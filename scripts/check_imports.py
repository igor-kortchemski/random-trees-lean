#!/usr/bin/env python3
"""Check BGW's import graph and its allowed dependency directions.

Standard library only. This script never invokes Lean or Lake. Exit status is zero
for a clean graph, one for graph violations, and two for command-line/input errors.
"""

from __future__ import annotations

import argparse
from pathlib import Path
import re
import sys

from import_layers import imports_in_file, module_name


ROOT = Path(__file__).resolve().parents[1]
PROJECT_PREFIXES = ("BGW", "BGWTest", "Challenge", "Solution")
EXTERNAL_ROOTS = {"Mathlib", "Std", "Lean", "Init", "Batteries", "Aesop", "Qq"}


class ImportGraph:
    """The scanned project graph, retaining missing targets for diagnostics."""

    def __init__(self, root: Path):
        self.root = root
        paths = sorted((root / "BGW").rglob("*.lean"))
        root_file = root / "BGW.lean"
        if root_file.is_file():
            paths.append(root_file)
        paths.extend(sorted((root / "BGWTest").rglob("*.lean")))
        self.paths = paths
        self.modules = {module_name(path, root): path for path in paths}
        self.imports = {name: imports_in_file(path) for name, path in self.modules.items()}

    @staticmethod
    def is_project(name: str) -> bool:
        return any(name == prefix or name.startswith(prefix + ".") for prefix in PROJECT_PREFIXES)

    @staticmethod
    def is_external(name: str) -> bool:
        return name.split(".", 1)[0] in EXTERNAL_ROOTS

    @staticmethod
    def in_namespace(name: str, prefix: str) -> bool:
        return name == prefix or name.startswith(prefix + ".")

    def bgw_imports(self, source: str) -> list[str]:
        return [target for target in self.imports[source]
                if target == "BGW" or target.startswith("BGW.")]

    def closure(self, start: str) -> set[str]:
        """Return the known BGW closure, ignoring missing targets already reported."""
        seen: set[str] = set()
        pending = list(self.bgw_imports(start))
        while pending:
            current = pending.pop()
            if current in seen or current not in self.modules:
                continue
            seen.add(current)
            pending.extend(self.bgw_imports(current))
        seen.discard(start)
        return seen

    def cycles(self) -> list[list[str]]:
        """Find elementary cycles deterministically with an iterative three-color DFS."""
        color: dict[str, int] = {}
        stack: list[str] = []
        cycles: set[tuple[str, ...]] = set()

        def canonical(cycle: list[str]) -> tuple[str, ...]:
            body = cycle[:-1]
            rotations = [tuple(body[i:] + body[:i] + [body[i]]) for i in range(len(body))]
            return min(rotations)

        def visit(start: str) -> None:
            frames: list[tuple[str, int]] = [(start, 0)]
            color[start] = 1
            stack.append(start)
            while frames:
                node, index = frames[-1]
                edges = sorted(target for target in self.imports[node]
                               if self.is_project(target) and target in self.modules)
                if index == len(edges):
                    frames.pop()
                    stack.pop()
                    color[node] = 2
                    continue
                frames[-1] = (node, index + 1)
                target = edges[index]
                if color.get(target, 0) == 0:
                    color[target] = 1
                    stack.append(target)
                    frames.append((target, 0))
                elif color.get(target) == 1:
                    begin = stack.index(target)
                    cycles.add(canonical(stack[begin:] + [target]))

        for name in sorted(self.modules):
            if color.get(name, 0) == 0:
                visit(name)
        return [list(cycle) for cycle in sorted(cycles)]

    def rank(self, name: str) -> int | None:
        """The layer order from scripts/import_layers.py."""
        if name == "BGW":
            return None
        parts = name.split(".")
        ranks = {
            "Analysis": 0, "Probability": 0, "Skorokhod": 0, "MetricMeasure": 0,
            "Tree": 1, "LocallyFinite": 1, "(top-level files)": 1,
            "StableTrees": 2, "ContinuumTrees": 3, "Combinatorics": 2,
            "Graph": 0, "Looptrees": 4,
        }
        return ranks.get(parts[1], 1 if len(parts) == 2 else None)

    def upward_edges(self) -> set[tuple[str, str]]:
        result = set()
        for source in self.modules:
            if not (source == "BGW" or source.startswith("BGW.")):
                continue
            source_rank = self.rank(source)
            if source_rank is None:
                continue
            for target in self.bgw_imports(source):
                if target not in self.modules:
                    continue
                target_rank = self.rank(target)
                if target_rank is not None and source_rank < target_rank:
                    result.add((source, target))
        return result


def read_baseline(path: Path) -> set[tuple[str, str]]:
    result = set()
    for number, raw in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        fields = line.split()
        if len(fields) != 2:
            raise ValueError(f"{path}:{number}: expected exactly 'SOURCE TARGET'")
        edge = (fields[0], fields[1])
        if edge in result:
            raise ValueError(f"{path}:{number}: duplicate baseline edge {' '.join(edge)}")
        result.add(edge)
    return result


def step5_violations(graph: ImportGraph) -> list[str]:
    """Step 5 layer rules, with exact module-name matching.

    1. Every `BGW.Probability.CompoundPoisson*` module reaches only `BGW.Probability.RealWalk` and
       `BGW.Probability.CompoundPoisson*` modules in BGW.
    2. Generic layers, global ratchet: no module of `BGW.Probability` or `BGW.Analysis` (aggregators
       included) reaches a stable-tree, tree, continuum-tree, locally-finite, combinatorics,
       looptree or generating-function module.
    3. Index-one analytic closure: `IndexOne.{Existence, CharFun, Analytic, Kernel, KernelAux}` reach
       only the explicit whitelist (no attraction, witness or tree module).
    4. Stable laws for 1 < θ ≤ 2: every `BGW.Probability.Stable*` module reaches only `RealWalk`,
       `LaplaceUniqueness`, `LaplaceContinuity`, `CompoundPoisson*`, `Analysis.StableKernel*` and
       `Probability.Stable*`; `Scalar.LimitLawExistence` additionally reaches exactly
       `Scalar.Analytic` and `Scalar.LimitLaw`. A fixed whitelist, never computed from the
       current closure.
    5. Clean process boundary: every BGW module that `StableTrees.StableProcessLaw` reaches belongs
       to the fixed 61-module whitelist, never computed from the current closure.
    """
    violations: list[str] = []
    cp = "BGW.Probability.CompoundPoisson"
    generic_forbidden = ("BGW.StableTrees", "BGW.Tree", "BGW.ContinuumTrees", "BGW.LocallyFinite",
                         "BGW.Combinatorics", "BGW.Looptrees", "BGW.GeneratingFunction")
    io = "BGW.StableTrees.IndexOne"
    analytic_roots = {f"{io}.{name}" for name in ("Existence", "CharFun", "Analytic", "Kernel", "KernelAux")}
    analytic_allowed = analytic_roots | {f"{io}.LawDefs", "BGW.Probability.ExpLogBounds",
                                         "BGW.Probability.LaplaceUniqueness",
                                         "BGW.Probability.LaplaceContinuity",
                                         "BGW.Probability.RealWalk"}
    optional_layers = ("BGW.Laminations", "BGW.Multitype", "BGW.RandomGrowth", "BGW.Spine")
    # Allow the one optional import of a non-optional module.
    # These six Gaussian-identification sources have the same designation.
    gaussian_identification = "BGW.Looptrees.GaussianIdentification"
    gaussian_identification_family = {gaussian_identification + suffix for suffix in (
        "", "AuxAsymptotics", "AuxConcentration", "AuxMirror", "AuxMoments", "AuxTransfer",
    )}
    cactus_optional_import = {"BGW.Looptrees.Cactus": "BGW.Multitype.TwoType.JansonStefansson"}
    # Allow the exact two Spine targets only through GaussianIdentification.
    gaussian_crt = "BGW.Looptrees.GaussianCRT"
    gaussian_crt_family = {gaussian_crt + suffix for suffix in (
        "", "AuxDistortion", "AuxGHLaw", "AuxGHLimit", "AuxJoint",
        "AuxPrefix", "AuxUniform", "AuxVertex",
    )}

    def spine_without_gaussian_identification(source: str) -> set[str]:
        seen: set[str] = set()
        pending = list(graph.bgw_imports(source))
        while pending:
            target = pending.pop()
            if target == gaussian_identification or target in seen:
                continue
            seen.add(target)
            if target in graph.modules:
                pending.extend(graph.bgw_imports(target))
        return seen & {"BGW.Spine.Trunk", "BGW.Spine.SizeBias"}

    # The allowance belongs only to these sources.
    labelled_mobile_sources = {"BGW.RandomMaps." + name for name in (
        "LabelledMobile",
        "LabelledMobileAuxBase",
        "LabelledMobileAuxBlackVisits",
        "LabelledMobileAuxBridgeLaw",
        "LabelledMobileAuxCanonicalGeometry",
        "LabelledMobileAuxContour",
        "LabelledMobileAuxContourEndpoints",
        "LabelledMobileAuxContourEnumeration",
        "LabelledMobileAuxContourLabels",
        "LabelledMobileAuxContourOrder",
        "LabelledMobileAuxContourRecognition",
        "LabelledMobileAuxContourReturns",
        "LabelledMobileAuxDFSLabels",
        "LabelledMobileAuxDartCycles",
        "LabelledMobileAuxFaceAddresses",
        "LabelledMobileAuxFaceDegree",
        "LabelledMobileAuxFaces",
        "LabelledMobileAuxForward",
        "LabelledMobileAuxForwardContour",
        "LabelledMobileAuxForwardFaces",
        "LabelledMobileAuxForwardTree",
        "LabelledMobileAuxGap",
        "LabelledMobileAuxGapWalk",
        "LabelledMobileAuxGeometry",
        "LabelledMobileAuxIncidence",
        "LabelledMobileAuxInsertion",
        "LabelledMobileAuxInverseContour",
        "LabelledMobileAuxInverseCounts",
        "LabelledMobileAuxInverseIncidence",
        "LabelledMobileAuxInverseTree",
        "LabelledMobileAuxJS",
        "LabelledMobileAuxOrientation",
        "LabelledMobileAuxReconstruction",
        "LabelledMobileAuxRecoveredTurns",
        "LabelledMobileAuxReinsertRotation",
        "LabelledMobileAuxReinsertion",
        "LabelledMobileAuxRotationRecovery",
        "LabelledMobileAuxTreeTraversal",
        "LabelledMobileAuxTurnOrder",
        "LabelledMobileAuxTurns",
        "LabelledMobileAuxWhite",
    )}
    labelled_mobile_targets = {
        "BGW.Multitype.TwoType.JansonStefansson",
        "BGW.Multitype.TwoType.Basic",
    }
    # Per-source allowlists of direct external BGW imports for two laminations modules.
    lam_direct_allow = {
        # This source has two direct suppliers, whose closures are also covered.
        "BGW.Laminations.SimplyGeneratedNoncrossingPartition": {
            "BGW.Combinatorics.NonCrossing.Law",
            "BGW.StableTrees.ExactPlaneTreeLaw",
        },
        # Six pairs, plus four `Aux` pairs inside those closures.
        "BGW.Laminations.FactorizationBrownianRegime": {
            "BGW.Multitype.TwoType.BorelZeroDensity", "BGW.Probability.SkorokhodLift",
        },
        "BGW.Laminations.FactorizationBrownianRegimeComparison": {
            "BGW.Combinatorics.NonCrossing.LongCycleFactorization",
            "BGW.Multitype.TwoType.FactorizationBrownianRegime",
            "BGW.Multitype.TwoType.LongCycleFactorization",
            "BGW.Multitype.TwoType.LongCycleFactorizationAuxFinite",
        },
        "BGW.Laminations.FactorizationBrownianRegimeAux": {
            "BGW.Multitype.TwoType.BorelZeroDensity", "BGW.Probability.SkorokhodLift",
        },
        "BGW.Laminations.FactorizationBrownianRegimeAuxPathLaw": {
            "BGW.Multitype.TwoType.BorelZeroDensity",
            "BGW.Multitype.TwoType.ExceptionalRootTransferRerootLawAux",
        },
        # Two primary pairs, eight helper pairs, and two additional pairs.
        "BGW.Laminations.FactorizationBrownianReductions": {
            "BGW.Combinatorics.NonCrossing.LongCycleFactorization",
            "BGW.Multitype.TwoType.ExceptionalRootTransferPathAux",
        },
        "BGW.Laminations.FactorizationBrownianReductionsAuxCoding": {
            "BGW.Combinatorics.NonCrossing.LongCycleFactorization",
            "BGW.Multitype.TwoType.ExceptionalRootTransferPathAux",
            "BGW.Multitype.TwoType.ExceptionalRootTransferRerootPathAux",
        },
        "BGW.Laminations.FactorizationBrownianReductionsAuxComplement": {
            "BGW.Combinatorics.NonCrossing.LongCycleFactorization",
            "BGW.Combinatorics.NonCrossing.LongCycleFactorizationAuxPerm",
            "BGW.Combinatorics.MinimalTranspositionFactorization",
        },
        "BGW.Laminations.FactorizationBrownianReductionsAuxCorners": {
            "BGW.Multitype.TwoType.ExceptionalRootTransferCornerAux",
        },
        "BGW.Laminations.FactorizationBrownianReductionsAuxSpanning": {
            "BGW.Combinatorics.NonCrossing.LongCycleFactorization",
            "BGW.Combinatorics.MinimalTranspositionFactorization",
            "BGW.Combinatorics.NonCrossing.GeodesicKrewerasAux2",
        },
        # Exact direct edges for the two suppliers.
        "BGW.Laminations.NoncrossingTreeCodingAux": {
            "BGW.Combinatorics.NonCrossingTree.Basic", "BGW.Tree.Height", "BGW.Tree.Forest",
            "BGW.Tree.ForestCycle", "BGW.Skorokhod.Continuous",
        },
        "BGW.Laminations.NoncrossingTreeCodingAuxJumpGrid": {"BGW.Tree.Height"},
        "BGW.Laminations.UniformlyEmbeddedTreeAuxFinite": {
            "BGW.Combinatorics.NonCrossingTree.Basic", "BGW.LocallyFinite.FiniteTreeDecode",
        },
        "BGW.Laminations.UniformlyEmbeddedTreeAuxJumps": {"BGW.Skorokhod.JumpEnumeration"},
        "BGW.Laminations.UniformlyEmbeddedTree": {
            "BGW.StableTrees.ExactPlaneTreeLaw", "BGW.Probability.SkorokhodLift",
        },
        # Exact direct edges of the two proof helpers.
        "BGW.Laminations.CodedRangeMeasurableAux": {"BGW.Skorokhod.JumpMatching"},
        "BGW.Laminations.CodedRangeMeasurableAuxJoint": {"BGW.Skorokhod.JumpEnumeration"},
        # Direct jump enumeration and matching.
        "BGW.Laminations.UniformJumpLabels": {
            "BGW.Skorokhod.JumpEnumeration", "BGW.Skorokhod.JumpMatching",
        },
        # The finite dissection law is the sole direct external import.
        "BGW.Laminations.UniformDissection": {"BGW.Combinatorics.Dissection.Law"},
        "BGW.Laminations.DecoratedFaces": {"BGW.Skorokhod.StepApprox"},
        # Direct external imports by source.
        "BGW.Laminations.TreeDissection": {
            "BGW.Combinatorics.Dissection.Basic", "BGW.Tree.FringeWalk", "BGW.Tree.Height",
        },
        "BGW.Laminations.TreeDissectionBridgeAux": {"BGW.Combinatorics.Dissection.Basic"},
        "BGW.Laminations.TreeDissectionPolygonAux": {"BGW.Tree.FringeWalk"},
        "BGW.Laminations.BrownianWalkApproximation": {"BGW.Skorokhod.Continuous"},
        "BGW.Laminations.BrownianWalkApproximationAux": {"BGW.Skorokhod.Continuous"},
        "BGW.Laminations.ConditionedDissection": {
            "BGW.StableTrees.BrownianExcursion", "BGW.LocallyFinite.Atoms",
            "BGW.Probability.WeakConvergence",
        },
        "BGW.Laminations.ConditionedDissectionBrownianAux": {"BGW.StableTrees.BrownianExcursion"},
        "BGW.Laminations.ConditionedDissectionStableAux": {"BGW.Skorokhod.JumpEnumeration"},
        # Only the direct external imports of ConditionedLeafClock.
        "BGW.Laminations.ConditionedLeafClock": {
            "BGW.StableTrees.LeafConditioning.LeafLimitsGeneral.WalkLattice",
            "BGW.StableTrees.LeafConditioning.LeafMass.LeafCountDeviation",
            "BGW.StableTrees.LeafConditioning.LeafLimits.TreeSizeRatioPeriodic",
            "BGW.StableTrees.LeafConditioning.Coding.Norming",
            "BGW.StableTrees.LeafConditioning.LeafLimits.LeafLukasiewiczLaw",
            "BGW.StableTrees.LeafConditioning.Coding.Defs",
            "BGW.StableTrees.LeafConditioning.LeafConcentration.Defs",
            "BGW.Probability.WeakConvergence",
            "BGW.Probability.SkorokhodLift",
        },
        "BGW.Laminations.Cadlag": {"BGW.Skorokhod.Basic", "BGW.Skorokhod.Vervaat",
                                            "BGW.Skorokhod.UnitPathRegularity"},
        # Exactly three direct cross-layer suppliers.
        "BGW.Laminations.RootModifiedResidualWalk": {
            "BGW.Spine.RootModifiedSize", "BGW.StableTrees.ExactPlaneTreeLaw",
        },
        "BGW.Laminations.SimplyGeneratedNoncrossingTree": {
            "BGW.Combinatorics.NonCrossingTree.ShapeLaw",
        },
        "BGW.Laminations.CadlagApproximation": {"BGW.Skorokhod.JumpMatching",
                                                "BGW.Skorokhod.VervaatStep",
                                                "BGW.Tree.Excursion"},
        # The stable lamination regularity module imports exactly these three stable suppliers.
        "BGW.Laminations.StableExcursion": {"BGW.StableTrees.StraddlingExcursionLaw",
                                            "BGW.StableTrees.StablePositiveJumps",
                                            "BGW.StableTrees.ExhaustionLadder",
                                            "BGW.StableTrees.StableExcursionPathRegularity"},
        # The two exact height suppliers of the chord relation.
        "BGW.Laminations.StableHeightChordRelation": {
            "BGW.StableTrees.ExcursionHeightReversal",
            "BGW.StableTrees.ExcursionHeightJumpClasses",
        },
        # The sole direct record-range supplier.
        "BGW.Laminations.StableDimension": {"BGW.StableTrees.RecordRangeDimension"},
        # The seven Brownian-regularity wrappers import only the lower implementation.
        "BGW.Laminations.BridgeDownwardOscillation": {"BGW.ContinuumTrees.BrownianPathRegularity"},
        "BGW.Laminations.BridgeUpwardOscillation": {"BGW.ContinuumTrees.BrownianPathRegularity"},
        "BGW.Laminations.BrownianAux": {"BGW.ContinuumTrees.BrownianPathRegularity"},
        "BGW.Laminations.BrownianOscillation": {"BGW.ContinuumTrees.BrownianPathRegularity"},
        "BGW.Laminations.LusinImage": {"BGW.ContinuumTrees.BrownianPathRegularity"},
        "BGW.Laminations.RotationRegularity": {"BGW.ContinuumTrees.BrownianPathRegularity"},
        "BGW.Laminations.VervaatRegularity": {"BGW.ContinuumTrees.BrownianPathRegularity"},
        "BGW.Laminations.Brownian": {"BGW.ContinuumTrees.BrownianBridgeUniqueMinimum"},
    }
    tree_free_probability = ("BGW.Probability.WeightedBridge", "BGW.Probability.TotalVariation",
                             "BGW.Probability.WordStatistics", "BGW.Probability.OneLargeJump",
                             "BGW.Probability.TailMoments", "BGW.Probability.ForestMaximum",
                             "BGW.Probability.Subexponential")
    # Exact generic-probability checker pairs.
    generic_probability_allow = {
        "BGW.Probability.OneLargeJump.RandomJumpBridge": {
            "BGW.Skorokhod.ExitPartition",
            "BGW.Skorokhod.Measurable",
            "BGW.Skorokhod.MeasurableCylinders",
            "BGW.Skorokhod.Scaling",
        },
        "BGW.Probability.OneLargeJump.RandomJumpBridgeAuxLimit": {
            "BGW.MetricMeasure.WeakPerturbation",
            "BGW.Skorokhod.Separable",
        },
        "BGW.Probability.OneLargeJump.RandomJumpBridgeAuxOneJump": {
            "BGW.Skorokhod.ExitPartition",
            "BGW.Skorokhod.Measurable",
            "BGW.Skorokhod.MeasurableCylinders",
            "BGW.Skorokhod.Scaling",
        },
        "BGW.Probability.OneLargeJump.LocalBigJump": {
            "BGW.Analysis.RegularVariation.Defs",
            "BGW.Analysis.RegularVariation.SlowVariation",
        },
        "BGW.Probability.OneLargeJump.LocalBigJumpAux": {
            "BGW.Analysis.RegularVariation.Defs",
            "BGW.Analysis.RegularVariation.SlowVariation",
        },
        "BGW.Probability.OneLargeJump.LocalBigJumpAuxModerate": {
            "BGW.Analysis.RegularVariation.MonotoneDensity",
        },
        "BGW.Probability.OneLargeJump.LocalBigJumpAuxModerateRatio": {
            "BGW.Analysis.RegularVariation.SlowVariation",
        },
    }
    # Exact witnessed transitive pairs; direct imports of these targets stay forbidden.
    generic_probability_transitive_allow = {
        "BGW.Probability.OneLargeJump.RandomJumpBridge": {
            "BGW.MetricMeasure.WeakPerturbation",
            "BGW.Skorokhod.Basic",
            "BGW.Skorokhod.CompleteMetric",
            "BGW.Skorokhod.CompleteMetricComparison",
            "BGW.Skorokhod.CompleteMetricCompleteness",
            "BGW.Skorokhod.CompleteMetricCore",
            "BGW.Skorokhod.CompleteMetricInterpolation",
            "BGW.Skorokhod.CompleteMetricLimits",
            "BGW.Skorokhod.CompleteMetricSpace",
            "BGW.Skorokhod.CompleteMetricTimeChange",
            "BGW.Skorokhod.CompleteMetricTopology",
            "BGW.Skorokhod.CompleteMetricUniform",
            "BGW.Skorokhod.Continuous",
            "BGW.Skorokhod.ExitPartitionAux",
            "BGW.Skorokhod.Restrict",
            "BGW.Skorokhod.RestrictContinuity",
            "BGW.Skorokhod.RestrictContinuityTimeChange",
            "BGW.Skorokhod.ScalingMultiplication",
            "BGW.Skorokhod.ScalingTimeChange",
            "BGW.Skorokhod.Separable",
            "BGW.Skorokhod.StepApprox",
            "BGW.Skorokhod.Tightness",
            "BGW.Skorokhod.TightnessDiscretization",
            "BGW.Skorokhod.TightnessMatching",
            "BGW.Skorokhod.TightnessPartitions",
            "BGW.Skorokhod.TimeChange",
        },
        "BGW.Probability.OneLargeJump.RandomJumpBridgeAuxCond": {
            "BGW.Skorokhod.Basic",
            "BGW.Skorokhod.CompleteMetric",
            "BGW.Skorokhod.CompleteMetricComparison",
            "BGW.Skorokhod.CompleteMetricCompleteness",
            "BGW.Skorokhod.CompleteMetricCore",
            "BGW.Skorokhod.CompleteMetricInterpolation",
            "BGW.Skorokhod.CompleteMetricLimits",
            "BGW.Skorokhod.CompleteMetricSpace",
            "BGW.Skorokhod.CompleteMetricTimeChange",
            "BGW.Skorokhod.CompleteMetricTopology",
            "BGW.Skorokhod.CompleteMetricUniform",
            "BGW.Skorokhod.Continuous",
            "BGW.Skorokhod.ExitPartition",
            "BGW.Skorokhod.ExitPartitionAux",
            "BGW.Skorokhod.Measurable",
            "BGW.Skorokhod.MeasurableCylinders",
            "BGW.Skorokhod.Restrict",
            "BGW.Skorokhod.RestrictContinuity",
            "BGW.Skorokhod.RestrictContinuityTimeChange",
            "BGW.Skorokhod.Scaling",
            "BGW.Skorokhod.ScalingMultiplication",
            "BGW.Skorokhod.ScalingTimeChange",
            "BGW.Skorokhod.Separable",
            "BGW.Skorokhod.StepApprox",
            "BGW.Skorokhod.Tightness",
            "BGW.Skorokhod.TightnessDiscretization",
            "BGW.Skorokhod.TightnessMatching",
            "BGW.Skorokhod.TightnessPartitions",
            "BGW.Skorokhod.TimeChange",
        },
        "BGW.Probability.OneLargeJump.RandomJumpBridgeAuxIndex": {
            "BGW.MetricMeasure.WeakPerturbation",
            "BGW.Skorokhod.Basic",
            "BGW.Skorokhod.CompleteMetric",
            "BGW.Skorokhod.CompleteMetricComparison",
            "BGW.Skorokhod.CompleteMetricCompleteness",
            "BGW.Skorokhod.CompleteMetricCore",
            "BGW.Skorokhod.CompleteMetricInterpolation",
            "BGW.Skorokhod.CompleteMetricLimits",
            "BGW.Skorokhod.CompleteMetricSpace",
            "BGW.Skorokhod.CompleteMetricTimeChange",
            "BGW.Skorokhod.CompleteMetricTopology",
            "BGW.Skorokhod.CompleteMetricUniform",
            "BGW.Skorokhod.Continuous",
            "BGW.Skorokhod.ExitPartition",
            "BGW.Skorokhod.ExitPartitionAux",
            "BGW.Skorokhod.Measurable",
            "BGW.Skorokhod.MeasurableCylinders",
            "BGW.Skorokhod.Restrict",
            "BGW.Skorokhod.RestrictContinuity",
            "BGW.Skorokhod.RestrictContinuityTimeChange",
            "BGW.Skorokhod.Scaling",
            "BGW.Skorokhod.ScalingMultiplication",
            "BGW.Skorokhod.ScalingTimeChange",
            "BGW.Skorokhod.Separable",
            "BGW.Skorokhod.StepApprox",
            "BGW.Skorokhod.Tightness",
            "BGW.Skorokhod.TightnessDiscretization",
            "BGW.Skorokhod.TightnessMatching",
            "BGW.Skorokhod.TightnessPartitions",
            "BGW.Skorokhod.TimeChange",
        },
        "BGW.Probability.OneLargeJump.RandomJumpBridgeAuxLimit": {
            "BGW.Skorokhod.Basic",
            "BGW.Skorokhod.CompleteMetric",
            "BGW.Skorokhod.CompleteMetricComparison",
            "BGW.Skorokhod.CompleteMetricCompleteness",
            "BGW.Skorokhod.CompleteMetricCore",
            "BGW.Skorokhod.CompleteMetricInterpolation",
            "BGW.Skorokhod.CompleteMetricLimits",
            "BGW.Skorokhod.CompleteMetricSpace",
            "BGW.Skorokhod.CompleteMetricTimeChange",
            "BGW.Skorokhod.CompleteMetricTopology",
            "BGW.Skorokhod.CompleteMetricUniform",
            "BGW.Skorokhod.Continuous",
            "BGW.Skorokhod.ExitPartition",
            "BGW.Skorokhod.ExitPartitionAux",
            "BGW.Skorokhod.Measurable",
            "BGW.Skorokhod.MeasurableCylinders",
            "BGW.Skorokhod.Restrict",
            "BGW.Skorokhod.RestrictContinuity",
            "BGW.Skorokhod.RestrictContinuityTimeChange",
            "BGW.Skorokhod.Scaling",
            "BGW.Skorokhod.ScalingMultiplication",
            "BGW.Skorokhod.ScalingTimeChange",
            "BGW.Skorokhod.StepApprox",
            "BGW.Skorokhod.Tightness",
            "BGW.Skorokhod.TightnessDiscretization",
            "BGW.Skorokhod.TightnessMatching",
            "BGW.Skorokhod.TightnessPartitions",
            "BGW.Skorokhod.TimeChange",
        },
        "BGW.Probability.OneLargeJump.RandomJumpBridgeAuxOneJump": {
            "BGW.Skorokhod.Basic",
            "BGW.Skorokhod.CompleteMetric",
            "BGW.Skorokhod.CompleteMetricComparison",
            "BGW.Skorokhod.CompleteMetricCompleteness",
            "BGW.Skorokhod.CompleteMetricCore",
            "BGW.Skorokhod.CompleteMetricInterpolation",
            "BGW.Skorokhod.CompleteMetricLimits",
            "BGW.Skorokhod.CompleteMetricSpace",
            "BGW.Skorokhod.CompleteMetricTimeChange",
            "BGW.Skorokhod.CompleteMetricTopology",
            "BGW.Skorokhod.CompleteMetricUniform",
            "BGW.Skorokhod.Continuous",
            "BGW.Skorokhod.ExitPartitionAux",
            "BGW.Skorokhod.Restrict",
            "BGW.Skorokhod.RestrictContinuity",
            "BGW.Skorokhod.RestrictContinuityTimeChange",
            "BGW.Skorokhod.ScalingMultiplication",
            "BGW.Skorokhod.ScalingTimeChange",
            "BGW.Skorokhod.Separable",
            "BGW.Skorokhod.StepApprox",
            "BGW.Skorokhod.Tightness",
            "BGW.Skorokhod.TightnessDiscretization",
            "BGW.Skorokhod.TightnessMatching",
            "BGW.Skorokhod.TightnessPartitions",
            "BGW.Skorokhod.TimeChange",
        },
        "BGW.Probability.OneLargeJump.RandomJumpBridgeAuxPath": {
            "BGW.Skorokhod.Basic",
            "BGW.Skorokhod.CompleteMetric",
            "BGW.Skorokhod.CompleteMetricComparison",
            "BGW.Skorokhod.CompleteMetricCompleteness",
            "BGW.Skorokhod.CompleteMetricCore",
            "BGW.Skorokhod.CompleteMetricInterpolation",
            "BGW.Skorokhod.CompleteMetricLimits",
            "BGW.Skorokhod.CompleteMetricSpace",
            "BGW.Skorokhod.CompleteMetricTimeChange",
            "BGW.Skorokhod.CompleteMetricTopology",
            "BGW.Skorokhod.CompleteMetricUniform",
            "BGW.Skorokhod.Continuous",
            "BGW.Skorokhod.ExitPartition",
            "BGW.Skorokhod.ExitPartitionAux",
            "BGW.Skorokhod.Measurable",
            "BGW.Skorokhod.MeasurableCylinders",
            "BGW.Skorokhod.Restrict",
            "BGW.Skorokhod.RestrictContinuity",
            "BGW.Skorokhod.RestrictContinuityTimeChange",
            "BGW.Skorokhod.Scaling",
            "BGW.Skorokhod.ScalingMultiplication",
            "BGW.Skorokhod.ScalingTimeChange",
            "BGW.Skorokhod.Separable",
            "BGW.Skorokhod.StepApprox",
            "BGW.Skorokhod.Tightness",
            "BGW.Skorokhod.TightnessDiscretization",
            "BGW.Skorokhod.TightnessMatching",
            "BGW.Skorokhod.TightnessPartitions",
            "BGW.Skorokhod.TimeChange",
        },
        "BGW.Probability.OneLargeJump.RandomJumpBridgeAuxTime": {
            "BGW.MetricMeasure.WeakPerturbation",
            "BGW.Skorokhod.Basic",
            "BGW.Skorokhod.CompleteMetric",
            "BGW.Skorokhod.CompleteMetricComparison",
            "BGW.Skorokhod.CompleteMetricCompleteness",
            "BGW.Skorokhod.CompleteMetricCore",
            "BGW.Skorokhod.CompleteMetricInterpolation",
            "BGW.Skorokhod.CompleteMetricLimits",
            "BGW.Skorokhod.CompleteMetricSpace",
            "BGW.Skorokhod.CompleteMetricTimeChange",
            "BGW.Skorokhod.CompleteMetricTopology",
            "BGW.Skorokhod.CompleteMetricUniform",
            "BGW.Skorokhod.Continuous",
            "BGW.Skorokhod.ExitPartition",
            "BGW.Skorokhod.ExitPartitionAux",
            "BGW.Skorokhod.Measurable",
            "BGW.Skorokhod.MeasurableCylinders",
            "BGW.Skorokhod.Restrict",
            "BGW.Skorokhod.RestrictContinuity",
            "BGW.Skorokhod.RestrictContinuityTimeChange",
            "BGW.Skorokhod.Scaling",
            "BGW.Skorokhod.ScalingMultiplication",
            "BGW.Skorokhod.ScalingTimeChange",
            "BGW.Skorokhod.Separable",
            "BGW.Skorokhod.StepApprox",
            "BGW.Skorokhod.Tightness",
            "BGW.Skorokhod.TightnessDiscretization",
            "BGW.Skorokhod.TightnessMatching",
            "BGW.Skorokhod.TightnessPartitions",
            "BGW.Skorokhod.TimeChange",
        },
        "BGW.Probability.OneLargeJump.LocalBigJump": {
            "BGW.Analysis.RegularVariation.MonotoneDensity",
        },
        "BGW.Probability.OneLargeJump.LocalBigJumpAuxModerate": {
            "BGW.Analysis.RegularVariation.Defs",
            "BGW.Analysis.RegularVariation.SlowVariation",
        },
        "BGW.Probability.OneLargeJump.LocalBigJumpAuxModerateRatio": {
            "BGW.Analysis.RegularVariation.Defs",
            "BGW.Analysis.RegularVariation.MonotoneDensity",
        },
        "BGW.Probability.OneLargeJump.LocalBigJumpAuxWindows": {
            "BGW.Analysis.RegularVariation.Defs",
            "BGW.Analysis.RegularVariation.SlowVariation",
        },
    }
    light_tree = {"BGW.Tree.Width", "BGW.Tree.GraphMetric", "BGW.Tree.MarkedCount"}
    light_tree_dirs = ("BreadthFirst",)
    light_tree_forbidden = ("BGW.Probability", "BGW.LocallyFinite", "BGW.StableTrees",
                            "BGW.ContinuumTrees", "BGW.MetricMeasure")
    stable = "BGW.Probability.Stable"
    stable_allowed = {"BGW.Probability.RealWalk", "BGW.Probability.LaplaceUniqueness",
                      "BGW.Probability.LaplaceContinuity"}
    limit_existence = "BGW.StableTrees.Scalar.LimitLawExistence"
    limit_existence_extra = {"BGW.StableTrees.Scalar.Analytic", "BGW.StableTrees.Scalar.LimitLaw"}
    sc = "BGW.StableTrees.Scalar"
    slice3_scalar = {f"{sc}.{m}" for m in ("Analytic", "LimitLaw", "Density", "LimitLawExistence",
                                           "DensityNonneg", "DensityLawAnalytic")}
    slice3_roots = {f"{sc}.LimitLawExistence", f"{sc}.DensityNonneg", f"{sc}.DensityLawAnalytic",
                    "BGW.StableTrees.StableLaw", "BGW.StableTrees.StableLawAnalytic"}
    process_boundary_allowed = {
        "BGW.Analysis.StableKernel.Power",
        "BGW.MetricMeasure.WeakPerturbation",
        "BGW.Probability.CompoundPoisson.Basic",
        "BGW.Probability.CompoundPoisson.Transforms",
        "BGW.Probability.LaplaceContinuity",
        "BGW.Probability.LaplaceUniqueness",
        "BGW.Probability.RealWalk",
        "BGW.Probability.RealWalkExitCount",
        "BGW.Probability.RealWalkExits",
        "BGW.Probability.RealWalkMaximal",
        "BGW.Probability.Stable.Power",
        "BGW.Probability.WeakConvergence",
        "BGW.Skorokhod.Basic",
        "BGW.Skorokhod.CompleteMetric",
        "BGW.Skorokhod.CompleteMetricComparison",
        "BGW.Skorokhod.CompleteMetricCompleteness",
        "BGW.Skorokhod.CompleteMetricCore",
        "BGW.Skorokhod.CompleteMetricInterpolation",
        "BGW.Skorokhod.CompleteMetricLimits",
        "BGW.Skorokhod.CompleteMetricSpace",
        "BGW.Skorokhod.CompleteMetricTimeChange",
        "BGW.Skorokhod.CompleteMetricTopology",
        "BGW.Skorokhod.CompleteMetricUniform",
        "BGW.Skorokhod.Continuous",
        "BGW.Skorokhod.ExitPartition",
        "BGW.Skorokhod.ExitPartitionAux",
        "BGW.Skorokhod.Measurable",
        "BGW.Skorokhod.MeasurableCylinders",
        "BGW.Skorokhod.MeasurableExtrema",
        "BGW.Skorokhod.MeasurableJumps",
        "BGW.Skorokhod.MeasurableLaws",
        "BGW.Skorokhod.MeasurableMaps",
        "BGW.Skorokhod.Restrict",
        "BGW.Skorokhod.RestrictContinuity",
        "BGW.Skorokhod.RestrictContinuityTimeChange",
        "BGW.Skorokhod.Scaling",
        "BGW.Skorokhod.ScalingMultiplication",
        "BGW.Skorokhod.ScalingTimeChange",
        "BGW.Skorokhod.Separable",
        "BGW.Skorokhod.StepApprox",
        "BGW.Skorokhod.Tightness",
        "BGW.Skorokhod.TightnessDiscretization",
        "BGW.Skorokhod.TightnessMatching",
        "BGW.Skorokhod.TightnessPartitions",
        "BGW.Skorokhod.TimeChange",
        "BGW.StableTrees.RealAttraction",
        "BGW.StableTrees.RealAttractionBounds",
        "BGW.StableTrees.RealWalkTightness",
        "BGW.StableTrees.Scalar.Analytic",
        "BGW.StableTrees.Scalar.Density",
        "BGW.StableTrees.Scalar.DensityLawAnalytic",
        "BGW.StableTrees.Scalar.DensityNonneg",
        "BGW.StableTrees.Scalar.LimitLaw",
        "BGW.StableTrees.Scalar.LimitLawExistence",
        "BGW.StableTrees.StableLaw",
        "BGW.StableTrees.StableLevyLaw",
        "BGW.StableTrees.StableProcessCompactness",
        "BGW.StableTrees.StableProcessLaw",
        "BGW.StableTrees.StableProcessLimits",
        "BGW.StableTrees.WalkPathFDD",
        "BGW.StableTrees.WalkPathTightness",
    }
    for source in sorted(graph.modules):
        closure = graph.closure(source)
        if graph.in_namespace(source, cp):
            for target in sorted(closure):
                if not (target == "BGW.Probability.RealWalk" or graph.in_namespace(target, cp)):
                    violations.append(f"forbidden compound-Poisson dependency: {source} -> {target}")
        if (graph.in_namespace(source, "BGW.Probability")
                or graph.in_namespace(source, "BGW.Analysis")):
            for target in sorted(closure):
                if any(graph.in_namespace(target, f) for f in generic_forbidden):
                    violations.append(f"forbidden generic-layer dependency: {source} -> {target}")
        if source in analytic_roots:
            for target in sorted(closure):
                if not (target in analytic_allowed or graph.in_namespace(target, cp)):
                    violations.append(f"forbidden index-one analytic dependency: {source} -> {target}")
        if source in light_tree or any(graph.in_namespace(source, f"BGW.Tree.{d}") for d in light_tree_dirs):
            # Light tree modules: no probability, locally finite, stable, continuum or
            # metric-measure dependency.
            for target in sorted(closure):
                if any(graph.in_namespace(target, f) for f in light_tree_forbidden):
                    violations.append(f"forbidden light-tree dependency: {source} -> {target}")
        # Optional layers: laminations, spines and multitype trees stay outside `import BGW`;
        # only `Laminations.Finite` may reach `Combinatorics.NonCrossing`, only
        # `Laminations.Continuous` may reach `ContinuumTrees`, and only `Multitype.TwoType.NoncrossingPartitionCollapse` may reach
        # `Combinatorics.NonCrossing` among the multitype modules.
        if (not any(graph.in_namespace(source, l) for l in optional_layers)
                and (source == "BGW" or source.startswith("BGW."))):
            # `BGW.Looptrees.Cactus` alone may import `BGW.Multitype.TwoType.JansonStefansson`
            # (its closure reaches `TwoType.Basic`), and that is its sole direct optional import.
            # The exemption is per source: it covers that one import and its closure for `Cactus`
            # only.
            # Any other direct optional import of `Cactus`, any optional module reached otherwise,
            # every other source (the helper `CactusAux` and any importer of `Cactus` included) and
            # the reverse direction (no `import BGW` reaching the looptree layer, enforced by the
            # step-4 rule below) are unchanged.
            cactus_target = cactus_optional_import.get(source)
            exempt: set[str] = set()
            if cactus_target is not None:
                exempt = {cactus_target} | graph.closure(cactus_target)
            flagged = {t for t in graph.bgw_imports(source)
                       if cactus_target is not None and t != cactus_target
                       and any(graph.in_namespace(t, l) for l in optional_layers)}
            # One optional target for this source alone.
            if source == "BGW.Combinatorics.Dissection.SpineDeviation":
                exempt.add("BGW.Spine.SizeBias")
            # This source reaches SizeBias through SpineDeviation.
            if source == "BGW.Combinatorics.Dissection.RandomThreshold":
                exempt.add("BGW.Spine.SizeBias")
            # Transitive SizeBias reach through RandomThreshold.
            if source in {
                "BGW.Combinatorics.Dissection.GaussianLimit",
                "BGW.Combinatorics.Dissection.MomentConvergence",
            }:
                exempt.add("BGW.Spine.SizeBias")
            # Reach through the ordinary LeafCountCut import.
            if source == "BGW.Combinatorics.Dissection.MomentConvergence":
                exempt.update({"BGW.Spine.LeafCountCut", "BGW.Spine.GenerationSizeBias"})
            # Exact optional-layer reach from the scalar cutting module.
            if source == "BGW.StableTrees.Scalar.HeightTailCutting":
                exempt.update({"BGW.Spine.GenerationSizeBias", "BGW.Spine.SizeBias"})
            if source in gaussian_identification_family:
                exempt.update(("BGW.Spine.Trunk", "BGW.Spine.SizeBias"))
            # Only BrownianLooptree, and only through its direct Rémy process import.
            if source == "BGW.Looptrees.BrownianLooptree":
                remy_process = "BGW.RandomGrowth.RemyProcess"
                direct = set(graph.bgw_imports(source))
                if remy_process in direct:
                    bypass = set()
                    pending = list(direct - {remy_process})
                    while pending:
                        target = pending.pop()
                        if target in bypass or target == remy_process:
                            continue
                        bypass.add(target)
                        pending.extend(graph.bgw_imports(target))
                    remy_targets = {remy_process, "BGW.RandomGrowth.RemyLoopGlu",
                                    "BGW.RandomGrowth.PlanePreferential"}
                    exempt.update((remy_targets & ({remy_process} | graph.closure(remy_process)))
                                  - bypass)
            if source in gaussian_crt_family:
                through_supplier = {"BGW.Spine.Trunk", "BGW.Spine.SizeBias"} & graph.closure(
                    gaussian_identification
                )
                exempt.update(through_supplier - spine_without_gaussian_identification(source))
            flagged |= {t for t in closure - exempt
                        if any(graph.in_namespace(t, l) for l in optional_layers)}
            if source in labelled_mobile_sources:
                flagged -= labelled_mobile_targets
            # Exact scoop-law closure pairs.
            flagged -= {
                # The comparison module has this exact closure pair.
                "BGW.RandomMaps.PlanarRotationComparison": {
                    "BGW.Multitype.TwoType.Basic",
                    "BGW.Multitype.TwoType.JansonStefansson",
                },
                "BGW.RandomMaps.ScoopLaw": {
                    "BGW.Multitype.TwoType.Basic",
                    "BGW.Multitype.TwoType.CountConditioning",
                    "BGW.Multitype.TwoType.GeometricDegrees",
                    "BGW.Multitype.TwoType.GeometricReduction",
                    "BGW.Multitype.TwoType.JansonStefansson",
                },
                "BGW.RandomMaps.ScoopLawAuxBase": {
                    "BGW.Multitype.TwoType.Basic",
                    "BGW.Multitype.TwoType.JansonStefansson",
                },
                "BGW.RandomMaps.ScoopLawAuxCell": {
                    "BGW.Multitype.TwoType.Basic",
                    "BGW.Multitype.TwoType.CountConditioning",
                    "BGW.Multitype.TwoType.GeometricDegrees",
                    "BGW.Multitype.TwoType.GeometricReduction",
                    "BGW.Multitype.TwoType.JansonStefansson",
                },
                "BGW.RandomMaps.ScoopLawAuxCore": {
                    "BGW.Multitype.TwoType.Basic",
                    "BGW.Multitype.TwoType.CountConditioning",
                    "BGW.Multitype.TwoType.GeometricDegrees",
                    "BGW.Multitype.TwoType.GeometricReduction",
                    "BGW.Multitype.TwoType.JansonStefansson",
                },
                "BGW.RandomMaps.ScoopLawAuxFree": {
                    "BGW.Multitype.TwoType.Basic",
                    "BGW.Multitype.TwoType.CountConditioning",
                    "BGW.Multitype.TwoType.GeometricDegrees",
                    "BGW.Multitype.TwoType.GeometricReduction",
                    "BGW.Multitype.TwoType.JansonStefansson",
                },
                "BGW.RandomMaps.ScoopLawAuxFreeBase": {
                    "BGW.Multitype.TwoType.Basic",
                    "BGW.Multitype.TwoType.CountConditioning",
                    "BGW.Multitype.TwoType.GeometricDegrees",
                    "BGW.Multitype.TwoType.GeometricReduction",
                    "BGW.Multitype.TwoType.JansonStefansson",
                },
                "BGW.RandomMaps.ScoopLawAuxGH": {
                    "BGW.Multitype.TwoType.Basic",
                    "BGW.Multitype.TwoType.JansonStefansson",
                },
                "BGW.RandomMaps.ScoopLawAuxParity": {
                    "BGW.Multitype.TwoType.Basic",
                    "BGW.Multitype.TwoType.GeometricDegrees",
                    "BGW.Multitype.TwoType.GeometricReduction",
                    "BGW.Multitype.TwoType.JansonStefansson",
                },
                "BGW.RandomMaps.ScoopLawAuxPartition": {
                    "BGW.Multitype.TwoType.Basic",
                    "BGW.Multitype.TwoType.CountConditioning",
                    "BGW.Multitype.TwoType.GeometricDegrees",
                    "BGW.Multitype.TwoType.GeometricReduction",
                    "BGW.Multitype.TwoType.JansonStefansson",
                },
                "BGW.RandomMaps.ScoopLawAuxSplitWeights": {
                    "BGW.Multitype.TwoType.Basic",
                    "BGW.Multitype.TwoType.JansonStefansson",
                },
                "BGW.RandomMaps.ScoopLawAuxTail": {
                    "BGW.Multitype.TwoType.Basic",
                    "BGW.Multitype.TwoType.CountConditioning",
                    "BGW.Multitype.TwoType.GeometricDegrees",
                    "BGW.Multitype.TwoType.GeometricReduction",
                    "BGW.Multitype.TwoType.JansonStefansson",
                },
                "BGW.RandomMaps.ScoopLawAuxTransport": {
                    "BGW.Multitype.TwoType.Basic",
                    "BGW.Multitype.TwoType.CountConditioning",
                    "BGW.Multitype.TwoType.GeometricDegrees",
                    "BGW.Multitype.TwoType.GeometricReduction",
                    "BGW.Multitype.TwoType.JansonStefansson",
                },
                "BGW.RandomMaps.ScoopLawAuxWeights": {
                    "BGW.Multitype.TwoType.Basic",
                    "BGW.Multitype.TwoType.JansonStefansson",
                },
            # Exact optional-layer closure pairs.
                "BGW.RandomMaps.ScoopBoltzmannTriangulation": {
                    "BGW.Multitype.TwoType.Basic",
                    "BGW.Multitype.TwoType.JansonStefansson",
                    "BGW.Multitype.TwoType.GeometricReduction",
                },
                "BGW.RandomMaps.ScoopBoltzmannTriangulationAuxWeights": {
                    "BGW.Multitype.TwoType.Basic",
                    "BGW.Multitype.TwoType.JansonStefansson",
                    "BGW.Multitype.TwoType.GeometricReduction",
                },
                "BGW.RandomMaps.ScoopBoltzmannTriangulationAuxTree": {
                    "BGW.Multitype.TwoType.Basic",
                    "BGW.Multitype.TwoType.JansonStefansson",
                },
                "BGW.RandomMaps.ScoopBoltzmannTriangulationAuxPrivate": {
                    "BGW.Multitype.TwoType.Basic",
                    "BGW.Multitype.TwoType.JansonStefansson",
                },
            # Exact optional-layer closure pairs.
                "BGW.RandomMaps.SimpleBoundaryTriangulationEnumeration": {
                    "BGW.Multitype.TwoType.Basic",
                    "BGW.Multitype.TwoType.JansonStefansson",
                },
                "BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxCore": {
                    "BGW.Multitype.TwoType.Basic",
                    "BGW.Multitype.TwoType.JansonStefansson",
                },
                "BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxMaps": {
                    "BGW.Multitype.TwoType.Basic",
                    "BGW.Multitype.TwoType.JansonStefansson",
                },
                "BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxMonogon": {
                    "BGW.Multitype.TwoType.Basic",
                    "BGW.Multitype.TwoType.JansonStefansson",
                },
                "BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxRootEdge": {
                    "BGW.Multitype.TwoType.Basic",
                    "BGW.Multitype.TwoType.JansonStefansson",
                },
                "BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxRootIso": {
                    "BGW.Multitype.TwoType.Basic",
                    "BGW.Multitype.TwoType.JansonStefansson",
                },
                "BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxRootSplit": {
                    "BGW.Multitype.TwoType.Basic",
                    "BGW.Multitype.TwoType.JansonStefansson",
                },
                "BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxRootPieces": {
                    "BGW.Multitype.TwoType.Basic",
                    "BGW.Multitype.TwoType.JansonStefansson",
                },
                "BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxRootCount": {
                    "BGW.Multitype.TwoType.Basic",
                    "BGW.Multitype.TwoType.JansonStefansson",
                },
            }.get(source, set())
            # Scoop gluing.
            flagged -= {
                "BGW.RandomMaps.ScoopAuxGlue": {
                    "BGW.Multitype.TwoType.Basic",
                    "BGW.Multitype.TwoType.JansonStefansson",
                },
                "BGW.RandomMaps.ScoopAuxGlueBase": {
                    "BGW.Multitype.TwoType.Basic",
                    "BGW.Multitype.TwoType.JansonStefansson",
                },
                "BGW.RandomMaps.ScoopAuxGlueContour": {
                    "BGW.Multitype.TwoType.Basic",
                    "BGW.Multitype.TwoType.JansonStefansson",
                },
                "BGW.RandomMaps.ScoopAuxGlueCorners": {
                    "BGW.Multitype.TwoType.Basic",
                    "BGW.Multitype.TwoType.JansonStefansson",
                },
                "BGW.RandomMaps.ScoopAuxGlueCounting": {
                    "BGW.Multitype.TwoType.Basic",
                    "BGW.Multitype.TwoType.JansonStefansson",
                },
                "BGW.RandomMaps.ScoopAuxGlueCut": {
                    "BGW.Multitype.TwoType.Basic",
                    "BGW.Multitype.TwoType.JansonStefansson",
                },
                "BGW.RandomMaps.ScoopAuxGlueEuler": {
                    "BGW.Multitype.TwoType.Basic",
                    "BGW.Multitype.TwoType.JansonStefansson",
                },
                "BGW.RandomMaps.ScoopAuxGlueOrbitCounting": {
                    "BGW.Multitype.TwoType.Basic",
                    "BGW.Multitype.TwoType.JansonStefansson",
                },
                "BGW.RandomMaps.ScoopAuxGlueRecover": {
                    "BGW.Multitype.TwoType.Basic",
                    "BGW.Multitype.TwoType.JansonStefansson",
                },
                "BGW.RandomMaps.ScoopAuxGlueRecoverTree": {
                    "BGW.Multitype.TwoType.Basic",
                    "BGW.Multitype.TwoType.JansonStefansson",
                },
                "BGW.RandomMaps.ScoopAuxGlueRotation": {
                    "BGW.Multitype.TwoType.Basic",
                    "BGW.Multitype.TwoType.JansonStefansson",
                },
                "BGW.RandomMaps.ScoopAuxGlueSingle": {
                    "BGW.Multitype.TwoType.Basic",
                    "BGW.Multitype.TwoType.JansonStefansson",
                },
                "BGW.RandomMaps.ScoopAuxGlueSplitStats": {
                    "BGW.Multitype.TwoType.Basic",
                    "BGW.Multitype.TwoType.JansonStefansson",
                },
                "BGW.RandomMaps.ScoopAuxGlueTreeCode": {
                    "BGW.Multitype.TwoType.Basic",
                    "BGW.Multitype.TwoType.JansonStefansson",
                },
                "BGW.RandomMaps.ScoopAuxGlueVertex": {
                    "BGW.Multitype.TwoType.Basic",
                    "BGW.Multitype.TwoType.JansonStefansson",
                },
            }.get(source, set())
            # Only these five sources may reach these two targets.
            if source in {
                "BGW.RandomMaps.Scoop",
                "BGW.RandomMaps.ScoopAuxEuler",
                "BGW.RandomMaps.ScoopAuxEulerGraph",
                "BGW.RandomMaps.ScoopAuxEulerOrbits",
                "BGW.RandomMaps.ScoopAuxSplit",
                "BGW.RandomMaps.ScoopAuxSplitBase",
                "BGW.RandomMaps.ScoopAuxSplitCount",
                "BGW.RandomMaps.ScoopAuxSplitEulerSplit",
                "BGW.RandomMaps.ScoopAuxSplitFill",
                "BGW.RandomMaps.ScoopAuxSplitFillFacts",
                "BGW.RandomMaps.ScoopAuxSplitGraph",
                "BGW.RandomMaps.ScoopAuxSplitIso",
                "BGW.RandomMaps.ScoopAuxSplitIsoMore",
                "BGW.RandomMaps.ScoopAuxSplitOrbits",
                "BGW.RandomMaps.ScoopAuxSplitTree",
                "BGW.RandomMaps.ScoopAuxSplitTreeFacts",
            }:
                flagged -= {
                    "BGW.Multitype.TwoType.JansonStefansson",
                    "BGW.Multitype.TwoType.Basic",
                }
            for target in sorted(flagged):
                violations.append(f"forbidden optional-layer dependency: {source} -> {target}")
        if graph.in_namespace(source, "BGW.Multitype") and source not in (
                "BGW.Multitype.TwoType.NoncrossingPartitionCollapse", "BGW.Multitype.TwoType", "BGW.Multitype"):
            for target in sorted(closure):
                if graph.in_namespace(target, "BGW.Combinatorics"):
                    violations.append(f"forbidden multitype dependency: {source} -> {target}")
        lam_gates = ("BGW.Laminations", "BGW.Laminations.Finite", "BGW.Laminations.Continuous")
        if graph.in_namespace(source, "BGW.Laminations") and source not in lam_gates:
            # Other laminations modules reach outside modules only through the two gate modules.
            through_gates = set().union(*(graph.closure(g) for g in lam_gates[1:]
                                          if g in graph.modules))
            # `Laminations.Cadlag` and `Laminations.CadlagApproximation` each keep a per-source
            # allowlist of direct external BGW imports (`lam_direct_allow`), with the transitive
            # closures of those imports. A module inherits an allowance only by actually reaching an
            # allowlisted module (as with the gates), and then only the closure of that module's
            # allowlist; a direct external import is permitted only from the allowlisted source
            # itself or from a gate closure, so a helper such as `CadlagApproximationAux` (which
            # imports `Cadlag` only) is covered by inheritance, not by name, and any new
            # direct import it made would be reported.
            allowed_targets = set(through_gates)
            for holder in ({source} | closure) & set(lam_direct_allow):
                for imported in lam_direct_allow[holder]:
                    if imported in graph.modules:
                        allowed_targets |= {imported} | graph.closure(imported)
            direct_ok = through_gates | lam_direct_allow.get(source, set())
            for target in sorted(closure):
                if (target.startswith("BGW.") and not graph.in_namespace(target, "BGW.Laminations")
                        and target not in allowed_targets):
                    violations.append(f"forbidden laminations dependency: {source} -> {target}")
            for target in sorted(graph.bgw_imports(source)):
                if (target.startswith("BGW.") and not graph.in_namespace(target, "BGW.Laminations")
                        and target in allowed_targets and target not in direct_ok):
                    violations.append(f"forbidden laminations direct import: {source} -> {target}")
        if any(graph.in_namespace(source, p) for p in tree_free_probability):
            # Generic probability remains tree-free: no tree, locally finite, stable-tree, looptree
            # or other application module.
            for target in sorted(closure):
                if target in generic_probability_allow.get(source, ()):
                    continue
                if (target in generic_probability_transitive_allow.get(source, ())
                        and target not in graph.bgw_imports(source)):
                    continue
                if target.startswith("BGW.") and not graph.in_namespace(target, "BGW.Probability"):
                    violations.append(f"forbidden generic-probability dependency: {source} -> {target}")
        if graph.in_namespace(source, "BGW.Geometry.Dimension"):
            # Generic dimension tools: Mathlib only.
            for target in sorted(closure):
                if not graph.in_namespace(target, "BGW.Geometry.Dimension"):
                    violations.append(f"forbidden generic-dimension dependency: {source} -> {target}")
        if source in slice3_roots and source != limit_existence:
            # A fixed positive whitelist for the analytic stable-law roots; `StableLaw` itself is
            # allowed only for `StableLawAnalytic`.
            for target in sorted(closure):
                ok = (target in stable_allowed or target in slice3_scalar
                      or graph.in_namespace(target, cp)
                      or graph.in_namespace(target, "BGW.Analysis.StableKernel")
                      or graph.in_namespace(target, stable)
                      or (source == "BGW.StableTrees.StableLawAnalytic"
                          and target == "BGW.StableTrees.StableLaw"))
                if not ok:
                    violations.append(f"forbidden stable-law analytic dependency: {source} -> {target}")
        if source == "BGW.StableTrees.StableProcessLaw":
            # Rule 5: the fixed 61-module whitelist of the clean process boundary.
            for target in sorted(closure):
                if target.startswith("BGW.") and target not in process_boundary_allowed:
                    violations.append(f"forbidden process-boundary dependency: {source} -> {target}")
        is_stable = graph.in_namespace(source, stable)
        if is_stable or source == limit_existence:
            for target in sorted(closure):
                ok = (target in stable_allowed or graph.in_namespace(target, cp)
                      or graph.in_namespace(target, "BGW.Analysis.StableKernel")
                      or graph.in_namespace(target, stable)
                      or (source == limit_existence and target in limit_existence_extra))
                if not ok:
                    violations.append(f"forbidden stable-law analytic dependency: {source} -> {target}")
    return violations


def run_checks(root: Path, baseline_path: Path) -> tuple[list[str], list[str]]:
    graph = ImportGraph(root)
    baseline = read_baseline(baseline_path)
    violations: list[str] = []
    notes: list[str] = []

    for source in sorted(graph.modules):
        for target in sorted(set(graph.imports[source])):
            if graph.is_project(target) and target not in graph.modules:
                violations.append(f"missing project import: {source} -> {target}")

    for cycle in graph.cycles():
        violations.append("import cycle: " + " -> ".join(cycle))

    # The allowance is direct for the tail module and inherited by its sibling.
    rw_tail = "BGW.Probability.RandomWalk.NegativeDriftHittingTail"
    rw_passage = "BGW.Probability.RandomWalk.FirstPassageSubexponential"
    fuk_nagaev = "BGW.Probability.OneLargeJump.FukNagaev"
    # Exact direct-import allowances for path-limit modules.
    rw_path_direct = {
        "BGW.Probability.RandomWalk.NegativeDriftPathCouplingAux": {
            "BGW.Probability.SkorokhodRepresentationReal",
        },
        "BGW.Probability.RandomWalk.NegativeDriftPathLimit": {
            "BGW.Skorokhod.ExitPartition",
            "BGW.Skorokhod.PolishTightness",
        },
        "BGW.Probability.RandomWalk.NegativeDriftPathTV": {
            "BGW.Probability.TotalVariation.Bounds",
            "BGW.Probability.TotalVariation.Discrete",
        },
        "BGW.Probability.RandomWalk.NegativeDriftPathTimeChangeAux": {
            "BGW.Skorokhod.Basic",
        },
    }
    rw_path_transitive = {
        "BGW.Probability.RandomWalk.NegativeDriftPathAux": {
            "BGW.Probability.OneLargeJump.FukNagaev",
        },
        "BGW.Probability.RandomWalk.NegativeDriftPathCouplingAux": {
            "BGW.Probability.OneLargeJump.FukNagaev",
            "BGW.Probability.SkorokhodRepresentationReal",
            "BGW.Probability.TotalVariation.Bounds",
            "BGW.Probability.TotalVariation.Discrete",
        },
        "BGW.Probability.RandomWalk.NegativeDriftPathLimit": {
            "BGW.MetricMeasure.WeakPerturbation",
            "BGW.Probability.OneLargeJump.FukNagaev",
            "BGW.Probability.RealWalk",
            "BGW.Probability.SkorokhodRepresentation",
            "BGW.Probability.SkorokhodRepresentationEncoding",
            "BGW.Probability.SkorokhodRepresentationPartitions",
            "BGW.Probability.SkorokhodRepresentationReal",
            "BGW.Probability.SkorokhodRepresentationTransport",
            "BGW.Probability.TotalVariation.Bounds",
            "BGW.Probability.TotalVariation.Discrete",
            "BGW.Probability.WeakConvergence",
            "BGW.Skorokhod.Basic",
            "BGW.Skorokhod.CompleteMetric",
            "BGW.Skorokhod.CompleteMetricComparison",
            "BGW.Skorokhod.CompleteMetricCompleteness",
            "BGW.Skorokhod.CompleteMetricCore",
            "BGW.Skorokhod.CompleteMetricInterpolation",
            "BGW.Skorokhod.CompleteMetricLimits",
            "BGW.Skorokhod.CompleteMetricSpace",
            "BGW.Skorokhod.CompleteMetricTimeChange",
            "BGW.Skorokhod.CompleteMetricTopology",
            "BGW.Skorokhod.CompleteMetricUniform",
            "BGW.Skorokhod.ExitPartition",
            "BGW.Skorokhod.ExitPartitionAux",
            "BGW.Skorokhod.Measurable",
            "BGW.Skorokhod.PolishTightness",
            "BGW.Skorokhod.Separable",
            "BGW.Skorokhod.StepApprox",
            "BGW.Skorokhod.Tightness",
            "BGW.Skorokhod.TightnessDiscretization",
            "BGW.Skorokhod.TightnessMatching",
            "BGW.Skorokhod.TightnessPartitions",
            "BGW.Skorokhod.TimeChange",
        },
        "BGW.Probability.RandomWalk.NegativeDriftPathTV": {
            "BGW.Probability.OneLargeJump.FukNagaev",
            "BGW.Probability.TotalVariation.Bounds",
            "BGW.Probability.TotalVariation.Discrete",
        },
        "BGW.Probability.RandomWalk.NegativeDriftPathTimeChangeAux": {
            "BGW.Probability.OneLargeJump.FukNagaev",
            "BGW.Skorokhod.Basic",
            "BGW.Skorokhod.TimeChange",
        },
    }
    for source in sorted(graph.modules):
        is_analysis = graph.in_namespace(source, "BGW.Analysis")
        is_random_walk = graph.in_namespace(source, "BGW.Probability.RandomWalk")
        is_library = source == "BGW" or source.startswith("BGW.")
        for target in sorted(set(graph.imports[source])):
            if is_library and target.startswith(("BGWTest.", "Challenge", "Solution")):
                violations.append(f"forbidden application import: {source} -> {target}")
            if (is_analysis or is_random_walk) and not graph.is_external(target):
                allowed = (
                    graph.in_namespace(target, "BGW.Analysis")
                    or (is_random_walk and graph.in_namespace(
                        target, "BGW.Probability.RandomWalk"))
                    # The sum-tail proof uses the Mathlib-only Fuk-Nagaev estimate.
                    or (source, target) == (rw_tail, fuk_nagaev)
                    or target in rw_path_direct.get(source, ())
                )
                if not allowed:
                    violations.append(
                        f"forbidden isolated-layer import: {source} -> {target}")

        if is_analysis or is_random_walk:
            for target in sorted(graph.closure(source)):
                allowed = (
                    graph.in_namespace(target, "BGW.Analysis")
                    or (is_random_walk and graph.in_namespace(
                        target, "BGW.Probability.RandomWalk"))
                    or (source, target) in {(rw_tail, fuk_nagaev), (rw_passage, fuk_nagaev)}
                    # Transitive reach via NegativeDriftHittingTail.
                    or (source, target) == ("BGW.Probability.RandomWalk.WienerHopf", fuk_nagaev)
                    # LastLadder inherits the same reach through WienerHopf.
                    or (source, target) == ("BGW.Probability.RandomWalk.LastLadder", fuk_nagaev)
                    or target in rw_path_transitive.get(source, ())
                )
                if not allowed:
                    violations.append(
                        f"forbidden transitive isolated-layer dependency: {source} -> {target}")

    # Step-3 layers: the weighted finite laws and the core of the non-crossing partitions
    # (definitions and block-minimum words) depend on no other BGW module,
    # and no library module outside the combinatorics topic layer (the root `BGW` and the tree
    # foundations included) depends on it, so that `import BGW` stays free of it.
    nc_core = {"BGW.Combinatorics.NonCrossing.Basic", "BGW.Combinatorics.NonCrossing.Word",
               "BGW.Combinatorics.NonCrossing.WordAux"}
    # Exact step-3 allowances for four Fragmentation importer families: each importer and its
    # same-namespace `<Importer>Aux*` helpers share one direct import, and each supplier contributes
    # its entry point and `<Supplier>Aux*` helpers to the permitted closure.
    c = "BGW.Combinatorics."
    f = "BGW.Fragmentation."
    count, pair, poisson = (c + s for s in (
        "LabelledTreeCount", "CayleyPairDistance", "PoissonCayley"))
    rules = {
        f + "CayleyCutCompensator": (count, {count}),
        f + "CayleyCutComparison": (pair, {count, pair}),
        f + "BrownianCutDistanceLaw": (poisson, {count, pair, poisson}),
        f + "BrownianCutTree": (None, {count, pair, poisson}),
    }

    def family(name: str) -> str:
        return re.sub(r"Aux[^.]*\Z", "", name)

    for source in sorted(graph.modules):
        rule = rules.get(family(source))
        if rule:
            for target in sorted(set(graph.bgw_imports(source))):
                if graph.in_namespace(target, "BGW.Combinatorics") and target != rule[0]:
                    violations.append(f"forbidden step-3 direct import: {source} -> {target}")
        is_weighted_finite = source == "BGW.Probability.WeightedFinite"
        is_nc_core = source in nc_core
        # Explicit optional edges into the non-crossing layer: the finite laminations and the
        # [KortchemskiMarzouk2015NonCrossing] two-type adapter (and the optional aggregators above
        # them).
        nc_clients = {"BGW.Laminations.Finite", "BGW.Laminations", "BGW.Multitype.TwoType.NoncrossingPartitionCollapse",
                      "BGW.Multitype.TwoType", "BGW.Multitype"}
        is_outside = ((source == "BGW" or source.startswith("BGW."))
                      and not graph.in_namespace(source, "BGW.Combinatorics")
                      and source not in nc_clients
                      and not graph.in_namespace(source, "BGW.Laminations"))
        if not (is_weighted_finite or is_nc_core or is_outside):
            continue
        for target in sorted(graph.closure(source)):
            if is_weighted_finite:
                allowed = False
            elif is_nc_core:
                allowed = target in nc_core
            elif rule and graph.in_namespace(target, "BGW.Combinatorics"):
                allowed = family(target) in rule[1]
            else:
                allowed = not graph.in_namespace(target, "BGW.Combinatorics")
            if not allowed:
                violations.append(f"forbidden step-3 layer dependency: {source} -> {target}")

    # Step-4 layers: no library module outside the optional looptree layer `BGW.Looptrees` depends
    # on it (so `import BGW` stays free of it); the layer depends on no
    # `BGW.Combinatorics` module; light modules, including `BGW.Tree.VertexFinite`, acquire no
    # metric-measure, continuum-tree or stable-tree dependency. Only the designated heavy looptree
    # modules may reach metric-measure/continuum modules, and only five of those may reach stable
    # trees, through narrow imports rather than `BGW.StableTrees`. The aggregator is exempt. The
    # generic `BGW.Graph.Distance` depends on no BGW module, and `BGW.Looptrees.CycleDist` only on it.
    # `LeafConvergencePeriodic` is the periodic export boundary beside `LeafConvergence` and has the
    # same designation.
    lt_light = {"BGW.Looptrees.CycleDist", "BGW.Looptrees.Discrete",
                "BGW.Looptrees.DiscreteDist", "BGW.Looptrees.DiscreteCoding",
                "BGW.Looptrees.CodedDist", "BGW.Looptrees.CircleMetric",
                "BGW.Looptrees.LoopExcursion", "BGW.Looptrees.ExcursionAncestry",
                "BGW.Looptrees.ExcursionCodingAux", "BGW.Looptrees.ExcursionCoding",
                "BGW.Looptrees.ExcursionQuotient", "BGW.Looptrees.FiniteTreeDecode",
                "BGW.Tree.VertexFinite"}
    lt_heavy = {f"BGW.Looptrees.{name}" for name in
                ("RemyGluQuotient", "GaussianHeight", "DiscreteComparison", "ExcursionGH",
                 "CodingConvergence", "StableCoding",
                 "StableConvergence", "LeafConvergence", "LeafConvergencePeriodic", "LengthSpace",
                 # `DominantCycle` is heavy and stable-free (not in `lt_stable`); the `designated`
                 # rule covers its `DominantCycleAux` helpers. No broader exception.
                 "DominantCycle", "AtLeastSizeCircle", "StableBallLowerBound",
                 "TailTreeMaximum", "CircleLimit")}
    lt_stable = {"BGW.Looptrees.RemyGluQuotient", "BGW.Looptrees.GaussianHeight",
                 "BGW.Looptrees.StableCoding", "BGW.Looptrees.StableConvergence",
                 "BGW.Looptrees.LeafConvergence", "BGW.Looptrees.LeafConvergencePeriodic",
                 "BGW.Looptrees.LengthSpace", "BGW.Looptrees.StableBallLowerBound",
                 "BGW.Looptrees.TailTreeMaximum", "BGW.Looptrees.CircleLimit"}
    # Exact Step-4 root and helper family for ParameterOne.
    parameter_one = "BGW.Looptrees.ParameterOne"
    parameter_one_family = {
        "BGW.Looptrees.ParameterOne",
        "BGW.Looptrees.ParameterOneAux",
        "BGW.Looptrees.ParameterOneAuxBlocks",
        "BGW.Looptrees.ParameterOneAuxBridge",
        "BGW.Looptrees.ParameterOneAuxWindow"
    }
    lt_heavy.add(parameter_one)
    lt_stable.add(parameter_one)
    # Exact Step-4 root and helper family for ParameterTwo.
    parameter_two = "BGW.Looptrees.ParameterTwo"
    parameter_two_family = {
        "BGW.Looptrees.ParameterTwo",
        "BGW.Looptrees.ParameterTwoAux",
        "BGW.Looptrees.ParameterTwoAuxBranches",
        "BGW.Looptrees.ParameterTwoAuxBridge",
        "BGW.Looptrees.ParameterTwoAuxEvaluation",
        "BGW.Looptrees.ParameterTwoAuxFeller",
        "BGW.Looptrees.ParameterTwoAuxGH",
        "BGW.Looptrees.ParameterTwoAuxModulus",
        "BGW.Looptrees.ParameterTwoAuxProduct",
        "BGW.Looptrees.ParameterTwoAuxWindow",
        "BGW.Looptrees.ParameterTwoRecordPrefix",
        "BGW.Looptrees.ParameterTwoRecordPrefixAuxIntegrals",
        "BGW.Looptrees.ParameterTwoRecordPrefixAuxLevy",
        "BGW.Looptrees.ParameterTwoRecordPrefixAuxLimit",
        "BGW.Looptrees.ParameterTwoRecordPrefixAuxMoments",
        "BGW.Looptrees.ParameterTwoRecordPrefixAuxReverse",
        "BGW.Looptrees.ParameterTwoRecordPrefixAuxSimple",
        "BGW.Looptrees.ParameterTwoRecordPrefixAuxSplit",
        "BGW.Looptrees.ParameterTwoRecordPrefixAuxSummability",
        "BGW.Looptrees.ParameterTwoRecordPrefixAuxWeighted"
    }
    lt_heavy.add(parameter_two)
    lt_stable.add(parameter_two)

    # Seven exact source/reachable-target pairs.
    remy_step4 = {
        # Attachment martingale closure pairs.
        ("BGW.RandomGrowth.AttachmentMartingale", "BGW.Looptrees.Discrete"),
        ("BGW.RandomGrowth.AttachmentMartingale", "BGW.Looptrees.RemyGlu"),
        ("BGW.RandomGrowth.AttachmentMartingaleAux", "BGW.Looptrees.Discrete"),
        ("BGW.RandomGrowth.AttachmentMartingaleAuxCorner", "BGW.Looptrees.Discrete"),
        # Exact scoop-law closure pairs.
        ("BGW.RandomMaps.ScoopLaw", "BGW.Looptrees.Cactus"),
        ("BGW.RandomMaps.ScoopLaw", "BGW.Looptrees.CactusAux"),
        ("BGW.RandomMaps.ScoopLaw", "BGW.Looptrees.Contracted"),
        ("BGW.RandomMaps.ScoopLaw", "BGW.Looptrees.Discrete"),
        ("BGW.RandomMaps.ScoopLawAuxBase", "BGW.Looptrees.Cactus"),
        ("BGW.RandomMaps.ScoopLawAuxBase", "BGW.Looptrees.CactusAux"),
        ("BGW.RandomMaps.ScoopLawAuxBase", "BGW.Looptrees.Contracted"),
        ("BGW.RandomMaps.ScoopLawAuxBase", "BGW.Looptrees.Discrete"),
        ("BGW.RandomMaps.ScoopLawAuxCell", "BGW.Looptrees.Cactus"),
        ("BGW.RandomMaps.ScoopLawAuxCell", "BGW.Looptrees.CactusAux"),
        ("BGW.RandomMaps.ScoopLawAuxCell", "BGW.Looptrees.Contracted"),
        ("BGW.RandomMaps.ScoopLawAuxCell", "BGW.Looptrees.Discrete"),
        ("BGW.RandomMaps.ScoopLawAuxCore", "BGW.Looptrees.Cactus"),
        ("BGW.RandomMaps.ScoopLawAuxCore", "BGW.Looptrees.CactusAux"),
        ("BGW.RandomMaps.ScoopLawAuxCore", "BGW.Looptrees.Contracted"),
        ("BGW.RandomMaps.ScoopLawAuxCore", "BGW.Looptrees.Discrete"),
        ("BGW.RandomMaps.ScoopLawAuxFree", "BGW.Looptrees.Cactus"),
        ("BGW.RandomMaps.ScoopLawAuxFree", "BGW.Looptrees.CactusAux"),
        ("BGW.RandomMaps.ScoopLawAuxFree", "BGW.Looptrees.Contracted"),
        ("BGW.RandomMaps.ScoopLawAuxFree", "BGW.Looptrees.Discrete"),
        ("BGW.RandomMaps.ScoopLawAuxFreeBase", "BGW.Looptrees.Cactus"),
        ("BGW.RandomMaps.ScoopLawAuxFreeBase", "BGW.Looptrees.CactusAux"),
        ("BGW.RandomMaps.ScoopLawAuxFreeBase", "BGW.Looptrees.Contracted"),
        ("BGW.RandomMaps.ScoopLawAuxFreeBase", "BGW.Looptrees.Discrete"),
        ("BGW.RandomMaps.ScoopLawAuxGH", "BGW.Looptrees.Cactus"),
        ("BGW.RandomMaps.ScoopLawAuxGH", "BGW.Looptrees.CactusAux"),
        ("BGW.RandomMaps.ScoopLawAuxGH", "BGW.Looptrees.Contracted"),
        ("BGW.RandomMaps.ScoopLawAuxGH", "BGW.Looptrees.Discrete"),
        ("BGW.RandomMaps.ScoopLawAuxParity", "BGW.Looptrees.Cactus"),
        ("BGW.RandomMaps.ScoopLawAuxParity", "BGW.Looptrees.CactusAux"),
        ("BGW.RandomMaps.ScoopLawAuxParity", "BGW.Looptrees.Contracted"),
        ("BGW.RandomMaps.ScoopLawAuxParity", "BGW.Looptrees.Discrete"),
        ("BGW.RandomMaps.ScoopLawAuxPartition", "BGW.Looptrees.Cactus"),
        ("BGW.RandomMaps.ScoopLawAuxPartition", "BGW.Looptrees.CactusAux"),
        ("BGW.RandomMaps.ScoopLawAuxPartition", "BGW.Looptrees.Contracted"),
        ("BGW.RandomMaps.ScoopLawAuxPartition", "BGW.Looptrees.Discrete"),
        ("BGW.RandomMaps.ScoopLawAuxSplitWeights", "BGW.Looptrees.Cactus"),
        ("BGW.RandomMaps.ScoopLawAuxSplitWeights", "BGW.Looptrees.CactusAux"),
        ("BGW.RandomMaps.ScoopLawAuxSplitWeights", "BGW.Looptrees.Contracted"),
        ("BGW.RandomMaps.ScoopLawAuxSplitWeights", "BGW.Looptrees.Discrete"),
        ("BGW.RandomMaps.ScoopLawAuxTail", "BGW.Looptrees.Cactus"),
        ("BGW.RandomMaps.ScoopLawAuxTail", "BGW.Looptrees.CactusAux"),
        ("BGW.RandomMaps.ScoopLawAuxTail", "BGW.Looptrees.Contracted"),
        ("BGW.RandomMaps.ScoopLawAuxTail", "BGW.Looptrees.Discrete"),
        ("BGW.RandomMaps.ScoopLawAuxTransport", "BGW.Looptrees.Cactus"),
        ("BGW.RandomMaps.ScoopLawAuxTransport", "BGW.Looptrees.CactusAux"),
        ("BGW.RandomMaps.ScoopLawAuxTransport", "BGW.Looptrees.Contracted"),
        ("BGW.RandomMaps.ScoopLawAuxTransport", "BGW.Looptrees.Discrete"),
        # Exact closure pairs.
        ("BGW.RandomMaps.ScoopBoltzmannTriangulation", "BGW.Looptrees.Cactus"),
        ("BGW.RandomMaps.ScoopBoltzmannTriangulation", "BGW.Looptrees.CactusAux"),
        ("BGW.RandomMaps.ScoopBoltzmannTriangulation", "BGW.Looptrees.Contracted"),
        ("BGW.RandomMaps.ScoopBoltzmannTriangulation", "BGW.Looptrees.Discrete"),
        ("BGW.RandomMaps.ScoopBoltzmannTriangulationAuxWeights", "BGW.Looptrees.Cactus"),
        ("BGW.RandomMaps.ScoopBoltzmannTriangulationAuxWeights", "BGW.Looptrees.CactusAux"),
        ("BGW.RandomMaps.ScoopBoltzmannTriangulationAuxWeights", "BGW.Looptrees.Contracted"),
        ("BGW.RandomMaps.ScoopBoltzmannTriangulationAuxWeights", "BGW.Looptrees.Discrete"),
        ("BGW.RandomMaps.ScoopBoltzmannTriangulationAuxTree", "BGW.Looptrees.Cactus"),
        ("BGW.RandomMaps.ScoopBoltzmannTriangulationAuxTree", "BGW.Looptrees.CactusAux"),
        ("BGW.RandomMaps.ScoopBoltzmannTriangulationAuxTree", "BGW.Looptrees.Contracted"),
        ("BGW.RandomMaps.ScoopBoltzmannTriangulationAuxTree", "BGW.Looptrees.Discrete"),
        ("BGW.RandomMaps.ScoopBoltzmannTriangulationAuxPrivate", "BGW.Looptrees.Cactus"),
        ("BGW.RandomMaps.ScoopBoltzmannTriangulationAuxPrivate", "BGW.Looptrees.CactusAux"),
        ("BGW.RandomMaps.ScoopBoltzmannTriangulationAuxPrivate", "BGW.Looptrees.Contracted"),
        ("BGW.RandomMaps.ScoopBoltzmannTriangulationAuxPrivate", "BGW.Looptrees.Discrete"),
        # Exact closure pairs.
        ("BGW.RandomMaps.SimpleBoundaryTriangulationEnumeration", "BGW.Looptrees.Cactus"),
        ("BGW.RandomMaps.SimpleBoundaryTriangulationEnumeration", "BGW.Looptrees.CactusAux"),
        ("BGW.RandomMaps.SimpleBoundaryTriangulationEnumeration", "BGW.Looptrees.Contracted"),
        ("BGW.RandomMaps.SimpleBoundaryTriangulationEnumeration", "BGW.Looptrees.Discrete"),
        ("BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxCore", "BGW.Looptrees.Cactus"),
        ("BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxCore", "BGW.Looptrees.CactusAux"),
        ("BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxCore", "BGW.Looptrees.Contracted"),
        ("BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxCore", "BGW.Looptrees.Discrete"),
        ("BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxMaps", "BGW.Looptrees.Cactus"),
        ("BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxMaps", "BGW.Looptrees.CactusAux"),
        ("BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxMaps", "BGW.Looptrees.Contracted"),
        ("BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxMaps", "BGW.Looptrees.Discrete"),
        ("BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxMonogon", "BGW.Looptrees.Cactus"),
        ("BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxMonogon", "BGW.Looptrees.CactusAux"),
        ("BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxMonogon", "BGW.Looptrees.Contracted"),
        ("BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxMonogon", "BGW.Looptrees.Discrete"),
        ("BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxRootEdge", "BGW.Looptrees.Cactus"),
        ("BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxRootEdge", "BGW.Looptrees.CactusAux"),
        ("BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxRootEdge", "BGW.Looptrees.Contracted"),
        ("BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxRootEdge", "BGW.Looptrees.Discrete"),
        ("BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxRootIso", "BGW.Looptrees.Cactus"),
        ("BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxRootIso", "BGW.Looptrees.CactusAux"),
        ("BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxRootIso", "BGW.Looptrees.Contracted"),
        ("BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxRootIso", "BGW.Looptrees.Discrete"),
        ("BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxRootSplit", "BGW.Looptrees.Cactus"),
        ("BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxRootSplit", "BGW.Looptrees.CactusAux"),
        ("BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxRootSplit", "BGW.Looptrees.Contracted"),
        ("BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxRootSplit", "BGW.Looptrees.Discrete"),
        ("BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxRootPieces", "BGW.Looptrees.Cactus"),
        ("BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxRootPieces", "BGW.Looptrees.CactusAux"),
        ("BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxRootPieces", "BGW.Looptrees.Contracted"),
        ("BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxRootPieces", "BGW.Looptrees.Discrete"),
        ("BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxRootCount", "BGW.Looptrees.Cactus"),
        ("BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxRootCount", "BGW.Looptrees.CactusAux"),
        ("BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxRootCount", "BGW.Looptrees.Contracted"),
        ("BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxRootCount", "BGW.Looptrees.Discrete"),
        # Scoop gluing.
        ("BGW.RandomMaps.Scoop", "BGW.Looptrees.Cactus"),
        ("BGW.RandomMaps.Scoop", "BGW.Looptrees.CactusAux"),
        ("BGW.RandomMaps.Scoop", "BGW.Looptrees.Contracted"),
        ("BGW.RandomMaps.Scoop", "BGW.Looptrees.Discrete"),
        ("BGW.RandomMaps.ScoopAuxGlue", "BGW.Looptrees.Cactus"),
        ("BGW.RandomMaps.ScoopAuxGlue", "BGW.Looptrees.CactusAux"),
        ("BGW.RandomMaps.ScoopAuxGlue", "BGW.Looptrees.Contracted"),
        ("BGW.RandomMaps.ScoopAuxGlue", "BGW.Looptrees.Discrete"),
        ("BGW.RandomMaps.ScoopAuxGlueBase", "BGW.Looptrees.Cactus"),
        ("BGW.RandomMaps.ScoopAuxGlueBase", "BGW.Looptrees.CactusAux"),
        ("BGW.RandomMaps.ScoopAuxGlueBase", "BGW.Looptrees.Contracted"),
        ("BGW.RandomMaps.ScoopAuxGlueBase", "BGW.Looptrees.Discrete"),
        ("BGW.RandomMaps.ScoopAuxGlueContour", "BGW.Looptrees.Cactus"),
        ("BGW.RandomMaps.ScoopAuxGlueContour", "BGW.Looptrees.CactusAux"),
        ("BGW.RandomMaps.ScoopAuxGlueContour", "BGW.Looptrees.Contracted"),
        ("BGW.RandomMaps.ScoopAuxGlueContour", "BGW.Looptrees.Discrete"),
        ("BGW.RandomMaps.ScoopAuxGlueCorners", "BGW.Looptrees.Cactus"),
        ("BGW.RandomMaps.ScoopAuxGlueCorners", "BGW.Looptrees.CactusAux"),
        ("BGW.RandomMaps.ScoopAuxGlueCorners", "BGW.Looptrees.Contracted"),
        ("BGW.RandomMaps.ScoopAuxGlueCorners", "BGW.Looptrees.Discrete"),
        ("BGW.RandomMaps.ScoopAuxGlueEuler", "BGW.Looptrees.Cactus"),
        ("BGW.RandomMaps.ScoopAuxGlueEuler", "BGW.Looptrees.CactusAux"),
        ("BGW.RandomMaps.ScoopAuxGlueEuler", "BGW.Looptrees.Contracted"),
        ("BGW.RandomMaps.ScoopAuxGlueEuler", "BGW.Looptrees.Discrete"),
        ("BGW.RandomMaps.ScoopAuxGlueRecover", "BGW.Looptrees.Cactus"),
        ("BGW.RandomMaps.ScoopAuxGlueRecover", "BGW.Looptrees.CactusAux"),
        ("BGW.RandomMaps.ScoopAuxGlueRecover", "BGW.Looptrees.Contracted"),
        ("BGW.RandomMaps.ScoopAuxGlueRecover", "BGW.Looptrees.Discrete"),
        ("BGW.RandomMaps.ScoopAuxGlueRecoverTree", "BGW.Looptrees.Cactus"),
        ("BGW.RandomMaps.ScoopAuxGlueRecoverTree", "BGW.Looptrees.CactusAux"),
        ("BGW.RandomMaps.ScoopAuxGlueRecoverTree", "BGW.Looptrees.Contracted"),
        ("BGW.RandomMaps.ScoopAuxGlueRecoverTree", "BGW.Looptrees.Discrete"),
        ("BGW.RandomMaps.ScoopAuxGlueRotation", "BGW.Looptrees.Cactus"),
        ("BGW.RandomMaps.ScoopAuxGlueRotation", "BGW.Looptrees.CactusAux"),
        ("BGW.RandomMaps.ScoopAuxGlueRotation", "BGW.Looptrees.Contracted"),
        ("BGW.RandomMaps.ScoopAuxGlueRotation", "BGW.Looptrees.Discrete"),
        ("BGW.RandomMaps.ScoopAuxGlueSingle", "BGW.Looptrees.Cactus"),
        ("BGW.RandomMaps.ScoopAuxGlueSingle", "BGW.Looptrees.CactusAux"),
        ("BGW.RandomMaps.ScoopAuxGlueSingle", "BGW.Looptrees.Contracted"),
        ("BGW.RandomMaps.ScoopAuxGlueSingle", "BGW.Looptrees.Discrete"),
        ("BGW.RandomMaps.ScoopAuxGlueSplitStats", "BGW.Looptrees.Cactus"),
        ("BGW.RandomMaps.ScoopAuxGlueSplitStats", "BGW.Looptrees.CactusAux"),
        ("BGW.RandomMaps.ScoopAuxGlueSplitStats", "BGW.Looptrees.Contracted"),
        ("BGW.RandomMaps.ScoopAuxGlueSplitStats", "BGW.Looptrees.Discrete"),
        ("BGW.RandomMaps.ScoopAuxGlueTreeCode", "BGW.Looptrees.Cactus"),
        ("BGW.RandomMaps.ScoopAuxGlueTreeCode", "BGW.Looptrees.CactusAux"),
        ("BGW.RandomMaps.ScoopAuxGlueTreeCode", "BGW.Looptrees.Contracted"),
        ("BGW.RandomMaps.ScoopAuxGlueTreeCode", "BGW.Looptrees.Discrete"),
        ("BGW.RandomMaps.ScoopAuxGlueVertex", "BGW.Looptrees.Cactus"),
        ("BGW.RandomMaps.ScoopAuxGlueVertex", "BGW.Looptrees.CactusAux"),
        ("BGW.RandomMaps.ScoopAuxGlueVertex", "BGW.Looptrees.Contracted"),
        ("BGW.RandomMaps.ScoopAuxGlueVertex", "BGW.Looptrees.Discrete"),
        ("BGW.Looptrees.RemyGlu", "BGW.StableTrees.MarchalChainGraft"),
        ("BGW.Looptrees.RemyGlu", "BGW.StableTrees.MarchalChainFinite"),
        ("BGW.Looptrees.RemyGlu", "BGW.StableTrees.MarchalChainBasic"),
        ("BGW.Looptrees.RemyGlu", "BGW.StableTrees.MarchalWeights"),
        ("BGW.RandomGrowth.PlanePreferential", "BGW.Looptrees.Discrete"),
        ("BGW.RandomGrowth.RemyLoopGlu", "BGW.Looptrees.RemyGlu"),
        ("BGW.RandomGrowth.RemyLoopGlu", "BGW.Looptrees.Discrete"),
        # Exact Step 4 reach from Rémy's process module.
        ("BGW.RandomGrowth.RemyProcess", "BGW.Looptrees.Discrete"),
        ("BGW.RandomGrowth.RemyProcess", "BGW.Looptrees.RemyGlu"),
    }

    # The Gaussian-identification family is also needed in this scope for the heavy designation and
    # `designated` below (the copy in `step5_violations` is local to that function).
    gaussian_identification = "BGW.Looptrees.GaussianIdentification"
    gaussian_identification_family = {gaussian_identification + suffix for suffix in (
        "", "AuxAsymptotics", "AuxConcentration", "AuxMirror", "AuxMoments", "AuxTransfer",
    )}
    lt_heavy.add(gaussian_identification)
    lt_stable.add(gaussian_identification)

    # LoopCodingGH is heavy and stable-free. Only this CRT family is stable.
    gaussian_crt = "BGW.Looptrees.GaussianCRT"
    gaussian_crt_family = {gaussian_crt + suffix for suffix in (
        "", "AuxDistortion", "AuxGHLaw", "AuxGHLimit", "AuxJoint",
        "AuxPrefix", "AuxUniform", "AuxVertex",
    )}
    lt_heavy.update(("BGW.Looptrees.LoopCodingGH", gaussian_crt))
    lt_stable.add(gaussian_crt)

    # The Brownian looptree and its four named helpers are heavy and stable.
    brownian_looptree = "BGW.Looptrees.BrownianLooptree"
    brownian_looptree_helpers = {brownian_looptree + suffix for suffix in (
        "AuxScaling", "AuxMeasurable", "AuxMarked", "AuxTransport",
    )}
    lt_heavy.add(brownian_looptree)
    lt_stable.add(brownian_looptree)

    def designated(name: str) -> str:
        if name in parameter_one_family:
            return parameter_one
        if name in parameter_two_family:
            return parameter_two
        if name in brownian_looptree_helpers:
            return brownian_looptree
        if name in gaussian_identification_family:
            return gaussian_identification
        if name in gaussian_crt_family:
            return gaussian_crt
        if name in {"BGW.Looptrees.GaussianHeightAuxLaw", "BGW.Looptrees.GaussianHeightAuxWindow"}:
            return "BGW.Looptrees.GaussianHeight"
        # Size-driven helper modules `<Module>Aux`, `<Module>Aux2`, ... of a designated heavy module
        # inherit its designation to keep the light modules free of these layers. Light helpers stay
        # listed in `lt_light`.
        return re.sub(r"Aux\d*$", "", name) if name not in lt_light else name
    for source in sorted(graph.modules):
        if not (source == "BGW" or source.startswith("BGW.")):
            continue
        is_lt = graph.in_namespace(source, "BGW.Looptrees")
        if (is_lt and source != "BGW.Looptrees"
                and "BGW.StableTrees" in graph.bgw_imports(source)):
            violations.append(
                f"forbidden step-4 stable umbrella import: {source} -> BGW.StableTrees")
        for target in sorted(graph.closure(source)):
            if not is_lt and graph.in_namespace(target, "BGW.Looptrees"):
                allowed = (source, target) in remy_step4
                # Six split modules and four exact looptree targets.
                allowed |= source in {
                    f"BGW.RandomMaps.ScoopAuxSplit{suffix}"
                    for suffix in ("", "Fill", "Graph", "IsoMore", "Tree", "TreeFacts")
                } and target in {
                    f"BGW.Looptrees.{suffix}"
                    for suffix in ("Cactus", "CactusAux", "Contracted", "Discrete")
                }
            elif is_lt and graph.in_namespace(target, "BGW.Combinatorics"):
                allowed = False
            elif source in lt_light and (
                    graph.in_namespace(target, "BGW.MetricMeasure")
                    or graph.in_namespace(target, "BGW.ContinuumTrees")
                    or graph.in_namespace(target, "BGW.StableTrees")):
                allowed = False
            elif (source.startswith("BGW.Looptrees.") and source != "BGW.Looptrees"
                  and designated(source) not in lt_heavy
                  and (graph.in_namespace(target, "BGW.MetricMeasure")
                       or graph.in_namespace(target, "BGW.ContinuumTrees"))):
                allowed = False
            elif (source.startswith("BGW.Looptrees.") and source != "BGW.Looptrees"
                  and designated(source) not in lt_stable
                  and graph.in_namespace(target, "BGW.StableTrees")):
                allowed = (source, target) in remy_step4
            elif source == "BGW.Graph.Distance":
                allowed = False
            elif source == "BGW.Looptrees.CycleDist":
                allowed = target == "BGW.Graph.Distance"
            else:
                allowed = True
            if not allowed:
                violations.append(f"forbidden step-4 layer dependency: {source} -> {target}")

    # Leaf extraction: no module imports a donor module (`BGWLeaves.*`);
    # the reused analytic, probabilistic, path-space, tree and scalar foundations do not depend on
    # `BGW.StableTrees.LeafConditioning`; the extracted modules import no `BGW.ContinuumTrees` module
    # directly. (`LeafConditioning` reaching `BGW.Looptrees` is already forbidden by the step-4 rule above.)
    # Inherited continuum reachability through existing stable-tree suppliers (e.g. ExactContourBasic,
    # recorded in the upward baseline) is not a new edge and is not claimed absent.
    leaf = "BGW.StableTrees.LeafConditioning"
    foundations = ("BGW.Analysis", "BGW.Probability", "BGW.Skorokhod", "BGW.Tree", "BGW.LocallyFinite",
                   "BGW.MetricMeasure", "BGW.ContinuumTrees", "BGW.StableTrees.Attraction",
                   "BGW.StableTrees.Scalar")
    for source in sorted(graph.modules):
        for target in graph.imports[source]:
            if target == "BGWLeaves" or target.startswith("BGWLeaves."):
                violations.append(f"forbidden donor import: {source} -> {target}")
        if any(graph.in_namespace(source, f) for f in foundations):
            for target in sorted(graph.closure(source)):
                if graph.in_namespace(target, leaf):
                    violations.append(f"forbidden leaf-extraction dependency: {source} -> {target}")
        if graph.in_namespace(source, leaf):
            for target in graph.bgw_imports(source):
                if graph.in_namespace(target, "BGW.ContinuumTrees"):
                    violations.append(f"forbidden leaf-extraction import: {source} -> {target}")

    violations.extend(step5_violations(graph))

    upward = graph.upward_edges()
    for source, target in sorted(upward - baseline):
        violations.append(f"new upward import: {source} -> {target}")
    for source, target in sorted(baseline - upward):
        notes.append(f"recorded upward import no longer present: {source} -> {target}")
    return violations, notes


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT,
                        help="repository root (default: the script's parent repository)")
    parser.add_argument("--baseline", type=Path,
                        default=Path(__file__).with_name("import_upward_baseline.txt"),
                        help="upward-edge baseline file")
    args = parser.parse_args(argv)
    try:
        root = args.root.resolve()
        if not (root / "BGW").is_dir() or not (root / "BGWTest").is_dir():
            raise ValueError(f"not a BGW repository root: {root}")
        violations, notes = run_checks(root, args.baseline.resolve())
    except (OSError, UnicodeError, ValueError) as error:
        print(f"check_imports.py: {error}", file=sys.stderr)
        return 2
    for note in notes:
        print("NOTE: " + note)
    for violation in violations:
        print("VIOLATION: " + violation)
    if violations:
        print(f"Import check failed: {len(violations)} violation(s).")
        return 1
    print("Import check passed.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
