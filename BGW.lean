/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Tree
public import BGW.Tree.Finite
public import BGW.Tree.Fringe
public import BGW.Tree.Vertices
public import BGW.Tree.DFS
public import BGW.Tree.Decode
public import BGW.Tree.Excursion
public import BGW.Tree.Forest
public import BGW.Tree.LocallyFinite
public import BGW.Tree.Weight
public import BGW.Tree.SimplyGenerated
public import BGW.Tree.WalkWeight
public import BGW.Tree.CycleLemma
public import BGW.Tree.ForestCycle
public import BGW.Tree.FirstPassage
public import BGW.Tree.FringeWalk
public import BGW.Tree.FringeWeight
public import BGW.Tree.Contour
public import BGW.Tree.ContourVertices
public import BGW.Tree.ContourBracket
public import BGW.Tree.ContourMetric
public import BGW.Tree.ContourInterpolation
public import BGW.Tree.Height
public import BGW.Tree.ObservationLift
public import BGW.Tree.Geometry
public import BGW.Tree.VertexFinite
public import BGW.Tree.DegreeCount
public import BGW.Tree.DegreeStatistics
public import BGW.Tree.MarkedCount
public import BGW.Tree.Width
public import BGW.Tree.GraphMetric
public import BGW.Tree.BreadthFirst.Basic
public import BGW.Tree.BreadthFirst.Decode
public import BGW.Tree.BreadthFirst.Weight
public import BGW.Tree.BreadthFirst.WidthComparison
public import BGW.Tree.AttachedForestHeight
public import BGW.GeneratingFunction
public import BGW.LocallyFinite.Topology
public import BGW.LocallyFinite.Prune
public import BGW.LocallyFinite.Law
public import BGW.LocallyFinite.Groups
public import BGW.LocallyFinite.Branching
public import BGW.LocallyFinite.Cylinders
public import BGW.LocallyFinite.Unique
public import BGW.LocallyFinite.Atoms
public import BGW.LocallyFinite.Extinction
public import BGW.LocallyFinite.Normalization
public import BGW.LocallyFinite.Supercritical
public import BGW.LocallyFinite.Generation
public import BGW.LocallyFinite.GenerationLaw
public import BGW.LocallyFinite.GenerationField
public import BGW.LocallyFinite.GenerationProcess
public import BGW.LocallyFinite.SizeConditioning
public import BGW.LocallyFinite.ForestSize
public import BGW.LocallyFinite.RootModified
public import BGW.LocallyFinite.WalkLaw
public import BGW.LocallyFinite.ForestWalkLaw
public import BGW.LocallyFinite.FirstPassageLaw
public import BGW.LocallyFinite.BridgeLaw
public import BGW.LocallyFinite.ExcursionLaw
public import BGW.LocallyFinite.BreadthFirstLaw
public import BGW.LocallyFinite.BreadthFirstWidth
public import BGW.LocallyFinite.Tilting
public import BGW.LocallyFinite.Geometric
public import BGW.LocallyFinite.FringeLaw
public import BGW.LocallyFinite.DegreeConditioning
public import BGW.LocallyFinite.FiniteTreeEvent
public import BGW.LocallyFinite.BridgeStatistics
public import BGW.LocallyFinite.MarkedConditioning.Basic
public import BGW.LocallyFinite.MarkedConditioning.Law
public import BGW.LocallyFinite.MarkedConditioning.LeafOnly
public import BGW.LocallyFinite.ForestHeight
public import BGW.LocallyFinite.SurvivalBridges
public import BGW.LocallyFinite.SubcriticalSurvival
public import BGW.LocallyFinite.MaximumDeletion
public import BGW.LocallyFinite.DeletedMaximumDensity
public import BGW.LocallyFinite.AttachedForestHeight
public import BGW.LocallyFinite.SubcriticalSurvivalCriterion
public import BGW.LocallyFinite.CriticalSurvival
public import BGW.Geometry.Dimension
public import BGW.Probability
public import BGW.Analysis
public import BGW.Skorokhod
public import BGW.MetricMeasure
public import BGW.ContinuumTrees
public import BGW.StableTrees
public import BGW.LocallyFinite.SimplyGenerated
public import BGW.BranchingRandomWalk.AdditiveMartingale
public import BGW.ContinuumTrees.BridgeConvergence.SmallEndpointSquares
public import BGW.ContinuumTrees.StandardBrownianExcursion

/-!
# BGW formalization

Entry point of the library. It imports the core areas below. The opt-in areas (`BGW.Laminations`,
`BGW.Multitype`, `BGW.RandomGrowth`, `BGW.Spine`, `BGW.Looptrees`) and some specialized modules are
imported directly; `docs/RESULT_INDEX.md` gives the import of every advertised result.

* **Discrete trees and BGW laws** (`BGW.Tree`, `BGW.LocallyFinite.*`, `BGW.GeneratingFunction`):
  finite plane trees with their list interface, Łukasiewicz coding and cycle lemmas, locally
  finite trees with the Bienaymé–Galton–Watson law of an arbitrary offspring law, its branching
  property and uniqueness, extinction, generations, size and degree conditioning, Kemperman
  identities, tilting, fringe laws and discrete contours.
* **Probability tools** (`BGW.Probability`): weak convergence, the continuous mapping theorem,
  Slutsky on varying spaces, Prokhorov and Skorokhod representation, convergence in measure.
* **Skorokhod space** (`BGW.Skorokhod`): càdlàg paths `D T E` with the J1 metric and
  Billingsley's complete metric, measurability, tightness criteria, scaling, the Vervaat map,
  jumps, and local paths `DLoc`.
* **Metric-measure geometry** (`BGW.MetricMeasure`): the Gromov–Hausdorff–Prokhorov metric on
  compact metric probability spaces, unrooted and rooted, with Polishness and sampled laws.
* **Continuum trees** (`BGW.ContinuumTrees`): real trees coded by continuous functions, the
  transfer of contour convergence to rooted GHP laws, the Brownian bridge and its Vervaat image,
  and the uniform leaf measure.
* **Branching random walks** (`BGW.BranchingRandomWalk.AdditiveMartingale`): the mean-one additive
  martingale and its almost-sure convergence.
* **Bridge limits and the Brownian excursion**
  (`BGW.ContinuumTrees.BridgeConvergence.SmallEndpointSquares`,
  `BGW.ContinuumTrees.StandardBrownianExcursion`): square-sum limits of small-endpoint bridges, and
  the standard Brownian excursion with its identification with the Vervaat bridge.
* **Stable trees** (`BGW.StableTrees`): the stable law and Lévy process, fluctuation and
  excursion theory, the height process, the Duquesne–Le Gall forest theorem and the limits of
  conditioned BGW trees, stable bridges, and the Marchal growth chain.

`CLASSICAL_THEORY_COVERAGE.md` maps each classical result C1–C39 to its declarations and module.
-/
