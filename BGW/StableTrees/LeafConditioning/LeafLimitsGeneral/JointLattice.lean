/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.StableTrees.Attraction.Defs
public import BGW.StableTrees.LeafConditioning.ClassicalLimits.Defs
import BGW.StableTrees.LeafConditioning.Coding.Defs
import BGW.StableTrees.LeafConditioning.ContourTransport
import BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransport
import BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeMirror
import BGW.StableTrees.LeafConditioning.GeneralAFunctional.WalkCyclic
import BGW.StableTrees.LeafConditioning.LeafLimits.Defs
import BGW.StableTrees.LeafConditioning.LeafLimitsGeneral.ContourHeightLattice
import BGW.StableTrees.LeafConditioning.LeafLimitsGeneral.WalkLattice
import BGW.Skorokhod.Prefix
import BGW.Skorokhod.RestrictContinuity
import BGW.Skorokhod.OptionalGaps
import BGW.StableTrees.RealAttractionBounds
import BGW.Skorokhod.ContinuousEmbedding
import BGW.Skorokhod.ScalingMultiplication
public import BGW.StableTrees.RealAttractionInteger

/-!
Adapted from the formalization accompanying [Kortchemski2012],
`BGWLeaves/LeafLimitsGeneral/JointLattice.lean`.

# Lattice joint functional limit

Copied and adapted from `LeafLimits.Joint`, using lattice prefix and marginal
limits. The stopped joint walk/height limits preserve the excursion coupling;
the contour/height comparison supplies the contour coordinate.
-/

@[expose] public section

namespace BGW.StableTrees.LeafConditioning.LeafLimitsGeneral.JointLattice

open MeasureTheory ProbabilityTheory Filter BGW
open BGW.StableTrees BGW.LocallyFinite
open BGW.StableTrees.Attraction
open BGW.StableTrees.LeafConditioning.LeafLimits
open scoped ENNReal NNReal Topology BoundedContinuousFunction

/-- Introduction (II), retaining the joint walk/height coupling from Lemma 5.8,
without the aperiodicity assumption. This is the form used inside the coding chain; its public
export is `BGW.StableTrees.LeafConditioning.tendsto_leafCodingTriple`. -/
theorem tendsto_leafCodingTriple_general {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B)
    {q : ℕ → ℕ}
    (hqtop : Tendsto q atTop atTop) (hq : ∀ k, LeafAdmissible μ (q k)) :
    Tendsto (fun k => (leafTreeLaw μ (q k)).map (codingTriple B)) atTop
      (𝓝 (excTripleLaw θ)) := by
  have hsize (N : ℕ) :
      ∀ᶠ k in atTop, ∀ᵐ τ ∂(leafTreeLaw μ (q k)).toMeasure, N ≤ treeSize τ := by
    have h := GeneralAFunctional.eventually_ae_le_treeSize (μ := μ) (A := {0}) (q := q)
      hqtop (fun k => (GeneralAFunctional.zetaAAdmissible_singleton_zero μ (q k)).mpr (hq k)) N
    simpa only [GeneralAFunctional.zetaATreeLaw_singleton_zero] using h
  have hmir (k : ℕ) :
      (leafTreeLaw μ (q k)).map ExactContour.treeMirror = leafTreeLaw μ (q k) := by
    have h := GeneralAFunctional.map_mirror_zetaATreeLaw μ {0} (q k)
    rwa [GeneralAFunctional.zetaATreeLaw_singleton_zero] at h
  exact tendsto_codingTriple_of_sizePair hc hne hB (fun k => leafTreeLaw μ (q k))
    hsize hmir
    (fun _ ha => ContourHeightLattice.tendsto_treePairPath_treeSize_general hc hne hB ha hqtop hq)
    (WalkLattice.tendsto_leafTreeLaw_rescaledLuka hc hne hB hqtop hq)


-- Retain the original aperiodicity binder for interface compatibility.
set_option linter.unusedVariables false in
/-- Introduction (II), retaining the joint walk/height coupling from Lemma 5.8. -/
@[nolint unusedArguments]
theorem _root_.BGW.StableTrees.LeafConditioning.tendsto_leafCodingTriple_of_aperiodic
    {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hap : Aperiodic μ) (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B)
    {q : ℕ → ℕ}
    (hqtop : Tendsto q atTop atTop) (hq : ∀ k, LeafAdmissible μ (q k)) :
    Tendsto (fun k => (leafTreeLaw μ (q k)).map (codingTriple B)) atTop
      (𝓝 (excTripleLaw θ)) := by
  exact tendsto_leafCodingTriple_general hc hne hB hqtop hq


end BGW.StableTrees.LeafConditioning.LeafLimitsGeneral.JointLattice
