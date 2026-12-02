/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.LeafLimits.Amplitude
import BGW.StableTrees.LeafConditioning.Coding.Norming
import BGW.StableTrees.LeafConditioning.LeafLimits.TreeSizeRatioPeriodic
import BGW.StableTrees.LeafConditioning.LeafLimitsGeneral.CodingPeriodic
public import BGW.StableTrees.RealAttractionInteger

/-!
# Amplitude for leaf-conditioned trees, periodic offspring laws allowed

The amplitude statements of `LeafLimits.Amplitude` without the aperiodicity assumption. Each one
applies a conditional lemma of `Amplitude` to a supplier that covers periodic offspring laws:
the size concentration `tendsto_treeSize_div_leaf` for the norming ratio, and the joint coding
convergence `tendsto_leafCodingTriple` for the height.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter Topology
open BGW.StableTrees BGW.LocallyFinite

namespace BGW.StableTrees.LeafConditioning

/-- Amplitude ratio for leaf conditioning, periodic offspring laws allowed: under the law of a
BGW tree conditioned to have `q k` leaves, `B_{ζ(τ)} / B_{⌊q k / μ₀⌋}` converges to `1` in
probability, where `ζ(τ)` is the number of vertices and `μ₀ = μ 0`; `θ = 2` is allowed. -/
theorem tendsto_leafTree_norming_ratio {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, LeafAdmissible μ (q k)) :
    ∀ ε > 0, Tendsto (fun k =>
      (leafTreeLaw μ (q k) : Measure LocallyFinite.Tree).real
        {τ | ε < |B (treeSize τ) / B ⌊(q k : ℝ) / (μ 0).toReal⌋₊ - 1|}) atTop (𝓝 0) :=
  tendsto_leafTree_norming_ratio_of_size_concentration hc hne hB hqtop hq
    (tendsto_treeSize_div_leaf hc hne
      (Coding.Norming.stableDomain_of_isRealStableAttracted hc hne hB).1 hqtop hq)

/-- Height negligibility for leaf conditioning, periodic offspring laws allowed: under the law of
a BGW tree conditioned to have `q k` leaves, the height `H(τ)` divided by `B_{ζ(τ)}` converges to
`0` in probability, where `ζ(τ)` is the number of vertices; `1 < θ < 2`. -/
theorem tendsto_leafTree_height_div_norming {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B) (hθ : θ < 2)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, LeafAdmissible μ (q k)) :
    ∀ ε > 0, Tendsto (fun k =>
      (leafTreeLaw μ (q k) : Measure LocallyFinite.Tree).real
        {τ | ε < ((toPlaneTree τ).treeHeight : ℝ) / B (treeSize τ)}) atTop (𝓝 0) :=
  tendsto_leafTree_height_div_norming_of_coding_convergence hc hne hB hθ hqtop hq
    (tendsto_leafCodingTriple hc hne hB hqtop hq)

end BGW.StableTrees.LeafConditioning
