/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Looptrees.LeafConvergence
import BGW.StableTrees.LeafConditioning.Coding.Norming
import BGW.StableTrees.LeafConditioning.LeafLimits.TreeSizeRatioPeriodic
import BGW.StableTrees.LeafConditioning.LeafLimitsGeneral.CodingPeriodic
public import BGW.StableTrees.RealAttractionInteger

/-!
# Leaf-conditioned looptrees, periodic offspring laws allowed

Curien–Kortchemski, *Random stable looptrees* (arXiv:1304.1044): the looptrees of
Galton–Watson trees conditioned to have `q k` leaves converge to the stable looptree, without
the aperiodicity assumption of `LeafConvergence` (which the source also assumes, through the leaf
paper arXiv:1110.2163). Each theorem applies a conditional lemma of
`LeafConvergence` to the periodic suppliers `tendsto_treeSize_div_leaf` and
`tendsto_leafCodingTriple`.
-/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Topology
open BGW.Skorokhod BGW.StableTrees

namespace BGW.Looptrees
open BGW.PlaneTree GromovHausdorff BGW.StableTrees.LeafConditioning

attribute [local instance] ghMeasurableSpace ghBorelSpace
attribute [local instance] BGW.Probability.planeTreeMeasurableSpace

/-- Leaf-conditioned looptrees, random amplitude, periodic offspring laws allowed: for a critical
offspring law `μ` with `μ 1 ≠ 1` whose step law is attracted, with real norming `B`, to the
`θ`-stable law, `1 < θ < 2`, and admissible leaf counts `q k → ∞`, let `τ` have the law of a BGW
tree conditioned to have `q k` leaves and `ζ(τ)` vertices. Then the GH class of `Loop(τ)` with
distances divided by `B_{ζ(τ)}` (through `posScaleOrOne`, which a.s. never falls back for large
`k`) converges in law to `looptreeLaw θ = (levyExcLaw θ).map looptreeGH`; the same holds for
`LoopPrime(τ)`. -/
theorem tendsto_leafTree_loop_laws {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B) (hθ : 1 < θ ∧ θ < 2)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, LeafAdmissible μ (q k)) :
    Tendsto (fun k => (leafTreeLaw μ (q k)).map (fun τ =>
      scaledLoopGH (finiteTreeOrLeaf τ, posScaleOrOne (B (treeSize τ))))) atTop
      (𝓝 (looptreeLaw θ)) ∧
    Tendsto (fun k => (leafTreeLaw μ (q k)).map (fun τ =>
      scaledLoopPrimeGH (finiteTreeOrLeaf τ, posScaleOrOne (B (treeSize τ))))) atTop
      (𝓝 (looptreeLaw θ)) :=
  tendsto_leafTree_loop_laws_of_coding_convergence hc hne hB hθ hqtop hq
    (tendsto_leafCodingTriple hc hne hB hqtop hq)

/-- Leaf-conditioned looptrees, deterministic amplitude, periodic offspring laws allowed: same
hypotheses as `tendsto_leafTree_loop_laws`; with `b_k := B_{⌊q k / μ₀⌋}`, `μ₀ = μ 0` the
probability of no offspring, the GH class of `Loop(τ)` with distances divided by `b_k` (through
`posScaleOrOne`; `b_k > 0` for large `k`) converges in law to `looptreeLaw θ`, and the same holds
for `LoopPrime(τ)`. No span factor enters the amplitude. -/
theorem tendsto_leafTree_loop_laws_deterministic {μ : PMF ℕ} {θ : ℝ}
    {B : ℕ → ℝ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B) (hθ : 1 < θ ∧ θ < 2)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, LeafAdmissible μ (q k)) :
    Tendsto (fun k => (leafTreeLaw μ (q k)).map (fun τ =>
      scaledLoopGH (finiteTreeOrLeaf τ,
        posScaleOrOne (B ⌊(q k : ℝ) / (μ 0).toReal⌋₊)))) atTop (𝓝 (looptreeLaw θ)) ∧
    Tendsto (fun k => (leafTreeLaw μ (q k)).map (fun τ =>
      scaledLoopPrimeGH (finiteTreeOrLeaf τ,
        posScaleOrOne (B ⌊(q k : ℝ) / (μ 0).toReal⌋₊)))) atTop (𝓝 (looptreeLaw θ)) :=
  tendsto_leafTree_loop_laws_deterministic_of_size_concentration_of_coding_convergence
    hc hne hB hθ hqtop hq
    (tendsto_treeSize_div_leaf hc hne
      (Coding.Norming.stableDomain_of_isRealStableAttracted hc hne hB).1 hqtop hq)
    (tendsto_leafCodingTriple hc hne hB hqtop hq)

end BGW.Looptrees
