/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeSize
public import BGW.StableTrees.JointExcursion
import BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeEvents
import BGW.StableTrees.ExactPair
import all BGW.StableTrees.LeafConditioning.ContourTransportAuxEngine
import BGW.StableTrees.LeafConditioning.Coding.Norming
import BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeMarkTail
import all BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAuxRandom
import all BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAuxFixed
import all BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAuxClockFinal

/-!
# Marked-tree clock transport

Almost-sure finite marked trees have diverging size along every admissible mark sequence.
-/

@[expose] public section
namespace BGW.StableTrees.LeafConditioning.GeneralAFunctional

open MeasureTheory ProbabilityTheory Filter Set BGW
open BGW.StableTrees BGW.LocallyFinite BGW.StableTrees.Attraction
open BGW.StableTrees.LeafConditioning
open scoped ENNReal NNReal Topology

/-- Along every admissible marked-count sequence tending to infinity, for each threshold `N`,
the marked law eventually gives probability one to `N ≤ treeSize`. Infinite trees have size `0`,
so at `N = 1` this also excludes infinite trees eventually almost surely. -/
theorem eventually_ae_le_treeSize {μ : PMF ℕ} {A : Set ℕ} {q : ℕ → ℕ}
    (hqtop : Tendsto q atTop atTop) (hq : ∀ k, ZetaAAdmissible μ A (q k)) (N : ℕ) :
    ∀ᶠ k in atTop, ∀ᵐ τ ∂(zetaATreeLaw μ A (q k)).toMeasure, N ≤ treeSize τ := by
  filter_upwards [hqtop.eventually_ge_atTop N] with k hk
  filter_upwards [ae_finite_marks (hq k)] with τ hτ
  obtain ⟨t, rfl, ht⟩ := hτ
  rw [treeSize_toLocallyFinite]
  exact hk.trans (ht ▸ treeACount_le_size A t)

/-- Deterministic-clock prefix pair under marked conditioning. A diverging admissible sequence
under the critical nondegenerate law forces positive mark mass; the full-mass case is identified
with exact-size conditioning, while the remaining case uses the marked-prefix density limit. -/
theorem tendsto_zetaATreeLaw_treePairPath {μ : PMF ℕ} {θ : ℝ} {A : Set ℕ} {B : ℕ → ℝ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B)
    {a : ℝ≥0} (ha : a ∈ Ioo (0 : ℝ≥0) 1)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, ZetaAAdmissible μ A (q k)) :
    Tendsto (fun k => (zetaATreeLaw μ A (q k)).map
      (TailPair.treePairPath B ⌊(q k : ℝ) / (μ.toMeasure A).toReal⌋₊ a)) atTop
      (𝓝 ((excLaw θ).map (restrictPair ha.2.le))) := by
  have hA := measure_ne_zero_of_sequence hc hne hqtop hq
  obtain ⟨B', hdom, hratio⟩ := ContourTransportAux.exists_stableDomain_ratio hc hne hB
  by_cases hA1 : μ.toMeasure A = 1
  · have hadm (k : ℕ) : Admissible μ (q k) := by
      change bienaymeLaw μ.toMeasure (sizeEvent (q k)) ≠ 0
      rw [← measure_congr (full_marks_event_ae hc hne hA1 (q k))]
      exact hq k
    have ht := ExactPair.tendsto_exactPairLaw_prefix hdom hqtop hadm a ha
    have ht' : Tendsto (fun k => (zetaATreeLaw μ A (q k)).map
        (TailPair.treePairPath B' (q k) a)) atTop
        (𝓝 ((excLaw θ).map (restrictPair ha.2.le))) := by
      simpa only [ExactPair.exactPairLaw, full_marks_law_eq hc hne hA1] using ht
    have ht'' := TreeClockTransportAux.tendsto_treePairPath_of_stableDomain hB hdom hratio
      (fun k => zetaATreeLaw μ A (q k)) q hqtop ha ht'
    simpa only [hA1, ENNReal.toReal_one, div_one, Nat.floor_natCast] using ht''
  · have ht := TreeClockTransportAux.TreePrefixLimit.marked_pair_prefix_tendsto
      hdom hA hA1 hqtop hq a ha
    have hclock : Tendsto (fun k => ⌊(q k : ℝ) / (μ.toMeasure A).toReal⌋₊) atTop atTop :=
      (TreeClockTransportAux.TreeClocks.explorationIndex_atTop hA).comp hqtop
    exact TreeClockTransportAux.tendsto_treePairPath_of_stableDomain hB hdom hratio
      (fun k => zetaATreeLaw μ A (q k))
      (fun k => ⌊(q k : ℝ) / (μ.toMeasure A).toReal⌋₊) hclock ha ht

/-- Joint stopped walk/height convergence at the random tree size. `_hfc` is the source's
infinite-variance qualification of [Kortchemski2012], Theorem 8.1, retained for fidelity
and forwarded to size concentration through `tendsto_treeSize_div_marked`. -/
@[nolint unusedArguments]
theorem tendsto_zetaATreeLaw_sizePair {μ : PMF ℕ} {θ : ℝ} {A : Set ℕ} {B : ℕ → ℝ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (_hfc : ¬ Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepLaw μ) → A.Finite ∨ Aᶜ.Finite)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B)
    {a : ℝ≥0} (ha : a ∈ Ioo (0 : ℝ≥0) 1)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, ZetaAAdmissible μ A (q k)) :
    Tendsto (fun k => (zetaATreeLaw μ A (q k)).map (sizePair B a)) atTop
      (𝓝 ((excLaw θ).map (restrictPair ha.2.le))) := by
  have hDA := (Coding.Norming.stableDomain_of_isRealStableAttracted hc hne hB).1
  have hsize : ∀ ε > 0, Tendsto (fun k => (zetaATreeLaw μ A (q k)).toMeasure.real
      {τ | ε < dist ((treeSize τ : ℝ) / q k) (1 / (μ.toMeasure A).toReal)})
      atTop (𝓝 0) := by
    intro ε hε
    simpa only [Real.dist_eq] using
      tendsto_treeSize_div_marked hc hne hDA _hfc hqtop hq hε
  obtain ⟨B', hdom, hnorm⟩ := ContourTransportAux.exists_stableDomain_ratio hc hne hB
  exact TreeClockTransportAux.tendsto_sizePair_of_deterministic hc hne hB B' hdom hnorm ha
    hqtop hq hsize (fun C hC b hb =>
      tendsto_zetaATreeLaw_treePairPath hc hne hC.isRealStableAttracted hb hqtop hq)

end BGW.StableTrees.LeafConditioning.GeneralAFunctional
