/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAuxExitBase
import BGW.BranchingRandomWalk.UpperExitIndependence
import BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAuxExitMoments
import BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAuxHighLimit

/-!
# Exits far from the subcritical high-start limit

Implementation helpers for the subcritical fixed-start AHZ asymptotic. An upper exit is independent
of its descendant field, so the probability that some first strict upper exit of the barriers `0`
and `L` has a descendant field whose high-start statistic is farther than `θ` from `c*` times its
Liu limit is at most `E[H(L)] sup_{t > L} P(far at t) ≤ exp (ρ₊ (x - L)) sup_{t > L} P(far at t)`.
With AHZ Lemma 21 in probability, `sup_{t ≥ T} P(far at t) → 0`, this is negligible at the scale
`n^{-ρ₊/ρ₋}` at the barrier `L_{n,A}` ([AidekonHuZindy2013], proof of Theorem 1(ii)).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAux

open BGW.LocallyFinite

/-- AHZ Lemma 21 in probability: for every `θ > 0`, the probability that the high-start statistic
from `t` is farther than `θ` from `c*` times the Liu limit tends to zero as `t → ∞`. -/
private theorem eventually_measure_subHighStartFar_le (d : ℕ) (hd : 2 ≤ d) (lam : ℝ)
    (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) {θ : ℝ} (hθ : 0 < θ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ T : ℝ, ∀ t ≥ T,
      fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)
        (subHighStartFar d lam θ t) ≤ ε :=
  eventually_measure_subHighStartFar_le_aux d hd lam hlam hsub hθ hε

/-- The bad set is measurable. -/
private theorem measurableSet_subBadSet (d : ℕ) (lam θ L x : ℝ) :
    MeasurableSet (subBadSet d lam θ L x) := by
  have heq : subBadSet d lam θ L x = ⋃ u : Address, upperExitEvent L x u ∩
      (fun ω => (position x ω u, criticalDescendantField ω u)) ⁻¹'
        {p : ℝ × ReproductionField | p.2 ∈ subHighStartFar d lam θ p.1} := by
    ext ω
    simp only [subBadSet, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_preimage]
  rw [heq]
  exact MeasurableSet.iUnion fun u => (measurableSet_upperExitEvent L x u).inter
    (((measurable_position x u).prodMk (measurable_criticalDescendantField u))
      (measurableSet_subHighStartFar_joint d lam θ))

/-- The bad set has probability at most `c exp (ρ₊ (x - L))` when the far sets above `L` have
probability at most `c`. -/
private theorem measure_subBadSet_le (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) {θ L x : ℝ} {c : ℝ≥0∞}
    (hc : ∀ t, L < t → fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)
      (subHighStartFar d lam θ t) ≤ c) :
    fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) (subBadSet d lam θ L x) ≤
      c * ENNReal.ofReal (Real.exp (sharedShiftRhoPlus d lam * (x - L))) := by
  set P := fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)
  set F : ℝ → ReproductionField → ℝ≥0∞ := fun t ω' =>
    (subHighStartFar d lam θ t).indicator 1 ω'
  have hFeq : Function.uncurry F =
      {p : ℝ × ReproductionField | p.2 ∈ subHighStartFar d lam θ p.1}.indicator 1 := by
    funext p
    by_cases hp : p.2 ∈ subHighStartFar d lam θ p.1
    · simp only [Function.uncurry, F, Set.indicator_of_mem hp,
        Set.indicator_of_mem (show p ∈ {p : ℝ × ReproductionField |
          p.2 ∈ subHighStartFar d lam θ p.1} from hp), Pi.one_apply]
    · simp only [Function.uncurry, F, Set.indicator_of_notMem hp,
        Set.indicator_of_notMem (show p ∉ {p : ℝ × ReproductionField |
          p.2 ∈ subHighStartFar d lam θ p.1} from hp)]
  have hF : Measurable (Function.uncurry F) := by
    rw [hFeq]
    exact measurable_one.indicator (measurableSet_subHighStartFar_joint d lam θ)
  have hc' : ∀ t, L < t → ∫⁻ ω', F t ω' ∂P ≤ c := fun t ht => by
    simp only [F]
    rw [lintegral_indicator_one (measurableSet_subHighStartFar d lam θ t)]
    exact hc t ht
  calc P (subBadSet d lam θ L x) = ∫⁻ ω, (subBadSet d lam θ L x).indicator 1 ω ∂P :=
        (lintegral_indicator_one (measurableSet_subBadSet d lam θ L x)).symm
    _ ≤ ∫⁻ ω, ∑' u : Address, (upperExitEvent L x u).indicator
          (fun ω => F (position x ω u) (criticalDescendantField ω u)) ω ∂P := by
        refine lintegral_mono fun ω => ?_
        by_cases hω : ω ∈ subBadSet d lam θ L x
        · obtain ⟨u, hu, hfar⟩ := hω
          rw [Set.indicator_of_mem (show ω ∈ subBadSet d lam θ L x from ⟨u, hu, hfar⟩)]
          refine le_trans ?_ (ENNReal.le_tsum u)
          rw [Set.indicator_of_mem hu]
          simp only [F, Set.indicator_of_mem hfar, Pi.one_apply, le_refl]
        · rw [Set.indicator_of_notMem hω]
          exact zero_le
    _ ≤ c * ∫⁻ ω, absorbedAtLevel L x ω ∂P :=
        lintegral_tsum_upperExit_descendant_le_general
          (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) L x hF hc'
    _ ≤ c * ENNReal.ofReal (Real.exp (sharedShiftRhoPlus d lam * (x - L))) :=
        mul_le_mul_right (lintegral_absorbedAtLevel_le d hd lam hlam hsub L x) c

private theorem rpow_mul_exp_sub_barrier {r s : ℝ} (hr : 0 < r) {n : ℕ} (hn : 1 ≤ n)
    (x A : ℝ) :
    (n : ℝ) ^ (s / r) * Real.exp (s * (x - (Real.log n / r - A))) =
      Real.exp (s * (x + A)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.rpow_def_of_pos hn0, ← Real.exp_add]
  congr 1
  field_simp
  ring

/-- The bad set at the barrier `L_{n,A}` is negligible at the scale `n^{-ρ₊/ρ₋}`. -/
theorem tendsto_rpow_mul_measure_subBadSet (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) {x : ℝ} {θ : ℝ} (hθ : 0 < θ) (A : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (sharedShiftRhoPlus d lam / sharedShiftRhoMinus d lam) *
      (fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)
        (subBadSet d lam θ (Real.log n / sharedShiftRhoMinus d lam - A) x)).toReal)
      atTop (𝓝 0) := by
  obtain ⟨hr0, -, -, -, -⟩ := subcriticalDary_roots d hd hlam hsub
  set P := fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)
  set r := sharedShiftRhoMinus d lam
  set s := sharedShiftRhoPlus d lam
  have hbar : Tendsto (fun n : ℕ => Real.log n / r - A) atTop atTop :=
    tendsto_atTop_add_const_right _ (-A)
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const hr0)
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun n =>
    lt_of_lt_of_le ha (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) ENNReal.toReal_nonneg),
    fun b hb => ?_⟩
  set κ := b / 2 * Real.exp (-(s * (x + A))) with hκ
  have hκ0 : 0 < κ := by positivity
  obtain ⟨T, hT⟩ := eventually_measure_subHighStartFar_le d hd lam hlam hsub hθ
    (ε := ENNReal.ofReal κ) (ENNReal.ofReal_pos.mpr hκ0)
  filter_upwards [hbar.eventually_ge_atTop T, eventually_ge_atTop 1] with n hLT hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hbound := measure_subBadSet_le d hd lam hlam hsub (θ := θ)
    (L := Real.log n / r - A) (x := x) (c := ENNReal.ofReal κ)
    (fun t ht => hT t (hLT.trans ht.le))
  rw [← ENNReal.ofReal_mul hκ0.le] at hbound
  have hreal := ENNReal.toReal_le_of_le_ofReal (by positivity) hbound
  have hnp : 0 ≤ (n : ℝ) ^ (s / r) := Real.rpow_nonneg hn0.le _
  calc (n : ℝ) ^ (s / r) * (P (subBadSet d lam θ (Real.log n / r - A) x)).toReal ≤
        (n : ℝ) ^ (s / r) * (κ * Real.exp (s * (x - (Real.log n / r - A)))) :=
        mul_le_mul_of_nonneg_left hreal hnp
    _ = κ * ((n : ℝ) ^ (s / r) * Real.exp (s * (x - (Real.log n / r - A)))) := by ring
    _ = b / 2 := by
        rw [rpow_mul_exp_sub_barrier hr0 hn1 x A, hκ, mul_assoc, ← Real.exp_add, neg_add_cancel,
          Real.exp_zero, mul_one]
    _ < b := by linarith

end BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAux
