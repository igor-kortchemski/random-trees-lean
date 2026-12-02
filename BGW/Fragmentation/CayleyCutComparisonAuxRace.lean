/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.ExponentialResidual

/-! The late winner of independent exponential clocks indexed by a finite set. -/

namespace BGW.Fragmentation.CayleyCutComparisonAux

open MeasureTheory ProbabilityTheory BGW.Probability Set
open scoped ENNReal

/-- An indicated clock is the minimum after the horizon with the constant-rate race mass. -/
public theorem measure_lateWinner {ι : Type*} [Fintype ι] (i : ι) {lam T : ℝ}
    (hlam : 0 < lam) (hT : 0 ≤ T) :
    (Measure.pi (fun _ : ι => expMeasure lam)) {t | T < t i ∧ ∀ j, t i ≤ t j} =
      ENNReal.ofReal (Real.exp (-((Fintype.card ι : ℝ) * lam * T)) / Fintype.card ι) := by
  classical
  let _ : Nonempty ι := ⟨i⟩
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let _ : ∀ _ : ι, SigmaFinite (expMeasure lam) := fun _ => inferInstance
  let _ : ∀ _ : {j : ι // j ≠ i}, SigmaFinite (expMeasure lam) := fun _ => inferInstance
  let _ : ∀ j : {j : ι // j ≠ i}, IsProbabilityMeasure (expMeasure lam) :=
    fun _ => isProbabilityMeasure_expMeasure hlam
  let μ : Measure (ι → ℝ) := Measure.pi fun _ => expMeasure lam
  let f (t : ι → ℝ) : ℝ × ({j : ι // j ≠ i} → ℝ) :=
    (earliestClock t, fun j => t j - earliestClock t)
  have hf : Measurable f := measurable_earliestClock.prodMk
    (Measurable.of_eval fun j => (measurable_pi_apply (j : ι)).sub measurable_earliestClock)
  have hE : MeasurableSet {t : ι → ℝ | T < earliestClock t} :=
    measurableSet_lt measurable_const measurable_earliestClock
  have hw : {t : ι → ℝ | T < t i ∧ ∀ j, t i ≤ t j} =ᵐ[μ]
      {t : ι → ℝ | T < earliestClock t} ∩ clockWins i := by
    filter_upwards [independent_exponential_has_winner (fun _ : ι => lam) (fun _ => hlam)]
      with t ht
    apply propext
    change (T < t i ∧ ∀ j, t i ≤ t j) ↔ T < earliestClock t ∧ t ∈ clockWins i
    constructor
    · rintro ⟨hi, hmin⟩
      obtain ⟨j, hj⟩ := ht
      have hji : j = i := by
        by_contra hji
        exact (not_lt_of_ge (hmin j)) (hj i (Ne.symm hji))
      subst j
      exact ⟨(clockWins_earliestClock hj).symm ▸ hi, hj⟩
    · rintro ⟨hm, hi⟩
      refine ⟨(clockWins_earliestClock hi) ▸ hm, fun j => ?_⟩
      by_cases hj : j = i
      · rw [hj]
      · exact (hi j hj).le
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [measure_congr hw]
  change μ ({t : ι → ℝ | T < earliestClock t} ∩ clockWins i) = _
  rw [← Measure.restrict_apply hE]
  have hmap : ((μ.restrict (clockWins i)).map f) (Ioi T ×ˢ univ) =
      (μ.restrict (clockWins i)) {t | T < earliestClock t} := by
    rw [Measure.map_apply hf (measurableSet_Ioi.prod MeasurableSet.univ)]
    congr 1
    ext t
    simp [f]
  rw [← hmap]
  have hlaw := independent_exponential_winner_minimum_residual_law (fun _ : ι => lam)
    (fun _ => hlam) i
  rw [show (μ.restrict (clockWins i)).map f = _ from hlaw]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Measure.smul_apply, smul_eq_mul,
    Measure.prod_prod, measure_univ, mul_one, expMeasure_Ioi_of_nonneg (mul_pos hcard hlam) hT]
  rw [← ENNReal.ofReal_mul (div_nonneg hlam.le (mul_nonneg hcard.le hlam.le))]
  congr 1
  field_simp [hlam.ne', hcard.ne']

/-- An independent stop clock almost surely avoids a measurable threshold determined
by all the other clock coordinates. -/
public theorem ae_clock_ne_rest {ι : Type*} [Fintype ι] (i : ι) {lam : ℝ} (hlam : 0 < lam)
    {f : ({j : ι // j ≠ i} → ℝ) → ℝ} (hf : Measurable f) :
    ∀ᵐ c ∂(Measure.pi (fun _ : ι => expMeasure lam)), c i ≠ f (fun j => c j.val) := by
  classical
  let μ : Measure ℝ := expMeasure lam
  let ν : Measure ({j : ι // j ≠ i} → ℝ) := Measure.pi fun _ => expMeasure lam
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure hlam
  let _ : ∀ _ : {j : ι // j ≠ i}, IsProbabilityMeasure (expMeasure lam) :=
    fun _ => isProbabilityMeasure_expMeasure hlam
  let _ : IsProbabilityMeasure ν := by
    unfold ν
    infer_instance
  let _ : NullSingletonClass μ := by
    change NullSingletonClass (volume.withDensity (gammaPDF 1 lam))
    infer_instance
  let split (c : ι → ℝ) := (c i, fun j : {j : ι // j ≠ i} => c j.val)
  have hs : Measurable split := (measurable_pi_apply i).prodMk
    (Measurable.of_eval fun j => measurable_pi_apply j.val)
  have hm : (Measure.pi (fun _ : ι => expMeasure lam)).map split = μ.prod ν :=
    independent_clock_split_law (fun _ : ι => lam) (fun _ => hlam) i
  have he : MeasurableSet {z : ℝ × ({j : ι // j ≠ i} → ℝ) | z.1 = f z.2} :=
    measurableSet_eq_fun measurable_fst (hf.comp measurable_snd)
  apply (ae_map_iff hs.aemeasurable he.compl).mp
  rw [hm, ae_iff]
  change (μ.prod ν) {z | ¬ z.1 ≠ f z.2} = 0
  simp only [not_not]
  rw [Measure.prod_apply_symm he]
  have hsection (c : {j : ι // j ≠ i} → ℝ) :
      (fun r : ℝ => (r, c)) ⁻¹' {z | z.1 = f z.2} = {f c} := rfl
  simp only [hsection, measure_singleton, lintegral_zero]

end BGW.Fragmentation.CayleyCutComparisonAux
