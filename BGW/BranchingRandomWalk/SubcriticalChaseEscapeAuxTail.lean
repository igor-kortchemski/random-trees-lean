/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.SubcriticalChaseEscapeAuxCore
import all BGW.BranchingRandomWalk.SubcriticalChaseEscapeAuxCore
import BGW.BranchingRandomWalk.SubcriticalChaseEscapeAuxProduct
import BGW.Probability.ExponentialResidual

/-!
# Conditional limits for subcritical chase--escape tails
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk.SubcriticalChaseEscapeAux

open BGW.LocallyFinite

/-- Clock average of a fixed-start tail. -/
@[no_expose]
private def randomStartTail (d : ℕ) (hd : 2 ≤ d) (lam : ℝ)
    (hlam : 0 < lam) (hsub : lam < sharedShiftCriticalRate d) (R : ℝ) (n : ℕ) : ℝ :=
  ∫ e in Set.Iio R, subcriticalDaryProgenyTailStart d hd lam hlam hsub (R - e) n
    ∂expMeasure lam

/-- Clock average of its AHZ weight. -/
@[no_expose]
def randomStartWeight (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) (R : ℝ) : ℝ :=
  subcriticalRootConstant d hd lam hlam hsub *
    ∫ e in Set.Iio R, subcriticalDaryRenewalFunction d lam (R - e) *
      Real.exp (sharedShiftRhoPlus d lam * (R - e)) ∂expMeasure lam

private theorem randomStartWeight_def_aux (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) (R : ℝ) :
    randomStartWeight d hd lam hlam hsub R =
      subcriticalRootConstant d hd lam hlam hsub *
        ∫ e in Set.Iio R, subcriticalDaryRenewalFunction d lam (R - e) *
          Real.exp (sharedShiftRhoPlus d lam * (R - e)) ∂expMeasure lam := rfl

/-- Exposed equation for the clock-averaged AHZ weight. -/
theorem randomStartWeight_def (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) (R : ℝ) :
    randomStartWeight d hd lam hlam hsub R =
      subcriticalRootConstant d hd lam hlam hsub *
        ∫ e in Set.Iio R, subcriticalDaryRenewalFunction d lam (R - e) *
          Real.exp (sharedShiftRhoPlus d lam * (R - e)) ∂expMeasure lam :=
  randomStartWeight_def_aux d hd lam hlam hsub R

private theorem measurable_fixedTail (d : ℕ) (hd : 2 ≤ d) (lam : ℝ)
    (hlam : 0 < lam) (hsub : lam < sharedShiftCriticalRate d) (n : ℕ) :
    Measurable (subcriticalDaryProgenyTailStart d hd lam hlam hsub · n) := by
  have hset : MeasurableSet {p : ℝ × ReproductionField |
      (n : ℝ≥0∞) < totalSurvivingProgeny p.1 p.2} :=
    measurableSet_lt measurable_const measurable_totalSurvivingProgeny
  exact (measurable_measure_prodMk_left hset).ennreal_toReal

private theorem measurable_gated (x : ℝ) :
    Measurable (fun z : ℝ × ReproductionField =>
      if z.1 < x then totalSurvivingProgeny (x - z.1) z.2 else 0) :=
  (measurable_subcriticalGatedJoint measurable_totalSurvivingProgeny).comp
    (measurable_const.prodMk measurable_id)

private theorem randomStartTail_of_nonpos (d : ℕ) (hd : 2 ≤ d) (lam : ℝ)
    (hlam : 0 < lam) (hsub : lam < sharedShiftCriticalRate d) {R : ℝ}
    (hR : R ≤ 0) (n : ℕ) : randomStartTail d hd lam hlam hsub R n = 0 := by
  unfold randomStartTail
  apply integral_eq_zero_of_ae
  have henonneg : ∀ᵐ e ∂(expMeasure lam).restrict (Set.Iio R), 0 ≤ e :=
    (ae_restrict_iff' measurableSet_Iio).mpr
      ((BGW.Probability.expMeasure_ae_nonneg hlam).mono fun _ he _ => he)
  filter_upwards [ae_restrict_mem measurableSet_Iio, henonneg] with e heR he
  change e < R at heR
  exfalso
  linarith

private theorem randomStartWeight_of_nonpos (d : ℕ) (hd : 2 ≤ d) (lam : ℝ)
    (hlam : 0 < lam) (hsub : lam < sharedShiftCriticalRate d) {R : ℝ}
    (hR : R ≤ 0) : randomStartWeight d hd lam hlam hsub R = 0 := by
  unfold randomStartWeight
  have hz : (∫ e in Set.Iio R, subcriticalDaryRenewalFunction d lam (R - e) *
      Real.exp (sharedShiftRhoPlus d lam * (R - e)) ∂expMeasure lam) = 0 := by
    apply integral_eq_zero_of_ae
    have henonneg : ∀ᵐ e ∂(expMeasure lam).restrict (Set.Iio R), 0 ≤ e :=
      (ae_restrict_iff' measurableSet_Iio).mpr
        ((BGW.Probability.expMeasure_ae_nonneg hlam).mono fun _ he _ => he)
    filter_upwards [ae_restrict_mem measurableSet_Iio, henonneg] with e heR he
    change e < R at heR
    exfalso
    linarith
  rw [hz, mul_zero]

private theorem randomStart_prod_tail_eq (d : ℕ) (hd : 2 ≤ d) (lam : ℝ)
    (hlam : 0 < lam) (hsub : lam < sharedShiftCriticalRate d) (R : ℝ) (n : ℕ) :
    randomStartTail d hd lam hlam hsub R n =
      (((expMeasure lam).prod (fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)))
        {z | (n : ℝ≥0∞) < if z.1 < R then
          totalSurvivingProgeny (R - z.1) z.2 else 0}).toReal := by
  symm
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let S := {z : ℝ × ReproductionField | (n : ℝ≥0∞) < if z.1 < R then
    totalSurvivingProgeny (R - z.1) z.2 else 0}
  have hS : MeasurableSet S :=
    measurableSet_lt measurable_const (measurable_gated R)
  have hm : Measurable (fun e : ℝ => (fieldLaw
      (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)) (Prod.mk e ⁻¹' S)) :=
    measurable_measure_prodMk_left hS
  unfold randomStartTail
  rw [Measure.prod_apply hS,
    ← integral_toReal hm.aemeasurable (Measure.ae_measure_lt_top hS (measure_ne_top _ _)),
    ← integral_indicator measurableSet_Iio]
  apply integral_congr_ae
  filter_upwards with e
  by_cases he : e < R <;>
    simp [subcriticalDaryProgenyTailStart, S, Set.indicator, he]

private theorem normalized_fixed_le (d : ℕ) (hd : 2 ≤ d) (lam : ℝ)
    (hlam : 0 < lam) (hsub : lam < sharedShiftCriticalRate d) {C : ℝ}
    (hb : ∀ x : ℝ, 0 ≤ x → ∀ n : ℕ, 1 ≤ n →
      subcriticalDaryProgenyTailStart d hd lam hlam hsub x n ≤
        C * Real.exp (sharedShiftRhoPlus d lam * x) *
          (n : ℝ) ^ (-sharedShiftRhoPlus d lam / sharedShiftRhoMinus d lam))
    {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (sharedShiftRhoPlus d lam / sharedShiftRhoMinus d lam) *
      subcriticalDaryProgenyTailStart d hd lam hlam hsub x n ≤
        C * Real.exp (sharedShiftRhoPlus d lam * x) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hw : 0 < (n : ℝ) ^ (sharedShiftRhoPlus d lam / sharedShiftRhoMinus d lam) :=
    Real.rpow_pos_of_pos hnpos _
  calc
    _ ≤ (n : ℝ) ^ (sharedShiftRhoPlus d lam / sharedShiftRhoMinus d lam) *
        (C * Real.exp (sharedShiftRhoPlus d lam * x) *
          (n : ℝ) ^ (-sharedShiftRhoPlus d lam / sharedShiftRhoMinus d lam)) :=
      mul_le_mul_of_nonneg_left (hb x hx n hn) hw.le
    _ = _ := by
      rw [show -sharedShiftRhoPlus d lam / sharedShiftRhoMinus d lam =
        -(sharedShiftRhoPlus d lam / sharedShiftRhoMinus d lam) by ring,
        Real.rpow_neg hnpos.le]
      field_simp [hw.ne']

/-- Averaging fixed-start AHZ tails over the infection clock. -/
private theorem tendsto_randomStartTail (d : ℕ) (hd : 2 ≤ d)
    (lam : ℝ) (hlam : 0 < lam) (hsub : lam < sharedShiftCriticalRate d) (R : ℝ) :
    Tendsto (fun n : ℕ =>
        (n : ℝ) ^ (sharedShiftRhoPlus d lam / sharedShiftRhoMinus d lam) *
          randomStartTail d hd lam hlam hsub R n)
      atTop (𝓝 (randomStartWeight d hd lam hlam hsub R)) := by
  by_cases hR0 : R ≤ 0
  · simp only [randomStartTail_of_nonpos d hd lam hlam hsub hR0,
      randomStartWeight_of_nonpos d hd lam hlam hsub hR0, mul_zero]
    exact tendsto_const_nhds
  obtain ⟨C, hC, hbound⟩ := subcritical_dary_progeny_tail_le d hd lam hlam hsub
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let α := sharedShiftRhoPlus d lam / sharedShiftRhoMinus d lam
  let B : ℝ → ℝ := fun _ => C * Real.exp (sharedShiftRhoPlus d lam * R)
  have hBint : Integrable B (expMeasure lam) := integrable_const _
  have hlim : Tendsto (fun n : ℕ => ∫ e,
      (Set.Iio R).indicator (fun e => (n : ℝ) ^ α *
        subcriticalDaryProgenyTailStart d hd lam hlam hsub (R - e) n) e
        ∂expMeasure lam) atTop
      (𝓝 (∫ e, (Set.Iio R).indicator (fun e =>
        subcriticalRootConstant d hd lam hlam hsub *
          subcriticalDaryRenewalFunction d lam (R - e) *
          Real.exp (sharedShiftRhoPlus d lam * (R - e))) e ∂expMeasure lam)) := by
    apply tendsto_integral_filter_of_dominated_convergence B
    · filter_upwards with n
      exact (Measurable.indicator (measurable_const.mul
        ((measurable_fixedTail d hd lam hlam hsub n).comp
          (measurable_const.sub measurable_id))) measurableSet_Iio).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop 1] with n hn
      filter_upwards [BGW.Probability.expMeasure_ae_nonneg hlam] with e he
      by_cases heR : e < R
      · have hx : 0 ≤ R - e := by linarith
        have hle := normalized_fixed_le d hd lam hlam hsub hbound hx hn
        simp only [Set.indicator, heR, Set.mem_Iio, ite_true]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (by unfold subcriticalDaryProgenyTailStart; positivity))]
        have hρ : 0 ≤ sharedShiftRhoPlus d lam :=
          (sharedShiftRhoPlus_pos (by exact_mod_cast (show 1 < d by omega)) hlam hsub.le).le
        have hexp : Real.exp (sharedShiftRhoPlus d lam * (R - e)) ≤
            Real.exp (sharedShiftRhoPlus d lam * R) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_self R he) hρ)
        exact hle.trans (mul_le_mul_of_nonneg_left hexp hC.le)
      · simp [Set.indicator, heR, B]
        positivity
    · exact hBint
    · filter_upwards [BGW.Probability.expMeasure_ae_nonneg hlam] with e he
      by_cases heR : e < R
      · have hlocal := ahzSubcriticalFixedStartTail d hd lam hlam hsub (sub_nonneg.mpr heR.le)
        simpa only [Set.indicator, heR, Set.mem_Iio, ite_true, α] using hlocal
      · simp [Set.indicator, heR]
  have hind (n : ℕ) :
      (Set.Iio R).indicator (fun e => (n : ℝ) ^ α *
        subcriticalDaryProgenyTailStart d hd lam hlam hsub (R - e) n) =
        (n : ℝ) ^ α • (Set.Iio R).indicator (fun e =>
          subcriticalDaryProgenyTailStart d hd lam hlam hsub (R - e) n) := by
    funext e
    by_cases heR : e < R <;> simp [Set.indicator, heR]
  have hindW :
      (Set.Iio R).indicator (fun e => subcriticalRootConstant d hd lam hlam hsub *
        subcriticalDaryRenewalFunction d lam (R - e) *
        Real.exp (sharedShiftRhoPlus d lam * (R - e))) =
        subcriticalRootConstant d hd lam hlam hsub • (Set.Iio R).indicator (fun e =>
          subcriticalDaryRenewalFunction d lam (R - e) *
            Real.exp (sharedShiftRhoPlus d lam * (R - e))) := by
    funext e
    by_cases heR : e < R
    · simp [Set.indicator, heR, mul_assoc]
    · simp [Set.indicator, heR]
  simp_rw [hind, hindW] at hlim
  unfold randomStartTail randomStartWeight
  dsimp [α] at hlim
  simp_rw [← integral_indicator measurableSet_Iio, ← integral_const_mul]
  exact hlim

/-- Conditional on recovery, finite independent gated progenies have additive tail coefficients. -/
private theorem tendsto_conditionalTail (d : ℕ) (hd : 2 ≤ d)
    (lam : ℝ) (hlam : 0 < lam) (hsub : lam < sharedShiftCriticalRate d)
    {ι : Type*} [Fintype ι] (R : ι → ℝ) (a : ℕ) :
    Tendsto (fun n : ℕ =>
        (n : ℝ) ^ (sharedShiftRhoPlus d lam / sharedShiftRhoMinus d lam) *
          subcriticalDaryConditionalBoundaryProgenyTail d hd lam hlam hsub R a n)
      atTop (𝓝 (∑ i, randomStartWeight d hd lam hlam hsub (R i))) := by
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let g : ι → ℝ × ReproductionField → ℝ≥0∞ := fun i z =>
    if z.1 < R i then totalSurvivingProgeny (R i - z.1) z.2 else 0
  let Q : Measure (ℝ × ReproductionField) :=
    (expMeasure lam).prod (fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub))
  let μ : ι → Measure ℝ≥0∞ := fun i => Q.map (g i)
  have hg (i : ι) : Measurable (g i) := measurable_gated (R i)
  have hm (i : ι) : IsProbabilityMeasure (μ i) := by
    dsimp [μ]
    infer_instance
  let _ : ∀ i, IsProbabilityMeasure (μ i) := hm
  have hmapped (i : ι) (n : ℕ) : μ i {z | (n : ℝ≥0∞) < z} =
      Q {z | (n : ℝ≥0∞) < g i z} :=
    Measure.map_apply (hg i) (measurableSet_lt measurable_const measurable_id)
  have htail (i : ι) : Tendsto (fun n : ℕ =>
      (n : ℝ) ^ (sharedShiftRhoPlus d lam / sharedShiftRhoMinus d lam) *
        (μ i {z | (n : ℝ≥0∞) < z}).toReal)
      atTop (𝓝 (randomStartWeight d hd lam hlam hsub (R i))) := by
    have h := tendsto_randomStartTail d hd lam hlam hsub (R i)
    simp_rw [randomStart_prod_tail_eq d hd lam hlam hsub (R i)] at h
    apply Tendsto.congr' ?_ h
    filter_upwards with n
    exact congrArg (fun p : ℝ≥0∞ => (n : ℝ) ^
      (sharedShiftRhoPlus d lam / sharedShiftRhoMinus d lam) * p.toReal) (hmapped i n).symm
  have hfin (i : ι) : ∀ᵐ z ∂μ i, z ≠ ⊤ := by
    apply (ae_map_iff (hg i).aemeasurable (measurableSet_singleton (⊤ : ℝ≥0∞)).compl).mpr
    apply (Measure.ae_prod_iff_ae_ae ((measurableSet_singleton (⊤ : ℝ≥0∞)).compl.preimage
      (hg i))).mpr
    filter_upwards with e
    by_cases he : e < R i
    · simpa only [g, he, ite_true, Set.mem_compl_iff,
      Set.mem_singleton_iff] using
        ae_subcriticalDaryTotalSurvivingProgeny_ne_top d hd lam hlam hsub (R i - e)
    · simp [g, he, ENNReal.zero_ne_top]
  have hαm := sharedShiftRhoMinus_pos (d := (d : ℝ≥0∞))
    (by exact_mod_cast (show 1 < d by omega)) hlam hsub
  have hρlt := sharedShiftRhoMinus_lt_sharedShiftRhoPlus
    (d := (d : ℝ≥0∞)) (by exact_mod_cast (show 1 < d by omega)) hlam hsub
  have hα : 1 < sharedShiftRhoPlus d lam / sharedShiftRhoMinus d lam :=
    (one_lt_div hαm).mpr hρlt
  have h := tendsto_rpow_mul_pi_add_sum_tail μ _ hα hfin
    (fun i => randomStartWeight d hd lam hlam hsub (R i)) htail a
  let G : (ι → ℝ × ReproductionField) → (ι → ℝ≥0∞) := fun z i => g i (z i)
  have hmap : Measure.pi μ = (Measure.pi (fun _ : ι => Q)).map G :=
    (Measure.pi_map_pi (fun i => (hg i).aemeasurable)).symm
  have hmg : Measurable G := measurable_pi_iff.mpr fun i => (hg i).comp (measurable_pi_apply i)
  apply Tendsto.congr' ?_ h
  filter_upwards with n
  let A : Set (ι → ℝ≥0∞) := {z | (n : ℝ≥0∞) < (a : ℝ≥0∞) + ∑ i, z i}
  have hA : MeasurableSet A := measurableSet_lt measurable_const
    ((Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i).const_add _)
  change _ * (Measure.pi μ A).toReal = _
  rw [hmap, Measure.map_apply hmg hA]
  rfl


private theorem conditional_of_isEmpty (d : ℕ) (hd : 2 ≤ d) (lam : ℝ)
    (hlam : 0 < lam) (hsub : lam < sharedShiftCriticalRate d)
    {ι : Type*} [Fintype ι] [IsEmpty ι] (R : ι → ℝ) (a n : ℕ) :
    subcriticalDaryConditionalBoundaryProgenyTail d hd lam hlam hsub R a n =
      if n < a then 1 else 0 := by
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  unfold subcriticalDaryConditionalBoundaryProgenyTail
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  by_cases h : n < a
  · have hset : {z : ι → ℝ × ReproductionField |
        (n : ℝ≥0∞) < (a : ℝ≥0∞)} = Set.univ := by
      apply Set.eq_univ_of_forall
      intro z
      exact_mod_cast h
    rw [hset]
    simp [h]
  · have hset : {z : ι → ℝ × ReproductionField |
        (n : ℝ≥0∞) < (a : ℝ≥0∞)} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact h (by exact_mod_cast hz)
    rw [hset]
    simp [h]

private theorem measurable_conditional (d : ℕ) (hd : 2 ≤ d) (lam : ℝ)
    (hlam : 0 < lam) (hsub : lam < sharedShiftCriticalRate d)
    {ι : Type*} [Fintype ι] (a n : ℕ) :
    Measurable (fun R : ι → ℝ =>
      subcriticalDaryConditionalBoundaryProgenyTail d hd lam hlam hsub R a n) := by
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let X := (ι → ℝ) × (ι → ℝ × ReproductionField)
  have hg (i : ι) : Measurable (fun p : X =>
      if (p.2 i).1 < p.1 i then totalSurvivingProgeny (p.1 i - (p.2 i).1) (p.2 i).2 else 0) := by
    have hi : Measurable (fun p : X => (p.1 i, p.2 i)) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
    exact (measurable_subcriticalGatedJoint measurable_totalSurvivingProgeny).comp hi
  have hn : Measurable (fun p : X => (a : ℝ≥0∞) + ∑ i,
      if (p.2 i).1 < p.1 i then totalSurvivingProgeny (p.1 i - (p.2 i).1) (p.2 i).2 else 0) :=
    (Finset.measurable_fun_sum _ fun i _ => hg i).const_add _
  exact (measurable_measure_prodMk_left
    (measurableSet_lt measurable_const hn)).ennreal_toReal

/-- Integration of conditional limits over an arbitrary joint recovery law. -/
theorem tendsto_integralTail (d : ℕ) (hd : 2 ≤ d)
    (lam : ℝ) (hlam : 0 < lam) (hsub : lam < sharedShiftCriticalRate d)
    {ι : Type*} [Fintype ι] (ν : Measure (ι → ℝ)) [IsProbabilityMeasure ν] (a : ℕ)
    (hsupport : ∀ᵐ R ∂ν, ∀ i, 0 ≤ R i)
    (hmajorant : Integrable (fun R => ∑ i, Real.exp (sharedShiftRhoPlus d lam * R i)) ν) :
    Tendsto (fun n : ℕ =>
        (n : ℝ) ^ (sharedShiftRhoPlus d lam / sharedShiftRhoMinus d lam) *
          ∫ R, subcriticalDaryConditionalBoundaryProgenyTail d hd lam hlam hsub R a n ∂ν)
      atTop (𝓝 (∫ R, ∑ i, randomStartWeight d hd lam hlam hsub (R i) ∂ν)) := by
  classical
  let α := sharedShiftRhoPlus d lam / sharedShiftRhoMinus d lam
  have hαm := sharedShiftRhoMinus_pos (d := (d : ℝ≥0∞))
    (by exact_mod_cast (show 1 < d by omega)) hlam hsub
  have hρlt := sharedShiftRhoMinus_lt_sharedShiftRhoPlus
    (d := (d : ℝ≥0∞)) (by exact_mod_cast (show 1 < d by omega)) hlam hsub
  have hα : 1 < α := (one_lt_div hαm).mpr hρlt
  cases isEmpty_or_nonempty ι with
  | inl hempty =>
      have hzero : Tendsto (fun n : ℕ => (n : ℝ) ^ α * (if n < a then 1 else 0))
          atTop (𝓝 0) := by
        apply Tendsto.congr' ?_ (tendsto_const_nhds (x := (0 : ℝ)))
        filter_upwards [eventually_ge_atTop a] with n hn
        simp [show ¬n < a by omega]
      have heq (R : ι → ℝ) (n : ℕ) := conditional_of_isEmpty d hd lam hlam hsub R a n
      simpa only [heq, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
        smul_eq_mul, one_mul, mul_zero, α, Finset.univ_eq_empty, Finset.sum_empty,
        integral_zero] using hzero
  | inr hnonempty =>
      obtain ⟨C, hC, hbound⟩ := subcritical_dary_progeny_tail_le d hd lam hlam hsub
      let K := Fintype.card ι
      have hK : 1 ≤ K := by
        dsimp [K]
        exact Fintype.card_pos_iff.mpr hnonempty
      obtain ⟨D, hD, hDratio⟩ := exists_rpow_ratio_sub_div_bound α a K hK
      let B : (ι → ℝ) → ℝ := fun R =>
        D * C * ∑ i, Real.exp (sharedShiftRhoPlus d lam * R i)
      let Q : Measure (ℝ × ReproductionField) :=
        (expMeasure lam).prod (fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub))
      let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
      let g : (ι → ℝ) → ι → ℝ × ReproductionField → ℝ≥0∞ := fun R i z =>
        if z.1 < R i then totalSurvivingProgeny (R i - z.1) z.2 else 0
      let μ : (ι → ℝ) → ι → Measure ℝ≥0∞ := fun R i => Q.map (g R i)
      have hg (R : ι → ℝ) (i : ι) : Measurable (g R i) := measurable_gated (R i)
      have hμprob (R : ι → ℝ) (i : ι) : IsProbabilityMeasure (μ R i) := by
        dsimp [μ]; infer_instance
      have hcond (R : ι → ℝ) (n : ℕ) :
          subcriticalDaryConditionalBoundaryProgenyTail d hd lam hlam hsub R a n =
            (Measure.pi (μ R) {z | (n : ℝ≥0∞) < (a : ℝ≥0∞) + ∑ i, z i}).toReal := by
        let G : (ι → ℝ × ReproductionField) → (ι → ℝ≥0∞) := fun z i => g R i (z i)
        have hmap : Measure.pi (μ R) = (Measure.pi (fun _ : ι => Q)).map G :=
          (Measure.pi_map_pi (fun i => (hg R i).aemeasurable)).symm
        have hmg : Measurable G := measurable_pi_iff.mpr fun i =>
          (hg R i).comp (measurable_pi_apply i)
        let A : Set (ι → ℝ≥0∞) := {z | (n : ℝ≥0∞) < (a : ℝ≥0∞) + ∑ i, z i}
        have hA : MeasurableSet A := measurableSet_lt measurable_const
          ((Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i).const_add _)
        change (Measure.pi (fun _ : ι => Q) {z | (n : ℝ≥0∞) < (a : ℝ≥0∞) +
          ∑ i, g R i (z i)}).toReal = (Measure.pi (μ R) A).toReal
        rw [hmap, Measure.map_apply hmg hA]
        rfl
      have hmeas (n : ℕ) := measurable_conditional (ι := ι) d hd lam hlam hsub a n
      have hBint : Integrable B ν := (hmajorant.const_mul (D * C)).congr (by
        filter_upwards with R
        rfl)
      have hratio (n : ℕ) : (n : ℝ) ^ α / (((n - a) / K : ℕ) : ℝ) ^ α ≤ D := hDratio n
      have hbound (R : ι → ℝ) (hR : ∀ i, 0 ≤ R i) {n : ℕ} (hn : a + 2 * K ≤ n) :
          (n : ℝ) ^ α *
            subcriticalDaryConditionalBoundaryProgenyTail d hd lam hlam hsub R a n ≤ B R := by
        let q := (n - a) / K
        have hKq : K * q ≤ n - a := Nat.mul_div_le _ _
        have hq : 1 ≤ q := by
          dsimp [q]
          apply (Nat.one_le_div_iff (by omega : 0 < K)).2
          omega
        have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
        have hAw : (n : ℝ) ^ α = ((n : ℝ) ^ α / (q : ℝ) ^ α) * (q : ℝ) ^ α := by
          field_simp [(Real.rpow_pos_of_pos hqpos α).ne']
        have hmeasure : ((Measure.pi (μ R))
            {z | (n : ℝ≥0∞) < (a : ℝ≥0∞) + ∑ i, z i}).toReal ≤
            ∑ i, (μ R i {z | (q : ℝ≥0∞) < z}).toReal := by
          have hsubset :
              {z : ι → ℝ≥0∞ | (n : ℝ≥0∞) < (a : ℝ≥0∞) + ∑ i, z i} ⊆
                ⋃ i, {z | (q : ℝ≥0∞) < z i} := by
            intro z hz
            change (n : ℝ≥0∞) < (a : ℝ≥0∞) + ∑ i, z i at hz
            simp only [Set.mem_iUnion]
            by_contra hall
            have hall (i : ι) : z i ≤ (q : ℝ≥0∞) :=
              le_of_not_gt (fun hi => hall ⟨i, hi⟩)
            have hsum : (∑ i, z i) ≤ (K : ℝ≥0∞) * q := by
              calc
                _ ≤ ∑ _i : ι, (q : ℝ≥0∞) := Finset.sum_le_sum fun i _ => hall i
                _ = (K : ℝ≥0∞) * q := by
                  simp [K]
            have hna : (n - a : ℝ≥0∞) < ∑ i, z i := by
              have ha : (a : ℝ≥0∞) ≤ n := by
                exact_mod_cast (show a ≤ n by omega)
              exact (ENNReal.add_lt_add_iff_left (ENNReal.natCast_ne_top a)).mp (by
                simpa only [add_tsub_cancel_of_le ha, add_comm] using hz)
            have hlt : (K : ℝ≥0∞) * q < ∑ i, z i := by
              apply lt_of_le_of_lt ?_ hna
              exact_mod_cast hKq
            exact (not_lt_of_ge hsum) hlt
          calc
            _ ≤ ((Measure.pi (μ R)) (⋃ i, {z | (q : ℝ≥0∞) < z i})).toReal := by
              apply ENNReal.toReal_mono (by simp)
              exact measure_mono hsubset
            _ ≤ ∑ i, ((Measure.pi (μ R)) {z | (q : ℝ≥0∞) < z i}).toReal := by
              exact measureReal_iUnion_fintype_le (μ := Measure.pi (μ R))
                (fun i => {z | (q : ℝ≥0∞) < z i})
            _ = _ := by
              apply Finset.sum_congr rfl
              intro i _
              rw [← (measurePreserving_eval (μ R) i).map_eq,
                Measure.map_apply (measurePreserving_eval (μ R) i).measurable
                  (show MeasurableSet {z : ℝ≥0∞ | (q : ℝ≥0∞) < z} from
                    measurableSet_lt measurable_const measurable_id)]
              rfl
        rw [hcond R n]
        calc
          _ ≤ (n : ℝ) ^ α * ∑ i, (μ R i {z | (q : ℝ≥0∞) < z}).toReal :=
            mul_le_mul_of_nonneg_left hmeasure (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          _ = ∑ i, ((n : ℝ) ^ α / (q : ℝ) ^ α) * ((q : ℝ) ^ α *
              (μ R i {z | (q : ℝ≥0∞) < z}).toReal) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            field_simp [(Real.rpow_pos_of_pos hqpos α).ne']
          _ ≤ ∑ i, D * (C * Real.exp (sharedShiftRhoPlus d lam * R i)) := by
            apply Finset.sum_le_sum
            intro i _
            have hmarg : (q : ℝ) ^ α * (μ R i {z | (q : ℝ≥0∞) < z}).toReal ≤
                C * Real.exp (sharedShiftRhoPlus d lam * R i) := by
              have hmap : μ R i {z | (q : ℝ≥0∞) < z} = Q {z | (q : ℝ≥0∞) < g R i z} :=
                Measure.map_apply (hg R i) (measurableSet_lt measurable_const measurable_id)
              rw [hmap, ← randomStart_prod_tail_eq d hd lam hlam hsub (R i) q]
              have hnorm : (q : ℝ) ^ α * randomStartTail d hd lam hlam hsub (R i) q ≤
                  C * Real.exp (sharedShiftRhoPlus d lam * (R i)) := by
                unfold randomStartTail
                rw [← integral_const_mul]
                calc
                  _ ≤ ∫ _e in Set.Iio (R i), C * Real.exp (sharedShiftRhoPlus d lam * R i)
                      ∂expMeasure lam := by
                    apply setIntegral_mono_on_ae
                    · apply Integrable.of_bound
                        ((measurable_const.mul ((measurable_fixedTail d hd lam hlam hsub q).comp
                          (measurable_const.sub measurable_id))).aestronglyMeasurable)
                        ((q : ℝ) ^ α)
                      filter_upwards with e
                      change |(q : ℝ) ^ α *
                        subcriticalDaryProgenyTailStart d hd lam hlam hsub (R i - e) q| ≤
                          (q : ℝ) ^ α
                      rw [abs_of_nonneg (mul_nonneg
                        (Real.rpow_nonneg (by positivity) _)
                        (by unfold subcriticalDaryProgenyTailStart; positivity))]
                      exact mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) _)
                        (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one)
                    · exact (integrable_const
                        (C * Real.exp (sharedShiftRhoPlus d lam * R i))).integrableOn
                    · exact measurableSet_Iio
                    · filter_upwards [BGW.Probability.expMeasure_ae_nonneg hlam] with e he
                      intro heR
                      change e < R i at heR
                      have hle := normalized_fixed_le d hd lam hlam hsub hbound
                        (sub_nonneg.mpr heR.le) hq
                      have hρ : 0 ≤ sharedShiftRhoPlus d lam :=
                        (sharedShiftRhoPlus_pos (by exact_mod_cast (show 1 < d by omega))
                          hlam hsub.le).le
                      have hexp : Real.exp (sharedShiftRhoPlus d lam * (R i - e)) ≤
                          Real.exp (sharedShiftRhoPlus d lam * R i) :=
                        Real.exp_le_exp.mpr
                          (mul_le_mul_of_nonneg_left (sub_le_self (R i) he) hρ)
                      have hle' : (q : ℝ) ^ α *
                          subcriticalDaryProgenyTailStart d hd lam hlam hsub (R i - e) q ≤
                            C * Real.exp (sharedShiftRhoPlus d lam * (R i - e)) := by
                        simpa only [α] using hle
                      exact hle'.trans (mul_le_mul_of_nonneg_left hexp hC.le)
                  _ ≤ C * Real.exp (sharedShiftRhoPlus d lam * R i) := by
                    rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ]
                    have hmass : (expMeasure lam).real (Set.Iio (R i)) ≤ 1 := by
                      calc
                        _ ≤ (expMeasure lam).real Set.univ :=
                          measureReal_mono (Set.subset_univ _)
                        _ = 1 := by simp [Measure.real]
                    exact mul_le_of_le_one_left (by positivity) hmass
              exact hnorm
            calc
              _ ≤ D * ((q : ℝ) ^ α * (μ R i {z | (q : ℝ≥0∞) < z}).toReal) :=
                mul_le_mul_of_nonneg_right (hratio n) (by positivity)
              _ ≤ D * (C * Real.exp (sharedShiftRhoPlus d lam * R i)) :=
                mul_le_mul_of_nonneg_left hmarg hD
          _ = B R := by simp [B, Finset.mul_sum, mul_assoc]
      have hlim := tendsto_integral_filter_of_dominated_convergence B
        (f := fun R => ∑ i, randomStartWeight d hd lam hlam hsub (R i))
        (F := fun (n : ℕ) (R : ι → ℝ) => (n : ℝ) ^ α *
          subcriticalDaryConditionalBoundaryProgenyTail d hd lam hlam hsub R a n)
        (μ := ν) (l := atTop) (by
          filter_upwards with n
          exact (measurable_const.mul (hmeas n)).aestronglyMeasurable)
        (by
          filter_upwards [eventually_ge_atTop (a + 2 * K)] with n hn
          filter_upwards [hsupport] with R hR
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
            (by unfold subcriticalDaryConditionalBoundaryProgenyTail; positivity))]
          exact hbound R hR hn) hBint (by
          filter_upwards with R
          exact tendsto_conditionalTail d hd lam hlam hsub R a)
      simpa only [← integral_const_mul] using hlim

end BGW.BranchingRandomWalk.SubcriticalChaseEscapeAux
