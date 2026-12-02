/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.BranchingRandomWalk.RandomStartProgenyTail

/-!
# Narrow consumer for critical random-start progeny tails
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

#check criticalProgenyTailStart
#check measurable_criticalProgenyTailStart
#check criticalFixedStartWeight
#check AHZCriticalBinaryFixedStartTail
#check randomStartProgenyTail
#check randomStartProgenyTail_eq_prod_tail
#check criticalRandomStartWeight
#check measurable_randomStartProgenyTail
#check measurable_criticalRandomStartWeight
#check randomStartProgenyTail_of_nonpos
#check criticalRandomStartWeight_of_nonpos
#check criticalRandomStartWeight_eq
#check tendsto_randomStartProgenyTail_mul
#check tendsto_mul_pi_add_sum_tail
#check conditionalBoundaryProgenyTail
#check measurable_conditionalBoundaryProgenyTail
#check conditionalBoundaryProgenyTail_of_unique
#check tendsto_conditionalBoundaryProgenyTail_mul
#check boundaryRecoveryProgenyTail
#check tendsto_boundaryRecoveryProgenyTail_mul
#check criticalBoundaryStartWeight
#check criticalBoundaryStartWeight_eq
#check sharedShiftCriticalBinaryLaw
#check sharedShiftCriticalBinaryLaw_probability
#check totalSurvivingProgeny
#check measurable_totalSurvivingProgeny
#check ae_totalSurvivingProgeny_ne_top
#check critical_binary_progeny_tail_le
#check critical_binary_progeny_tail_one

private theorem binaryRate_narrow : sharedShiftCriticalRate 2 = 3 - 2 * Real.sqrt 2 := by
  unfold sharedShiftCriticalRate
  norm_num

private theorem binaryTilt_narrow : sharedShiftCriticalTilt 2 = Real.sqrt 2 - 1 := by
  unfold sharedShiftCriticalTilt
  norm_num
  ring

example : (1 + sharedShiftCriticalRate 2) / 2 = 2 - Real.sqrt 2 := by
  rw [binaryRate_narrow]
  ring

example : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x → ∀ n : ℕ, 2 ≤ n →
    (fieldLaw sharedShiftCriticalBinaryLaw
      {ω | (n : ℝ≥0∞) < totalSurvivingProgeny x ω}).toReal ≤
      C * (x + 1) * Real.exp ((Real.sqrt 2 - 1) * x) / (n * Real.log n ^ 2) := by
  obtain ⟨C, hC, h⟩ := critical_binary_progeny_tail_le
  refine ⟨C, hC, fun x hx n hn => ?_⟩
  have h' := h x hx n hn
  rw [binaryTilt_narrow] at h'
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h').trans_eq
    (ENNReal.toReal_ofReal (by positivity))

example : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x →
    fieldLaw sharedShiftCriticalBinaryLaw {ω | (2 : ℝ≥0∞) < totalSurvivingProgeny x ω} ≤
      ENNReal.ofReal (C * (x + 1) * Real.exp ((Real.sqrt 2 - 1) * x) /
        (2 * Real.log 2 ^ 2)) := by
  obtain ⟨C, hC, h⟩ := critical_binary_progeny_tail_le
  refine ⟨C, hC, fun x hx => ?_⟩
  simpa [binaryTilt_narrow] using h x hx 2 le_rfl

example : fieldLaw sharedShiftCriticalBinaryLaw
    {ω | (1 : ℝ≥0∞) < totalSurvivingProgeny 0 ω} =
      ENNReal.ofReal ((6 - 4 * Real.sqrt 2) / (7 - 4 * Real.sqrt 2)) := by
  rw [critical_binary_progeny_tail_one (x := 0) le_rfl, binaryRate_narrow]
  simp only [mul_zero, neg_zero, Real.exp_zero]
  congr 1
  have hrate := sharedShiftCriticalRate_pos (d := 2) (by norm_num)
  rw [binaryRate_narrow] at hrate
  have hden : 7 - 4 * Real.sqrt 2 ≠ 0 := by linarith
  rw [show 1 + 2 * (3 - 2 * Real.sqrt 2) = 7 - 4 * Real.sqrt 2 by ring, one_sub_div hden]
  congr 1
  ring

example (hAHZ : AHZCriticalBinaryFixedStartTail) :
    Tendsto (fun n : ℕ => (n * Real.log n ^ 2) * criticalProgenyTailStart 0 n)
      atTop (𝓝 (1 + Real.sqrt 2)) := by
  simpa [criticalFixedStartWeight] using hAHZ 0 le_rfl

example (hAHZ : AHZCriticalBinaryFixedStartTail) :
    Tendsto (fun n : ℕ => (n * Real.log n ^ 2) * criticalProgenyTailStart 1 n)
      atTop (𝓝 ((1 + Real.sqrt 2) * (3 - Real.sqrt 2) *
        Real.exp (Real.sqrt 2 - 1))) := by
  have hw : criticalFixedStartWeight 1 = (1 + Real.sqrt 2) * (3 - Real.sqrt 2) *
      Real.exp (Real.sqrt 2 - 1) := by
    simp only [criticalFixedStartWeight, zero_le_one, ite_true, mul_one]
    ring
  simpa only [hw] using hAHZ 1 zero_le_one

example : criticalFixedStartWeight (-1) = 0 := by simp [criticalFixedStartWeight]

example (hAHZ : AHZCriticalBinaryFixedStartTail) (R : ℝ) :
    Tendsto (fun n : ℕ => (n * Real.log n ^ 2) * randomStartProgenyTail R n)
      atTop (𝓝 (criticalRandomStartWeight R)) :=
  tendsto_randomStartProgenyTail_mul R hAHZ

example : randomStartProgenyTail (-1) 7 = 0 := by
  exact randomStartProgenyTail_of_nonpos (by norm_num) 7

example : randomStartProgenyTail 0 7 = 0 := by
  exact randomStartProgenyTail_of_nonpos le_rfl 7

example : criticalRandomStartWeight (-1) = 0 := by
  exact criticalRandomStartWeight_of_nonpos (by norm_num)

example : criticalRandomStartWeight 0 = 0 := by
  exact criticalRandomStartWeight_of_nonpos le_rfl

example : criticalRandomStartWeight (-1) =
    (1 + Real.sqrt 2) * sharedShiftCriticalRate 2 * max (-1 : ℝ) 0 *
      Real.exp ((Real.sqrt 2 - 1) * (-1)) := criticalRandomStartWeight_eq _

example : criticalRandomStartWeight 0 =
    (1 + Real.sqrt 2) * sharedShiftCriticalRate 2 * max (0 : ℝ) 0 *
      Real.exp ((Real.sqrt 2 - 1) * 0) := criticalRandomStartWeight_eq _

example : criticalRandomStartWeight 2 =
    (1 + Real.sqrt 2) * sharedShiftCriticalRate 2 * max (2 : ℝ) 0 *
      Real.exp ((Real.sqrt 2 - 1) * 2) := criticalRandomStartWeight_eq _

example : Measurable (randomStartProgenyTail · 2) := measurable_randomStartProgenyTail 2

example : Measurable criticalRandomStartWeight := measurable_criticalRandomStartWeight

example (R : Unit → ℝ) (n : ℕ) :
    conditionalBoundaryProgenyTail R 0 n =
      (((expMeasure (sharedShiftCriticalRate 2)).prod
        (fieldLaw sharedShiftCriticalBinaryLaw))
        {z | (n : ℝ≥0∞) < if z.1 < R default then
          totalSurvivingProgeny (R default - z.1) z.2 else 0}).toReal := by
  rw [conditionalBoundaryProgenyTail_of_unique, randomStartProgenyTail_eq_prod_tail]

example (R : Unit → ℝ) (hR : R default ≤ 0) (n : ℕ) :
    conditionalBoundaryProgenyTail R 0 n = 0 := by
  rw [conditionalBoundaryProgenyTail_of_unique, randomStartProgenyTail_of_nonpos hR]

private theorem ae_dirac_zero_finite : ∀ᵐ z ∂Measure.dirac (0 : ℝ≥0∞), z ≠ ⊤ :=
  (ae_dirac_iff (measurableSet_singleton (⊤ : ℝ≥0∞)).compl).2 ENNReal.zero_ne_top

private theorem tendsto_dirac_zero_tail : Tendsto (fun n : ℕ => (n * Real.log n ^ 2) *
    ((Measure.dirac (0 : ℝ≥0∞)) {z | (n : ℝ≥0∞) < z}).toReal) atTop (𝓝 0) := by
  have hzero (n : ℕ) : (Measure.dirac (0 : ℝ≥0∞)) {z | (n : ℝ≥0∞) < z} = 0 := by
    rw [Measure.dirac_apply, Set.indicator_of_notMem]
    change ¬(n : ℝ≥0∞) < 0
    exact not_lt_of_ge (show (0 : ℝ≥0∞) ≤ n from bot_le)
  simp only [hzero, ENNReal.toReal_zero, mul_zero]
  exact tendsto_const_nhds

example : Tendsto (fun n : ℕ => (n * Real.log n ^ 2) *
    (Measure.pi (fun _ : Unit => Measure.dirac (0 : ℝ≥0∞))
      {z | (n : ℝ≥0∞) < (1 : ℝ≥0∞) + ∑ i, z i}).toReal) atTop (𝓝 0) := by
  have h := tendsto_mul_pi_add_sum_tail (fun _ : Unit => Measure.dirac (0 : ℝ≥0∞))
    (fun _ => ae_dirac_zero_finite) (fun _ : Unit => (0 : ℝ))
    (fun _ => tendsto_dirac_zero_tail) 1
  simpa using h

example : Tendsto (fun n : ℕ => (n * Real.log n ^ 2) *
    (Measure.pi (fun _ : Empty => Measure.dirac (0 : ℝ≥0∞))
      {z | (n : ℝ≥0∞) < (1 : ℝ≥0∞) + ∑ i, z i}).toReal) atTop (𝓝 0) := by
  simpa using tendsto_mul_pi_add_sum_tail (fun _ : Empty => Measure.dirac (0 : ℝ≥0∞))
    (fun i => Empty.elim i) (fun _ => 0) (fun i => Empty.elim i) 1

private def mixedLaw : Fin 2 → Measure ℝ≥0∞ :=
  ![(fieldLaw sharedShiftCriticalBinaryLaw).map (totalSurvivingProgeny 0), Measure.dirac 0]

private theorem mixedLaw_probability (i : Fin 2) : IsProbabilityMeasure (mixedLaw i) := by
  fin_cases i <;> dsimp [mixedLaw] <;> infer_instance

private theorem measurable_progeny_zero : Measurable (totalSurvivingProgeny 0) :=
  Measurable.of_uncurry_left (f := totalSurvivingProgeny) (x := 0)
    measurable_totalSurvivingProgeny

private theorem mixedLaw_finite (i : Fin 2) : ∀ᵐ z ∂mixedLaw i, z ≠ ⊤ := by
  fin_cases i
  · dsimp [mixedLaw]
    apply (ae_map_iff measurable_progeny_zero.aemeasurable
      (measurableSet_singleton (⊤ : ℝ≥0∞)).compl).mpr
    exact ae_totalSurvivingProgeny_ne_top 0
  · exact ae_dirac_zero_finite

private theorem mixedLaw_tails (hAHZ : AHZCriticalBinaryFixedStartTail) (i : Fin 2) :
    Tendsto (fun n : ℕ => (n * Real.log n ^ 2) *
      (mixedLaw i {z | (n : ℝ≥0∞) < z}).toReal)
      atTop (𝓝 ((![1 + Real.sqrt 2, 0] : Fin 2 → ℝ) i)) := by
  fin_cases i
  · dsimp [mixedLaw]
    have h : Tendsto (fun n : ℕ => (n * Real.log n ^ 2) * criticalProgenyTailStart 0 n)
        atTop (𝓝 (1 + Real.sqrt 2)) := by
      simpa [criticalFixedStartWeight] using hAHZ 0 le_rfl
    apply Tendsto.congr' ?_ h
    filter_upwards with n
    have hs : MeasurableSet {z : ℝ≥0∞ | (n : ℝ≥0∞) < z} :=
      measurableSet_lt measurable_const measurable_id
    rw [Measure.map_apply measurable_progeny_zero hs]
    rfl
  · exact tendsto_dirac_zero_tail

example (hAHZ : AHZCriticalBinaryFixedStartTail) : Tendsto (fun n : ℕ =>
    (n * Real.log n ^ 2) * (Measure.pi mixedLaw
      {z | (n : ℝ≥0∞) < (1 : ℝ≥0∞) + ∑ i, z i}).toReal)
      atTop (𝓝 (1 + Real.sqrt 2)) := by
  let _ (i : Fin 2) : IsProbabilityMeasure (mixedLaw i) := mixedLaw_probability i
  have h := tendsto_mul_pi_add_sum_tail mixedLaw mixedLaw_finite
    ![1 + Real.sqrt 2, 0] (mixedLaw_tails hAHZ) 1
  simpa [Fin.sum_univ_two] using h

example (hAHZ : AHZCriticalBinaryFixedStartTail) (R : Fin 2 → ℝ) :
    Tendsto (fun n : ℕ => (n * Real.log n ^ 2) * conditionalBoundaryProgenyTail R 1 n)
      atTop (𝓝 (criticalRandomStartWeight (R 0) + criticalRandomStartWeight (R 1))) := by
  simpa [Fin.sum_univ_two] using tendsto_conditionalBoundaryProgenyTail_mul R hAHZ 1

example (n : ℕ) :
    Integrable (fun R : Fin 2 → ℝ => conditionalBoundaryProgenyTail R 1 n)
      ((expMeasure 1).map (fun R => fun _ : Fin 2 => R)) := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate 2)) :=
    isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos (d := 2) (by norm_num))
  refine Integrable.of_bound
    (measurable_conditionalBoundaryProgenyTail 1 n).aestronglyMeasurable 1 ?_
  filter_upwards with R
  unfold conditionalBoundaryProgenyTail
  rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one

example : criticalBoundaryStartWeight 0 = (1 + Real.sqrt 2) / 2 := by
  rw [criticalBoundaryStartWeight_eq]
  norm_num

example (hAHZ : AHZCriticalBinaryFixedStartTail) :
    let μ : Measure (Empty → ℝ) := Measure.dirac Empty.elim
    Tendsto (fun n : ℕ => (n * Real.log n ^ 2) * boundaryRecoveryProgenyTail μ 1 n)
      atTop (𝓝 0) := by
  let μ : Measure (Empty → ℝ) := Measure.dirac Empty.elim
  have h := tendsto_boundaryRecoveryProgenyTail_mul μ 1 hAHZ
    (ae_of_all _ (fun R i => Empty.elim i)) (by simp)
  simpa using h

private theorem exp_one_ae_nonneg : ∀ᵐ R ∂expMeasure 1, 0 ≤ R := by
  rw [ae_iff]
  rw [show {R : ℝ | ¬ 0 ≤ R} = Set.Iio 0 by ext R; simp]
  change volume.withDensity (gammaPDF 1 1) (Set.Iio 0) = 0
  rw [withDensity_apply _ measurableSet_Iio, lintegral_gammaPDF_of_nonpos le_rfl]

private theorem integrable_recovery_majorant {t : ℝ} (ht : t < 1) :
    Integrable (fun R : ℝ => (R + 1) * Real.exp (t * R)) (expMeasure 1) := by
  let r := 1 - t
  have hr : 0 < r := sub_pos.mpr ht
  have hpdf {a : ℝ} (ha : 0 < a) : Integrable (gammaPDFReal a r) volume := by
    refine ⟨(stronglyMeasurable_gammaPDFReal a r).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (gammaPDFReal_nonneg ha hr))]
    exact (lintegral_gammaPDF_eq_one ha hr).trans_lt ENNReal.one_lt_top
  change Integrable _ (volume.withDensity (gammaPDF 1 1))
  have hd : Measurable (gammaPDF 1 1) := (measurable_gammaPDFReal 1 1).ennreal_ofReal
  have hdfin : ∀ᵐ R ∂(volume : Measure ℝ), gammaPDF 1 1 R < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  apply (integrable_withDensity_iff_integrable_smul' hd hdfin).mpr
  have h := ((hpdf (a := 2) two_pos).const_mul (r ^ 2)⁻¹).add
    ((hpdf zero_lt_one).const_mul r⁻¹)
  refine h.congr (ae_of_all _ fun R => ?_)
  rw [Pi.add_apply]
  change (r ^ 2)⁻¹ * gammaPDFReal 2 r R + r⁻¹ * gammaPDFReal 1 r R =
    (gammaPDF 1 1 R).toReal * ((R + 1) * Real.exp (t * R))
  rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg zero_lt_one zero_lt_one R)]
  have hGamma : Real.Gamma 2 = 1 := by simp
  by_cases hR : 0 ≤ R
  · have hexp : Real.exp (-R) * Real.exp (t * R) = Real.exp (-(r * R)) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [r]
      ring
    norm_num [gammaPDFReal, hR, hGamma, Real.Gamma_one, Real.rpow_two, Real.rpow_one,
      Real.rpow_zero]
    rw [mul_left_comm _ (R + 1), hexp]
    field_simp [hr.ne']
  · simp [gammaPDFReal, hR]

example (hAHZ : AHZCriticalBinaryFixedStartTail) :
    letI : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
      isProbabilityMeasure_expMeasure zero_lt_one
    Tendsto (fun n : ℕ => (n * Real.log n ^ 2) *
      boundaryRecoveryProgenyTail
        ((expMeasure 1).map (fun R => fun _ : Fin 2 => R)) 1 n)
      atTop (𝓝 (1 + Real.sqrt 2)) := by
  let ρ : Measure (Fin 2 → ℝ) := (expMeasure 1).map (fun R => fun _ : Fin 2 => R)
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have ht : sharedShiftCriticalTilt 2 < 1 := by
    rw [binaryTilt_narrow]
    nlinarith
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure ρ := by
    dsimp [ρ]
    infer_instance
  have hdiag : Measurable (fun R : ℝ => fun _ : Fin 2 => R) :=
    measurable_pi_iff.mpr fun _ => measurable_id
  have hmeas : Measurable (fun R : Fin 2 → ℝ => ∑ i,
      (R i + 1) * Real.exp (sharedShiftCriticalTilt 2 * R i)) := by fun_prop
  have hsupport : ∀ᵐ R ∂ρ, ∀ i, 0 ≤ R i := by
    have hsuppSet : MeasurableSet {R : Fin 2 → ℝ | ∀ i, 0 ≤ R i} := by
      rw [show {R : Fin 2 → ℝ | ∀ i, 0 ≤ R i} = ⋂ i, {R | 0 ≤ R i} by
        ext R
        simp]
      exact MeasurableSet.iInter fun i =>
        measurableSet_le measurable_const (measurable_pi_apply i)
    apply (ae_map_iff hdiag.aemeasurable hsuppSet).mpr
    exact exp_one_ae_nonneg.mono fun R hR _ => hR
  have hsingle := integrable_recovery_majorant ht
  have hm : Integrable (fun R : Fin 2 → ℝ => ∑ i,
      (R i + 1) * Real.exp (sharedShiftCriticalTilt 2 * R i)) ρ := by
    apply (integrable_map_measure hmeas.aestronglyMeasurable hdiag.aemeasurable).mpr
    refine (hsingle.add hsingle).congr (ae_of_all _ fun R => ?_)
    simp only [Pi.add_apply, Function.comp_apply, Fin.sum_univ_two]
  have h := tendsto_boundaryRecoveryProgenyTail_mul ρ 1 hAHZ hsupport hm
  have hG : Integrable criticalRandomStartWeight (expMeasure 1) := by
    let c := (1 + Real.sqrt 2) * sharedShiftCriticalRate 2
    have hc : 0 ≤ c := by
      dsimp [c]
      exact mul_nonneg (by positivity)
        (sharedShiftCriticalRate_pos (d := 2) (by norm_num)).le
    refine (hsingle.const_mul c).mono' measurable_criticalRandomStartWeight.aestronglyMeasurable ?_
    filter_upwards [exp_one_ae_nonneg] with R hR
    rw [criticalRandomStartWeight_eq, max_eq_left hR, ← binaryTilt_narrow]
    change ‖c * R * Real.exp (sharedShiftCriticalTilt 2 * R)‖ ≤
      c * ((R + 1) * Real.exp (sharedShiftCriticalTilt 2 * R))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hc hR) (Real.exp_pos _).le),
      mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le) hc
  have hlim : (∫ R : Fin 2 → ℝ, ∑ i, criticalRandomStartWeight (R i) ∂ρ) =
      2 * criticalBoundaryStartWeight 0 := by
    dsimp [ρ]
    simp_rw [Fin.sum_univ_two]
    have hGsum : Measurable (fun R : Fin 2 → ℝ =>
        criticalRandomStartWeight (R 0) + criticalRandomStartWeight (R 1)) :=
      (measurable_criticalRandomStartWeight.comp (measurable_pi_apply 0)).add
        (measurable_criticalRandomStartWeight.comp (measurable_pi_apply 1))
    rw [integral_map hdiag.aemeasurable hGsum.aestronglyMeasurable]
    change (∫ R, criticalRandomStartWeight R + criticalRandomStartWeight R ∂expMeasure 1) = _
    rw [integral_add hG hG, ← two_mul]
    simp only [criticalBoundaryStartWeight, Nat.cast_zero, zero_add, expMeasure]
  have hcoef : 2 * criticalBoundaryStartWeight 0 = 1 + Real.sqrt 2 := by
    rw [criticalBoundaryStartWeight_eq]
    simp only [Nat.cast_zero, zero_add, pow_zero, mul_one]
    ring
  rw [hlim, hcoef] at h
  exact h

end BGW.BranchingRandomWalk
