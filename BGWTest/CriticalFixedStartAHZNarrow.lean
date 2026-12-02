/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalFixedStartAHZ

/-!
# Narrow checks for the fixed-start critical binary tail interface

These examples check the exact binary shift, the explicit coefficient at zero and one, and the
small-index probabilities under the actual critical binary field law.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

private theorem one_le_totalSurvivingProgeny {x : ℝ} {ω : ReproductionField}
    (hx : 0 ≤ x) : 1 ≤ totalSurvivingProgeny x ω := by
  have h0 : (1 : ℝ≥0∞) ≤ ((survivingGeneration x ω 0).card : ℝ≥0∞) := by
    simp [survivingGeneration_zero, hx]
  change 1 ≤ ∑' n : ℕ, ((survivingGeneration x ω n).card : ℝ≥0∞)
  exact h0.trans (ENNReal.le_tsum
    (f := fun n : ℕ => ((survivingGeneration x ω n).card : ℝ≥0∞)) 0)

private theorem criticalProgenyTailStart_zero_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    criticalProgenyTailStart x 0 = 1 := by
  unfold criticalProgenyTailStart
  have heq : {ω : ReproductionField | (0 : ℝ≥0∞) < totalSurvivingProgeny x ω} =
      Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact zero_lt_one.trans_le (one_le_totalSurvivingProgeny hx)
  simp only [Nat.cast_zero]
  rw [heq, measure_univ, ENNReal.toReal_one]

example : criticalFirstNegativeTailStart 0 1 = criticalProgenyTailStart 0 0 :=
  criticalFirstNegativeTailStart_add_one 0 0

example : criticalProgenyTailStart 0 0 = 1 :=
  criticalProgenyTailStart_zero_of_nonneg (le_refl 0)

example : criticalFirstNegativeTailStart 0 1 = 1 := by
  rw [show 1 = 0 + 1 by omega, criticalFirstNegativeTailStart_add_one]
  exact criticalProgenyTailStart_zero_of_nonneg (le_refl 0)

example : criticalFirstNegativeTailStart 0 2 =
    1 - 1 / (1 + 2 * sharedShiftCriticalRate 2) := by
  rw [show 2 = 1 + 1 by omega, criticalFirstNegativeTailStart_add_one]
  unfold criticalProgenyTailStart
  simp only [Nat.cast_one]
  rw [critical_binary_progeny_tail_one (le_refl 0)]
  norm_num
  have hlam : 0 < sharedShiftCriticalRate 2 := sharedShiftCriticalRate_pos (by norm_num)
  have hden : 0 < 1 + 2 * sharedShiftCriticalRate 2 := by positivity
  have hfrac : 1 / (1 + 2 * sharedShiftCriticalRate 2) ≤ 1 := by
    rw [div_le_one hden]
    linarith
  simpa only [one_div] using hfrac

example : 0 < criticalFirstNegativeTailStart 0 2 ∧
    criticalFirstNegativeTailStart 0 2 < 1 := by
  rw [show 2 = 1 + 1 by omega, criticalFirstNegativeTailStart_add_one]
  have hvalue : criticalProgenyTailStart (0 : ℝ) 1 =
      1 - 1 / (1 + 2 * sharedShiftCriticalRate 2) := by
    unfold criticalProgenyTailStart
    simp only [Nat.cast_one]
    rw [critical_binary_progeny_tail_one (le_refl 0)]
    norm_num
    have hlam : 0 < sharedShiftCriticalRate 2 := sharedShiftCriticalRate_pos (by norm_num)
    have hden : 0 < 1 + 2 * sharedShiftCriticalRate 2 := by positivity
    have hfrac : 1 / (1 + 2 * sharedShiftCriticalRate 2) ≤ 1 := by
      rw [div_le_one hden]
      linarith
    simpa only [one_div] using hfrac
  rw [hvalue]
  have hlam : 0 < sharedShiftCriticalRate 2 := sharedShiftCriticalRate_pos (by norm_num)
  have hden : 0 < 1 + 2 * sharedShiftCriticalRate 2 := by positivity
  have hpos : 0 < 1 / (1 + 2 * sharedShiftCriticalRate 2) := one_div_pos.mpr hden
  have hlt : 1 / (1 + 2 * sharedShiftCriticalRate 2) < 1 := by
    rw [div_lt_one hden]
    linarith
  constructor <;> linarith

example : criticalFixedStartWeight 0 = 1 + Real.sqrt 2 := by
  norm_num [criticalFixedStartWeight]

example : criticalFixedStartWeight 1 =
    (1 + Real.sqrt 2) * (3 - Real.sqrt 2) * Real.exp (Real.sqrt 2 - 1) := by
  rw [criticalFixedStartWeight, ite_eq_left (by norm_num : 0 ≤ (1 : ℝ))]
  congr 1
  · ring
  · congr 1
    ring

/-- The source expression evaluates through the undershoot and stopped-renewal formulas. -/
private theorem criticalFixedStartWeight_source_evaluated {x : ℝ} (hx : 0 ≤ x) :
    criticalFixedStartWeight x =
      (1 + Real.sqrt 2) * (1 + (2 - Real.sqrt 2) * x) *
        Real.exp ((Real.sqrt 2 - 1) * x) := by
  have hmean : offspringMean (Measure.dirac 2) = 2 := by
    norm_num [offspringMean]
  have hm : 1 < (offspringMean (Measure.dirac 2)).toReal := by
    rw [hmean]
    norm_num
  have hlam : 0 < sharedShiftCriticalRate 2 := sharedShiftCriticalRate_pos (by norm_num)
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate 2)) :=
    isProbabilityMeasure_expMeasure hlam
  let _ : IsProbabilityMeasure (tiltedStepLaw sharedShiftCriticalBinaryLaw
      (sharedShiftCriticalTilt 2)) :=
    isProbabilityMeasure_tiltedStepLaw_of_eq_one _
      (by
        simpa only [sharedShiftCriticalBinaryLaw, hmean] using
          exponentialIntensity_sharedShiftLaw_criticalTilt (Measure.dirac 2) hm)
  have hU := lintegral_exp_sharedShiftCriticalTilt_mul_firstNegativeUndershoot
    (Measure.dirac 2) hm
  have hR := stoppedRenewal_sharedShiftCritical_eq (Measure.dirac 2) hm hx
  simp only [hmean] at hU hR
  rw [criticalFixedStartWeight_eq_source hx]
  simp only [sharedShiftCriticalBinaryLaw]
  rw [hU, hR]
  have hU_nonneg : 0 ≤ (1 + sharedShiftCriticalRate 2) /
      (2 * sharedShiftCriticalRate 2) := by positivity
  have hR_nonneg : 0 ≤ 1 + (1 + sharedShiftCriticalRate 2) * x / 2 := by positivity
  rw [ENNReal.toReal_ofReal hU_nonneg, ENNReal.toReal_ofReal hR_nonneg]
  have hrate : sharedShiftCriticalRate 2 = 3 - 2 * Real.sqrt 2 := by
    norm_num [sharedShiftCriticalRate]
  have htilt : sharedShiftCriticalTilt 2 = Real.sqrt 2 - 1 := by
    unfold sharedShiftCriticalTilt
    norm_num
    ring
  rw [hrate, htilt]
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_ne : 3 - 2 * Real.sqrt 2 ≠ 0 := by
    rw [← hrate]
    exact hlam.ne'
  have htransform : (1 + (3 - 2 * Real.sqrt 2)) / (2 * (3 - 2 * Real.sqrt 2)) - 1 =
      1 + Real.sqrt 2 := by
    field_simp [hsqrt_ne]
    nlinarith
  have hrenewal : 1 + (1 + (3 - 2 * Real.sqrt 2)) * x / 2 =
      1 + (2 - Real.sqrt 2) * x := by ring
  rw [htransform, hrenewal]
  norm_num

example : criticalFixedStartWeight 0 = 1 + Real.sqrt 2 := by
  simpa using criticalFixedStartWeight_source_evaluated (x := 0) le_rfl

example : criticalFixedStartWeight 1 =
    (1 + Real.sqrt 2) * (3 - Real.sqrt 2) * Real.exp (Real.sqrt 2 - 1) := by
  rw [criticalFixedStartWeight_source_evaluated zero_le_one]
  congr 1
  · ring
  · congr 1
    ring

/-! ## first test: the fixed-start limits without an AHZ premise -/

example (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ => (n * Real.log n ^ 2) * criticalProgenyTailStart x n)
      atTop (𝓝 (criticalFixedStartWeight x)) :=
  ahzCriticalBinaryFixedStartTail x hx

example (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ => (n * Real.log n ^ 2) * criticalFirstNegativeTailStart x n)
      atTop (𝓝 (criticalFixedStartWeight x)) :=
  ahzCriticalBinaryLeafTail hx

example : Tendsto (fun n : ℕ => (n * Real.log n ^ 2) * criticalProgenyTailStart 0 n)
    atTop (𝓝 (1 + Real.sqrt 2)) := by
  have h := ahzCriticalBinaryFixedStartTail 0 le_rfl
  rwa [show criticalFixedStartWeight 0 = 1 + Real.sqrt 2 by
    norm_num [criticalFixedStartWeight]] at h

example : Tendsto (fun n : ℕ => (n * Real.log n ^ 2) * criticalProgenyTailStart 1 n)
    atTop (𝓝 ((1 + Real.sqrt 2) * (3 - Real.sqrt 2) * Real.exp (Real.sqrt 2 - 1))) := by
  have h := ahzCriticalBinaryFixedStartTail 1 zero_le_one
  have hw : criticalFixedStartWeight 1 =
      (1 + Real.sqrt 2) * (3 - Real.sqrt 2) * Real.exp (Real.sqrt 2 - 1) := by
    rw [criticalFixedStartWeight, ite_eq_left (by norm_num : 0 ≤ (1 : ℝ))]
    congr 1
    · ring
    · congr 1
      ring
  rwa [hw] at h

/-- The AHZ premise of the random-start asymptotic is discharged by the fixed-start theorem. -/
example (R : ℝ) :
    Tendsto (fun n : ℕ => (n * Real.log n ^ 2) * randomStartProgenyTail R n)
      atTop (𝓝 (criticalRandomStartWeight R)) :=
  tendsto_randomStartProgenyTail_mul R ahzCriticalBinaryFixedStartTail

end BGW.BranchingRandomWalk
