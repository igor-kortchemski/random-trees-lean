/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomGrowth.YuleMarginals

/-!
# Narrow checks for Yule population marginals

These examples recover the time-zero law and the one-individual mass for the holding-time law.
They also check the mass `1 / 4` at time `Real.log 2` under both constructions.
-/

@[expose] public section

namespace BGW.RandomGrowth

open MeasureTheory ProbabilityTheory Set Filter
open BGW.Probability
open scoped BigOperators ENNReal

example (lam : ℝ) (hlam : 0 < lam) :
    (yuleHoldingLaw lam).map (fun ω => yulePopulation ω 0) =
      MeasureTheory.Measure.dirac 1 := by
  apply Measure.ext_of_singleton
  intro k
  rw [Measure.map_apply (measurable_yulePopulation 0) (MeasurableSet.singleton k)]
  change (yuleHoldingLaw lam) {ω | yulePopulation ω 0 = k} = _
  by_cases hk : k = 1
  · subst k
    rw [yuleHoldingLaw_yulePopulation_eq lam hlam le_rfl le_rfl]
    simp
  · by_cases hk0 : k = 0
    · subst k
      let _ := isProbabilityMeasure_yuleHoldingLaw lam hlam
      have hmeas : MeasurableSet {ω | yulePopulation ω 0 = 1} :=
        (measurable_yulePopulation 0) (MeasurableSet.singleton 1)
      have hone : (yuleHoldingLaw lam) {ω | yulePopulation ω 0 = 1} = 1 := by
        rw [yuleHoldingLaw_yulePopulation_eq lam hlam le_rfl le_rfl]
        simp
      have hcompl : (yuleHoldingLaw lam) {ω | yulePopulation ω 0 = 1}ᶜ = 0 := by
        rw [measure_compl hmeas (by simp [hone]), measure_univ, hone, tsub_self]
      have hzero : (yuleHoldingLaw lam) {ω | yulePopulation ω 0 = 0} = 0 :=
        measure_mono_null
          (fun ω (hω : yulePopulation ω 0 = 0) => show yulePopulation ω 0 ≠ 1 by simp [hω])
          hcompl
      rw [hzero]
      simp
    · rw [yuleHoldingLaw_yulePopulation_eq lam hlam le_rfl (by omega)]
      simp [hk, show k - 1 ≠ 0 by omega]

example (lam : ℝ) (hlam : 0 < lam) {t : ℝ} (ht : 0 ≤ t) :
    (yuleHoldingLaw lam) {ω | yulePopulation ω t = 1} =
      ENNReal.ofReal (Real.exp (-(lam * t))) := by
  simpa using yuleHoldingLaw_yulePopulation_eq lam hlam ht le_rfl

example :
    (yuleHoldingLaw 1) {ω | yulePopulation ω (Real.log 2) = 2} =
      ENNReal.ofReal ((1 : ℝ) / 4) := by
  rw [yuleHoldingLaw_yulePopulation_eq 1 one_pos
    (Real.log_nonneg (by norm_num)) (by omega)]
  simp only [one_mul, Nat.reduceSub, pow_one]
  rw [Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

example :
    (yuleClockSourceLaw 1 one_pos)
        {ξ | yulePopulation (fun n => yuleClockGap ξ n) (Real.log 2) = 2} =
      ENNReal.ofReal ((1 : ℝ) / 4) := by
  rw [yuleClockSourceLaw_yulePopulation_eq 1 one_pos
    (Real.log_nonneg (by norm_num)) (by omega)]
  simp only [one_mul, Nat.reduceSub, pow_one]
  rw [Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

end BGW.RandomGrowth
