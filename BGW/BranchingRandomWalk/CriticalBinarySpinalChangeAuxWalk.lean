/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalProgenyMoments
import BGW.BranchingRandomWalk.CriticalUndershoot

/-!
# Private renewal-weight calculations for critical binary spinal changes

The affine renewal formula and its totalization at negative parameters, together with
measurability of the resulting real weight.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace BGW.BranchingRandomWalk

open BGW BGW.Probability BGW.LocallyFinite

private def binarySpinalStepLaw : Measure ℝ :=
  tiltedStepLaw sharedShiftCriticalBinaryLaw (sharedShiftCriticalTilt 2)

private instance binarySpinalStepLaw_probability : IsProbabilityMeasure binarySpinalStepLaw := by
  have hm : 1 < (offspringMean (Measure.dirac (2 : ℕ))).toReal := by simp [offspringMean]
  apply isProbabilityMeasure_tiltedStepLaw_of_eq_one
  simpa [binarySpinalStepLaw, sharedShiftCriticalBinaryLaw, offspringMean] using
    exponentialIntensity_sharedShiftLaw_criticalTilt (Measure.dirac 2) hm

private def binarySpinalPositiveWalkWeight (y : ℝ) : ℝ :=
  (stoppedRenewal binarySpinalStepLaw y).toReal

private theorem binarySpinalPositiveWalkWeight_eq {y : ℝ} (hy : 0 ≤ y) :
    binarySpinalPositiveWalkWeight y = 1 + (1 + sharedShiftCriticalRate 2) * y / 2 := by
  have hm : 1 < (offspringMean (Measure.dirac (2 : ℕ))).toReal := by simp [offspringMean]
  have h := stoppedRenewal_sharedShiftCritical_eq (Measure.dirac 2) hm hy
  have h' : stoppedRenewal binarySpinalStepLaw y =
      ENNReal.ofReal (1 + (1 + sharedShiftCriticalRate 2) * y / 2) := by
    simpa [binarySpinalStepLaw, sharedShiftCriticalBinaryLaw, offspringMean] using h
  rw [binarySpinalPositiveWalkWeight, h']
  have hr : 0 < sharedShiftCriticalRate 2 :=
    sharedShiftCriticalRate_pos (d := 2) (by norm_num [offspringMean])
  simp [show 0 ≤ 1 + (1 + sharedShiftCriticalRate 2) * y / 2 by positivity]

private theorem binarySpinalPositiveWalkWeight_of_neg {y : ℝ} (hy : y < 0) :
    binarySpinalPositiveWalkWeight y = 0 := by
  unfold binarySpinalPositiveWalkWeight stoppedRenewal
  have hsum (ξ : ℕ → ℝ) : ∑' j : ℕ,
      (if (j : ℕ∞) < firstNonnegative (walkPositions 0 ξ) then
        Set.indicator (Set.Ici (-y)) (fun _ => (1 : ℝ≥0∞)) (walkPositions 0 ξ j)
      else 0) = 0 := by
    apply ENNReal.tsum_eq_zero.mpr
    intro j
    by_cases hj : (j : ℕ∞) < firstNonnegative (walkPositions 0 ξ)
    · have hnot : walkPositions 0 ξ j ∉ Set.Ici (-y) := by
        cases j with
        | zero => simp [walkPositions_zero, not_le_of_gt (neg_pos.mpr hy)]
        | succ j =>
            have hneg := (lt_firstNonnegative_iff (walkPositions 0 ξ) (j + 1)).mp hj
              (j + 1) (by omega) le_rfl
            exact not_le_of_gt (hneg.trans_le (by linarith))
      simp [hj, Set.indicator_of_notMem hnot]
    · simp [hj]
  simp_rw [hsum]
  simp

private theorem binarySpinal_measurablePositiveWalkWeight : Measurable binarySpinalPositiveWalkWeight := by
  have heq : binarySpinalPositiveWalkWeight = fun y => if 0 ≤ y then
      1 + (1 + sharedShiftCriticalRate 2) * y / 2 else 0 := by
    funext y
    by_cases hy : 0 ≤ y
    · simp [hy, binarySpinalPositiveWalkWeight_eq hy]
    · simp [hy, binarySpinalPositiveWalkWeight_of_neg (not_le.mp hy)]
  rw [heq]
  exact Measurable.ite (measurableSet_le measurable_const measurable_id)
    (by fun_prop) measurable_const

end BGW.BranchingRandomWalk
