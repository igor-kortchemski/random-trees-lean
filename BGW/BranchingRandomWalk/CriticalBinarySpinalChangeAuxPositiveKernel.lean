/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import all BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxCore
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxProofs
import all BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxHarmonic
import all BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxProduct

/-!
# The harmonic transform of the marked-litter trajectory

The renewal ratio biases the entire tilted marked litter by a function of its selected
displacement. The kernel on negative histories is completed by the original tilted row.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Classical

namespace BGW.BranchingRandomWalk

open BGW BGW.LocallyFinite BGW.Probability

private local instance binarySpinalPositiveBaseRowProbability :
    IsProbabilityMeasure binarySpinalMarkedStepLaw :=
  binarySpinalMarkedStepLaw_probability

private def binarySpinalPositiveRatio (y z : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (if 0 ≤ y + z then
    binarySpinal_criticalPositiveWalkWeight (y + z) / binarySpinal_criticalPositiveWalkWeight y else 0)

private theorem measurable_binarySpinalPositiveRatio :
    Measurable (fun p : ℝ × ℝ => binarySpinalPositiveRatio p.1 p.2) := by
  apply ENNReal.measurable_ofReal.comp
  have hadd : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := measurable_fst.add measurable_snd
  exact Measurable.ite (measurableSet_le measurable_const hadd)
    ((binarySpinal_measurable_walkWeight.comp hadd).div
      (binarySpinal_measurable_walkWeight.comp measurable_fst)) measurable_const

private def binarySpinalPositiveMarkedStepLaw (y : ℝ) : Measure BinarySpinalMarkedStep :=
  if 0 ≤ y then binarySpinalMarkedStepLaw.withDensity (fun p => binarySpinalPositiveRatio y
    (binarySpinalMarkedIncrement p)) else binarySpinalMarkedStepLaw

private theorem measurable_binarySpinalPositiveMarkedStepLaw : Measurable binarySpinalPositiveMarkedStepLaw := by
  unfold binarySpinalPositiveMarkedStepLaw
  apply Measurable.ite (measurableSet_le measurable_const measurable_id) _ measurable_const
  apply measurable_binarySpinal_withDensity
  exact measurable_binarySpinalPositiveRatio.comp
    (measurable_fst.prodMk (measurable_binarySpinalMarkedIncrement.comp measurable_snd))

private theorem binarySpinalPositiveMarkedStepLaw_map_increment {y : ℝ} (hy : 0 ≤ y) :
    (binarySpinalPositiveMarkedStepLaw y).map binarySpinalMarkedIncrement = binarySpinal_criticalPositiveWalkKernel y
      := by
  refine Measure.ext fun A hA => ?_
  have hw : Measurable (binarySpinalPositiveRatio y) :=
    measurable_binarySpinalPositiveRatio.comp (measurable_const.prodMk measurable_id)
  simp only [binarySpinalPositiveMarkedStepLaw, binarySpinal_criticalPositiveWalkKernel, hy, ite_eq_left]
  rw [Measure.map_apply measurable_binarySpinalMarkedIncrement hA, withDensity_apply _
    (measurable_binarySpinalMarkedIncrement hA), withDensity_apply _ hA,
    ← lintegral_map hw measurable_binarySpinalMarkedIncrement,
    ← Measure.restrict_map measurable_binarySpinalMarkedIncrement hA,
    binarySpinalMarkedStepLaw_map_increment]
  rfl

private theorem binarySpinalPositiveMarkedStepLaw_probability (y : ℝ) :
    IsProbabilityMeasure (binarySpinalPositiveMarkedStepLaw y) := by
  by_cases hy : 0 ≤ y
  · have h : IsProbabilityMeasure (binarySpinal_criticalPositiveWalkKernel y) :=
      binarySpinalHarmonicKernel_probability hy
    refine ⟨?_⟩
    have he := congrArg (fun m : Measure ℝ => m Set.univ)
      (binarySpinalPositiveMarkedStepLaw_map_increment hy)
    rwa [Measure.map_apply measurable_binarySpinalMarkedIncrement MeasurableSet.univ,
      Set.preimage_univ, h.measure_univ] at he
  · simpa only [binarySpinalPositiveMarkedStepLaw, ite_eq_right hy] using binarySpinalMarkedStepLaw_probability

private theorem ae_binarySpinalPositiveMarkedStepLaw_valid (y : ℝ) :
    ∀ᵐ p ∂binarySpinalPositiveMarkedStepLaw y, binarySpinalValidMarkedStep p := by
  by_cases hy : 0 ≤ y
  · rw [binarySpinalPositiveMarkedStepLaw, ite_eq_left hy]
    exact (withDensity_absolutelyContinuous _ _) ae_binarySpinalMarkedStepLaw_valid
  · simpa only [binarySpinalPositiveMarkedStepLaw, ite_eq_right hy] using ae_binarySpinalMarkedStepLaw_valid

private theorem ae_binarySpinalPositiveMarkedStepLaw_nonnegative {y : ℝ} (hy : 0 ≤ y) :
    ∀ᵐ p ∂binarySpinalPositiveMarkedStepLaw y, 0 ≤ y + binarySpinalMarkedIncrement p := by
  rw [binarySpinalPositiveMarkedStepLaw, ite_eq_left hy]
  have hw : Measurable (fun p : BinarySpinalMarkedStep =>
      binarySpinalPositiveRatio y (binarySpinalMarkedIncrement p)) :=
    measurable_binarySpinalPositiveRatio.comp (measurable_const.prodMk measurable_binarySpinalMarkedIncrement)
  rw [ae_withDensity_iff hw]
  filter_upwards with p hp
  by_contra h
  apply hp
  simp [binarySpinalPositiveRatio, h]

private def binarySpinalMarkedHistoryPosition (x : ℝ) {n : ℕ}
    (h : Finset.Iic n → BinarySpinalMarkedStep) : ℝ :=
  x + ∑ i : Finset.Iic n, binarySpinalMarkedIncrement (h i)

private theorem measurable_binarySpinalMarkedHistoryPosition (x : ℝ) (n : ℕ) :
    Measurable (binarySpinalMarkedHistoryPosition x (n := n)) :=
  measurable_const.add (Finset.measurable_fun_sum _ fun i _ =>
    measurable_binarySpinalMarkedIncrement.comp (measurable_pi_apply i))

private def binarySpinalPositiveHistoryKernel (x : ℝ) (n : ℕ) :
    Kernel (Finset.Iic n → BinarySpinalMarkedStep) BinarySpinalMarkedStep :=
  ⟨fun h => binarySpinalPositiveMarkedStepLaw (binarySpinalMarkedHistoryPosition x h),
    measurable_binarySpinalPositiveMarkedStepLaw.comp (measurable_binarySpinalMarkedHistoryPosition x n)⟩

private local instance binarySpinalPositiveHistoryIsMarkov (x : ℝ) (n : ℕ) :
    IsMarkovKernel (binarySpinalPositiveHistoryKernel x n) :=
  ⟨fun h => binarySpinalPositiveMarkedStepLaw_probability (binarySpinalMarkedHistoryPosition x h)⟩

private def binarySpinalPositiveSequenceLaw (x : ℝ) : Measure (ℕ → BinarySpinalMarkedStep) :=
  Kernel.trajMeasure (X := fun _ => BinarySpinalMarkedStep) (binarySpinalPositiveMarkedStepLaw x)
    (binarySpinalPositiveHistoryKernel x)

private theorem binarySpinalPositiveSequenceLaw_probability (x : ℝ) :
    IsProbabilityMeasure (binarySpinalPositiveSequenceLaw x) := by
  let _ := binarySpinalPositiveMarkedStepLaw_probability x
  unfold binarySpinalPositiveSequenceLaw
  infer_instance

private def binarySpinalPositivePrefixWeight (x : ℝ) (n : ℕ) (w : ℕ → ℝ) : ℝ≥0∞ :=
  if ∀ k ≤ n, 0 ≤ walkPositions x w k then
    ENNReal.ofReal (binarySpinal_criticalPositiveWalkWeight (walkPositions x w n) /
      binarySpinal_criticalPositiveWalkWeight x) else 0

private theorem binarySpinalPositivePrefixWeight_succ {x : ℝ} (hx : 0 ≤ x) (n : ℕ)
    (w : ℕ → ℝ) :
    binarySpinalPositivePrefixWeight x (n + 1) w =
      binarySpinalPositivePrefixWeight x n w *
        (if 0 ≤ walkPositions x w n then binarySpinalPositiveRatio (walkPositions x w n) (w n) else 1)
        := by
  have hiff : (∀ k ≤ n + 1, 0 ≤ walkPositions x w k) ↔
      (∀ k ≤ n, 0 ≤ walkPositions x w k) ∧ 0 ≤ walkPositions x w (n + 1) := by
    constructor
    · exact fun h => ⟨fun k hk => h k (hk.trans (Nat.le_succ n)), h _ le_rfl⟩
    · intro h k hk
      rcases eq_or_lt_of_le hk with rfl | hlt
      · exact h.2
      · exact h.1 k (Nat.le_of_lt_succ hlt)
  by_cases hn : ∀ k ≤ n, 0 ≤ walkPositions x w k
  · have hnow := hn n le_rfl
    by_cases hnext : 0 ≤ walkPositions x w (n + 1)
    · have hbefore : binarySpinalPositivePrefixWeight x n w =
          ENNReal.ofReal (binarySpinal_criticalPositiveWalkWeight (walkPositions x w n) /
            binarySpinal_criticalPositiveWalkWeight x) := by
        rw [binarySpinalPositivePrefixWeight, ite_eq_left hn]
      have hafter : binarySpinalPositivePrefixWeight x (n + 1) w =
          ENNReal.ofReal (binarySpinal_criticalPositiveWalkWeight (walkPositions x w (n + 1)) /
            binarySpinal_criticalPositiveWalkWeight x) := by
        rw [binarySpinalPositivePrefixWeight, ite_eq_left (hiff.mpr ⟨hn, hnext⟩)]
      rw [hbefore, hafter, ite_eq_left hnow, binarySpinalPositiveRatio, ← walkPositions_succ,
        ite_eq_left hnext]
      have hR (a : ℝ) (ha : 0 ≤ a) := binarySpinal_walkWeight_pos ha
      rw [← ENNReal.ofReal_mul (div_nonneg (hR _ hnow).le (hR _ hx).le)]
      congr 1
      field_simp [(hR _ hnow).ne', (hR _ hx).ne']
    · simp [binarySpinalPositivePrefixWeight, hiff, hn, hnext, binarySpinalPositiveRatio,
        ← walkPositions_succ]
  · simp [binarySpinalPositivePrefixWeight, hiff, hn]

end BGW.BranchingRandomWalk
