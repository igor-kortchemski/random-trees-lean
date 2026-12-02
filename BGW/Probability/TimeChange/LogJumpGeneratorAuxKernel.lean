/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.TimeChange.LogJumpGeneratorAuxCore

/-!
# Boundedness of the [BertoinKortchemski2016] truncated jump kernels

This module proves the uniform finite-total-rate bound for the cutoff kernels using only the
core interpolation definitions and the Markov-kernel normalization.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal NNReal Topology ProbabilityTheory ZeroAtInfty

namespace BGW.Probability.TimeChange

open BGW.Skorokhod BGW.Probability.Feller

private theorem logRatioJumpLaw_univ_le_one (data : LogJumpGeneratorData) [IsMarkovKernel data.P]
    (j : ℕ) : logRatioJumpLaw data.P j univ ≤ 1 := by
  classical
  by_cases hj : j = 0
  · simp [logRatioJumpLaw, hj]
  · simp only [logRatioJumpLaw, hj, ↓reduceIte]
    rw [Measure.map_apply measurable_from_nat MeasurableSet.univ]
    simp

private theorem interpFraction_nonneg (n : ℕ) (x : ℝ) : 0 ≤ interpFraction n x := by
  have hx : 0 ≤ (n : ℝ) * Real.exp x := by positivity
  exact Nat.zero_le_self_sub_floor hx

private theorem interpFraction_le_one (n : ℕ) (x : ℝ) : interpFraction n x ≤ 1 := by
  exact (Nat.self_sub_floor_lt_one ((n : ℝ) * Real.exp x)).le

private theorem ofReal_weight_mul_le {w a : ℝ} (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) :
    ENNReal.ofReal (w * a) ≤ ENNReal.ofReal |a| := by
  apply ENNReal.ofReal_le_ofReal
  calc
    w * a ≤ |w * a| := le_abs_self _
    _ = |w| * |a| := abs_mul _ _
    _ = w * |a| := by rw [abs_of_nonneg hw₀]
    _ ≤ 1 * |a| := mul_le_mul_of_nonneg_right hw₁ (abs_nonneg a)
    _ = |a| := one_mul _

/-- Every fixed-`n` truncated kernel has a finite total rate, uniformly in space. -/
theorem truncatedJumpKernel_bounded (data : LogJumpGeneratorData) [IsMarkovKernel data.P]
    (n : ℕ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ x, truncatedJumpKernel data n x univ ≤ C := by
  classical
  let B : ℝ≥0∞ := ∑ j ∈ Finset.range (n ^ 2 + 2), ENNReal.ofReal |data.a j|
  have hB : B ≠ ⊤ := by
    apply ENNReal.sum_ne_top.2
    intro j hj
    exact ENNReal.ofReal_ne_top
  have hmem {j : ℕ} (hj : j < n ^ 2 + 2) : ENNReal.ofReal |data.a j| ≤ B := by
    dsimp [B]
    exact Finset.single_le_sum_of_canonicallyOrdered
      (f := fun j => ENNReal.ofReal |data.a j|) (Finset.mem_range.2 hj)
  refine ⟨B + B, ENNReal.add_ne_top.2 ⟨hB, hB⟩, fun x => ?_⟩
  have hfrac₀ := interpFraction_nonneg n x
  have hfrac₁ := interpFraction_le_one n x
  have hfirst : ENNReal.ofReal ((1 - interpFraction n x) *
      if interpFloor n x ≤ n ^ 2 then data.a (interpFloor n x) else 0) ≤ B := by
    by_cases hj : interpFloor n x ≤ n ^ 2
    · simp only [hj, ite_true]
      calc
        ENNReal.ofReal ((1 - interpFraction n x) * data.a (interpFloor n x)) ≤
            ENNReal.ofReal |data.a (interpFloor n x)| :=
          ofReal_weight_mul_le (sub_nonneg.2 hfrac₁) (by linarith)
        _ ≤ B := hmem (by omega)
    · simp [hj]
  have hsecond : ENNReal.ofReal (interpFraction n x *
      if interpFloor n x + 1 ≤ n ^ 2 then data.a (interpFloor n x + 1) else 0) ≤ B := by
    by_cases hj : interpFloor n x + 1 ≤ n ^ 2
    · simp only [hj, ite_true]
      calc
        ENNReal.ofReal (interpFraction n x * data.a (interpFloor n x + 1)) ≤
            ENNReal.ofReal |data.a (interpFloor n x + 1)| :=
          ofReal_weight_mul_le hfrac₀ hfrac₁
        _ ≤ B := hmem (by omega)
    · simp [hj]
  simp only [truncatedJumpKernel, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  apply add_le_add
  · calc
      _ ≤ _ * 1 := by gcongr; exact logRatioJumpLaw_univ_le_one data _
      _ ≤ B := by simpa using hfirst
  · calc
      _ ≤ _ * 1 := by gcongr; exact logRatioJumpLaw_univ_le_one data _
      _ ≤ B := by simpa using hsecond

end BGW.Probability.TimeChange
