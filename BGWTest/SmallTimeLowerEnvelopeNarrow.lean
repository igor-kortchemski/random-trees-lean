/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.StableTrees.SmallTimeLowerEnvelope

/-!
# Small-time lower envelope checks

Numerical Chernoff checks and endpoint specializations of the lower envelope.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal
open BGW.Skorokhod

namespace BGW.StableTrees

private lemma rpow_four_half : (4 : ℝ) ^ (1 / (2 : ℝ)) = 2 := by
  convert Real.pow_rpow_inv_natCast (x := (2 : ℝ)) (n := 2)
    (by norm_num) (by norm_num) using 1; norm_num

private lemma rpow_eight_two_thirds : (8 : ℝ) ^ (1 / (3 / 2 : ℝ)) = 4 := by
  have hcube : (8 : ℝ) ^ ((3 : ℕ)⁻¹ : ℝ) = 2 := by
    convert Real.pow_rpow_inv_natCast (x := (2 : ℝ)) (n := 3)
      (by norm_num) (by norm_num) using 1; norm_num
  calc
    (8 : ℝ) ^ (1 / (3 / 2 : ℝ)) = ((8 : ℝ) ^ ((3 : ℕ)⁻¹ : ℝ)) ^ (2 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8)]
      congr 1
      norm_num
    _ = 4 := by rw [hcube, Real.rpow_two]; norm_num

example : 0 < ENNReal.ofReal (Real.exp (-(1 / 2)) - Real.exp (-1)) := by
  rw [ENNReal.ofReal_pos]
  exact sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num))

example : ENNReal.ofReal (Real.exp (-(1 / 2)) - Real.exp (-1)) ≤
    passageLaw 2 (1 / 4) (Set.Iic (1 / 4)) := by
  have h := chernoff_le_passageLaw_Iic (θ := 2) (by norm_num) (1 / 4 : ℝ≥0)
    (t := 1 / 4) (q := 4) (by norm_num)
  norm_num [rpow_four_half] at h
  exact h

example : ENNReal.ofReal (Real.exp (-(1 / 2)) - Real.exp (-1)) ≤
    passageLaw (3 / 2) (1 / 8) (Set.Iic (1 / 8)) := by
  have h := chernoff_le_passageLaw_Iic (θ := 3 / 2) (by norm_num) (1 / 8 : ℝ≥0)
    (t := 1 / 8) (q := 8) (by norm_num)
  norm_num [rpow_eight_two_thirds] at h
  exact h

example : (0 : ℝ≥0∞) ≤ passageLaw 2 1 (Set.Iic (1 : ℝ)) := by
  have h := chernoff_le_passageLaw_Iic (θ := 2) (by norm_num) (1 : ℝ≥0)
    (t := 1) (q := 0) (by norm_num)
  convert h using 1; norm_num

example : ∀ᵐ f ∂(stableLocalLaw 2 : Measure DLoc), ∃ k : ℕ,
    ((((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ) ^ (3 / 4 : ℝ)) ≤
      -runningInfLoc f ((2⁻¹ : ℝ≥0) ^ k) := by
  filter_upwards [ae_eventually_dyadic_rpow_le_neg_runningInfLoc
    (θ := 2) (κ := 3 / 4) (by norm_num) (by norm_num)] with f hf
  exact hf.exists

example : ∀ᵐ f ∂(stableLocalLaw (3 / 2) : Measure DLoc), ∃ k : ℕ,
    ((((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ) ^ (1 : ℝ)) ≤
      -runningInfLoc f ((2⁻¹ : ℝ≥0) ^ k) := by
  filter_upwards [ae_eventually_dyadic_rpow_le_neg_runningInfLoc
    (θ := 3 / 2) (κ := 1) (by norm_num) (by norm_num)] with f hf
  exact hf.exists

example : ∀ᵐ f ∂(stableLocalLaw 2 : Measure DLoc), ∃ ε : ℝ≥0, 0 < ε ∧
    (2 : ℝ) ^ (-(3 / 4) : ℝ) * (ε : ℝ) ^ (3 / 4 : ℝ) ≤ -runningInfLoc f ε := by
  filter_upwards [ae_smallTime_rpow_le_neg_runningInfLoc
    (θ := 2) (κ := 3 / 4) (by norm_num) (by norm_num)] with f hf
  obtain ⟨ε, hε, hbound⟩ := hf
  exact ⟨ε, hε, hbound ε hε le_rfl⟩

example : ∀ᵐ f ∂(stableLocalLaw (3 / 2) : Measure DLoc), ∃ ε : ℝ≥0, 0 < ε ∧
    (2 : ℝ) ^ (-1 : ℝ) * (ε : ℝ) ^ (1 : ℝ) ≤ -runningInfLoc f ε := by
  filter_upwards [ae_smallTime_rpow_le_neg_runningInfLoc
    (θ := 3 / 2) (κ := 1) (by norm_num) (by norm_num)] with f hf
  obtain ⟨ε, hε, hbound⟩ := hf
  exact ⟨ε, hε, hbound ε hε le_rfl⟩

example : ∀ᵐ f ∂(stableLocalLaw 2 : Measure DLoc), ∃ ε : ℝ≥0, 0 < ε ∧
    (2 : ℝ) ^ (-(3 / 4) : ℝ) * (ε : ℝ) ^ (3 / 8 : ℝ) ≤
      -runningInfLoc f (ε ^ (1 / 2 : ℝ)) := by
  filter_upwards [ae_smallTime_barrier_rpow_le_neg_runningInfLoc
    (θ := 2) (η := 1 / 2) (by norm_num) (by norm_num)] with f hf
  obtain ⟨ε, hε, hbound⟩ := hf
  refine ⟨ε, hε, ?_⟩
  convert hbound ε hε le_rfl using 1 <;> norm_num

example : ∀ᵐ f ∂(stableLocalLaw (3 / 2) : Measure DLoc), ∃ ε : ℝ≥0, 0 < ε ∧
    (ε : ℝ) ^ (1 / 2 : ℝ) / 2 ≤ -runningInfLoc f (ε ^ (1 / 2 : ℝ)) := by
  filter_upwards [ae_smallTime_barrier_rpow_le_neg_runningInfLoc
    (θ := 3 / 2) (η := 1 / 2) (by norm_num) (by norm_num)] with f hf
  obtain ⟨ε, hε, hbound⟩ := hf
  refine ⟨ε, hε, ?_⟩
  convert hbound ε hε le_rfl using 1 <;> norm_num [Real.rpow_neg_one]
  ring

end BGW.StableTrees
