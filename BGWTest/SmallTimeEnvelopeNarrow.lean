/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.SmallTimeEnvelope

/-!
# Narrow consumer for the small-time stable upper envelope

The only BGW import is `BGW.StableTrees.SmallTimeEnvelope`. The examples check the Chernoff
bound at `q = 0`, compose the strict-crossing comparison with the optimized tails at `θ = 2` and
`θ = 3 / 2` (with `x = t = 1`) and show that these bounds are below one, extract the positive
threshold of the all-small-times envelope at `(θ, κ) = (2, 1 / 4)` and `(3 / 2, 1 / 2)` with the
deterministic constant `2 ^ κ` visible, extract a dyadic index from the eventual dyadic bound,
and record the numerical normalizations `1 / 4` and `4 / 27`.
-/

@[expose] public section

namespace BGW.StableTrees

open MeasureTheory Filter
open scoped NNReal ENNReal
open BGW.Skorokhod

/-! ## 1. Chernoff at `q = 0` -/

example {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) (x : ℝ≥0) (t : ℝ) :
    (stableLocalLaw θ : Measure DLoc) {f | (passageTime x f : ℝ) ≤ t} ≤
      ENNReal.ofReal (Real.exp 0) := by
  have h := measure_passageTime_le_le_chernoff hθ x (t := t) (le_refl (0 : ℝ))
  have h0 : (0 : ℝ) ^ (1 / θ) = 0 :=
    Real.zero_rpow (one_div_ne_zero (by linarith [hθ.1]))
  rw [h0, zero_mul, mul_zero, sub_zero] at h
  exact h

example : ENNReal.ofReal (Real.exp 0) = 1 := by simp

/-! ## 2. Strict crossing composed with the optimized tails -/

example : (stableLocalLaw 2 : Measure DLoc) {f | runningInfLoc f 1 < -1} ≤
    ENNReal.ofReal (Real.exp (-(1 / 4))) := by
  have hθ : (1 : ℝ) < 2 ∧ (2 : ℝ) ≤ 2 := by norm_num
  have h1 := measure_runningInfLoc_lt_le_passageTime_le hθ 1 1
  have h2 := measure_passageTime_le_le_optimized hθ 1 (t := 1) one_pos
  rw [passageSmallTimeConstant_two] at h2
  simp only [NNReal.coe_one, Real.one_rpow, mul_one] at h1 h2
  exact h1.trans h2

example : ENNReal.ofReal (Real.exp (-(1 / 4))) < 1 := by
  rw [ENNReal.ofReal_lt_one]
  exact Real.exp_lt_one_iff.mpr (by norm_num)

example : (stableLocalLaw (3 / 2) : Measure DLoc) {f | runningInfLoc f 1 < -1} ≤
    ENNReal.ofReal (Real.exp (-(4 / 27))) := by
  have hθ : (1 : ℝ) < 3 / 2 ∧ (3 / 2 : ℝ) ≤ 2 := by norm_num
  have h1 := measure_runningInfLoc_lt_le_passageTime_le hθ 1 1
  have h2 := measure_passageTime_le_le_optimized hθ 1 (t := 1) one_pos
  rw [passageSmallTimeConstant_three_halves] at h2
  simp only [NNReal.coe_one, Real.one_rpow, mul_one] at h1 h2
  exact h1.trans h2

example : ENNReal.ofReal (Real.exp (-(4 / 27))) < 1 := by
  rw [ENNReal.ofReal_lt_one]
  exact Real.exp_lt_one_iff.mpr (by norm_num)

/-! ## 3. Envelope with the deterministic constant visible -/

example : ∀ᵐ f ∂(stableLocalLaw 2 : Measure DLoc), ∃ ε : ℝ≥0, 0 < ε ∧
    -runningInfLoc f ε ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * (ε : ℝ) ^ (1 / 4 : ℝ) := by
  filter_upwards [ae_smallTime_neg_runningInfLoc_le_rpow (θ := 2) (κ := 1 / 4)
    (by norm_num) (by norm_num)] with f hf
  obtain ⟨ε, hε, hbound⟩ := hf
  exact ⟨ε, hε, hbound ε hε le_rfl⟩

example : ∀ᵐ f ∂(stableLocalLaw (3 / 2) : Measure DLoc), ∃ ε : ℝ≥0, 0 < ε ∧
    -runningInfLoc f ε ≤ (2 : ℝ) ^ (1 / 2 : ℝ) * (ε : ℝ) ^ (1 / 2 : ℝ) := by
  filter_upwards [ae_smallTime_neg_runningInfLoc_le_rpow (θ := 3 / 2) (κ := 1 / 2)
    (by norm_num) (by norm_num)] with f hf
  obtain ⟨ε, hε, hbound⟩ := hf
  exact ⟨ε, hε, hbound ε hε le_rfl⟩

example : ∀ᵐ f ∂(stableLocalLaw 2 : Measure DLoc), ∃ k : ℕ,
    -((((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ) ^ (1 / 4 : ℝ)) ≤ runningInfLoc f ((2⁻¹ : ℝ≥0) ^ k) := by
  filter_upwards [ae_eventually_dyadic_runningInfLoc_ge_neg_rpow (θ := 2) (κ := 1 / 4)
    (by norm_num) (by norm_num)] with f hf
  exact hf.exists

example : ∀ᵐ f ∂(stableLocalLaw (3 / 2) : Measure DLoc), ∃ k : ℕ,
    -((((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ) ^ (1 / 2 : ℝ)) ≤ runningInfLoc f ((2⁻¹ : ℝ≥0) ^ k) := by
  filter_upwards [ae_eventually_dyadic_runningInfLoc_ge_neg_rpow (θ := 3 / 2) (κ := 1 / 2)
    (by norm_num) (by norm_num)] with f hf
  exact hf.exists

/-! ## 4. Numerical normalizations -/

example : passageSmallTimeConstant 2 = 1 / 4 := passageSmallTimeConstant_two

example : passageSmallTimeConstant (3 / 2) = 4 / 27 := passageSmallTimeConstant_three_halves

/-- Hand check of the non-Gaussian value: `(1 / 2) * (3 / 2) ^ (-3) = 4 / 27`. -/
example : (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ (-3 : ℤ) = 4 / 27 := by norm_num

end BGW.StableTrees
