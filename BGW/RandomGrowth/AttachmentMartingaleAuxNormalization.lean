/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Power bounds for attachment normalizations

The reciprocal product of the diagonal recurrence factors is comparable to a pure power.
-/

@[expose] public section

namespace BGW.RandomGrowth.AttachmentMartingaleAux

private theorem normalization_factor_bounds {p k : ℝ} (hp : 1 ≤ p) (hk : 0 < k) :
    ((k + p + 1) / (k + p)) ^ p ≤ 1 + p / k ∧
      1 + p / k ≤ ((k + 1) / k) ^ p := by
  have hp₀ : 0 < p := by linarith
  have hkp : 0 < k + p := add_pos hk hp₀
  have h₁ : (k + p + 1) / (k + p) = 1 + 1 / (k + p) := by field_simp
  have h₂ : (k + 1) / k = 1 + 1 / k := by field_simp
  rw [h₁, h₂]
  constructor
  · have hu : Real.log (1 + 1 / (k + p)) ≤ 1 / (k + p) := by
      simpa using Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (k + p) by positivity)
    have hl := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + p / k by positivity)
    have he : 1 - (1 + p / k)⁻¹ = p / (k + p) := by
      field_simp
      ring
    rw [he] at hl
    apply (Real.rpow_le_iff_le_log (by positivity) (by positivity)).mpr
    exact (mul_le_mul_of_nonneg_left hu hp₀.le).trans (by simpa [div_eq_mul_inv] using hl)
  · have hs : -1 ≤ 1 / k := (by norm_num : (-1 : ℝ) ≤ 0).trans (by positivity)
    simpa [div_eq_mul_inv, mul_comm p] using one_add_mul_self_le_rpow_one_add hs hp

/-- Two-sided power bounds for the reciprocal product of the diagonal factors. -/
theorem normalization_product_power_bounds {p : ℝ} (hp : 1 ≤ p) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ n : ℕ, 2 ≤ n →
      A * (n : ℝ) ^ (-p) ≤
        (∏ j ∈ Finset.Ico 2 n, (1 + p / ((j : ℝ) - 1))⁻¹) ∧
      (∏ j ∈ Finset.Ico 2 n, (1 + p / ((j : ℝ) - 1))⁻¹) ≤ B * (n : ℝ) ^ (-p) := by
  let f (n : ℕ) : ℝ := ∏ j ∈ Finset.Ico 2 n, (1 + p / ((j : ℝ) - 1))⁻¹
  have hp₀ : 0 < p := by linarith
  have h (n : ℕ) (hn : 2 ≤ n) :
      1 ≤ f n * ((n : ℝ) - 1) ^ p ∧
      f n * ((n : ℝ) - 1 + p) ^ p ≤ (1 + p) ^ p := by
    induction n, hn using Nat.le_induction with
    | base => norm_num [f]
    | succ n hn ih =>
      have hk : 0 < (n : ℝ) - 1 := by
        have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      have hkp : 0 < (n : ℝ) - 1 + p := add_pos hk hp₀
      have hq : 0 < 1 + p / ((n : ℝ) - 1) := by positivity
      obtain ⟨hl, hu⟩ := normalization_factor_bounds hp hk
      rw [Real.div_rpow (by positivity) hkp.le, div_le_iff₀ (by positivity)] at hl
      rw [Real.div_rpow (by positivity) hk.le, le_div_iff₀ (by positivity)] at hu
      have hnonneg : 0 ≤ f n := by
        apply Finset.prod_nonneg
        intro j hj
        have hj' : (2 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Ico.mp hj).1
        have : 0 < (j : ℝ) - 1 := by linarith
        positivity
      have hstep : f (n + 1) = f n / (1 + p / ((n : ℝ) - 1)) := by
        simp only [f, Finset.prod_Ico_succ_top hn, div_eq_mul_inv]
      rw [hstep, Nat.cast_add, Nat.cast_one]
      have e₁ : (n : ℝ) + 1 - 1 = (n : ℝ) - 1 + 1 := by ring
      have e₂ : (n : ℝ) - 1 + 1 + p = (n : ℝ) - 1 + p + 1 := by ring
      rw [e₁, e₂]
      constructor
      · refine ih.1.trans ?_
        rw [div_mul_eq_mul_div, le_div_iff₀ hq]
        rw [mul_assoc, mul_comm (((n : ℝ) - 1) ^ p)]
        exact mul_le_mul_of_nonneg_left hu hnonneg
      · refine le_trans ?_ ih.2
        rw [div_mul_eq_mul_div, div_le_iff₀ hq]
        rw [mul_assoc, mul_comm (((n : ℝ) - 1 + p) ^ p)]
        exact mul_le_mul_of_nonneg_left hl hnonneg
  refine ⟨1, (1 + p) ^ p, one_pos, by positivity, ?_⟩
  intro n hn
  have hk : 0 < (n : ℝ) - 1 := by
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hn' : 0 < (n : ℝ) := by positivity
  obtain ⟨hl, hu⟩ := h n hn
  have hlo : 0 < f n :=
    pos_of_mul_pos_left (lt_of_lt_of_le one_pos hl) (Real.rpow_nonneg hk.le _)
  change 1 * (n : ℝ) ^ (-p) ≤ f n ∧ f n ≤ (1 + p) ^ p * (n : ℝ) ^ (-p)
  rw [one_mul, Real.rpow_neg hn'.le]
  constructor
  · rw [← one_div, div_le_iff₀ (by positivity)]
    exact hl.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hk.le (by linarith) hp₀.le) hlo.le)
  · rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hn'.le (by linarith) hp₀.le) hlo.le).trans hu


end BGW.RandomGrowth.AttachmentMartingaleAux
