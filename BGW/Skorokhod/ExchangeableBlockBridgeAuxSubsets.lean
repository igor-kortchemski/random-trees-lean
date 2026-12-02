/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Finite subset estimate for exchangeable bridge increments

An average over all subsets factors into one factor for each increment. For phases on the
unit circle this controls squared deviations of the individual phases from one.
-/

public section

open scoped BigOperators

namespace BGW.Skorokhod.ExchangeableBlockBridge

variable {ι : Type*}

private lemma subsetMean_eq_prod (s : Finset ι) (z : ι → ℂ) :
    (∑ t ∈ s.powerset, ∏ i ∈ t, z i) / 2 ^ s.card = ∏ i ∈ s, ((z i + 1) / 2) := by
  classical
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.prod_add]
  simp

private lemma midpoint_norm_sq (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(z + 1) / 2‖ ^ 2 = 1 - ‖z - 1‖ ^ 2 / 4 := by
  have hsq : ‖z‖ ^ 2 = 1 := by simp [hz]
  rw [Complex.sq_norm] at hsq
  rw [show ‖z - 1‖ ^ 2 = Complex.normSq (z - 1) from Complex.sq_norm _,
    norm_div, div_pow, Complex.sq_norm]
  norm_num [Complex.normSq_apply] at hsq ⊢
  ring_nf at hsq ⊢
  linarith only [hsq]

private lemma midpoint_norm_le (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(z + 1) / 2‖ ≤ Real.exp (-(‖z - 1‖ ^ 2 / 8)) := by
  have h := Real.one_sub_le_exp_neg (‖z - 1‖ ^ 2 / 4)
  rw [← midpoint_norm_sq z hz] at h
  have hsq : (Real.exp (-(‖z - 1‖ ^ 2 / 8))) ^ 2 =
      Real.exp (-(‖z - 1‖ ^ 2 / 4)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [← hsq] at h
  nlinarith only [h, norm_nonneg ((z + 1) / 2), Real.exp_pos (-(‖z - 1‖ ^ 2 / 8))]

private lemma subsetMean_re (s : Finset ι) (z : ι → ℂ) :
    1 - ((∑ t ∈ s.powerset, ∏ i ∈ t, z i) / 2 ^ s.card).re =
      (∑ t ∈ s.powerset, (1 - (∏ i ∈ t, z i).re)) / 2 ^ s.card := by
  rw [← Complex.ofReal_ofNat, ← Complex.ofReal_pow, Complex.div_ofReal_re]
  rw [show (∑ t ∈ s.powerset, ∏ i ∈ t, z i).re =
      ∑ t ∈ s.powerset, (∏ i ∈ t, z i).re from
    map_sum Complex.reAddGroupHom _ _]
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_powerset, Nat.cast_pow,
    Nat.cast_ofNat]
  field_simp

/-- The mean real-part defect of the products over all subsets controls the sum of squared
phase defects. The uniform constant is independent of the row length. -/
theorem subsetMean_defect_ge (s : Finset ι) (z : ι → ℂ) (hz : ∀ i ∈ s, ‖z i‖ = 1) :
    1 - Real.exp (-(∑ i ∈ s, ‖z i - 1‖ ^ 2) / 8) ≤
      (∑ t ∈ s.powerset, (1 - (∏ i ∈ t, z i).re)) / 2 ^ s.card := by
  rw [← subsetMean_re, subsetMean_eq_prod, sub_le_sub_iff_left]
  apply (Complex.re_le_norm _).trans
  rw [Complex.norm_prod]
  calc
    _ ≤ ∏ i ∈ s, Real.exp (-(‖z i - 1‖ ^ 2 / 8)) :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i hi => midpoint_norm_le _ (hz i hi)
    _ = _ := by
      rw [← Real.exp_sum]
      congr 1
      simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_neg_distrib, neg_mul]

/-- The unit complex phase of a centered increment. -/
@[expose] noncomputable def phase (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ))

/-- The phase of every real increment has norm one. -/
@[simp] theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 := by
  exact Complex.norm_exp_I_mul_ofReal _

/-- An increment of one has unit phase. -/
theorem phase_one : phase 1 = 1 := by
  unfold phase
  rw [mul_one, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_comm Complex.I,
    Complex.exp_two_pi_mul_I]

/-- Addition of increments becomes multiplication of phases. -/
theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  simp only [phase, mul_add, Complex.ofReal_add, Complex.exp_add]

/-- The distance to one on the unit circle bounds a small real increment. -/
theorem four_mul_abs_le_norm_phase_sub_one {x : ℝ} (hx : |x| ≤ 1 / 2) :
    4 * |x| ≤ ‖phase x - 1‖ := by
  have hpi := Real.pi_pos
  have hxpi : |Real.pi * x| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos hpi]
    linarith [mul_le_mul_of_nonneg_left hx hpi.le]
  have h : 2 * |x| ≤ |Real.sin (Real.pi * x)| := by
    convert Real.mul_abs_le_abs_sin hxpi using 1
    rw [abs_mul, abs_of_pos hpi]
    field_simp
  rw [phase, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    show 2 * Real.pi * x / 2 = Real.pi * x by ring]
  linarith

end BGW.Skorokhod.ExchangeableBlockBridge
