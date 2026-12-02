/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Third-order exponential estimates

A global cubic remainder bound for the imaginary exponential and elementary power-difference
estimates used in the Gaussian local limit argument.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace BGW.Probability.BridgeConvergence

/-- A global cubic remainder estimate for the imaginary exponential. -/
theorem norm_exp_I_sub_two_le (x : ℝ) :
    ‖Complex.exp (x * Complex.I) - 1 - x * Complex.I - (x * Complex.I) ^ 2 / 2‖ ≤
      |x| ^ 3 := by
  by_cases hx : |x| ≤ 2
  · have hsmall : ‖(x : ℂ) * Complex.I‖ / (Nat.succ 3) ≤ 1 / 2 := by
      simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Nat.succ_eq_add_one,
        Real.norm_eq_abs]
      linarith
    have h := Complex.exp_bound' (x := (x : ℂ) * Complex.I) (n := 3) hsmall
    have hpoly : (∑ m ∈ Finset.range 3, ((x : ℂ) * Complex.I) ^ m / m.factorial) =
        1 + x * Complex.I + (x * Complex.I) ^ 2 / 2 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    calc
      _ = ‖Complex.exp (x * Complex.I) -
          ∑ m ∈ Finset.range 3, ((x : ℂ) * Complex.I) ^ m / m.factorial‖ := by
        rw [hpoly]
        congr 1
        ring
      _ ≤ ‖(x : ℂ) * Complex.I‖ ^ 3 / (Nat.factorial 3) * 2 := h
      _ = |x| ^ 3 / 3 := by
        simp [Nat.factorial]
        ring
      _ ≤ |x| ^ 3 := by nlinarith [pow_nonneg (abs_nonneg x) 3]
  · have hx2 : 2 < |x| := lt_of_not_ge hx
    have hx0 : 0 ≤ |x| := abs_nonneg x
    have hnorm : ‖Complex.exp (x * Complex.I) - 1 - x * Complex.I -
        (x * Complex.I) ^ 2 / 2‖ ≤ 2 + |x| + |x| ^ 2 / 2 := by
      calc
        _ ≤ ‖Complex.exp (x * Complex.I) - 1 - x * Complex.I‖ +
            ‖(x * Complex.I) ^ 2 / 2‖ := norm_sub_le _ _
        _ ≤ ((‖Complex.exp (x * Complex.I)‖ + ‖(1 : ℂ)‖) + ‖x * Complex.I‖) +
            ‖(x * Complex.I) ^ 2 / 2‖ := by
          have h1 := norm_sub_le (Complex.exp (x * Complex.I) - 1) (x * Complex.I)
          have h2 := norm_sub_le (Complex.exp (x * Complex.I)) (1 : ℂ)
          linarith
        _ = 2 + |x| + |x| ^ 2 / 2 := by
          simp [norm_pow, Complex.norm_exp, Complex.mul_re]
          norm_num
    apply hnorm.trans
    have hsq : |x| ^ 2 ≤ |x| ^ 3 / 2 := by
      nlinarith [sq_nonneg (|x| - 2)]
    nlinarith [sq_nonneg |x|, pow_nonneg hx0 3]

/-- Norm of a difference of powers, with a common bound on the bases. -/
theorem norm_pow_sub_pow_le {a b : ℂ} {k : ℕ} {r : ℝ}
    (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) (hr : 0 ≤ r) :
    ‖a ^ k - b ^ k‖ ≤ k * ‖a - b‖ * r ^ (k - 1) := by
  rw [← geom_sum₂_mul, norm_mul]
  calc
    ‖∑ i ∈ Finset.range k, a ^ i * b ^ (k - 1 - i)‖ * ‖a - b‖ ≤
        (k * r ^ (k - 1)) * ‖a - b‖ := by
      gcongr
      calc
        _ ≤ ∑ i ∈ Finset.range k, ‖a ^ i * b ^ (k - 1 - i)‖ := norm_sum_le _ _
        _ ≤ ∑ _i ∈ Finset.range k, r ^ (k - 1) := by
          gcongr with i hi
          rw [norm_mul, norm_pow, norm_pow]
          have hik : i ≤ k - 1 := by
            have hik' := Finset.mem_range.mp hi
            omega
          calc
            ‖a‖ ^ i * ‖b‖ ^ (k - 1 - i) ≤ r ^ i * r ^ (k - 1 - i) := by
              gcongr
            _ = r ^ (k - 1) := by rw [← pow_add]; congr 1; omega
        _ = k * r ^ (k - 1) := by simp
    _ = k * ‖a - b‖ * r ^ (k - 1) := by ring

end BGW.Probability.BridgeConvergence
