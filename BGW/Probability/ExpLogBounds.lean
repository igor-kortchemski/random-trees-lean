/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# Truncated exponential estimate

The elementary bound `exp x ≤ 1 + x + x² exp (max x 0)` used for truncated exponential moments.

Ported from the formalization of arXiv:2503.07530 (Kortchemski–Vetter), module
`SubcriticalCauchy/TruncatedExponentialAux.lean` (lines 24–57). Only the namespace, module header,
and imports changed; the declaration and its proof are unchanged.
-/

@[expose] public section


namespace BGW.Probability

/-- The quadratic estimate for the exponential, with the exponential factor frozen at `max x 0`. -/
lemma exp_le_one_add_add_sq_mul_exp_max (x : ℝ) :
    Real.exp x ≤ 1 + x + x ^ 2 * Real.exp (max x 0) := by
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx, Real.exp_zero, mul_one]
    rcases le_total x (-1) with hx1 | hx1
    · calc
        Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr hx
        _ ≤ 1 + x + x ^ 2 := by nlinarith
    · have hE : (1 - x) * Real.exp x ≤ 1 := by
        have h := Real.add_one_le_exp (-x)
        have hmul := mul_le_mul_of_nonneg_right h (Real.exp_pos x).le
        rw [← Real.exp_add] at hmul
        simpa [add_comm, sub_eq_add_neg] using hmul
      have he : Real.exp x ≤ 1 / (1 - x) := by
        exact (le_div_iff₀ (by linarith)).mpr (by nlinarith)
      calc
        Real.exp x ≤ 1 / (1 - x) := he
        _ ≤ 1 + x + x ^ 2 := by
          rw [div_le_iff₀ (by linarith : 0 < 1 - x)]
          nlinarith [sq_nonneg x]
  · rw [max_eq_left hx]
    rcases le_total 1 x with hx1 | hx1
    · have hs : (1 : ℝ) ≤ x ^ 2 := by nlinarith
      calc
        Real.exp x = 1 * Real.exp x := by ring
        _ ≤ x ^ 2 * Real.exp x := mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le
        _ ≤ 1 + x + x ^ 2 * Real.exp x := by nlinarith [sq_nonneg x, Real.exp_pos x]
    · have hE : (1 - x) * Real.exp x ≤ 1 := by
        have h := Real.add_one_le_exp (-x)
        have hmul := mul_le_mul_of_nonneg_right h (Real.exp_pos x).le
        rw [← Real.exp_add] at hmul
        simpa [add_comm, sub_eq_add_neg] using hmul
      have hmul := mul_le_mul_of_nonneg_left hE (by linarith : 0 ≤ 1 + x)
      nlinarith

end BGW.Probability
