/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import Lean.Elab.Tactic.Omega
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Polynomial bounds for simple-boundary triangulation enumeration

Denominator-cleared elementary bounds used by the two parity branches of Krikun's formula.
-/

noncomputable section

namespace BGW.RandomMaps

private theorem simpleBoundary_odd_polynomial_bound (p k : ℕ) (hp : 1 ≤ p) (hk : p^2 ≤ k) :
    4 * ((k + 2 : ℕ) : ℝ)^2 *
        (((p + 3 * k - 1 : ℕ) + 1 : ℕ) : ℝ) *
        (((p + 3 * k - 1 : ℕ) + 2 : ℕ) : ℝ) *
        (((p + 3 * k - 1 : ℕ) + 3 : ℕ) : ℝ) ≤
      27 * ((k + 1 : ℕ) : ℝ)^2 * ((2 * k + 2 : ℕ) : ℝ) *
        ((2 * k + 3 : ℕ) : ℝ) * ((p + k + 1 : ℕ) : ℝ) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  simp only [Nat.succ_eq_add_one] at *
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hA : (((q + 1 + 3 * ((q + 1)^2 + n) - 1 : ℕ) : ℝ)) =
      (q : ℝ) + 1 + 3 * (((q : ℝ) + 1)^2 + n) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  push_cast
  rw [hA]
  apply sub_nonneg.mp
  ring_nf
  positivity

private theorem simpleBoundary_even_polynomial_bound (p k : ℕ) (hk : p^2 ≤ k) :
    ((k + 2 : ℕ) : ℝ)^2 * ((p + k + 1 : ℕ) : ℝ) *
        ((2 * (p + 3 * k) + 2 : ℕ) : ℝ) * ((2 * (p + 3 * k) + 3 : ℕ) : ℝ) *
        ((2 * (p + 3 * k) + 4 : ℕ) : ℝ) * ((2 * (p + 3 * k) + 5 : ℕ) : ℝ) *
        ((2 * (p + 3 * k) + 6 : ℕ) : ℝ) * ((2 * (p + 3 * k) + 7 : ℕ) : ℝ) ≤
      108 * ((k + 1 : ℕ) : ℝ)^2 * ((2 * k + 3 : ℕ) : ℝ) *
        ((2 * k + 4 : ℕ) : ℝ) * ((2 * (p + k) + 2 : ℕ) : ℝ) *
        ((2 * (p + k) + 3 : ℕ) : ℝ) * ((p + 3 * k + 1 : ℕ) : ℝ) *
        ((p + 3 * k + 2 : ℕ) : ℝ) * ((p + 3 * k + 3 : ℕ) : ℝ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  push_cast
  apply sub_nonneg.mp
  ring_nf
  positivity

end BGW.RandomMaps
