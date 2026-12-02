/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import Lean.Elab.Tactic.Omega
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Factorial majorants for simple-boundary triangulation enumeration

Private normalized real majorants and their successor ratios for the two parity classes.
-/

noncomputable section

namespace BGW.RandomMaps

private def oddCoefficientMajorant (p k : ℕ) (r : ℝ) : ℝ :=
  ((4^(2 * k) * 2^(p + 3 * k - 1) * (p + 3 * k - 1).factorial * p *
      Nat.choose (2 * p) p : ℕ) : ℝ) * r^(2 * k + 1) /
    (((2 * k + 1).factorial * 2^(p + k) * (p + k).factorial : ℕ) : ℝ)

private def seriesEvalTermenMajorant (p k : ℕ) (r : ℝ) : ℝ :=
  ((4^(2 * k + 1) * (2 * (p + 3 * k) + 1).factorial * 2^(p + k) *
      (p + k).factorial * p * Nat.choose (2 * p) p : ℕ) : ℝ) * r^(2 * k + 2) /
    (((2 * k + 2).factorial * (2 * (p + k) + 1).factorial * 2^(p + 3 * k) *
      (p + 3 * k).factorial : ℕ) : ℝ)


private theorem simpleBoundary_doubleFactorial_two_mul_add_one_cast (n : ℕ) :
    (Nat.doubleFactorial (2 * n + 1) : ℝ) =
      ((2 * n + 1).factorial : ℝ) / (2^n * n.factorial : ℕ) := by
  apply (eq_div_iff (by positivity)).mpr
  exact_mod_cast (congrArg (Nat.doubleFactorial (2 * n + 1) * ·)
    (Nat.doubleFactorial_two_mul n)).symm.trans
      (Nat.factorial_eq_mul_doubleFactorial (2 * n)).symm

private theorem oddCoefficientMajorant_pos (p k : ℕ) (hp : p ≠ 0) {r : ℝ} (hr : 0 < r) :
    0 < oddCoefficientMajorant p k r := by
  have hpN : 0 < p := Nat.pos_of_ne_zero hp
  have hc : 0 < Nat.choose (2 * p) p := Nat.choose_pos (by omega)
  unfold oddCoefficientMajorant
  apply div_pos
  · exact mul_pos (by norm_cast; positivity) (pow_pos hr _)
  · norm_cast
    positivity

private theorem seriesEvalTermenMajorant_pos (p k : ℕ) (hp : p ≠ 0) {r : ℝ} (hr : 0 < r) :
    0 < seriesEvalTermenMajorant p k r := by
  have hpN : 0 < p := Nat.pos_of_ne_zero hp
  have hc : 0 < Nat.choose (2 * p) p := Nat.choose_pos (by omega)
  unfold seriesEvalTermenMajorant
  apply div_pos
  · exact mul_pos (by norm_cast; positivity) (pow_pos hr _)
  · norm_cast
    positivity

private theorem oddCoefficientMajorant_succ (p k : ℕ) (hp : p ≠ 0) (r : ℝ) :
    oddCoefficientMajorant p (k + 1) r = oddCoefficientMajorant p k r *
      (64 * r^2 * (((p + 3 * k - 1 + 1 : ℕ) : ℝ)) *
        (((p + 3 * k - 1 + 2 : ℕ) : ℝ)) * (((p + 3 * k - 1 + 3 : ℕ) : ℝ)) /
        (((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 3 : ℕ) : ℝ) * ((p + k + 1 : ℕ) : ℝ))) := by
  have hA : p + 3 * (k + 1) - 1 = p + 3 * k - 1 + 3 := by omega
  have hB : p + (k + 1) = p + k + 1 := by omega
  have h4 : (4 : ℕ)^(2 * (k + 1)) = 4^(2 * k) * 4^2 := by rw [← pow_add]; congr 1
  have h2A : (2 : ℕ)^(p + 3 * (k + 1) - 1) = 2^(p + 3 * k - 1) * 2^3 := by
    rw [← pow_add]; congr 1
  have h2B : (2 : ℕ)^(p + (k + 1)) = 2^(p + k) * 2 := by rw [hB, pow_succ]
  have hr : r^(2 * (k + 1) + 1) = r^(2 * k + 1) * r^2 := by rw [← pow_add]; congr 1
  simp only [oddCoefficientMajorant]
  rw [h4, h2A, h2B, hr]
  push_cast
  rw [hA, hB, show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega]
  simp only [Nat.factorial_succ]
  push_cast
  field_simp
  ring

private theorem seriesEvalTermenMajorant_succ (p k : ℕ) (r : ℝ) :
    seriesEvalTermenMajorant p (k + 1) r = seriesEvalTermenMajorant p k r *
      (4 * r^2 * ((p + k + 1 : ℕ) : ℝ) *
        (((2 * (p + 3 * k) + 2 : ℕ) : ℝ)) * (((2 * (p + 3 * k) + 3 : ℕ) : ℝ)) *
        (((2 * (p + 3 * k) + 4 : ℕ) : ℝ)) * (((2 * (p + 3 * k) + 5 : ℕ) : ℝ)) *
        (((2 * (p + 3 * k) + 6 : ℕ) : ℝ)) * (((2 * (p + 3 * k) + 7 : ℕ) : ℝ)) /
        (((2 * k + 3 : ℕ) : ℝ) * ((2 * k + 4 : ℕ) : ℝ) *
          ((2 * (p + k) + 2 : ℕ) : ℝ) * ((2 * (p + k) + 3 : ℕ) : ℝ) *
          ((p + 3 * k + 1 : ℕ) : ℝ) * ((p + 3 * k + 2 : ℕ) : ℝ) *
          ((p + 3 * k + 3 : ℕ) : ℝ))) := by
  have hA : p + 3 * (k + 1) = p + 3 * k + 3 := by omega
  have hB : p + (k + 1) = p + k + 1 := by omega
  have h4 : (4 : ℕ)^(2 * (k + 1) + 1) = 4^(2 * k + 1) * 4^2 := by
    rw [← pow_add]; congr 1
  have h2A : (2 : ℕ)^(p + 3 * (k + 1)) = 2^(p + 3 * k) * 2^3 := by rw [hA, pow_add]
  have h2B : (2 : ℕ)^(p + (k + 1)) = 2^(p + k) * 2 := by rw [hB, pow_succ]
  have hr : r^(2 * (k + 1) + 2) = r^(2 * k + 2) * r^2 := by rw [← pow_add]; congr 1
  simp only [seriesEvalTermenMajorant]
  rw [h4, h2A, h2B, hr]
  push_cast
  rw [show 2 * (p + 3 * (k + 1)) + 1 = (2 * (p + 3 * k) + 1) + 6 by omega,
    show 2 * (k + 1) + 2 = (2 * k + 2) + 2 by omega,
    show 2 * (p + (k + 1)) + 1 = (2 * (p + k) + 1) + 2 by omega, hA, hB]
  simp only [Nat.factorial_succ]
  push_cast
  field_simp
  ring

end BGW.RandomMaps
