/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Elementary series comparison for triangulation enumeration

A private Raabe-type comparison with the convergent quadratic `p`-series.
-/

noncomputable section

namespace BGW.RandomMaps

private theorem simpleBoundary_bound_of_ratio_le_square {f : ℕ → ℝ} (N : ℕ)
    (h : ∀ n ≥ N, f (n + 1) ≤ f n *
      (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ))^2) (k : ℕ) :
    f (k + N) ≤ f N * (((N + 1 : ℕ) : ℝ) / ((N + k + 1 : ℕ) : ℝ))^2 := by
  let g : ℕ → ℝ := fun k => f (k + N)
  have hg0 : g 0 = f N := by simp [g]
  rw [← hg0]
  change g k ≤ g 0 * (((N + 1 : ℕ) : ℝ) / ((N + k + 1 : ℕ) : ℝ))^2
  have hr (k : ℕ) : g (k + 1) ≤ g k *
      (((N + k + 1 : ℕ) : ℝ) / ((N + k + 2 : ℕ) : ℝ))^2 := by
    have hh := h (k + N) (Nat.le_add_left N k)
    rw [show k + N + 1 = k + 1 + N by omega] at hh
    simpa only [g, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_comm N k,
      add_right_comm (k : ℝ) 1 N] using hh
  induction k with
  | zero =>
    have hN : (N : ℝ) + 1 ≠ 0 := by positivity
    simp only [g, zero_add, add_zero, Nat.cast_add, Nat.cast_one, div_self hN,
      one_pow, mul_one]
    exact le_rfl
  | succ k ih =>
    calc
      g (k + 1) ≤ g k *
          (((N + k + 1 : ℕ) : ℝ) / ((N + k + 2 : ℕ) : ℝ))^2 := hr k
      _ ≤ (g 0 * (((N + 1 : ℕ) : ℝ) / ((N + k + 1 : ℕ) : ℝ))^2) *
          (((N + k + 1 : ℕ) : ℝ) / ((N + k + 2 : ℕ) : ℝ))^2 :=
        mul_le_mul_of_nonneg_right ih (sq_nonneg _)
      _ = g 0 * (((N + 1 : ℕ) : ℝ) / ((N + (k + 1) + 1 : ℕ) : ℝ))^2 := by
        rw [show N + (k + 1) + 1 = N + k + 2 by omega]
        push_cast
        field_simp

private theorem simpleBoundary_summable_of_ratio_le_square {f : ℕ → ℝ}
    (hf : ∀ n, 0 < f n) (N : ℕ)
    (h : ∀ n ≥ N, f (n + 1) ≤ f n *
      (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ))^2) : Summable f := by
  rw [← summable_nat_add_iff N]
  have hs : Summable (fun k : ℕ => 1 / (((k + (N + 1) : ℕ) : ℝ)^2)) :=
    (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)^2) (N + 1)).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num))
  refine Summable.of_nonneg_of_le (β := ℕ) (g := fun k : ℕ => f (k + N))
    (f := fun k : ℕ => (f N * ((N + 1 : ℕ) : ℝ)^2) *
      (1 / (((k + (N + 1) : ℕ) : ℝ)^2)))
    (fun k => (hf (k + N)).le) ?_ (hs.mul_left _)
  intro k
  calc
    f (k + N) ≤ f N * (((N + 1 : ℕ) : ℝ) / ((N + k + 1 : ℕ) : ℝ))^2 :=
      simpleBoundary_bound_of_ratio_le_square N h k
    _ = (f N * ((N + 1 : ℕ) : ℝ)^2) *
        (1 / (((k + (N + 1) : ℕ) : ℝ)^2)) := by
      rw [show N + k + 1 = k + (N + 1) by omega]
      push_cast
      field_simp

end BGW.RandomMaps
