/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.TimeChange.LogJumpGeneratorAuxCompensated
import Mathlib.Analysis.Calculus.Deriv.Support

/-!
# Taylor estimates for the [BertoinKortchemski2016] small jumps

Subtracting the first two Taylor terms puts the error below the scale of the truncated
second moment.
-/

open Set
open scoped ContDiff ZeroAtInfty

namespace BGW.Probability.TimeChange

private theorem contDiff_deriv_top {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (deriv f) :=
  (contDiff_infty_iff_deriv.mp hf).2

private theorem exists_bound_of_compactSupport {g : ℝ → ℝ} (hg : Continuous g)
    (hgc : HasCompactSupport g) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, |g z| ≤ C := by
  let g₀ : C₀(ℝ, ℝ) := ⟨⟨g, hg⟩, hgc.is_zero_at_infty⟩
  obtain ⟨C, hC⟩ := g₀.isBounded_range.subset_closedBall 0
  have hbound (z : ℝ) : |g z| ≤ C := by
    simpa [g₀, Real.dist_eq] using Metric.mem_closedBall.mp (hC ⟨z, rfl⟩)
  exact ⟨C, (abs_nonneg (g 0)).trans (hbound 0), hbound⟩

private theorem second_order_remainder_bound {f : ℝ → ℝ} (hf : f ∈ smoothCompactSupportTestSet) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y,
      |f (x + y) - f x - deriv f x * y - deriv (deriv f) x * (y ^ 2 / 2)| ≤
        C * |y| ^ 3 := by
  have hf' := contDiff_deriv_top hf.1
  have hf'' := contDiff_deriv_top hf'
  have hf''' := contDiff_deriv_top hf''
  obtain ⟨C, hC, hbound⟩ :=
    exists_bound_of_compactSupport hf'''.continuous hf.2.deriv.deriv.deriv
  refine ⟨C / 6, by positivity, fun x y => ?_⟩
  by_cases hy : y = 0
  · simp [hy]
  have hne : x ≠ x + y := by
    intro heq
    apply hy
    linarith
  have hf₃ : ContDiffOn ℝ (2 + 1 : ℕ) f (uIcc x (x + y)) :=
    hf.1.contDiffOn.of_le (by norm_num)
  obtain ⟨z, _, hz⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne hf₃
  have hwithin (k : ℕ) :
      iteratedDerivWithin k f (uIcc x (x + y)) x = iteratedDeriv k f x :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne)
      (hf.1.of_le (by simp : (↑k : ℕ∞ω) ≤ ∞)).contDiffAt (by simp)
  have hpoly : taylorWithinEval f 2 (uIcc x (x + y)) x (x + y) =
      f x + deriv f x * y + deriv (deriv f) x * (y ^ 2 / 2) := by
    rw [show 2 = 1 + 1 by rfl, taylorWithinEval_succ, taylorWithinEval_succ,
      taylor_within_zero_eval, hwithin, hwithin]
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    norm_num [Nat.factorial]
    ring
  rw [hpoly] at hz
  have hz' : f (x + y) - f x - deriv f x * y - deriv (deriv f) x * (y ^ 2 / 2) =
      deriv (deriv (deriv f)) z * y ^ 3 / 6 := by
    convert hz using 1
    · ring
    · norm_num [Nat.factorial, iteratedDeriv_succ, iteratedDeriv_zero,
        show 3 = (0 + 1) + 1 + 1 by rfl, add_sub_cancel_left]
  rw [hz', abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  calc
    |deriv (deriv (deriv f)) z| * |y| ^ 3 / 6 ≤ C * |y| ^ 3 / 6 := by gcongr; exact hbound z
    _ = C / 6 * |y| ^ 3 := by ring

end BGW.Probability.TimeChange
