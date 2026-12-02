/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Skorokhod.ExchangeableBlockBridgeAuxSubsets
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Phase occupation bound for a bridge window

Outside the exceptional time interval the centered bridge is close to either zero or one.
These values have the same unit complex phase.
-/

public section

open scoped BigOperators

namespace BGW.Skorokhod.ExchangeableBlockBridge

private lemma norm_phase_sub_one_le (x : ℝ) :
    ‖phase x - 1‖ ≤ 2 * Real.pi * |x| := by
  rw [phase, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two,
    show 2 * Real.pi * x / 2 = Real.pi * x by ring, mul_assoc]
  calc
    2 * |Real.sin (Real.pi * x)| ≤ 2 * |Real.pi * x| :=
      mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
    _ = _ := by rw [abs_mul, abs_of_pos Real.pi_pos]

private lemma norm_phase_sub_one_le_shift (x : ℝ) :
    ‖phase x - 1‖ ≤ 2 * Real.pi * |x - 1| := by
  have h := phase_add (x - 1) 1
  rw [sub_add_cancel, phase_one, mul_one] at h
  rw [h]
  exact norm_phase_sub_one_le _

private lemma card_window_grid {n : ℕ} (hn : 0 < n) (u : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ((Finset.univ.filter fun i : Fin n =>
      u < (i : ℝ) / n ∧ (i : ℝ) / n < u + ε).card : ℝ) ≤ (n : ℝ) * ε + 1 := by
  let a : ℤ := ⌊u * (n : ℝ)⌋
  let b : ℤ := ⌈(u + ε) * (n : ℝ)⌉
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hab : a < b := Int.floor_lt_ceil_of_lt (by gcongr; linarith)
  have hcard : (Finset.univ.filter fun i : Fin n =>
      u < (i : ℝ) / n ∧ (i : ℝ) / n < u + ε).card ≤ (Finset.Ioo a b).card := by
    refine Finset.card_le_card_of_injOn (fun i : Fin n => (i.val : ℤ)) ?_ ?_
    · intro i hi
      obtain ⟨h₁, h₂⟩ := (Finset.mem_filter.mp hi).2
      refine Finset.mem_Ioo.mpr ⟨Int.floor_lt.mpr ?_, Int.lt_ceil.mpr ?_⟩
      · simpa using (lt_div_iff₀ hn').mp h₁
      · simpa using (div_lt_iff₀ hn').mp h₂
    · intro i _ j _ he
      exact Fin.ext (Int.ofNat_inj.mp he)
  have hceil := Int.ceil_lt_add_one ((u + ε) * (n : ℝ))
  have hfloor := Int.lt_floor_add_one (u * (n : ℝ))
  have hcast : ((Finset.Ioo a b).card : ℝ) = (b : ℝ) - a - 1 := by
    exact_mod_cast Int.card_Ioo_of_lt a b hab
  exact (Nat.cast_le.mpr hcard).trans (by
    rw [hcast]
    change (b : ℝ) < (u + ε) * n + 1 at hceil
    change u * (n : ℝ) < (a : ℝ) + 1 at hfloor
    linarith only [hceil, hfloor])

/-- For a window of width ε, the mean distance of vertex phases from one is bounded by
the error on the ramps plus the fraction of gridpoints in the window. -/
theorem sum_phase_le_of_window {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    {u ε : ℝ} (hε : 0 < ε)
    (hpre : ∀ i : Fin n, (i : ℝ) / n ≤ u → |x i| ≤ ε)
    (hpost : ∀ i : Fin n, u + ε ≤ (i : ℝ) / n → |x i - 1| ≤ ε) :
    (∑ i, ‖phase (x i) - 1‖) ≤
      (n : ℝ) * (2 * Real.pi * ε) + 2 * ((n : ℝ) * ε + 1) := by
  let bad (i : Fin n) : Prop := u < (i : ℝ) / n ∧ (i : ℝ) / n < u + ε
  classical
  have hterm (i : Fin n) :
      ‖phase (x i) - 1‖ ≤ (2 * Real.pi * ε) + if bad i then 2 else 0 := by
    have hc : 0 ≤ 2 * Real.pi := by positivity
    by_cases hi : bad i
    · have hnorm : ‖phase (x i) - 1‖ ≤ 2 := by
        simpa [one_add_one_eq_two] using norm_sub_le (phase (x i)) (1 : ℂ)
      rw [ite_eq_left hi]
      linarith [mul_nonneg hc hε.le]
    · have hle : (i : ℝ) / n ≤ u ∨ u + ε ≤ (i : ℝ) / n := by
        simpa only [bad, not_and_or, not_lt] using hi
      rw [ite_eq_right hi, add_zero]
      obtain h | h := hle
      · exact (norm_phase_sub_one_le _).trans (mul_le_mul_of_nonneg_left (hpre i h) hc)
      · exact (norm_phase_sub_one_le_shift _).trans (mul_le_mul_of_nonneg_left (hpost i h) hc)
  calc
    _ ≤ ∑ i, ((2 * Real.pi * ε) + if bad i then 2 else 0) :=
      Finset.sum_le_sum fun i _ => hterm i
    _ = (n : ℝ) * (2 * Real.pi * ε) + ((Finset.univ.filter bad).card : ℝ) * 2 := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp [nsmul_eq_mul]
    _ ≤ _ := by linarith [card_window_grid hn u hε]

end BGW.Skorokhod.ExchangeableBlockBridge
