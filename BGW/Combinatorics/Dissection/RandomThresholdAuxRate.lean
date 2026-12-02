/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Summing and absorbing exponential bounds for the random threshold

The deviation estimate at a generation above the cutoff uses that generation's own
exploration sum. Below the cutoff the nonnegative increments allow one common later sum.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace BGW.Combinatorics.Dissection.RandomThresholdAux

private theorem extend_positive_rate {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (x : ℕ → ℝ) (hx : Monotone x) {P : ℕ → ℝ → Prop}
    (hmono : ∀ n, ∀ {s t}, s ≤ t → P n s → P n t)
    (hunit : ∀ n, P n 1)
    (hlarge : ∀ᶠ n : ℕ in atTop, P n (C * Real.exp (-c * x n))) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, P n (D * Real.exp (-c * x n)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hlarge
  refine ⟨C + Real.exp (c * x N), by positivity, fun n => ?_⟩
  by_cases hn : N ≤ n
  · exact hmono n (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.exp_nonneg _))
      (Real.exp_nonneg _)) (hN n hn)
  · apply hmono n _ (hunit n)
    have hp := hx (Nat.le_of_lt (lt_of_not_ge hn))
    calc
      1 ≤ Real.exp (c * x N + -c * x n) := by
        apply Real.one_le_exp
        nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hp)]
      _ ≤ _ := by
        rw [Real.exp_add]
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)

private theorem fourth_root_large (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, K ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
  ((tendsto_rpow_atTop (by norm_num : 0 < (1 / 4 : ℝ))).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop K

private theorem exploration_cutoff {ε c : ℝ} (hε : 0 < ε) (hc : 0 ≤ c)
    {M : ℕ} (hM : 1 ≤ M) :
    ∀ᶠ N : ℕ in atTop,
      let x := (N : ℝ) ^ (1 / 4 : ℝ)
      let m := ⌈x⌉₊
      M ≤ m ∧ ∀ (h : ℕ) (S : ℕ → ℕ), Monotone S →
        ε * max ((h : ℝ) + 1) (Real.sqrt N) ≤ |(S h : ℝ) - c * ((h : ℝ) + 1)| →
        ε / 2 ≤ |(S (max h m) : ℝ) / (max h m : ℕ) - c| := by
  filter_upwards [fourth_root_large (max (M : ℝ) (max 1 (2 * (c + ε) / ε)))] with N hN
  let x := (N : ℝ) ^ (1 / 4 : ℝ)
  let m := ⌈x⌉₊
  change _ ≤ x at hN
  have hx1 : 1 ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hxc : 2 * (c + ε) ≤ ε * x := by
    have hh := (le_max_right 1 (2 * (c + ε) / ε)).trans ((le_max_right _ _).trans hN)
    nlinarith [(div_le_iff₀ hε).mp hh]
  have hxm : x ≤ (m : ℝ) := Nat.le_ceil x
  have hmM : M ≤ m := by
    exact_mod_cast (le_max_left (M : ℝ) _).trans (hN.trans hxm)
  have hms : (m : ℝ) ≤ x + 1 := by
    exact (Nat.ceil_lt_add_one (by linarith : 0 ≤ x)).le
  have hsqrt : Real.sqrt N = x * x := by
    rw [Real.sqrt_eq_rpow]
    dsimp [x]
    rw [← Real.rpow_add_of_nonneg (by positivity : 0 ≤ (N : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  refine ⟨hmM, ?_⟩
  intro h S hS hb
  have hratio (k : ℕ) (hk : 0 < k)
      (hdev : ε / 2 * (k : ℝ) ≤ |(S k : ℝ) - c * k|) :
      ε / 2 ≤ |(S k : ℝ) / k - c| := by
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    rw [sub_eq_add_neg]
    rw [show (S k : ℝ) / k + -c = ((S k : ℝ) - c * k) / k by field_simp; ring,
      abs_div, abs_of_pos hk']
    exact (le_div_iff₀ hk').mpr hdev
  by_cases hh : m ≤ h
  · rw [max_eq_left hh]
    apply hratio h (by omega)
    have hle : ε * ((h : ℝ) + 1) ≤ |(S h : ℝ) - c * ((h : ℝ) + 1)| :=
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hε.le).trans hb
    have htriangle : |(S h : ℝ) - c * ((h : ℝ) + 1)| ≤ |(S h : ℝ) - c * h| + c := by
      rw [show (S h : ℝ) - c * ((h : ℝ) + 1) = ((S h : ℝ) - c * h) + -c by ring]
      simpa [abs_of_nonneg hc] using abs_add_le ((S h : ℝ) - c * h) (-c)
    have hxh : x ≤ (h : ℝ) := hxm.trans (by exact_mod_cast hh)
    nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hxh)]
  · have hhm : h < m := lt_of_not_ge hh
    rw [max_eq_right hhm.le]
    apply hratio m (by omega)
    have hle : ε * Real.sqrt N ≤ |(S h : ℝ) - c * ((h : ℝ) + 1)| :=
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hε.le).trans hb
    have hscale : (c + ε) * (m : ℝ) ≤ ε * Real.sqrt N := by
      rw [hsqrt]
      have h1 : (m : ℝ) ≤ 2 * x := by linarith
      nlinarith [mul_nonneg (show 0 ≤ c + ε by positivity) (sub_nonneg.mpr h1),
        mul_nonneg (show 0 ≤ x by linarith) (sub_nonneg.mpr hxc)]
    have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hp : (h : ℝ) + 1 ≤ m := by exact_mod_cast hhm
    have hSh : 0 ≤ (S h : ℝ) := by positivity
    have hSm : (S h : ℝ) ≤ S m := by exact_mod_cast hS hhm.le
    have hhpos : 0 ≤ (S h : ℝ) - c * ((h : ℝ) + 1) := by
      by_contra! hneg
      rw [abs_of_neg hneg] at hle
      nlinarith [mul_nonneg hc (sub_nonneg.mpr hp), mul_pos hε hm']
    rw [abs_of_nonneg hhpos] at hle
    refine le_trans ?_ (le_abs_self ((S m : ℝ) - c * m))
    have hh0 : 0 ≤ (h : ℝ) + 1 := by positivity
    nlinarith [mul_nonneg hc hh0, mul_nonneg hε.le hm'.le]

end BGW.Combinatorics.Dissection.RandomThresholdAux
