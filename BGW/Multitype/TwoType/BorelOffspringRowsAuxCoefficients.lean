/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
Private radius estimate for normalized Borel coefficient sequences.
-/

@[expose] public section

open Filter
open scoped Topology BigOperators

namespace BGW.Multitype.TwoType.LongCycleFactorization

private theorem summable_borel_le_exp_neg_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : Summable (fun k : ℕ => a * b ^ k *
      (((k : ℝ) + 1) ^ k / (k + 1).factorial))) : b ≤ Real.exp (-1) := by
  let κ : ℕ → ℝ := fun k => ((k : ℝ) + 1) ^ k / (k + 1).factorial
  let f : ℕ → ℝ := fun k => a * b ^ k * κ k
  have hstep (k : ℕ) : f (k + 1) = b * f k * (1 + ((k : ℝ) + 1)⁻¹) ^ k := by
    simp only [f, κ, Nat.factorial_succ (k + 1), Nat.cast_mul, Nat.cast_succ]
    rw [pow_succ b, pow_succ (((k : ℝ) + 1) + 1)]
    have h : 1 + ((k : ℝ) + 1)⁻¹ = (((k : ℝ) + 1) + 1) / ((k : ℝ) + 1) := by
      field_simp
    rw [h, div_pow]
    field_simp
  have hfactor : Tendsto (fun k : ℕ => (1 + ((k : ℝ) + 1)⁻¹) ^ k) atTop
      (𝓝 (Real.exp 1)) := by
    have hk : Tendsto (fun k : ℕ => ((k : ℝ) + 1)) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    have hi := tendsto_inv_atTop_zero.comp hk
    have hg : Tendsto (fun k : ℕ => (k : ℝ) * (((k : ℝ) + 1)⁻¹)) atTop (𝓝 1) := by
      have hh : Tendsto (fun k : ℕ => 1 - ((k : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub hi
      apply hh.congr'
      filter_upwards with k
      have hk0 : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    simpa only [one_div, add_comm] using Real.tendsto_one_add_pow_exp_of_tendsto hg
  by_contra! hbc
  have hbe : 1 < b * Real.exp 1 := by
    have h : (Real.exp 1)⁻¹ < b := by simpa [Real.exp_neg] using hbc
    have h' : 1 / Real.exp 1 < b := by simpa only [one_div] using h
    exact (div_lt_iff₀ (Real.exp_pos 1)).mp h' 
  let r : ℝ := (1 + b * Real.exp 1) / 2
  have hr : 1 < r := by dsimp [r]; linarith
  have hrlim : r < b * Real.exp 1 := by dsimp [r]; linarith
  have hev := ((hfactor.const_mul b).eventually_const_lt hrlim)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hev
  have hfpos (k : ℕ) : 0 < f k := by dsimp [f, κ]; positivity
  have hmono : Monotone (fun j => f (n₀ + j)) := by
    apply monotone_nat_of_le_succ
    intro j
    change f (n₀ + j) ≤ f (n₀ + (j + 1))
    rw [show n₀ + (j + 1) = (n₀ + j) + 1 by omega, hstep]
    have h := hn₀ (n₀ + j) (Nat.le_add_right n₀ j)
    change r < b * (1 + (((n₀ + j : ℕ) : ℝ) + 1)⁻¹) ^ (n₀ + j) at h
    nlinarith [hfpos (n₀ + j)]
  have hz := hs.tendsto_atTop_zero.comp (tendsto_add_atTop_nat n₀)
  have hz' : Tendsto (fun j => f (n₀ + j)) atTop (𝓝 0) := by
    simpa [f, κ, Function.comp_def, Nat.add_comm] using hz
  obtain ⟨j, hj⟩ := (hz'.eventually_lt_const (hfpos n₀)).exists
  exact (not_lt_of_ge (hmono (Nat.zero_le j))) hj

end BGW.Multitype.TwoType.LongCycleFactorization
