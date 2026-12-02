/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.RandomWalk.Defs
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Normalization helpers for Gaussian raw squares

Span and dyadic-block normalization facts used by the raw-square argument. Local-limit
estimates are supplied by `CriticalDrift`.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace BGW.Probability.BridgeConvergence.CriticalDriftSquares

open BGW.Probability.RandomWalk

private theorem not_lattice_of_span_one {ν : Measure ℤ} (hspan : HasSpan ν 1) :
    ¬ IsLatticeLaw ν := by
  rintro ⟨b, d, hd, hbd⟩
  have hd1 : d ∣ 1 := hspan.2.2 d ⟨b, hbd⟩
  have : d = 1 := Nat.dvd_one.mp hd1
  omega

private theorem half_floor_ratio :
    Tendsto (fun n : ℕ => ((⌊(n : ℝ) / 2⌋₊ : ℕ) : ℝ) / n) atTop (𝓝 (1 / 2)) := by
  simpa only [Function.comp_def, div_eq_mul_inv, mul_comm, one_mul] using
    ((tendsto_nat_floor_mul_div_atTop (R := ℝ) (by norm_num : (0 : ℝ) ≤ 1 / 2)).comp
      tendsto_natCast_atTop_atTop)

private theorem nat_tendsto_of_ratio {k : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hk : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 c)) : Tendsto k atTop atTop := by
  have h1 : Tendsto (fun n : ℕ => (k n : ℝ) / n * n) atTop atTop :=
    Tendsto.pos_mul_atTop hc hk tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => (k n : ℝ)) atTop atTop := by
    apply h1.congr'
    filter_upwards [eventually_ne_atTop 0] with n hn
    field_simp
  exact tendsto_natCast_atTop_iff.mp h2

private theorem half_remaining_ratio :
    Tendsto (fun n : ℕ => (((n - ⌊(n : ℝ) / 2⌋₊ : ℕ) : ℝ) / n)) atTop
      (𝓝 (1 / 2)) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub half_floor_ratio
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hle : ⌊(n : ℝ) / 2⌋₊ ≤ n := by
    have h := Nat.floor_le (show (0 : ℝ) ≤ (n : ℝ) / 2 by positivity)
    have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hn2 : (n : ℝ) / 2 ≤ n := by linarith
    have hle' : (⌊(n : ℝ) / 2⌋₊ : ℝ) ≤ n := h.trans hn2
    exact_mod_cast hle'
  rw [Nat.cast_sub hle]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  field_simp

private theorem half_floor_le (n : ℕ) : ⌊(n : ℝ) / 2⌋₊ ≤ n := by
  have h := Nat.floor_le (show (0 : ℝ) ≤ (n : ℝ) / 2 by positivity)
  have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hn2 : (n : ℝ) / 2 ≤ n := by linarith
  exact_mod_cast h.trans hn2

private theorem half_add_remaining (n : ℕ) :
    ⌊(n : ℝ) / 2⌋₊ + (n - ⌊(n : ℝ) / 2⌋₊) = n :=
  Nat.add_sub_of_le (half_floor_le n)

end BGW.Probability.BridgeConvergence.CriticalDriftSquares
