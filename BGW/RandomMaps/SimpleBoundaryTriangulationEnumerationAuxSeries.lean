/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Series support for simple-boundary triangulation enumeration

Private conversions between `ℝ≥0∞` and real coefficient series.
-/

noncomputable section

open scoped ENNReal NNReal

namespace BGW.RandomMaps

private theorem simpleBoundary_toReal_tsum_natCast_mul_nnreal_pow (w : ℕ → ℕ) (r : ℝ≥0) :
    (∑' j : ℕ, (w j : ℝ≥0∞) * (r : ℝ≥0∞)^j).toReal =
      ∑' j : ℕ, (w j : ℝ) * (r : ℝ)^j := by
  rw [ENNReal.tsum_toReal_eq]
  · apply tsum_congr
    intro j
    simp
  · intro j
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.pow_ne_top ENNReal.coe_ne_top)

private theorem simpleBoundary_tsum_natCast_mul_nnreal_pow_ne_top_of_summable
    (w : ℕ → ℕ) (r : ℝ≥0)
    (h : Summable fun j : ℕ => (w j : ℝ) * (r : ℝ)^j) :
    (∑' j : ℕ, (w j : ℝ≥0∞) * (r : ℝ≥0∞)^j) ≠ ∞ := by
  have heq : (∑' j : ℕ, (w j : ℝ≥0∞) * (r : ℝ≥0∞)^j) =
      ∑' j : ℕ, (((w j : ℝ≥0) * r^j : ℝ≥0) : ℝ≥0∞) := by
    apply tsum_congr
    intro j
    simp
  rw [heq, ENNReal.tsum_coe_ne_top_iff_summable_coe]
  simpa using h

end BGW.RandomMaps
