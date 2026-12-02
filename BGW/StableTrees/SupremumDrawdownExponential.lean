/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.Distributions.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Exponential tails and transforms for the drawdown clock

Reference: J. Bertoin, *Lévy Processes*, Cambridge University Press, 1996, Chapters IV and VI.
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal

namespace BGW.StableTrees

/-- The strict upper tail of a positive-rate exponential law. -/
theorem expMeasure_Ioi_nonneg {r : ℝ} (hr : 0 < r) {y : ℝ} (hy : 0 ≤ y) :
    expMeasure r (Ioi y) = ENNReal.ofReal (Real.exp (-(r * y))) := by
  let := isProbabilityMeasure_expMeasure hr
  have he : expMeasure r (Iic y) = ENNReal.ofReal (1 - Real.exp (-(r * y))) := by
    rw [← ofReal_cdf, cdf_expMeasure_eq hr, ite_eq_left hy]
  rw [← compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ, he,
    ENNReal.ofReal_sub _ (Real.exp_pos _).le, ENNReal.ofReal_one]
  apply ENNReal.sub_sub_cancel (by simp)
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr.le hy))

end BGW.StableTrees
