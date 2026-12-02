/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.StableConvolution

/-!
# Narrow consumer for stable convolution

This consumer checks the triples at `θ = 2` and `θ = 3/2` and the time-zero stable marginal
through the single public import of `StableConvolution`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

open BGW.Probability.Levy BGW.Probability.Stable
open BGW.StableTrees

/-- At parameter two, the stable triple has zero drift and zero jump measure. -/
theorem stableConvolutionNarrow_two_drift_jumps :
    (stableLevyTriple 2).b = 0 ∧ (stableLevyTriple 2).Pi = 0 := by
  norm_num [stableLevyTriple]

/-- At parameter two, the Gaussian standard deviation coerces to `√2`. -/
theorem stableConvolutionNarrow_two_sigma :
    ((stableLevyTriple 2).σ : ℝ) = Real.sqrt 2 := by
  rw [show (stableLevyTriple 2).σ = NNReal.sqrt 2 by norm_num [stableLevyTriple],
    Real.coe_sqrt]
  norm_num

/-- At parameter `3 / 2`, the drift is the closed-unit compensation drift. -/
theorem stableConvolutionNarrow_three_halves_drift :
    (stableLevyTriple (3 / 2)).b = -2 * levyConst (3 / 2) := by
  norm_num [stableLevyTriple]
  ring

/-- At parameter `3 / 2`, the Gaussian part vanishes and the jumps are the stable measure. -/
theorem stableConvolutionNarrow_three_halves_sigma_jumps :
    (stableLevyTriple (3 / 2)).σ = 0 ∧
      (stableLevyTriple (3 / 2)).Pi = stableLevyMeasure (3 / 2) := by
  norm_num [stableLevyTriple]

/-- The time-zero marginal is the Dirac law at zero. -/
theorem stableConvolutionNarrow_zero_law :
    (stableMarginalFamily (3 / 2) 0 : Measure ℝ) = Measure.dirac 0 := by
  exact stableMarginalFamily_zero (by norm_num)

/-- The time-zero characteristic function is identically one. -/
theorem stableConvolutionNarrow_zero_charFun (u : ℝ) :
    charFun (stableMarginalFamily (3 / 2) 0 : Measure ℝ) u = 1 := by
  rw [charFun_stableMarginalFamily (by norm_num)]
  norm_num
