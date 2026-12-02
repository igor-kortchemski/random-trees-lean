/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.Scalar.LimitLawExistence

import Mathlib.Tactic.NormNum

/-!
# Narrow consumer examples: analytic stable laws for `1 < θ ≤ 2`

The only BGW import is `BGW.StableTrees.Scalar.LimitLawExistence`, whose closure contains no
attraction, witness or offspring module. The examples apply the existence and uniqueness of the
law with Laplace transform `e^{s^θ}`, at `θ = 3/2` and at the Gaussian endpoint `θ = 2`, and its
characteristic function.
-/

@[expose] public section

open MeasureTheory Filter Topology
open BGW.Probability BGW.Probability.Stable BGW.StableTrees.Scalar

/-- At `θ = 3/2`: a unique law with `E e^{-sX} = e^{s^{3/2}}` for all `s > 0`. -/
example : ∃! Q : ProbabilityMeasure ℝ, ∀ s : ℝ, 0 < s →
    Integrable (fun x : ℝ => Real.exp (-s * x)) (Q : Measure ℝ) ∧
    ∫ x, Real.exp (-s * x) ∂(Q : Measure ℝ) = Real.exp (s ^ (3 / 2 : ℝ)) :=
  existsUnique_laplace_eq_exp_rpow (by norm_num)

/-- At `θ = 2`: the law is `N(0, 2)`, with `E e^{-sX} = e^{s²}` for every real `s`. -/
example (s : ℝ) : ∫ x, Real.exp (-s * x) ∂(ProbabilityTheory.gaussianReal 0 2) =
    Real.exp (s ^ 2) :=
  integral_exp_neg_mul_gaussianReal_two s

/-- The compound Poisson approximants converge at `θ = 3/2`. -/
example : ∃ Q : ProbabilityMeasure ℝ,
    Tendsto (fun n : ℕ => compoundPoissonShift (levyPowTrunc (3 / 2) n) (levyPowShift (3 / 2) n))
      atTop (𝓝 Q) ∧
    ∀ s : ℝ, 0 < s →
      Integrable (fun x : ℝ => Real.exp (-s * x)) (Q : Measure ℝ) ∧
      ∫ x, Real.exp (-s * x) ∂(Q : Measure ℝ) = Real.exp (s ^ (3 / 2 : ℝ)) :=
  exists_tendsto_compoundPoissonShift_levyPow (by norm_num) (by norm_num)

/-- The characteristic function of a law with Laplace transform `e^{s^θ}` is `stableCF θ`. -/
example : ∃ Q : ProbabilityMeasure ℝ,
    (∀ s : ℝ, 0 < s →
      Integrable (fun x : ℝ => Real.exp (-s * x)) (Q : Measure ℝ) ∧
      ∫ x, Real.exp (-s * x) ∂(Q : Measure ℝ) = Real.exp (s ^ (2 : ℝ))) ∧
    ∀ t : ℝ, charFun (Q : Measure ℝ) t = stableCF 2 t :=
  exists_charFun_eq_stableCF (by norm_num)
