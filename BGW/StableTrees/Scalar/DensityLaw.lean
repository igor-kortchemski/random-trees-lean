/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.Scalar.DensityLawAnalytic
public import BGW.StableTrees.Scalar.LocalLimit

/-!
# The stable density as limit-law density

Following the domain-of-attraction argument, the function
`BGW.StableTrees.Scalar.stableDensity α` is defined by Fourier inversion of
`exp((-iθ)^α)`. Its nonnegativity and analytic density properties are proved for the whole stable
index range in `BGW.StableTrees.Scalar.DensityNonneg` and
`BGW.StableTrees.Scalar.DensityLawAnalytic`. This module specializes them to the domain of
attraction interface. These wrappers assume `StableDomain`, whereas the compatibility wrappers in
`BGW.StableTrees` assume only the stable index; qualify their shared short names when both
namespaces are open:

* `BGW.StableTrees.Scalar.stableDensity_nonneg`: `d_α ≥ 0`;
* `BGW.StableTrees.Scalar.integrable_stableDensity`: `d_α ∈ L¹`;
* `BGW.StableTrees.Scalar.charFun_withDensity_stableDensity`: the characteristic function of
  `d_α(x) dx` is `exp((-iθ)^α)`;
* `BGW.StableTrees.Scalar.limitLaw_eq_withDensity`: `ν = d_α(x) dx`;
* `BGW.StableTrees.Scalar.integral_stableDensity`: `∫ d_α = 1`.

Adapted from `PoissonDeclumping/Stable/DensityLaw.lean` in
`igor-kortchemski/rare-subtree-patterns`, commit
`fc5ef722392b1af41e8b9d5fc45d5a521b7823dd` (Apache-2.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Complex Filter Set
open scoped Topology FourierTransform

namespace BGW.StableTrees.Scalar

variable {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}

/-- `d_α ≥ 0`. -/
theorem stableDensity_nonneg (h : StableDomain μ α a) (x : ℝ) : 0 ≤ stableDensity α x :=
  stableDensity_nonneg_of_index h.alpha_mem x

/-- `d_α` is integrable. -/
theorem integrable_stableDensity (h : StableDomain μ α a) : Integrable (stableDensity α) :=
  integrable_stableDensity_of_index h.alpha_mem

/-- `charFun` of the measure `d_α(x) dx` is `exp((-iθ)^α)`. -/
theorem charFun_withDensity_stableDensity (h : StableDomain μ α a) (t : ℝ) :
    charFun (volume.withDensity fun x => ENNReal.ofReal (stableDensity α x)) t =
      stableCF α t :=
  charFun_withDensity_stableDensity_of_index h.alpha_mem t

/-- **`d_α` is the density of `Y_α`**: under `(H_α)`, the limit law `ν` (any probability measure
with `∫ e^{-λy} dν = e^{λ^α}`) is `d_α(x) dx`. -/
theorem limitLaw_eq_withDensity (h : StableDomain μ α a) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hL : ∀ lam : ℝ, 0 < lam → ∫ y, Real.exp (-lam * y) ∂ν = Real.exp (lam ^ α)) :
    ν = volume.withDensity fun x => ENNReal.ofReal (stableDensity α x) :=
  limitLaw_eq_withDensity_of_index h.alpha_mem hL

/-- `∫ d_α = 1`. -/
theorem integral_stableDensity (h : StableDomain μ α a) : ∫ x, stableDensity α x = 1 :=
  integral_stableDensity_of_index h.alpha_mem

end BGW.StableTrees.Scalar
