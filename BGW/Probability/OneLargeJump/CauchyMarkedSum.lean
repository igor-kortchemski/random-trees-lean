/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.LaplaceUniqueness
import BGW.Probability.OneLargeJump.CauchyMarkedSumAuxMixture
import BGW.Probability.OneLargeJump.CauchyMarkedSumAuxLaplace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.ProductMeasure

/-!
# Cauchy tails of sums with random marks and fixed weights

This interface gives a one-law Cauchy mixture limit, a uniform error bound for a family
of configuration laws, and a finite-product Laplace bridge identifying marked-sum tails.
-/

@[expose] public section

namespace BGW.Probability.OneLargeJump

open MeasureTheory Filter Set
open scoped Topology BigOperators ENNReal

noncomputable section

variable {ι : Type*} [Countable ι]

/-- Sum of the products of separately nonnegative-converted weights and marks.
Negative inputs contribute zero, and the sum may be infinite. -/
def weightedMarkSum (y g : ι → ℝ) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal (y i) * ENNReal.ofReal (g i)

/-- The real probability that independent `γ`-marks give a weighted sum strictly above `s`.
In intended use, `γ` is supported on `[0, ∞)`. The strict threshold is `max s 0`, so every
`s ≤ 0` tests whether the weighted sum is strictly positive. The probability instance fences
`Measure.infinitePi`'s zero-measure fallback for nonempty index types. -/
@[nolint unusedArguments]
def weightedMarkTail (γ : Measure ℝ) [IsProbabilityMeasure γ]
    (y : ι → ℝ) (s : ℝ) : ℝ :=
  (Measure.infinitePi fun _ : ι => γ).real {g | ENNReal.ofReal s < weightedMarkSum y g}

/-- A finitely supported weight configuration whose nonzero weights are at least one. -/
def UnitWeights (y : ι → ℝ) : Prop :=
  (Function.support y).Finite ∧ ∀ i, y i ≠ 0 → 1 ≤ y i

/-- Measurability of the marked-sum tail as a function of the fixed weight configuration.
Countability of `ι` is used only for measurability. -/
theorem measurable_weightedMarkTail (γ : Measure ℝ) [IsProbabilityMeasure γ] (s : ℝ) :
    Measurable (fun y : ι → ℝ => weightedMarkTail γ y s) :=
  CauchyMarkedSumAux.measurable_markTail γ s

/-- The one-law Cauchy mixture limit under the first-moment and log-tail hypotheses:
[AidekonHuZindy2013], Lemma 16(i), with weights at least one and the log-tail
condition. Countability of `ι` is used only for
measurability.
`_hγ` states the intended domain (marks supported on `[0, ∞)`), but marks
enter the sum through `ofReal`, so this conclusion holds without it. -/
@[nolint unusedArguments]
theorem tendsto_mul_integral_weightedMarkTail (γ : Measure ℝ) [IsProbabilityMeasure γ]
    (_hγ : γ (Iio 0) = 0) {a : ℝ}
    (htail : Tendsto (fun t => t * γ.real (Ioi t)) atTop (𝓝 a))
    {ν : Measure (ι → ℝ)} [IsFiniteMeasure ν]
    (hadm : ∀ᵐ y ∂ν, UnitWeights y) (hW : Integrable (fun y => ∑' i, y i) ν)
    (hlog : Tendsto
      (fun t => t * ν.real {y | t < (∑' i, y i) * (1 + Real.log (1 + ∑' i, y i))})
      atTop (𝓝 0)) :
    Tendsto (fun t => t * ∫ y, weightedMarkTail γ y t ∂ν) atTop
      (𝓝 (a * ∫ y, ∑' i, y i ∂ν)) := by
  exact CauchyMarkedSumAux.tendsto_mul_integral_markTail γ htail hadm hW hlog

/-- A simultaneous Cauchy mixture error bound for finite laws with uniformly integrable
log-weight tails; the bound is relative to total mass and covers zero measures.
Countability of `ι` is used only for measurability.
`_hγ` states the intended domain (marks supported on `[0, ∞)`), but marks
enter the sum through `ofReal`, so this conclusion holds without it. -/
@[nolint unusedArguments]
theorem eventually_abs_mul_integral_weightedMarkTail_sub_le
    (γ : Measure ℝ) [IsProbabilityMeasure γ] (_hγ : γ (Iio 0) = 0) {a : ℝ}
    (htail : Tendsto (fun t => t * γ.real (Ioi t)) atTop (𝓝 a)) {J : Type*}
    (ν : J → Measure (ι → ℝ)) [∀ j, IsFiniteMeasure (ν j)]
    (hadm : ∀ j, ∀ᵐ y ∂ν j, UnitWeights y)
    (hui : ∀ δ > 0, ∃ K, ∀ j, ∫⁻ y in {y | K < ∑' i, y i},
        ENNReal.ofReal ((∑' i, y i) * (1 + Real.log (1 + ∑' i, y i))) ∂ν j ≤
      ENNReal.ofReal δ * ν j univ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ j,
      |t * ∫ y, weightedMarkTail γ y t ∂ν j - a * ∫ y, ∑' i, y i ∂ν j| ≤
        ε * (ν j univ).toReal := by
  exact CauchyMarkedSumAux.eventually_abs_mul_integral_markTail_sub_le γ htail ν hadm hui hε

/-- The finite-product Laplace identity identifies every strict marked-sum tail with the tail of
an almost-surely finite ENNReal random variable, without any Cauchy-tail asymptotic.
Countability of `ι` is used only for measurability. -/
theorem measure_lt_eq_lintegral_weightedMarkTail_of_laplace {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (γ : Measure ℝ) [IsProbabilityMeasure γ]
    (hγ : γ (Iio 0) = 0) {S : Ω → ℝ≥0∞} (hS : Measurable S)
    (hSfin : ∀ᵐ ω ∂P, S ω ≠ ⊤) {Y : Ω → ι → ℝ} (hY : Measurable Y)
    (hYadm : ∀ᵐ ω ∂P, UnitWeights (Y ω))
    (hlap : ∀ r : ℝ, 0 < r →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-(r * (S ω).toReal))) ∂P =
        ∫⁻ ω, ⨅ F : Finset ι,
          ∏ i ∈ F, ENNReal.ofReal (∫ g, Real.exp (-(r * Y ω i * g)) ∂γ) ∂P)
    (s : ℝ) :
    P {ω | ENNReal.ofReal s < S ω} =
      ∫⁻ ω, ENNReal.ofReal (weightedMarkTail γ (Y ω) s) ∂P :=
  CauchyMarkedSumAux.measure_lt_eq_lintegral_markTail_of_laplace hγ hS hSfin hY hYadm hlap s
