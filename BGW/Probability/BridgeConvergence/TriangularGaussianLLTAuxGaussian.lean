/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.BridgeConvergence.TiltedA2

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Gaussian Fourier inversion

The centered Gaussian density with the normalization used by the triangular local limit theorem,
written as the inverse Fourier transform of a real Gaussian characteristic function.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace BGW.Probability.BridgeConvergence

/-- Fourier integral of the centered Gaussian characteristic function. -/
theorem integral_centeredGaussianCharFun {v : ℝ} (hv : 0 < v) (x : ℝ) :
    (∫ t : ℝ, Complex.exp (-x * t * Complex.I - v * t ^ 2 / 2)) =
      ((Real.sqrt (2 * Real.pi / v) * Real.exp (-x ^ 2 / (2 * v)) : ℝ) : ℂ) := by
  have hb : (0 : ℝ) < ((v / 2 : ℝ) : ℂ).re := by simpa using half_pos hv
  have hf := fourierIntegral_gaussian (b := ((v / 2 : ℝ) : ℂ)) hb (-x : ℂ)
  have hcoeff : ((Real.pi : ℂ) / ((v / 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
      ((Real.sqrt (2 * Real.pi / v) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    congr 1
    push_cast
    ring
    norm_num
  rw [show (∫ t : ℝ, Complex.exp (-x * t * Complex.I - v * t ^ 2 / 2)) =
      ∫ t : ℝ, Complex.exp (Complex.I * (-x : ℂ) * t) *
        Complex.exp (-((v / 2 : ℝ) : ℂ) * t ^ 2) by
    apply integral_congr_ae
    filter_upwards with t
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring]
  rw [hf, hcoeff]
  push_cast
  ring_nf

/-- Inverse Fourier representation of `normalDensity`, for positive variance. -/
theorem normalDensity_eq_integral {v : ℝ} (hv : 0 < v) (x : ℝ) :
    normalDensity v x =
      ((2 * Real.pi)⁻¹ : ℝ) * (∫ t : ℝ,
        Complex.exp (-x * t * Complex.I - v * t ^ 2 / 2)).re := by
  rw [integral_centeredGaussianCharFun hv]
  simp only [Complex.ofReal_re]
  unfold normalDensity
  have hpi : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hsq : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
  have hsqv : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
  rw [Real.sqrt_div hpi.le, Real.sqrt_mul hpi.le]
  field_simp
  rw [Real.sq_sqrt hpi.le]

/-- Integrability of the centered Gaussian characteristic function. -/
theorem integrable_centeredGaussianCharFun {v : ℝ} (hv : 0 < v) (x : ℝ) :
    Integrable (fun t : ℝ => Complex.exp (-x * t * Complex.I - v * t ^ 2 / 2)) := by
  apply Integrable.congr (integrable_cexp_quadratic (b := ((v / 2 : ℝ) : ℂ))
    (by simpa using half_pos hv) (-x * Complex.I) 0)
  filter_upwards with t
  congr 1
  push_cast
  ring

end BGW.Probability.BridgeConvergence
