/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.Scalar.Density
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import BGW.StableTrees.Scalar.LimitLawExistence
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Nonnegativity of the stable density

Gaussian smoothing identifies a law with characteristic function `stableCF θ` with a damped
inverse Fourier integral. Letting the Gaussian variance tend to zero proves that `stableDensity θ`
is nonnegative throughout the stable index range.

The Gaussian Fourier calculation is adapted from
`PoissonDeclumping/Stable/DensityLaw.lean` in `igor-kortchemski/rare-subtree-patterns`, commit
`fc5ef722392b1af41e8b9d5fc45d5a521b7823dd` (Apache-2.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Complex Filter Set
open scoped Topology ENNReal NNReal MeasureTheory

namespace BGW.StableTrees.Scalar

/-- The stable characteristic function has modulus at most one throughout the stable index range. -/
lemma norm_stableCF_le_one {α : ℝ} (hα : 1 < α ∧ α ≤ 2) (θ : ℝ) :
    ‖stableCF α θ‖ ≤ 1 := by
  rw [norm_stableCF (by linarith), Real.exp_le_one_iff]
  have := cos_pi_mul_div_two_neg hα
  have : 0 ≤ |θ| ^ α := by positivity
  nlinarith

/-- Exact complex Fourier integral of a centered real Gaussian with inverse variance `2 * b`. -/
lemma integral_cexp_mul_gaussian {b : ℝ} (hb : 0 < b) (θ : ℝ) :
    ∫ x : ℝ, cexp (-((θ : ℂ) * x * I)) * ((Real.exp (-b * x ^ 2) : ℝ) : ℂ) =
      ((Real.sqrt (Real.pi / b) : ℝ) : ℂ) * ((Real.exp (-θ ^ 2 / (4 * b)) : ℝ) : ℂ) := by
  have h := fourierIntegral_gaussian (b := (b : ℂ)) (by simpa using hb) (-(θ : ℂ))
  have e1 : ∀ x : ℝ, cexp (-((θ : ℂ) * x * I)) * ((Real.exp (-b * x ^ 2) : ℝ) : ℂ) =
      cexp (I * -(θ : ℂ) * x) * cexp (-(b : ℂ) * x ^ 2) := by
    intro x; rw [Complex.ofReal_exp]; push_cast; ring_nf
  simp_rw [e1, h]
  congr 1
  · rw [show (Real.pi : ℂ) / (b : ℂ) = ((Real.pi / b : ℝ) : ℂ) by push_cast; ring,
      Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    push_cast; ring_nf
  · rw [Complex.ofReal_exp]; push_cast; ring_nf

/-- Gaussian smoothing of a law with the stable characteristic function equals the Gaussian-damped
inverse Fourier integral. The index bounds delimit the stable-law interpretation; the smoothing
computation itself does not use `hθ`. -/
theorem integral_gaussian_eq_integral_stableCF {θ : ℝ}
    (hθ : 1 < θ ∧ θ ≤ 2) {Q : ProbabilityMeasure ℝ}
    (hQ : ∀ t : ℝ,
      charFun (Q : Measure ℝ) t = stableCF θ t)
    {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    (∫ y : ℝ,
        (1 / Real.sqrt (4 * Real.pi * ε)) *
          Real.exp (-((x - y) ^ 2) / (4 * ε))
        ∂(Q : Measure ℝ)) =
      (1 / (2 * Real.pi)) *
        (∫ t : ℝ,
          stableCF θ t *
            (Real.exp (-ε * t ^ 2) : ℂ) *
            Complex.exp (-(t * x * Complex.I))).re := by
  have _hθ0 : 0 < θ := by linarith [hθ.1]
  let F : ℝ → ℝ → ℂ := fun t y =>
    ((Real.exp (-ε * t ^ 2) : ℝ) : ℂ) * cexp ((t * y : ℝ) * I) *
      cexp (-(t * x * I))
  have hFint : Integrable (Function.uncurry F) (volume.prod (Q : Measure ℝ)) := by
    have hprod : Integrable (fun z : ℝ × ℝ => Real.exp (-ε * z.1 ^ 2) * 1)
        (volume.prod (Q : Measure ℝ)) :=
      (integrable_exp_neg_mul_sq hε).mul_prod (integrable_const 1)
    refine hprod.mono' ?_ (Eventually.of_forall fun z => ?_)
    · exact (by fun_prop : Continuous (Function.uncurry F)).aestronglyMeasurable
    · simp only [Function.uncurry, F, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), mul_one]
      rw [show ((z.1 * z.2 : ℝ) : ℂ) * I = -(((-z.1 : ℝ) : ℂ) * z.2 * I) by
        push_cast; ring, norm_cexp_neg_mul_I, norm_cexp_neg_mul_I, mul_one]
      simp
  have hQint (t : ℝ) : ∫ y, F t y ∂(Q : Measure ℝ) =
      ((Real.exp (-ε * t ^ 2) : ℝ) : ℂ) * charFun (Q : Measure ℝ) t *
        cexp (-(t * x * I)) := by
    have hchar : charFun (Q : Measure ℝ) t =
        ∫ y, cexp ((t * y : ℝ) * I) ∂(Q : Measure ℝ) := by
      rw [charFun_apply_real]
      congr 1
      funext y
      congr 1
      push_cast
      ring
    rw [hchar]
    calc
      ∫ y, F t y ∂(Q : Measure ℝ) = ∫ y,
          (((Real.exp (-ε * t ^ 2) : ℝ) : ℂ) * cexp (-(t * x * I))) *
            cexp ((t * y : ℝ) * I) ∂(Q : Measure ℝ) := by
          congr 1
          funext y
          simp only [F]
          ring
      _ = (((Real.exp (-ε * t ^ 2) : ℝ) : ℂ) * cexp (-(t * x * I))) *
          ∫ y, cexp ((t * y : ℝ) * I) ∂(Q : Measure ℝ) := integral_const_mul _ _
      _ = _ := by ring
  let G : ℝ → ℝ := fun y =>
    (1 / Real.sqrt (4 * Real.pi * ε)) * Real.exp (-((x - y) ^ 2) / (4 * ε))
  let L : ℝ := ∫ y, G y ∂(Q : Measure ℝ)
  have hsqrt : 2 * Real.pi * (1 / Real.sqrt (4 * Real.pi * ε)) =
      Real.sqrt (Real.pi / ε) := by
    rw [show 4 * Real.pi * ε = (2 * ε) ^ 2 * (Real.pi / ε) by field_simp; ring,
      Real.sqrt_mul (sq_nonneg (2 * ε)), Real.sqrt_sq (by positivity)]
    have hr : (Real.sqrt (Real.pi / ε)) ^ 2 * ε = Real.pi := by
      rw [Real.sq_sqrt (by positivity)]
      field_simp
    field_simp
    nlinarith
  have htint (y : ℝ) : ∫ t, F t y = ((2 * Real.pi * G y : ℝ) : ℂ) := by
    calc
      ∫ t, F t y = ∫ t : ℝ, cexp (-(((x - y : ℝ) : ℂ) * t * I)) *
          ((Real.exp (-ε * t ^ 2) : ℝ) : ℂ) := by
        apply integral_congr_ae
        refine Eventually.of_forall fun t => ?_
        simp only [F, Complex.ofReal_exp, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      _ = ((Real.sqrt (Real.pi / ε) : ℝ) : ℂ) *
          ((Real.exp (-(x - y) ^ 2 / (4 * ε)) : ℝ) : ℂ) :=
        integral_cexp_mul_gaussian hε (x - y)
      _ = _ := by
        have hsqrt' := congrArg (fun r : ℝ => (r : ℂ)) hsqrt
        push_cast at hsqrt'
        simp only [G]
        push_cast
        rw [← mul_assoc, ← hsqrt']
  have hcomplex :
      (∫ t : ℝ, stableCF θ t * (Real.exp (-ε * t ^ 2) : ℂ) * cexp (-(t * x * I))) =
        (2 * Real.pi : ℂ) * (L : ℂ) := by
    calc
      (∫ t : ℝ, stableCF θ t * (Real.exp (-ε * t ^ 2) : ℂ) * cexp (-(t * x * I))) =
          ∫ t, ∫ y, F t y ∂(Q : Measure ℝ) := by
        apply integral_congr_ae
        refine Eventually.of_forall fun t => ?_
        dsimp only
        rw [hQint, hQ t]
        ring
      _ = ∫ y, (∫ t, F t y) ∂(Q : Measure ℝ) := integral_integral_swap hFint
      _ = ∫ y, ((2 * Real.pi * G y : ℝ) : ℂ) ∂(Q : Measure ℝ) := by
        apply integral_congr_ae
        exact Eventually.of_forall htint
      _ = _ := by
        simp_rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
        rw [integral_const_mul, integral_complex_ofReal]
  have hreal := congrArg Complex.re hcomplex
  norm_num only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero,
    sub_zero] at hreal
  have h2re : (2 : ℂ).re = 2 := by norm_num
  rw [h2re] at hreal
  change L = _
  rw [hreal]
  field_simp

/-- Gaussian smoothing of a law with the stable characteristic function
converges pointwise to the stable density. -/
theorem tendsto_integral_gaussian_stableDensity {θ : ℝ}
    (hθ : 1 < θ ∧ θ ≤ 2) {Q : ProbabilityMeasure ℝ}
    (hQ : ∀ t : ℝ,
      charFun (Q : Measure ℝ) t = stableCF θ t)
    (x : ℝ) :
    Tendsto
      (fun ε : ℝ =>
        ∫ y : ℝ,
          (1 / Real.sqrt (4 * Real.pi * ε)) *
            Real.exp (-((x - y) ^ 2) / (4 * ε))
          ∂(Q : Measure ℝ))
      (𝓝[>] 0) (𝓝 (stableDensity θ x)) := by
  let F : ℝ → ℝ → ℂ := fun ε t =>
    stableCF θ t * (Real.exp (-ε * t ^ 2) : ℂ) * cexp (-(t * x * I))
  have htendsto : Tendsto (fun ε => ∫ t, F ε t) (𝓝[>] 0)
      (𝓝 (∫ t, stableCF θ t * cexp (-(t * x * I)))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun t => ‖stableCF θ t‖)
    · refine Eventually.of_forall fun ε => Continuous.aestronglyMeasurable ?_
      exact ((continuous_stableCF (by linarith : 0 < θ)).mul (by fun_prop)).mul (by fun_prop)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      refine Eventually.of_forall fun t => ?_
      simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), norm_cexp_neg_mul_I, mul_one]
      have hε' : 0 < ε := hε
      have hexp : Real.exp (-ε * t ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
      calc
        ‖stableCF θ t‖ * Real.exp (-ε * t ^ 2) ≤ ‖stableCF θ t‖ * 1 := by gcongr
        _ = ‖stableCF θ t‖ := mul_one _
    · exact (integrable_stableCF hθ).norm
    · refine Eventually.of_forall fun t => ?_
      apply tendsto_nhdsWithin_of_tendsto_nhds
      have hc : Continuous fun ε : ℝ => F ε t := by fun_prop
      simpa [F] using hc.tendsto 0
  have hmain : Tendsto
      (fun ε => (1 / (2 * Real.pi)) * (∫ t, F ε t).re) (𝓝[>] 0)
      (𝓝 (stableDensity θ x)) := by
    have hre : Tendsto (fun ε => (∫ t, F ε t).re) (𝓝[>] 0)
        (𝓝 (∫ t, stableCF θ t * cexp (-(t * x * I))).re) :=
      (Complex.continuous_re.tendsto _).comp htendsto
    simpa only [stableDensity] using hre.const_mul (1 / (2 * Real.pi))
  apply hmain.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (integral_gaussian_eq_integral_stableCF hθ hQ hε x).symm

/-- The stable density is nonnegative throughout the stable index range. -/
theorem stableDensity_nonneg_of_index {θ : ℝ}
    (hθ : 1 < θ ∧ θ ≤ 2) (x : ℝ) :
    0 ≤ stableDensity θ x := by
  obtain ⟨Q, -, hQ⟩ := exists_charFun_eq_stableCF hθ
  apply ge_of_tendsto (tendsto_integral_gaussian_stableDensity hθ hQ x)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact integral_nonneg fun y => mul_nonneg (by positivity) (Real.exp_pos _).le

end BGW.StableTrees.Scalar
