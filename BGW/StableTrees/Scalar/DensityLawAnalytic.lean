/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.Scalar.DensityNonneg
import BGW.StableTrees.Scalar.LimitLawExistence
import Mathlib.Analysis.Fourier.Inversion

/-!
# Identification of the stable density

Nonnegativity and Gaussian damping give integrability of `stableDensity θ`. Fourier inversion
then identifies its characteristic function, its total mass, and every probability law with the
normalized stable Laplace transform.

Adapted from `PoissonDeclumping/Stable/DensityLaw.lean` in
`igor-kortchemski/rare-subtree-patterns`, commit
`fc5ef722392b1af41e8b9d5fc45d5a521b7823dd` (Apache-2.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Complex Filter Set
open scoped Topology ENNReal NNReal MeasureTheory FourierTransform

namespace BGW.StableTrees.Scalar

/-- `∫ d_α(x) e^{-b x²} dx ≤ 1` for every `b > 0` (Fubini and the Gaussian Fourier transform:
the left side is `(1/2π) ∫ exp((-iθ)^α) √(π/b) e^{-θ²/4b} dθ`). -/
theorem integral_stableDensity_mul_gaussian_le {α : ℝ} (hα : 1 < α ∧ α ≤ 2) {b : ℝ}
    (hb : 0 < b) : ∫ x, stableDensity α x * Real.exp (-b * x ^ 2) ≤ 1 := by
  set g : ℝ → ℝ := fun x => Real.exp (-b * x ^ 2) with hg
  have hgi : Integrable g := integrable_exp_neg_mul_sq hb
  have hcf := integrable_stableCF hα
  set A : ℝ → ℝ → ℂ := fun θ x =>
    stableCF α θ * cexp (-((θ : ℂ) * x * I)) * (g x : ℂ) with hA
  have hAint : Integrable (Function.uncurry A) (volume.prod volume) := by
    have hprod : Integrable (fun z : ℝ × ℝ => ‖stableCF α z.1‖ * g z.2)
        (volume.prod volume) := hcf.norm.mul_prod hgi
    refine hprod.mono' ?_ (Eventually.of_forall fun z => ?_)
    · apply Continuous.aestronglyMeasurable
      have := continuous_stableCF (α := α) (by linarith)
      simp only [hA, hg]
      fun_prop
    · simp only [Function.uncurry, hA, norm_mul]
      rw [norm_cexp_neg_mul_I z.1 z.2, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
  have key : ∫ x, stableDensity α x * g x =
      (1 / (2 * Real.pi)) * (∫ θ, ∫ x, A θ x).re := by
    rw [integral_integral_swap hAint]
    have e1 : ∀ x, stableDensity α x * g x =
        (1 / (2 * Real.pi)) * (∫ θ, A θ x).re := by
      intro x
      rw [stableDensity, hA]
      simp only
      rw [integral_mul_const, mul_assoc, mul_comm _ (g x), Complex.re_mul_ofReal]
      ring
    simp_rw [e1]
    rw [integral_const_mul]
    congr 1
    exact integral_re (hAint.integral_prod_right)
  rw [key]
  have e2 : ∀ θ, ∫ x, A θ x = stableCF α θ * (((Real.sqrt (Real.pi / b) : ℝ) : ℂ) *
      ((Real.exp (-θ ^ 2 / (4 * b)) : ℝ) : ℂ)) := by
    intro θ
    rw [← integral_cexp_mul_gaussian hb θ, ← integral_const_mul]
    congr 1; funext x; simp only [hA, hg]; ring
  simp_rw [e2]
  have hgauss : ∫ θ : ℝ, Real.sqrt (Real.pi / b) * Real.exp (-θ ^ 2 / (4 * b)) =
      2 * Real.pi := by
    rw [integral_const_mul]
    have : ∀ θ : ℝ, Real.exp (-θ ^ 2 / (4 * b)) = Real.exp (-(1 / (4 * b)) * θ ^ 2) := by
      intro θ; congr 1; field_simp
    simp_rw [this]
    rw [integral_gaussian, ← Real.sqrt_mul (by positivity)]
    rw [show Real.pi / b * (Real.pi / (1 / (4 * b))) = (2 * Real.pi) ^ 2 by
      field_simp; ring, Real.sqrt_sq (by positivity)]
  calc (1 / (2 * Real.pi)) * (∫ θ, stableCF α θ * (((Real.sqrt (Real.pi / b) : ℝ) : ℂ) *
        ((Real.exp (-θ ^ 2 / (4 * b)) : ℝ) : ℂ))).re
      ≤ (1 / (2 * Real.pi)) *
        ∫ θ : ℝ, Real.sqrt (Real.pi / b) * Real.exp (-θ ^ 2 / (4 * b)) := by
        gcongr
        refine (Complex.re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
        apply integral_mono_of_nonneg (Eventually.of_forall fun θ => norm_nonneg _)
        · exact (integrable_exp_neg_mul_sq (b := 1 / (4 * b)) (by positivity)).const_mul _
            |>.congr (Eventually.of_forall fun θ => by simp only; congr 2; field_simp)
        · refine Eventually.of_forall fun θ => ?_
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (Real.exp_pos _)]
          have := norm_stableCF_le_one hα θ
          calc ‖stableCF α θ‖ * (Real.sqrt (Real.pi / b) * Real.exp (-θ ^ 2 / (4 * b)))
              ≤ 1 * (Real.sqrt (Real.pi / b) * Real.exp (-θ ^ 2 / (4 * b))) := by gcongr
            _ = _ := one_mul _
    _ = 1 := by rw [hgauss]; field_simp

/-- The stable density is integrable throughout the stable index range. -/
theorem integrable_stableDensity_of_index {θ : ℝ}
    (hθ : 1 < θ ∧ θ ≤ 2) :
    Integrable (stableDensity θ) := by
  have hnn := stableDensity_nonneg_of_index hθ
  have hcont := continuous_stableDensity hθ
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn)]
  set f : ℕ → ℝ → ENNReal := fun j x =>
    ENNReal.ofReal (stableDensity θ x * Real.exp (-(1 / ((j : ℝ) + 1)) * x ^ 2)) with hf
  have hmeas : ∀ j, AEMeasurable (f j) := fun j => by
    apply Measurable.aemeasurable
    apply ENNReal.measurable_ofReal.comp
    exact (hcont.mul (by fun_prop)).measurable
  have hmono : ∀ᵐ x, Monotone fun j => f j x := by
    refine Eventually.of_forall fun x j k hjk => ?_
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (hnn x)
    apply Real.exp_le_exp.2
    have : 1 / ((k : ℝ) + 1) ≤ 1 / ((j : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (j : ℝ) ≤ k := by exact_mod_cast hjk
      linarith
    nlinarith [sq_nonneg x]
  have hlim : ∀ᵐ x, Tendsto (fun j => f j x) atTop
      (𝓝 (ENNReal.ofReal (stableDensity θ x))) := by
    refine Eventually.of_forall fun x => ?_
    apply (ENNReal.continuous_ofReal.tendsto _).comp
    have h1 : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Tendsto (fun j : ℕ => Real.exp (-(1 / ((j : ℝ) + 1)) * x ^ 2)) atTop
        (𝓝 (Real.exp (-0 * x ^ 2))) :=
      ((Real.continuous_exp.tendsto _).comp ((h1.neg).mul_const _))
    rw [neg_zero, zero_mul, Real.exp_zero] at h2
    have := h2.const_mul (stableDensity θ x)
    rwa [mul_one] at this
  have hT := lintegral_tendsto_of_tendsto_of_monotone hmeas hmono hlim
  have hle : ∀ j, ∫⁻ x, f j x ≤ 1 := by
    intro j
    have hint : Integrable
        (fun x => stableDensity θ x * Real.exp (-(1 / ((j : ℝ) + 1)) * x ^ 2)) := by
      obtain ⟨M, -, hM⟩ := exists_stableDensity_le (α := θ)
      exact (integrable_exp_neg_mul_sq (b := 1 / ((j : ℝ) + 1)) (by positivity)).bdd_mul
        hcont.aestronglyMeasurable (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]; exact hM x)
    rw [hf, ← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun x => mul_nonneg (hnn x) (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_one.2 (integral_stableDensity_mul_gaussian_le hθ (by positivity))
  exact lt_of_le_of_lt (le_of_tendsto' hT hle) ENNReal.one_lt_top

/-- The inverse-Fourier integral of `stableCF` is real: its complex integral equals the coercion of
its real part. -/
lemma integral_stableCF_mul_cexp_real {α : ℝ} (hα : 1 < α ∧ α ≤ 2) (x : ℝ) :
    ((∫ θ : ℝ, stableCF α θ * cexp (-(θ * x * I))).re : ℂ) =
      ∫ θ : ℝ, stableCF α θ * cexp (-(θ * x * I)) := by
  rw [← Complex.conj_eq_iff_re, ← integral_conj]
  conv_rhs => rw [← integral_neg_eq_self]
  congr 1; funext θ
  rw [stableCF_neg (by linarith) θ, map_mul, ← Complex.exp_conj]
  congr 2
  simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

/-- The Fourier transform (mathlib normalization `𝓕 g(x) = ∫ e^{-2πiξx} g(ξ) dξ`) of the
rescaled characteristic function `ξ ↦ exp((-2πiξ)^α)` is `d_α`. -/
theorem fourier_stableCF_scaled {α : ℝ} (hα : 1 < α ∧ α ≤ 2) :
    𝓕 (fun ξ : ℝ => stableCF α (2 * Real.pi * ξ)) = fun x => (stableDensity α x : ℂ) := by
  funext x
  rw [Real.fourier_real_eq_integral_exp_smul]
  have e1 : ∀ ξ : ℝ, cexp (((-2 * Real.pi * ξ * x : ℝ) : ℂ) * I) •
      stableCF α (2 * Real.pi * ξ) =
      (fun θ : ℝ => stableCF α θ * cexp (-(θ * x * I))) (2 * Real.pi * ξ) := by
    intro ξ; simp only [smul_eq_mul]; rw [mul_comm]; congr 2; push_cast; ring
  simp_rw [e1]
  have h3 := Measure.integral_comp_mul_left
    (fun θ : ℝ => stableCF α θ * cexp (-(θ * x * I))) (2 * Real.pi)
  rw [h3, ← integral_stableCF_mul_cexp_real hα x, stableDensity,
    abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹), Complex.real_smul]
  push_cast; ring

/-- The measure with the stable density has the stable characteristic function. -/
theorem charFun_withDensity_stableDensity_of_index {θ : ℝ}
    (hθ : 1 < θ ∧ θ ≤ 2) (t : ℝ) :
    charFun
        (volume.withDensity
          fun x => ENNReal.ofReal (stableDensity θ x)) t =
      stableCF θ t := by
  have hnn := stableDensity_nonneg_of_index hθ
  set f : ℝ → ℂ := fun ξ => stableCF θ (2 * Real.pi * ξ) with hf
  have hfc : Continuous f := (continuous_stableCF (by linarith)).comp (by fun_prop)
  have hfi : Integrable f := (integrable_stableCF hθ).comp_mul_left' (by positivity)
  have hFf : 𝓕 f = fun x => (stableDensity θ x : ℂ) := fourier_stableCF_scaled hθ
  have hFi : Integrable (𝓕 f) := by
    rw [hFf]
    exact (integrable_stableDensity_of_index hθ).ofReal
  have hinv := hfc.fourierInv_fourier_eq hfi hFi
  rw [hFf] at hinv
  have h2 := congrFun hinv (t / (2 * Real.pi))
  rw [Real.fourierInv_eq'] at h2
  rw [charFun_apply_real, integral_withDensity_eq_integral_toReal_smul
    (f := fun x => ENNReal.ofReal (stableDensity θ x))
    (ENNReal.measurable_ofReal.comp (continuous_stableDensity hθ).measurable)
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  simp only [hf] at h2
  rw [show 2 * Real.pi * (t / (2 * Real.pi)) = t by field_simp] at h2
  rw [← h2]
  congr 1; funext v
  rw [ENNReal.toReal_ofReal (hnn v), Complex.real_smul, smul_eq_mul, mul_comm]
  congr 2
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast; field_simp

/-- A probability measure with the normalized stable Laplace transform has
the stable density. -/
theorem limitLaw_eq_withDensity_of_index {θ : ℝ}
    (hθ : 1 < θ ∧ θ ≤ 2) {ν : Measure ℝ}
    [IsProbabilityMeasure ν]
    (hL : ∀ lam : ℝ, 0 < lam →
      ∫ y, Real.exp (-lam * y) ∂ν = Real.exp (lam ^ θ)) :
    ν = volume.withDensity
      fun x => ENNReal.ofReal (stableDensity θ x) := by
  have : IsFiniteMeasure (volume.withDensity fun x => ENNReal.ofReal (stableDensity θ x)) :=
    isFiniteMeasure_withDensity_ofReal (integrable_stableDensity_of_index hθ).hasFiniteIntegral
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_eq_stableCF (by linarith) hL, charFun_withDensity_stableDensity_of_index hθ]

/-- The stable density has total integral one. -/
theorem integral_stableDensity_of_index {θ : ℝ}
    (hθ : 1 < θ ∧ θ ≤ 2) :
    ∫ x, stableDensity θ x = 1 := by
  obtain ⟨Q, hQ, -⟩ := exists_charFun_eq_stableCF hθ
  have h1 := limitLaw_eq_withDensity_of_index (ν := (Q : Measure ℝ)) hθ
    (fun lam hlam => (hQ lam hlam).2)
  have h2 : (volume.withDensity fun x => ENNReal.ofReal (stableDensity θ x)) Set.univ = 1 := by
    rw [← h1]
    exact measure_univ
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h2
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall (stableDensity_nonneg_of_index hθ))
    (continuous_stableDensity hθ).aestronglyMeasurable, h2, ENNReal.toReal_one]

end BGW.StableTrees.Scalar
