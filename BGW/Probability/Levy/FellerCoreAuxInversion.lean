/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.Levy.FellerCoreAuxSymbol
import BGW.Probability.Feller.Basic

/-! # Fourier inversion on compactly supported smooth tests -/

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff NNReal Topology FourierTransform SchwartzMap ZeroAtInfty LineDeriv

namespace BGW.Probability.Levy.LevyFellerConstruction

open BGW.Probability.Feller

private noncomputable def frequency (w : ℝ) : ℝ := 2 * Real.pi * w

private noncomputable def wave (x w : ℝ) : ℂ :=
  Complex.exp (Complex.I * frequency w * x)

private theorem continuous_wave (x : ℝ) : Continuous (wave x) := by
  unfold wave frequency
  fun_prop

private theorem norm_wave (x w : ℝ) : ‖wave x w‖ = 1 := by
  simp [wave, Complex.norm_exp]

private theorem wave_add (x y w : ℝ) : wave (x + y) w = wave x w * wave y w := by
  simp [wave, Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem inverse_apply (F : 𝓢(ℝ, ℂ)) (x : ℝ) :
    (𝓕⁻ F) x = ∫ w, wave x w * F w := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg,
    Real.fourier_real_eq_integral_exp_smul]
  congr 1
  funext w
  rw [smul_eq_mul, wave, frequency]
  congr 2
  push_cast
  ring

private theorem lineDeriv_one (F : 𝓢(ℝ, ℂ)) (x : ℝ) : ∂_{(1 : ℝ)} F x = deriv F x := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv]

private noncomputable def frequencyMul (F : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  (2 * (Real.pi : ℂ) * Complex.I) • SchwartzMap.smulLeftCLM ℂ (fun w : ℝ => w) F

private theorem frequencyMul_apply (F : 𝓢(ℝ, ℂ)) (w : ℝ) :
    frequencyMul F w = Complex.I * frequency w * F w := by
  unfold frequencyMul frequency
  have h : (fun w : ℝ => w).HasTemperateGrowth := by fun_prop
  rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply h]
  rw [smul_eq_mul, Complex.real_smul]
  push_cast
  ring

private theorem inverse_frequencyMul (F : 𝓢(ℝ, ℂ)) :
    𝓕⁻ (frequencyMul F) = SchwartzMap.derivCLM ℂ ℂ (𝓕⁻ F) := by
  have hl : (inner ℝ · (1 : ℝ)) = fun w : ℝ => w := by ext w; simp
  ext x
  rw [SchwartzMap.derivCLM_apply, ← lineDeriv_one, SchwartzMap.lineDerivOp_fourierInv_eq, hl]
  rfl

private noncomputable def complexTest {f : ℝ → ℝ} (hs : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : 𝓢(ℝ, ℂ) :=
  (hc.comp_left (g := Complex.ofReal) Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hs)

private theorem derivative_complexTest {f : ℝ → ℝ} (hs : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) :
    ⇑(SchwartzMap.derivCLM ℂ ℂ (complexTest hs hc)) =
      fun x => ((deriv f x : ℝ) : ℂ) := by
  funext x
  rw [SchwartzMap.derivCLM_apply]
  exact (((hs.differentiable (by simp) x).hasDerivAt).ofReal_comp).deriv

private theorem inverse_test {f : ℝ → ℝ} (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (x : ℝ) : (f x : ℂ) = ∫ w, wave x w * (𝓕 (complexTest hs hc)) w := by
  rw [← inverse_apply, FourierTransform.fourierInv_fourier_eq]
  rfl

private theorem inverse_test_deriv {f : ℝ → ℝ} (hs : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (x : ℝ) :
    ((deriv f x : ℝ) : ℂ) = ∫ w, wave x w * frequencyMul (𝓕 (complexTest hs hc)) w := by
  rw [← inverse_apply, inverse_frequencyMul, FourierTransform.fourierInv_fourier_eq]
  exact (congrFun (derivative_complexTest hs hc) x).symm

private theorem inverse_test_secondDeriv {f : ℝ → ℝ} (hs : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (x : ℝ) :
    ((deriv (deriv f) x : ℝ) : ℂ) =
      ∫ w, wave x w * frequencyMul (frequencyMul (𝓕 (complexTest hs hc))) w := by
  rw [← inverse_apply, inverse_frequencyMul, inverse_frequencyMul,
    FourierTransform.fourierInv_fourier_eq, SchwartzMap.derivCLM_apply,
    derivative_complexTest hs hc]
  have hd : Differentiable ℝ (deriv f) :=
    (contDiff_succ_iff_deriv.mp (hs.of_le (show (1 + 1 : WithTop ℕ∞) ≤ ∞ by simp))).2.2
      |>.differentiable one_ne_zero
  exact ((hd x).hasDerivAt.ofReal_comp).deriv.symm

private theorem integrable_wave_mul (F : 𝓢(ℝ, ℂ)) (x : ℝ) :
    Integrable (fun w => wave x w * F w) :=
  F.integrable.norm.mono' ((continuous_wave x).mul F.continuous).aestronglyMeasurable
    (ae_of_all _ fun w => by simp [norm_wave])

private theorem integrable_quadraticWeight (F : 𝓢(ℝ, ℂ)) (a b c : ℝ) :
    Integrable (fun w => (a + b * |frequency w| + c * (frequency w) ^ 2) * ‖F w‖) := by
  have h0 := (F.integrable (μ := volume)).norm
  have h1 := F.integrable_pow_mul volume 1
  have h2 := F.integrable_pow_mul volume 2
  have H := ((h0.const_mul a).add
    (h1.const_mul (b * |2 * Real.pi|))).add (h2.const_mul (c * (2 * Real.pi) ^ 2))
  refine H.congr (ae_of_all _ fun w => ?_)
  simp only [Pi.add_apply, frequency, abs_mul, Real.norm_eq_abs, mul_pow, sq_abs, pow_one]
  ring

private theorem integrable_frequencyExponent (F : 𝓢(ℝ, ℂ)) (data : RealLevyTriple)
    (hd : IsValidRealLevyTriple data) [SFinite data.Pi] :
    Integrable (fun w => ‖levyExponent data (frequency w)‖ * ‖F w‖) := by
  let J := ∫ y, min 1 (y ^ 2) ∂data.Pi
  refine (integrable_quadraticWeight F (2 * J) |data.b| (data.σ ^ 2 / 2 + 3 * J)).mono'
    (((measurable_levyExponent data).comp (by unfold frequency; fun_prop)).norm.mul
      F.continuous.norm.measurable).aestronglyMeasurable ?_
  filter_upwards [] with w
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  convert norm_levyExponent_le data hd (frequency w) using 1
  ring

private theorem expectation_wave (ν : ℝ≥0 → ProbabilityMeasure ℝ)
    (t : ℝ≥0) (u : ℝ) :
    ∫ y, Complex.exp (Complex.I * u * y) ∂(ν t : Measure ℝ) =
      charFun (ν t : Measure ℝ) u := by
  rw [charFun_apply_real]
  congr 1
  funext y
  congr 1
  ring

private theorem inverse_convolution (ν : ℝ≥0 → ProbabilityMeasure ℝ)
    (t : ℝ≥0) {f : ℝ → ℝ} (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (x : ℝ) :
    ((∫ y, f (x + y) ∂(ν t : Measure ℝ) : ℝ) : ℂ) =
      ∫ w, wave x w * (𝓕 (complexTest hs hc)) w * charFun (ν t : Measure ℝ) (frequency w) := by
  let F := 𝓕 (complexTest hs hc)
  have hfm : Integrable (fun p : ℝ × ℝ => wave (x + p.1) p.2 * F p.2)
      ((ν t : Measure ℝ).prod volume) := by
    refine ((integrable_const (1 : ℝ)).mul_prod F.integrable.norm).mono' ?_ ?_
    · have h : Continuous (fun p : ℝ × ℝ => wave (x + p.1) p.2 * F p.2) := by
        unfold wave frequency
        fun_prop
      exact h.aestronglyMeasurable
    · exact ae_of_all _ (fun p => by simp [norm_wave])
  rw [← integral_complex_ofReal (f := fun y => f (x + y))]
  simp_rw [inverse_test hs hc]
  change (∫ y, (∫ w, wave (x + y) w * F w) ∂(ν t : Measure ℝ)) = _
  rw [integral_integral_swap hfm]
  congr 1
  funext w
  simp_rw [wave_add, mul_right_comm (wave x w) _ (F w), integral_const_mul]
  change wave x w * F w *
    (∫ y : ℝ, Complex.exp (Complex.I * frequency w * y) ∂(ν t : Measure ℝ)) =
      wave x w * F w * charFun (ν t : Measure ℝ) (frequency w)
  rw [expectation_wave]

end BGW.Probability.Levy.LevyFellerConstruction
