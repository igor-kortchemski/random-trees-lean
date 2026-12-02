/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.Levy.FellerCoreAuxInversion
import all BGW.Probability.Levy.FellerCoreAuxGenerator

/-! # Uniform generator derivative on compactly supported smooth tests -/

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff NNReal Topology FourierTransform SchwartzMap ZeroAtInfty

namespace BGW.Probability.Levy.LevyFellerConstruction

open BGW.Probability.Feller

private theorem integrable_jumpSpectrum (data : RealLevyTriple)
    (hd : IsValidRealLevyTriple data) (F : 𝓢(ℝ, ℂ)) (x : ℝ) :
    Integrable (fun p : ℝ × ℝ => wave x p.1 * F p.1 * spectralJump (frequency p.1) p.2)
      (volume.prod data.Pi) := by
  refine ((integrable_quadraticWeight F 2 0 3).mul_prod hd.2.2.2).mono' ?_ ?_
  · have hj : Measurable (fun p : ℝ × ℝ => spectralJump (frequency p.1) p.2) := by
      unfold spectralJump frequency
      refine (by fun_prop : Measurable (fun p : ℝ × ℝ =>
        Complex.exp (Complex.I * (2 * Real.pi * p.1 : ℝ) * p.2) - 1)).sub ?_
      change Measurable ((Prod.snd ⁻¹' Icc (-1 : ℝ) 1).indicator
        (fun p : ℝ × ℝ => Complex.I * (2 * Real.pi * p.1 : ℝ) * p.2))
      exact Measurable.indicator (by fun_prop) (measurable_snd measurableSet_Icc)
    exact (((continuous_wave x).mul F.continuous).measurable.comp measurable_fst |>.mul
      hj).aestronglyMeasurable
  · filter_upwards [] with p
    simp only [norm_mul, norm_wave, one_mul, zero_mul, add_zero]
    calc
      _ ≤ ‖F p.1‖ * ((2 + 3 * |frequency p.1| ^ 2) * min 1 (p.2 ^ 2)) :=
        mul_le_mul_of_nonneg_left (norm_spectralJump_le _ _ _ le_rfl) (norm_nonneg _)
      _ = _ := by rw [sq_abs]; ring

private theorem inverse_jumpIntegrand {f : ℝ → ℝ} (hs : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (x y : ℝ) :
    (jumpIntegrand f x y : ℂ) =
      ∫ w, wave x w * (𝓕 (complexTest hs hc)) w * spectralJump (frequency w) y := by
  let F := 𝓕 (complexTest hs hc)
  have H₁ := integrable_wave_mul F (x + y)
  have H₂ := integrable_wave_mul F x
  have H₃ := (integrable_wave_mul (frequencyMul F) x).mul_const (y : ℂ)
  by_cases hy : y ∈ Icc (-1 : ℝ) 1
  · rw [jumpIntegrand, Set.indicator_of_mem hy]
    unfold spectralJump
    simp only [Set.indicator_of_mem hy, Complex.ofReal_sub, Complex.ofReal_mul]
    rw [inverse_test hs hc (x + y), inverse_test hs hc x, inverse_test_deriv hs hc x,
      ← integral_mul_const, ← integral_sub H₁ H₂]
    have H₄ : Integrable (fun w => wave (x + y) w * F w - wave x w * F w) := H₁.sub H₂
    erw [← integral_sub H₄ H₃]
    apply integral_congr_ae
    filter_upwards [] with w
    rw [frequencyMul_apply, wave_add]
    change _ = wave x w * F w * (wave y w - 1 - Complex.I * frequency w * y)
    ring
  · simp only [jumpIntegrand, spectralJump, Set.indicator_of_notMem hy, sub_zero,
      Complex.ofReal_sub]
    rw [inverse_test hs hc (x + y), inverse_test hs hc x, ← integral_sub H₁ H₂]
    apply integral_congr_ae
    filter_upwards [] with w
    rw [wave_add]
    change _ = wave x w * F w * (wave y w - 1)
    ring

private theorem inverse_generator (data : RealLevyTriple) (hd : IsValidRealLevyTriple data)
    [SFinite data.Pi] {f : ℝ → ℝ} (hs : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (x : ℝ) :
    (generatorValue data f x : ℂ) =
      ∫ w, wave x w * (𝓕 (complexTest hs hc)) w * levyExponent data (frequency w) := by
  let F := 𝓕 (complexTest hs hc)
  have hJ := integrable_jumpSpectrum data hd F x
  have hJ' : Integrable (fun w => ∫ y, wave x w * F w *
      spectralJump (frequency w) y ∂data.Pi) := hJ.integral_prod_left
  have hG := (integrable_wave_mul (frequencyMul (frequencyMul F)) x).const_mul
    ((1 / 2 : ℂ) * (data.σ : ℝ) ^ 2)
  have hB := (integrable_wave_mul (frequencyMul F) x).const_mul (data.b : ℂ)
  simp only [generatorValue, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_div, Complex.ofReal_one]
  rw [inverse_test_secondDeriv hs hc x, inverse_test_deriv hs hc x,
    ← integral_complex_ofReal (f := jumpIntegrand f x)]
  simp_rw [inverse_jumpIntegrand hs hc]
  change _ + (∫ y, (∫ w, wave x w * F w * spectralJump (frequency w) y) ∂data.Pi) = _
  rw [← integral_integral_swap hJ, ← integral_const_mul, ← integral_const_mul]
  erw [← integral_add hG hB, ← integral_add (hG.add hB) hJ']
  apply integral_congr_ae
  filter_upwards [] with w
  simp only [Pi.add_apply, frequencyMul_apply, integral_const_mul]
  change _ = wave x w * F w *
    (-((1 / 2 : ℂ) * (data.σ : ℝ) ^ 2 * (frequency w : ℂ) ^ 2) +
      Complex.I * data.b * frequency w + ∫ y, spectralJump (frequency w) y ∂data.Pi)
  linear_combination ((1 / 2 : ℂ) * (data.σ : ℝ) ^ 2 * (frequency w : ℂ) ^ 2 *
    wave x w * F w) * Complex.I_sq

private theorem measurable_timeMultiplier {ψ : ℝ → ℂ} (hψ : Measurable ψ) (h : ℝ) :
    Measurable (fun w => timeMultiplier (ψ w) h) := by
  unfold timeMultiplier
  exact ((hψ.const_mul (h : ℂ)).cexp.sub (measurable_const (a := (1 : ℂ)))).const_smul h⁻¹

private theorem integrable_frequencyTime (data : RealLevyTriple)
    (hd : IsValidRealLevyTriple data) [SFinite data.Pi] (F : 𝓢(ℝ, ℂ))
    (ν : ℝ≥0 → ProbabilityMeasure ℝ) (hexp : HasLevyExponent data ν)
    {h : ℝ} (hh : 0 < h) :
    Integrable (fun w => ‖timeMultiplier (levyExponent data (frequency w)) h‖ * ‖F w‖) := by
  refine (integrable_frequencyExponent F data hd).mono' ?_ ?_
  · have hΨ := (measurable_levyExponent data).comp
      (show Measurable frequency by unfold frequency; fun_prop)
    exact ((measurable_timeMultiplier hΨ h).norm.mul
      F.continuous.norm.measurable).aestronglyMeasurable
  · filter_upwards [] with w
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right
      (norm_timeMultiplier_le _ (levyExponent_re_nonpos data hexp _) hh) (norm_nonneg _)

private theorem norm_error_integral_tendsto (data : RealLevyTriple)
    (hd : IsValidRealLevyTriple data) [SFinite data.Pi] (F : 𝓢(ℝ, ℂ))
    (ν : ℝ≥0 → ProbabilityMeasure ℝ) (hexp : HasLevyExponent data ν) :
    Tendsto (fun h : ℝ => ∫ w,
      ‖timeMultiplier (levyExponent data (frequency w)) h - levyExponent data (frequency w)‖ *
        ‖F w‖) (𝓝[>] 0) (𝓝 0) := by
  have hΨ := (measurable_levyExponent data).comp
    (show Measurable frequency by unfold frequency; fun_prop)
  conv =>
    arg 3
    rw [← integral_zero (μ := volume) ℝ ℝ]
  apply tendsto_integral_filter_of_dominated_convergence
    (fun w => 2 * (‖levyExponent data (frequency w)‖ * ‖F w‖))
  · exact Eventually.of_forall fun h =>
      (((measurable_timeMultiplier hΨ h).sub hΨ).norm.mul
        F.continuous.norm.measurable).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact ae_of_all _ (fun w => by
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact (norm_sub_le _ _).trans (by
        rw [two_mul]
        exact add_le_add (norm_timeMultiplier_le _ (levyExponent_re_nonpos data hexp _) hh)
          le_rfl))
  · exact (integrable_frequencyExponent F data hd).const_mul _
  · filter_upwards [] with w
    have h := ((tendsto_timeMultiplier (levyExponent data (frequency w))).sub_const
      (levyExponent data (frequency w))).norm.mul_const ‖F w‖
    simpa using h

private theorem integrable_wave_multiplier (F : 𝓢(ℝ, ℂ)) (x : ℝ) {m : ℝ → ℂ}
    (hm : Measurable m) (hi : Integrable (fun w => ‖m w‖ * ‖F w‖)) :
    Integrable (fun w => wave x w * F w * m w) :=
  hi.mono' (((continuous_wave x).mul F.continuous).measurable.mul hm).aestronglyMeasurable
    (ae_of_all _ fun w => by simp [norm_wave, mul_comm])

private theorem generator_derivative (data : RealLevyTriple) (hd : IsValidRealLevyTriple data)
    (ν : ℝ≥0 → ProbabilityMeasure ℝ) (hexp : HasLevyExponent data ν)
    (S : C0FellerSemigroup ℝ)
    (hop : ∀ t f x, S.op t f x = ∫ y, f (x + y) ∂(ν t : Measure ℝ))
    {f g : C₀(ℝ, ℝ)} (hs : ContDiff ℝ ∞ (f : ℝ → ℝ)) (hc : HasCompactSupport f)
    (hg : ∀ x, g x = generatorValue data f x) :
    Tendsto (fun h : ℝ => h⁻¹ • (S.op h.toNNReal f - f)) (𝓝[>] 0) (𝓝 g) := by
  let _ : SigmaFinite data.Pi := sigmaFinite_jumpMeasure data hd
  let F := 𝓕 (complexTest hs hc)
  let Ψ := fun w => levyExponent data (frequency w)
  have hΨ : Measurable Ψ := (measurable_levyExponent data).comp
    (show Measurable frequency by unfold frequency; fun_prop)
  have hi := integrable_frequencyExponent F data hd
  have hx (h x : ℝ) (hh : 0 < h) :
      ((h⁻¹ • (S.op h.toNNReal f - f) - g : C₀(ℝ, ℝ)) x : ℂ) =
        ∫ w, wave x w * F w * (timeMultiplier (Ψ w) h - Ψ w) := by
    simp only [ZeroAtInftyContinuousMap.sub_apply, ZeroAtInftyContinuousMap.smul_apply,
      smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_inv]
    rw [hop, hg, inverse_convolution ν h.toNNReal hs hc x, inverse_test hs hc x,
      inverse_generator data hd hs hc x]
    have heq (w : ℝ) : charFun (ν h.toNNReal : Measure ℝ) (frequency w) =
        Complex.exp ((h : ℂ) * Ψ w) := by
      rw [hexp, Real.coe_toNNReal _ hh.le]
    simp_rw [heq]
    have hF := integrable_wave_mul F x
    have he : Integrable (fun w => wave x w * F w * Complex.exp ((h : ℂ) * Ψ w)) := by
      refine hF.norm.mono' (hF.aestronglyMeasurable.mul (hΨ.const_mul _).cexp.aestronglyMeasurable)
        (ae_of_all _ fun w => ?_)
      rw [norm_mul, ← heq]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_charFun_le_one _)
    have he' : Integrable (fun w => (h : ℂ)⁻¹ *
        (wave x w * F w * Complex.exp ((h : ℂ) * Ψ w) - wave x w * F w)) := by
      simpa only [Pi.sub_apply] using (he.sub hF).const_mul (h : ℂ)⁻¹
    rw [← integral_sub he hF, ← integral_const_mul,
      ← integral_sub he' (integrable_wave_multiplier F x hΨ hi)]
    apply integral_congr_ae
    filter_upwards [] with w
    rw [timeMultiplier, Complex.real_smul, Complex.ofReal_inv]
    ring
  apply tendsto_iff_norm_sub_tendsto_zero.2
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (norm_error_integral_tendsto data hd F ν hexp)
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  apply BoundedContinuousFunction.norm_le_of_nonempty.2
  intro x
  have hm : Measurable (fun w => timeMultiplier (Ψ w) h) :=
    measurable_timeMultiplier hΨ h
  have hib : Integrable (fun w => ‖timeMultiplier (Ψ w) h - Ψ w‖ * ‖F w‖) := by
    refine ((integrable_frequencyTime data hd F ν hexp hh).add hi).mono'
      (((hm.sub hΨ).norm.mul F.continuous.norm.measurable).aestronglyMeasurable)
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), Pi.add_apply, ← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
  change ‖(h⁻¹ • (S.op h.toNNReal f - f) - g : C₀(ℝ, ℝ)) x‖ ≤ _
  rw [← Complex.norm_real, hx h x hh]
  exact norm_integral_le_of_norm_le hib (ae_of_all _ fun w => by
    simp [norm_wave, mul_comm, Ψ])

end BGW.Probability.Levy.LevyFellerConstruction
