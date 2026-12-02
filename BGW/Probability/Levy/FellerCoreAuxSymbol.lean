/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.Levy.Convolution
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Fourier multipliers of the real Lévy semigroup -/

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff NNReal Topology FourierTransform SchwartzMap

namespace BGW.Probability.Levy.LevyFellerConstruction

private noncomputable def spectralJump (u y : ℝ) : ℂ :=
  Complex.exp (Complex.I * u * y) - 1 -
    Set.indicator (Icc (-1 : ℝ) 1) (fun z => Complex.I * u * z) y

private theorem measurable_spectralJump (u : ℝ) : Measurable (spectralJump u) := by
  unfold spectralJump
  exact (by fun_prop : Measurable (fun y : ℝ => Complex.exp (Complex.I * u * y) - 1)).sub
    (Measurable.indicator (by fun_prop) measurableSet_Icc)

private theorem norm_spectralJump_le (u y M : ℝ) (hu : |u| ≤ M) :
    ‖spectralJump u y‖ ≤ (2 + 3 * M ^ 2) * min 1 (y ^ 2) := by
  have hM : 0 ≤ M := (abs_nonneg u).trans hu
  have hexp : ‖Complex.exp (Complex.I * u * y)‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  have hsub : ‖Complex.exp (Complex.I * u * y) - 1‖ ≤ 2 := by
    simpa [hexp, one_add_one_eq_two] using norm_sub_le (Complex.exp (Complex.I * u * y)) (1 : ℂ)
  have hz : ‖Complex.I * (u : ℂ) * (y : ℂ)‖ = |u| * |y| := by
    simp
  by_cases hy : y ∈ Icc (-1 : ℝ) 1
  · have hys : y ^ 2 ≤ 1 := by
      nlinarith [hy.1, hy.2, mul_nonneg (show 0 ≤ y + 1 by linarith [hy.1])
        (show 0 ≤ 1 - y by linarith [hy.2])]
    have hnormsq : ‖Complex.I * (u : ℂ) * y‖ ^ 2 ≤ M ^ 2 * y ^ 2 := by
      rw [hz, mul_pow, sq_abs y]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg u) hu 2) (sq_nonneg y)
    rw [spectralJump, indicator_of_mem hy, min_eq_right hys]
    by_cases hsmall : ‖Complex.I * (u : ℂ) * y‖ ≤ 1
    · exact (Complex.norm_exp_sub_one_sub_id_le hsmall).trans (hnormsq.trans (by nlinarith))
    · have hlarge : 1 ≤ ‖Complex.I * (u : ℂ) * y‖ := (le_of_not_ge hsmall)
      calc
        _ ≤ ‖Complex.exp (Complex.I * u * y) - 1‖ + ‖Complex.I * (u : ℂ) * y‖ :=
          norm_sub_le _ _
        _ ≤ 3 * ‖Complex.I * (u : ℂ) * y‖ ^ 2 := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hlarge) (norm_nonneg
            (Complex.I * (u : ℂ) * (y : ℂ)))]
        _ ≤ _ := by nlinarith
  · have hyabs : 1 ≤ |y| := by
      by_contra! h
      exact hy ⟨by linarith [(abs_lt.mp h).1], (abs_lt.mp h).2.le⟩
    have hys : 1 ≤ y ^ 2 := by nlinarith [sq_abs y]
    rw [spectralJump, indicator_of_notMem hy, sub_zero, min_eq_left hys, mul_one]
    exact hsub.trans (by nlinarith [sq_nonneg M])

private theorem integrable_spectralJump {πμ : Measure ℝ}
    (hπμ : Integrable (fun y : ℝ => min 1 (y ^ 2)) πμ) (u : ℝ) :
    Integrable (spectralJump u) πμ :=
  (hπμ.const_mul (2 + 3 * |u| ^ 2)).mono' (measurable_spectralJump u).aestronglyMeasurable
    (ae_of_all _ fun y => norm_spectralJump_le u y |u| le_rfl)


private theorem sigmaFinite_jumpMeasure (data : RealLevyTriple)
    (hd : IsValidRealLevyTriple data) : SigmaFinite data.Pi := by
  obtain ⟨s, hs, hzero, hfinite⟩ :=
    hd.2.2.2.aefinStronglyMeasurable.exists_set_sigmaFinite
  have hs_ae : ∀ᵐ y ∂data.Pi, y ∈ s := by
    rw [Filter.EventuallyEq, ae_restrict_iff' hs.compl] at hzero
    have hne : ∀ᵐ y ∂data.Pi, y ≠ 0 := by
      rw [ae_iff]
      simpa using hd.1
    filter_upwards [hzero, hne] with y hy hn
    by_contra hys
    exact (ne_of_gt (lt_min zero_lt_one (sq_pos_of_ne_zero hn))) (hy hys)
  rwa [Measure.restrict_eq_self_of_ae_mem hs_ae] at hfinite

private theorem measurable_levyExponent (data : RealLevyTriple) [SFinite data.Pi] :
    Measurable (levyExponent data) := by
  have hj : Measurable (fun p : ℝ × ℝ => spectralJump p.1 p.2) := by
    unfold spectralJump
    refine (by fun_prop : Measurable (fun p : ℝ × ℝ =>
      Complex.exp (Complex.I * p.1 * p.2) - 1)).sub ?_
    change Measurable ((Prod.snd ⁻¹' Icc (-1 : ℝ) 1).indicator
      (fun p : ℝ × ℝ => Complex.I * p.1 * p.2))
    exact Measurable.indicator (by fun_prop) (measurable_snd measurableSet_Icc)
  have h : Measurable (fun u : ℝ => ∫ y, spectralJump u y ∂data.Pi) :=
    (hj.stronglyMeasurable.integral_prod_right').measurable
  exact (by fun_prop : Measurable (fun u : ℝ =>
    -((1 / 2 : ℂ) * (data.σ : ℝ) ^ 2 * (u : ℂ) ^ 2) + Complex.I * data.b * u)).add h

private theorem norm_levyExponent_le (data : RealLevyTriple) (hd : IsValidRealLevyTriple data)
    (u : ℝ) :
    ‖levyExponent data u‖ ≤
      (data.σ ^ 2 / 2 : ℝ) * u ^ 2 + |data.b| * |u| +
        (2 + 3 * u ^ 2) * ∫ y, min 1 (y ^ 2) ∂data.Pi := by
  have hj := integrable_spectralJump hd.2.2.2 u
  have hb : (∫ y, ‖spectralJump u y‖ ∂data.Pi) ≤
      (2 + 3 * u ^ 2) * ∫ y, min 1 (y ^ 2) ∂data.Pi := by
    rw [← integral_const_mul]
    exact integral_mono hj.norm (hd.2.2.2.const_mul _) fun y => by
      simpa only [sq_abs] using norm_spectralJump_le u y |u| le_rfl
  calc
    ‖levyExponent data u‖ ≤
        ‖-((1 / 2 : ℂ) * (data.σ : ℝ) ^ 2 * (u : ℂ) ^ 2)‖ +
          ‖Complex.I * data.b * u‖ + ‖∫ y, spectralJump u y ∂data.Pi‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by
      have hhalf : ‖(2 : ℂ)⁻¹‖ = 2⁻¹ := by
        rw [norm_inv, show ‖(2 : ℂ)‖ = 2 by exact Complex.norm_ofNat 2]
      simp only [div_eq_mul_inv, norm_neg, norm_mul, norm_pow, hhalf,
        Complex.norm_real, Complex.norm_I, Real.norm_eq_abs, abs_of_nonneg data.σ.coe_nonneg,
        sq_abs, one_mul]
      linarith [(norm_integral_le_integral_norm (fun y => spectralJump u y)).trans hb]

private noncomputable def timeMultiplier (z : ℂ) (t : ℝ) : ℂ :=
  t⁻¹ • (Complex.exp ((t : ℂ) * z) - 1)

private theorem hasDerivAt_timeExp (z : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * z))
      (Complex.exp ((t : ℂ) * z) * z) t := by
  have h : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := by
    exact Complex.ofRealCLM.hasDerivAt
  simpa only [one_mul] using (h.mul_const z).cexp

private theorem tendsto_timeMultiplier (z : ℂ) :
    Tendsto (timeMultiplier z) (𝓝[>] 0) (𝓝 z) := by
  have h := (hasDerivAt_timeExp z 0).tendsto_slope_zero_right
  simp only [zero_add, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at h
  exact h

private theorem norm_timeMultiplier_le (z : ℂ) (hz : z.re ≤ 0) {t : ℝ} (ht : 0 < t) :
    ‖timeMultiplier z t‖ ≤ ‖z‖ := by
  have hb := norm_image_sub_le_of_norm_deriv_le_segment'
    (a := 0) (b := t) (fun x _ => (hasDerivAt_timeExp z x).hasDerivWithinAt)
    (C := ‖z‖) (fun x hx => by
      rw [norm_mul, Complex.norm_exp, Complex.mul_re]
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonneg_of_nonpos hx.1 hz))) t ⟨ht.le, le_rfl⟩
  simp only [timeMultiplier, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht]
  apply (inv_mul_le_iff₀ ht).2
  simpa only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, sub_zero, mul_comm t ‖z‖]
    using hb

private theorem levyExponent_re_nonpos (data : RealLevyTriple) {ν : ℝ≥0 → ProbabilityMeasure ℝ}
    (hexp : HasLevyExponent data ν) (u : ℝ) : (levyExponent data u).re ≤ 0 := by
  have h := norm_charFun_le_one (μ := (ν 1 : Measure ℝ)) u
  rw [hexp 1 u, NNReal.coe_one, Complex.ofReal_one, one_mul, Complex.norm_exp] at h
  exact Real.exp_le_one_iff.mp h

end BGW.Probability.Levy.LevyFellerConstruction
