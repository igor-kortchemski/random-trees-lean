/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import all BGW.Probability.KeyRenewalAuxEquation
import all BGW.Probability.KeyRenewalAuxLimit
import all BGW.Probability.KeyRenewalAuxMeasure

/-! # Convergence for compactly supported Lipschitz test functions -/

open Filter Set MeasureTheory Topology
open scoped ENNReal MeasureTheory NNReal

namespace BGW.Probability.KeyRenewalAuxSmooth

open KeyRenewalAuxMeasure KeyRenewalAuxEquation KeyRenewalAuxLimit

attribute [local instance] convPowProbability

private theorem integrate_eq_setIntegral {U : Measure ℝ} {g : ℝ → ℝ} {s : Set ℝ}
    (hs : MeasurableSet s) (hg : ∀ x ∉ s, g x = 0) :
    (∫ x, g x ∂U) = ∫ x in s, g x ∂U := by
  rw [← integral_indicator hs]
  exact integral_congr_ae (ae_of_all _ fun x => by by_cases hx : x ∈ s <;> simp [hx, hg])

private theorem smooth_bound (U : Measure ℝ) (a b : ℝ) (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (hU : ∀ t, U (Icc (t - b) (t - a)) ≤ C)
    (f : ℝ → ℝ) {K : ℝ≥0} (hf : LipschitzWith K f)
    (hfs : ∀ x ∉ Icc a b, f x = 0) (M : ℝ) (hM : 0 ≤ M) (hfb : ∀ x, |f x| ≤ M) :
    (∀ t, Integrable (fun u => f (t - u)) U) ∧
      (∀ t, |∫ u, f (t - u) ∂U| ≤ C.toReal * M) ∧
      LipschitzWith ⟨(2 * C.toReal) * K, by positivity⟩ (fun t => ∫ u, f (t - u) ∂U) := by
  let s (t : ℝ) := Icc (t - b) (t - a)
  have hsm (t : ℝ) : MeasurableSet (s t) := measurableSet_Icc
  have hs (t : ℝ) : U (s t) < ⊤ := (hU t).trans_lt (lt_top_iff_ne_top.mpr hC)
  have hz (t u : ℝ) (hu : u ∉ s t) : f (t - u) = 0 := by
    apply hfs
    intro h
    apply hu
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  have hI (t : ℝ) : Integrable (fun u => f (t - u)) U := by
    have heq : (s t).indicator (fun u => f (t - u)) = fun u => f (t - u) := by
      funext u
      by_cases hu : u ∈ s t <;> simp [hu, hz]
    rw [← heq, integrable_indicator_iff (hsm t)]
    exact IntegrableOn.of_bound (hs t)
      (hf.continuous.measurable.comp (by fun_prop)).aestronglyMeasurable M
      (ae_of_all _ fun u => hfb _)
  refine ⟨hI, fun t => ?_, ?_⟩
  · rw [integrate_eq_setIntegral (hsm t) (hz t), ← Real.norm_eq_abs]
    rw [mul_comm C.toReal M]
    exact (norm_setIntegral_le_of_norm_le_const (hs t) (fun u _ => hfb (t - u))).trans
      (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hC (hU t)) hM)
  · apply LipschitzWith.of_dist_le_mul
    intro t v
    rw [dist_eq_norm, ← integral_sub (hI t) (hI v)]
    have hsub (u : ℝ) (hu : u ∉ s t ∪ s v) : f (t - u) - f (v - u) = 0 := by
      rw [hz t u (fun h => hu (Or.inl h)), hz v u (fun h => hu (Or.inr h)), sub_zero]
    rw [integrate_eq_setIntegral ((hsm t).union (hsm v)) hsub]
    have hμ : U (s t ∪ s v) ≤ C + C :=
      (measure_union_le _ _).trans (add_le_add (hU t) (hU v))
    have hCt : C + C ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hC, hC⟩
    have hnorm (u : ℝ) : ‖f (t - u) - f (v - u)‖ ≤ (K : ℝ) * dist t v := by
      have h := hf.dist_le_mul (t - u) (v - u)
      simpa only [Real.dist_eq, sub_sub_sub_cancel_right, Real.norm_eq_abs] using h
    calc
      _ ≤ ((K : ℝ) * dist t v) * U.real (s t ∪ s v) :=
        norm_setIntegral_le_of_norm_le_const (hμ.trans_lt (lt_top_iff_ne_top.mpr hCt))
          (fun u _ => hnorm u)
      _ ≤ ((K : ℝ) * dist t v) * (C.toReal + C.toReal) := by
        rw [← ENNReal.toReal_add hC hC]
        exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hCt hμ) (by positivity)
      _ = _ := by change _ = ((2 * C.toReal) * K) * dist t v; ring

private theorem lintegral_convolution_comm {f g : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (x : ℝ) :
    (∫⁻ y, f (x - y) * g y) = ∫⁻ y, f y * g (x - y) := by
  have hneg : MeasurePreserving (fun y : ℝ => -y) volume volume := by
    refine ⟨measurable_neg, ?_⟩
    rw [show (fun y : ℝ => -y) = fun y => -1 * y by ext y; ring,
      Real.map_volume_mul_left (by norm_num : (-1 : ℝ) ≠ 0)]
    simp
  have h : MeasurePreserving (fun y : ℝ => x - y) volume volume := by
    simpa only [Function.comp_def, sub_eq_add_neg] using
      (measurePreserving_add_left volume x).comp hneg
  have hm : Measurable (fun y => f y * g (x - y)) := by fun_prop
  simpa only [sub_sub_cancel] using h.lintegral_comp hm

private theorem smoothed_residual_identity (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Ioi 0)ᶜ = 0) (φ : ℝ → ℝ≥0∞) (hφ : Measurable φ) (t : ℝ) :
    (∫⁻ y, (∫⁻ u, φ (t - y - u) ∂Measure.sum (convPow ν)) * residualTail ν y) =
      ∫⁻ y, φ y * (if 0 ≤ t - y then 1 else 0) := by
  let U := Measure.sum (convPow ν)
  have hRm := residualTail_measurable ν
  calc
    _ = ∫⁻ y, ∫⁻ u, φ (t - y - u) * residualTail ν y ∂U := by
      apply lintegral_congr
      intro y
      rw [lintegral_mul_const _ (by fun_prop)]
    _ = ∫⁻ u, ∫⁻ y, φ (t - y - u) * residualTail ν y ∂volume ∂U := by
      exact lintegral_lintegral_swap (μ := volume) (ν := U)
        (f := fun y u => φ (t - y - u) * residualTail ν y)
        (show Measurable (fun p : ℝ × ℝ =>
          φ (t - p.1 - p.2) * residualTail ν p.1) by fun_prop).aemeasurable
    _ = ∫⁻ u, ∫⁻ y, φ y * residualTail ν (t - y - u) ∂volume ∂U := by
      apply lintegral_congr
      intro u
      simpa only [sub_right_comm t u] using lintegral_convolution_comm hφ hRm (t - u)
    _ = ∫⁻ y, ∫⁻ u, φ y * residualTail ν (t - y - u) ∂U := by
      exact lintegral_lintegral_swap (μ := U) (ν := volume)
        (f := fun u y => φ y * residualTail ν (t - y - u))
        (show Measurable (fun p : ℝ × ℝ =>
          φ p.2 * residualTail ν (t - p.2 - p.1)) by fun_prop).aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro y
      rw [lintegral_const_mul _ (by fun_prop), sum_convPow_residualTail_identity ν hν]

private theorem tendsto_smooth (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Ioi 0)ᶜ = 0)
    (hn : ∀ h : ℝ, 0 < h → 0 < ν (range (fun n : ℕ => (n : ℝ) * h))ᶜ)
    (hi : Integrable id ν) (hm : 0 < ∫ x, x ∂ν)
    (a b : ℝ) (f : ℝ → ℝ) {K : ℝ≥0} (hf : LipschitzWith K f)
    (hfs : ∀ x ∉ Icc a b, f x = 0) (hfn : ∀ x, 0 ≤ f x)
    (M : ℝ) (hM : 0 ≤ M) (hfb : ∀ x, |f x| ≤ M) :
    Tendsto (fun t : ℝ => ∫ u, f (t - u) ∂Measure.sum (convPow ν)) atTop
      (𝓝 ((∫ x, x ∂ν)⁻¹ * ∫ y, f y)) := by
  let U := Measure.sum (convPow ν)
  let d := b - a + 1
  let C := U (Icc 0 d)
  have hC : C ≠ ⊤ :=
    ne_top_of_le_ne_top (sum_convPow_Iic_lt_top ν hν d).ne (measure_mono Icc_subset_Iic_self)
  have hU (t : ℝ) : U (Icc (t - b) (t - a)) ≤ C := by
    refine (measure_mono (t := Ioc (t - b - 1) (t - b - 1 + d)) ?_).trans ?_
    · exact fun x hx => ⟨by linarith [hx.1], by dsimp [d]; linarith [hx.2]⟩
    · exact sum_convPow_Ioc_le ν hν d (t - b - 1)
  let A (t : ℝ) : ℝ := ∫ u, f (t - u) ∂U
  let φ (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (f x)
  have hφ : Measurable φ := ENNReal.measurable_ofReal.comp hf.continuous.measurable
  obtain ⟨hInt, hAb, hA⟩ := smooth_bound U a b C hC hU f hf hfs M hM hfb
  have hAn (t : ℝ) : 0 ≤ A t := integral_nonneg fun u => hfn _
  have hAE (t : ℝ) : ENNReal.ofReal (A t) = ∫⁻ u, φ (t - u) ∂U :=
    ofReal_integral_eq_lintegral_ofReal (hInt t) (ae_of_all _ fun _ => hfn _)
  have hr (t : ℝ) : A t = f t + ∫ y, A (t - y) ∂ν := by
    have hI : Integrable (fun y => A (t - y)) ν :=
      Integrable.of_bound (hA.continuous.measurable.comp (by fun_prop)).aestronglyMeasurable
        _ (ae_of_all _ fun _ => hAb _)
    apply (ENNReal.ofReal_eq_ofReal_iff (hAn t)
      (add_nonneg (hfn t) (integral_nonneg fun _ => hAn _))).mp
    rw [hAE, ENNReal.ofReal_add (hfn t) (integral_nonneg fun _ => hAn _),
      ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ => hAn _)]
    have hφt : Measurable (fun u => φ (t - u)) := by fun_prop
    conv_lhs =>
      rw [show U = Measure.dirac 0 + U ∗ ν from sum_convPow_eq_dirac_add_conv ν,
        lintegral_add_measure, lintegral_dirac, sub_zero, Measure.lintegral_conv hφt]
    congr 1
    simp_rw [hAE]
    have hs : Measurable (fun p : ℝ × ℝ => φ (t - (p.1 + p.2))) := by fun_prop
    rw [lintegral_lintegral_swap (μ := U) (ν := ν) (f := fun u y => φ (t - (u + y)))
      hs.aemeasurable]
    apply lintegral_congr
    intro y
    apply lintegral_congr
    intro u
    congr 1
    ring
  let ρ : Measure ℝ := volume.withDensity (residualTail ν)
  have hρ : ρ univ = ENNReal.ofReal (∫ x, x ∂ν) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_residualTail ν hν hi]
  let : IsFiniteMeasure ρ := ⟨by rw [hρ]; exact ENNReal.ofReal_lt_top⟩
  have hρreal : ρ.real univ = ∫ x, x ∂ν := by
    rw [measureReal_def, hρ, ENNReal.toReal_ofReal hm.le]
  have hnorm : ∀ᶠ t : ℝ in atTop, (∫ y, A (t - y) ∂ρ) = ∫ y, f y := by
    filter_upwards [eventually_ge_atTop b] with t ht
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => hAn _)
        (hA.continuous.measurable.comp (by fun_prop)).aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hfn) hf.continuous.aestronglyMeasurable]
    congr 1
    have hAm : Measurable A := hA.continuous.measurable
    have hAt : Measurable (fun y => ENNReal.ofReal (A (t - y))) := by fun_prop
    rw [lintegral_withDensity_eq_lintegral_mul volume (residualTail_measurable ν) hAt]
    simp_rw [Pi.mul_apply, hAE, mul_comm (residualTail ν _)]
    rw [smoothed_residual_identity ν hν φ hφ]
    apply lintegral_congr
    intro y
    by_cases hy : 0 ≤ t - y
    · simp [hy, φ]
    · have hz : y ∉ Icc a b := fun h => hy (sub_nonneg.mpr (h.2.trans ht))
      simp [φ, hfs y hz]
  have he : Tendsto f atTop (𝓝 0) := tendsto_const_nhds.congr' (by
    filter_upwards [eventually_gt_atTop b] with t ht
    exact (hfs t fun h => (not_le_of_gt ht) h.2).symm)
  simpa only [hρreal, div_eq_mul_inv, mul_comm] using
    tendsto_of_smoothed_renewal_eq ν ρ hν hn A f _ hAb hA he hr _ hnorm (hρreal.symm ▸ hm)

end BGW.Probability.KeyRenewalAuxSmooth
