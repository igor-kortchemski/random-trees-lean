/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.ExponentialResidual
import Mathlib.MeasureTheory.Measure.Prod

/-!
# The exponential holding-time occupation identity
-/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace BGW.Probability.JumpHold

private theorem lintegral_exponentialOccupation {r : ℝ} (hr : 0 < r)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ d, g d ∂expMeasure r) =
      ∫⁻ d in Ici (0 : ℝ), g d * ENNReal.ofReal r * expMeasure r (Ioi d) := by
  change (∫⁻ d, g d ∂volume.withDensity (exponentialPDF r)) = _
  rw [lintegral_withDensity_eq_lintegral_mul volume (measurable_exponentialPDF r) hg]
  have hs : ∫⁻ d in Iio (0 : ℝ), exponentialPDF r d * g d = 0 :=
    (setLIntegral_eq_zero_iff measurableSet_Iio
      ((measurable_exponentialPDF r).mul hg)).mpr (by
        apply Filter.Eventually.of_forall
        intro d hd
        simp [exponentialPDF_of_neg (mem_Iio.mp hd)])
  rw [← lintegral_add_compl _ (measurableSet_Ici (a := (0 : ℝ)))]
  simp only [compl_Ici, Pi.mul_apply, hs, add_zero]
  apply setLIntegral_congr_fun measurableSet_Ici
  intro d hd
  change exponentialPDF r d * g d = g d * ENNReal.ofReal r * expMeasure r (Ioi d)
  rw [exponentialPDF_of_nonneg (mem_Ici.mp hd), expMeasure_Ioi_of_nonneg hr (mem_Ici.mp hd),
    ENNReal.ofReal_mul hr.le]
  ac_rfl

private theorem lintegral_expJump_eq_lintexpTail {r : ℝ} (hr : 0 < r)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ d, g d ∂expMeasure r) =
      ∫⁻ h, ∫⁻ d, ENNReal.ofReal r * g d
        ∂volume.restrict (Ico (0 : ℝ) h) ∂expMeasure r := by
  let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hmeas : Measurable (fun p : ℝ × ℝ =>
      (Ioi p.1).indicator (fun _ => ENNReal.ofReal r * g p.1) p.2) := by
    change Measurable ({p : ℝ × ℝ | p.1 < p.2}.indicator
      (fun p => ENNReal.ofReal r * g p.1))
    exact (measurable_const.mul (hg.comp measurable_fst)).indicator
      (measurableSet_lt measurable_fst measurable_snd)
  calc
    _ = ∫⁻ d, ∫⁻ h, (Ioi d).indicator (fun _ => ENNReal.ofReal r * g d) h ∂expMeasure r
        ∂volume.restrict (Ici (0 : ℝ)) := by
      rw [lintegral_exponentialOccupation hr hg]
      apply lintegral_congr
      intro d
      rw [lintegral_indicator measurableSet_Ioi, setLIntegral_const, mul_comm (g d)]
    _ = ∫⁻ h, ∫⁻ d, (Ioi d).indicator (fun _ => ENNReal.ofReal r * g d) h
        ∂volume.restrict (Ici (0 : ℝ)) ∂expMeasure r := by
      rw [← lintegral_prod _ hmeas.aemeasurable, lintegral_prod_symm _ hmeas.aemeasurable]
    _ = _ := by
      apply lintegral_congr
      intro h
      simp only [show (fun d => (Ioi d).indicator (fun _ => ENNReal.ofReal r * g d) h) =
        (Iio h).indicator (fun d => ENNReal.ofReal r * g d) from rfl,
        lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
        Iio_inter_Ici]

private theorem map_unitClock_div {r : ℝ} (hr : 0 < r) :
    (expMeasure 1).map (fun t => t / r) = expMeasure r := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  apply Measure.ext_of_Iic
  intro b
  rw [← compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi,
    prob_compl_eq_one_sub measurableSet_Ioi, Measure.map_apply (measurable_div_const r)
      measurableSet_Ioi]
  have hpre : (fun t : ℝ => t / r) ⁻¹' Ioi b = Ioi (r * b) := by
    ext t
    simp only [mem_preimage, mem_Ioi, lt_div_iff₀ hr, mul_comm b r]
  rw [hpre]
  by_cases h : 0 ≤ b
  · rw [expMeasure_Ioi_of_nonneg one_pos (mul_nonneg hr.le h),
      expMeasure_Ioi_of_nonneg hr h, one_mul]
  · have h₁ : ∀ᵐ x ∂expMeasure 1, x ∈ Ioi (r * b) := by
      filter_upwards [expMeasure_ae_nonneg one_pos] with x hx
      exact (mul_neg_of_pos_of_neg hr (lt_of_not_ge h)).trans_le hx
    have h₂ : ∀ᵐ x ∂expMeasure r, x ∈ Ioi b := by
      filter_upwards [expMeasure_ae_nonneg hr] with x hx
      exact (lt_of_not_ge h).trans_le hx
    rw [(mem_ae_iff_prob_eq_one measurableSet_Ioi).mp h₁,
      (mem_ae_iff_prob_eq_one measurableSet_Ioi).mp h₂]

private theorem lintegral_unitClock_shifted {r : ℝ} (hr : 0 < r) (a : ℝ)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ e, g (a + e / r) ∂expMeasure 1) =
      ∫⁻ e, ∫⁻ t, ENNReal.ofReal r * g t ∂volume.restrict (Ico a (a + e / r))
        ∂expMeasure 1 := by
  let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  let g₀ (t : ℝ) := g (a + t)
  have hg₀ : Measurable g₀ := hg.comp (measurable_const.add measurable_id)
  have hφ : Measurable (fun h : ℝ =>
      ∫⁻ t, ENNReal.ofReal r * g₀ t ∂volume.restrict (Ico (0 : ℝ) h)) := by
    have h : Measurable (fun p : ℝ × ℝ =>
        ({u : ℝ × ℝ | 0 ≤ u.2 ∧ u.2 < u.1}).indicator
          (fun u => ENNReal.ofReal r * g₀ u.2) p) :=
      (measurable_const.mul (hg₀.comp measurable_snd)).indicator
        ((measurableSet_le measurable_const measurable_snd).inter
          (measurableSet_lt measurable_snd measurable_fst))
    convert Measurable.lintegral_prod_right' (ν := volume) h using 1
    funext d
    rw [← lintegral_indicator measurableSet_Ico]
    rfl
  have hmap := map_unitClock_div hr
  calc
    _ = ∫⁻ h, g₀ h ∂expMeasure r := by
      rw [← hmap, lintegral_map hg₀ (measurable_div_const _)]
    _ = ∫⁻ h, ∫⁻ t, ENNReal.ofReal r * g₀ t ∂volume.restrict (Ico (0 : ℝ) h)
        ∂expMeasure r := lintegral_expJump_eq_lintexpTail hr hg₀
    _ = ∫⁻ e, ∫⁻ t, ENNReal.ofReal r * g₀ t ∂volume.restrict (Ico (0 : ℝ) (e / r))
        ∂expMeasure 1 := by rw [← hmap, lintegral_map hφ (measurable_div_const _)]
    _ = _ := by
      apply lintegral_congr
      intro e
      have hmp : MeasurePreserving (fun t : ℝ => a + t) volume volume :=
        measurePreserving_add_left volume a
      have hpre : (fun t : ℝ => a + t) ⁻¹' Ico a (a + e / r) = Ico 0 (e / r) := by
        ext t
        simp [mem_Ico]
      rw [← hpre]
      have h := setLIntegral_map (μ := volume) (f := fun t => ENNReal.ofReal r * g t)
        (s := Ico a (a + e / r)) measurableSet_Ico (measurable_const.mul hg) hmp.measurable
      rw [hmp.map_eq] at h
      exact h.symm

private theorem lintegral_oneHoldingInterval (a r : ℝ≥0∞) (hr : r ≠ ⊤)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ e, (if a + ENNReal.ofReal e / r = ⊤ then 0 else
      g (a + ENNReal.ofReal e / r).toReal) ∂expMeasure 1) =
      ∫⁻ e, ∫⁻ t, (if 0 ≤ t ∧ a ≤ ENNReal.ofReal t ∧
        ENNReal.ofReal t < a + ENNReal.ofReal e / r then r * g t else 0)
        ∂volume ∂expMeasure 1 := by
  classical
  by_cases ha : a = ⊤
  · simp [ha, ENNReal.ofReal_ne_top]
  by_cases h0 : r = 0
  · simp only [h0, zero_mul, ite_self, lintegral_zero]
    have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    have hpos : ∀ᵐ e ∂expMeasure 1, 0 < e :=
      (mem_ae_iff_prob_eq_one measurableSet_Ioi).mpr (by
        rw [expMeasure_Ioi_of_nonneg one_pos le_rfl]
        norm_num)
    calc
      _ = ∫⁻ _ : ℝ, 0 ∂expMeasure 1 := by
        apply lintegral_congr_ae
        filter_upwards [hpos] with e he
        simp [ENNReal.div_zero (ENNReal.ofReal_ne_zero_iff.mpr he)]
      _ = _ := lintegral_zero
  let R := r.toReal
  have hR : 0 < R := ENNReal.toReal_pos h0 hr
  have hcast : ENNReal.ofReal R = r := ENNReal.ofReal_toReal hr
  have hj (e : ℝ) (he : 0 ≤ e) :
      a + ENNReal.ofReal e / r = ENNReal.ofReal (a.toReal + e / R) := by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (div_nonneg he hR.le),
      ENNReal.ofReal_toReal ha, ENNReal.ofReal_div_of_pos hR, hcast]
  have hnonneg (e : ℝ) (he : 0 ≤ e) : 0 ≤ a.toReal + e / R :=
    add_nonneg ENNReal.toReal_nonneg (div_nonneg he hR.le)
  calc
    _ = ∫⁻ e, g (a.toReal + e / R) ∂expMeasure 1 := by
      apply lintegral_congr_ae
      filter_upwards [expMeasure_ae_nonneg one_pos] with e he
      simp [hj e he, ENNReal.toReal_ofReal (hnonneg e he)]
    _ = ∫⁻ e, ∫⁻ t, ENNReal.ofReal R * g t
        ∂volume.restrict (Ico a.toReal (a.toReal + e / R)) ∂expMeasure 1 :=
      lintegral_unitClock_shifted hR a.toReal hg
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [expMeasure_ae_nonneg one_pos] with e he
      rw [← lintegral_indicator measurableSet_Ico]
      apply lintegral_congr
      intro t
      have hiff : t ∈ Ico a.toReal (a.toReal + e / R) ↔
          0 ≤ t ∧ a ≤ ENNReal.ofReal t ∧ ENNReal.ofReal t < a + ENNReal.ofReal e / r := by
        constructor
        · rintro ⟨h₁, h₂⟩
          have ht := ENNReal.toReal_nonneg.trans h₁
          refine ⟨ht, ?_, ?_⟩
          · simpa only [ENNReal.ofReal_toReal ha] using ENNReal.ofReal_le_ofReal h₁
          · rw [hj e he, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht]
            exact h₂
        · rintro ⟨ht, h₁, h₂⟩
          refine ⟨?_, ?_⟩
          · simpa only [ENNReal.toReal_ofReal ht] using
              ENNReal.toReal_mono ENNReal.ofReal_ne_top h₁
          · rwa [hj e he, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht] at h₂
      simp only [Set.indicator_apply, hiff, hcast]

end BGW.Probability.JumpHold
