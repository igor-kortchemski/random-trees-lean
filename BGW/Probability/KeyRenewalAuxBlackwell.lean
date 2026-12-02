/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import Mathlib.Topology.MetricSpace.Lipschitz
import all BGW.Probability.KeyRenewalAuxMeasure
import all BGW.Probability.KeyRenewalAuxSmooth

/-! # Interval limits for the non-lattice renewal measure -/

open Filter Set MeasureTheory Topology
open scoped ENNReal MeasureTheory NNReal

namespace BGW.Probability.KeyRenewalAuxBlackwell

open KeyRenewalAuxMeasure KeyRenewalAuxSmooth

private noncomputable def taper (l r ε x : ℝ) : ℝ :=
  max 0 (min 1 (min ((x - l) / ε) ((r - x) / ε)))

private theorem taper_nonneg (l r ε x : ℝ) : 0 ≤ taper l r ε x :=
  le_max_left _ _

private theorem taper_le_one (l r ε x : ℝ) : taper l r ε x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private theorem taper_zero_left {l r ε x : ℝ} (hε : 0 < ε) (hx : x ≤ l) :
    taper l r ε x = 0 :=
  max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hε.le)))

private theorem taper_zero_right {l r ε x : ℝ} (hε : 0 < ε) (hx : r ≤ x) :
    taper l r ε x = 0 :=
  max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hε.le)))

private theorem taper_zero_outside {l r ε x : ℝ} (hε : 0 < ε) (hx : x ∉ Icc l r) :
    taper l r ε x = 0 := by
  by_cases hl : l ≤ x
  · exact taper_zero_right hε (le_of_not_ge fun hr => hx ⟨hl, hr⟩)
  · exact taper_zero_left hε (le_of_not_ge hl)

private theorem taper_one {l r ε x : ℝ} (hε : 0 < ε) (hx : x ∈ Icc (l + ε) (r - ε)) :
    taper l r ε x = 1 := by
  have hl : 1 ≤ (x - l) / ε := (le_div_iff₀ hε).2 (by linarith [hx.1])
  have hr : 1 ≤ (r - x) / ε := (le_div_iff₀ hε).2 (by linarith [hx.2])
  simp [taper, min_eq_left (le_min hl hr)]

private theorem taper_lipschitz (l r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith ⟨ε⁻¹, inv_nonneg.mpr hε.le⟩ (taper l r ε) := by
  let K : ℝ≥0 := ⟨ε⁻¹, inv_nonneg.mpr hε.le⟩
  have hl : LipschitzWith K (fun x : ℝ => (x - l) / ε) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist ((x - l) / ε) ((y - l) / ε) ≤ ε⁻¹ * dist x y
    simp only [Real.dist_eq, ← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hε]
    rw [div_eq_mul_inv, mul_comm]
  have hr : LipschitzWith K (fun x : ℝ => (r - x) / ε) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist ((r - x) / ε) ((r - y) / ε) ≤ ε⁻¹ * dist x y
    simp only [Real.dist_eq, ← sub_div, show r - x - (r - y) = y - x by ring,
      abs_div, abs_of_pos hε, abs_sub_comm y x]
    rw [div_eq_mul_inv, mul_comm]
  have hmin := hl.min hr
  rw [max_self] at hmin
  exact (hmin.const_min 1).const_max 0

private theorem integrable_taper_shift (U : Measure ℝ) (hU : ∀ t, U (Iic t) < ⊤)
    (l r ε : ℝ) (hε : 0 < ε) (t : ℝ) :
    Integrable (fun u => taper l r ε (t - u)) U := by
  have heq : (Iic (t - l)).indicator (fun u => taper l r ε (t - u)) =
      fun u => taper l r ε (t - u) := by
    funext u
    by_cases hu : u ∈ Iic (t - l)
    · exact indicator_of_mem hu _
    · have h : t - u ≤ l := by
        have hu' : t - l < u := lt_of_not_ge hu
        linarith
      rw [indicator_of_notMem hu, taper_zero_left hε h]
  rw [← heq, integrable_indicator_iff measurableSet_Iic]
  exact IntegrableOn.of_bound (hU _)
    ((taper_lipschitz l r hε).continuous.measurable.comp (by fun_prop)).aestronglyMeasurable
    1 (ae_of_all _ fun u => by
      rw [Real.norm_eq_abs, abs_of_nonneg (taper_nonneg _ _ _ _)]
      exact taper_le_one _ _ _ _)

private theorem integral_lower_taper (a ε : ℝ) (hε : 0 < ε) :
    a - 2 * ε ≤ ∫ x, taper 0 a ε x := by
  have hi : Integrable (taper 0 a ε) := by
    apply Continuous.integrable_of_hasCompactSupport (taper_lipschitz 0 a hε).continuous
    exact HasCompactSupport.intro (K := Icc 0 a) isCompact_Icc
      (fun x hx => taper_zero_outside hε hx)
  have hm := hi.measure_le_integral (ae_of_all _ fun _ => taper_nonneg _ _ _ _)
    (s := Icc ε (a - ε)) (fun x hx => by
      rw [taper_one hε (by simpa only [zero_add] using hx)])
  rw [Real.volume_Icc, ENNReal.ofReal_le_ofReal_iff
    (integral_nonneg (taper_nonneg 0 a ε))] at hm
  linarith

private theorem integral_upper_taper (a ε : ℝ) (ha : 0 < a) (hε : 0 < ε) :
    (∫ x, taper (-ε) (a + ε) ε x) ≤ a + 2 * ε := by
  have h := integral_le_measure (μ := volume) (s := Icc (-ε) (a + ε))
    (f := taper (-ε) (a + ε) ε) (fun x _ => taper_le_one _ _ _ x)
    (fun x hx => (taper_zero_outside hε hx).le)
  rw [Real.volume_Icc, ENNReal.ofReal_le_ofReal_iff (by linarith : 0 ≤ a + ε - -ε)] at h
  linarith

private theorem window_taper_bounds (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Ioi 0)ᶜ = 0) (a ε : ℝ) (hε : 0 < ε) (t : ℝ) :
    (∫ u, taper 0 a ε (t + a - u) ∂Measure.sum (convPow ν)) ≤
        (Measure.sum (convPow ν)).real (Ioc t (t + a)) ∧
      (Measure.sum (convPow ν)).real (Ioc t (t + a)) ≤
        ∫ u, taper (-ε) (a + ε) ε (t + a - u) ∂Measure.sum (convPow ν) := by
  let U := Measure.sum (convPow ν)
  have hf : U (Ioc t (t + a)) ≠ ⊤ := (sum_convPow_Ioc_lt_top ν hν a t).ne
  constructor
  · have h := integral_le_measure (μ := U) (s := Ioc t (t + a))
      (f := fun u => taper 0 a ε (t + a - u)) (fun u _ => taper_le_one _ _ _ _)
      (fun u hu => by
        by_cases hut : t < u
        · have h : t + a < u := lt_of_not_ge fun h => hu ⟨hut, h⟩
          exact (taper_zero_left hε (by linarith)).le
        · exact (taper_zero_right hε (by linarith [le_of_not_gt hut])).le)
    simpa only [measureReal_def, ENNReal.toReal_ofReal (integral_nonneg fun _ =>
      taper_nonneg _ _ _ _)] using ENNReal.toReal_mono hf h
  · have hI := integrable_taper_shift U (sum_convPow_Iic_lt_top ν hν) (-ε) (a + ε) ε hε (t + a)
    have h := hI.measure_le_integral (ae_of_all _ fun _ => taper_nonneg _ _ _ _)
      (s := Ioc t (t + a)) (fun u hu => by
        rw [taper_one hε]
        exact ⟨by linarith [hu.2], by linarith [hu.1]⟩)
    simpa only [measureReal_def, ENNReal.toReal_ofReal (integral_nonneg fun _ =>
      taper_nonneg _ _ _ _)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top h

private theorem blackwell (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Ioi 0)ᶜ = 0)
    (hn : ∀ h : ℝ, 0 < h → 0 < ν (range (fun n : ℕ => (n : ℝ) * h))ᶜ)
    (hi : Integrable id ν) (hm : 0 < ∫ x, x ∂ν) (a : ℝ) (ha : 0 < a) :
    Tendsto (fun t : ℝ => (Measure.sum (convPow ν)).real (Ioc t (t + a))) atTop
      (𝓝 ((∫ x, x ∂ν)⁻¹ * a)) := by
  let c := (∫ x, x ∂ν)⁻¹
  have hc : 0 < c := inv_pos.mpr hm
  have hshift : Tendsto (fun t : ℝ => t + a) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b - a)] with t ht
    linarith
  have hlim (l r ε : ℝ) (hε : 0 < ε) :=
    (tendsto_smooth ν hν hn hi hm l r (taper l r ε) (taper_lipschitz l r hε)
      (fun _ hx => taper_zero_outside hε hx) (taper_nonneg l r ε) 1 zero_le_one
      (fun x => by rw [abs_of_nonneg (taper_nonneg _ _ _ _)]; exact taper_le_one _ _ _ _)
      ).comp hshift
  refine tendsto_order.2 ⟨fun d hd => ?_, fun d hd => ?_⟩
  · change d < c * a at hd
    let ε := min (a / 4) ((c * a - d) / (4 * c))
    have hε : 0 < ε := lt_min (by positivity) (div_pos (sub_pos.mpr hd) (by positivity))
    have hmε : ε * (4 * c) ≤ c * a - d :=
      (le_div_iff₀ (by positivity : 0 < 4 * c)).mp (min_le_right _ _)
    have hsmall : d < c * (a - 2 * ε) := by nlinarith [mul_pos hc hε]
    have hlt : d < c * (∫ u, taper 0 a ε u) :=
      hsmall.trans_le (mul_le_mul_of_nonneg_left (integral_lower_taper a ε hε) hc.le)
    exact ((tendsto_order.1 (hlim 0 a ε hε)).1 _ hlt).mono fun t ht =>
      ht.trans_le (window_taper_bounds ν hν a ε hε t).1
  · change c * a < d at hd
    let ε := (d - c * a) / (4 * c)
    have hε : 0 < ε := div_pos (sub_pos.mpr hd) (by positivity)
    have hmε : ε * (4 * c) = d - c * a := div_mul_cancel₀ _ (by positivity)
    have hsmall : c * (a + 2 * ε) < d := by nlinarith [mul_pos hc hε]
    have hlt : c * (∫ u, taper (-ε) (a + ε) ε u) < d :=
      (mul_le_mul_of_nonneg_left (integral_upper_taper a ε ha hε) hc.le).trans_lt hsmall
    exact ((tendsto_order.1 (hlim (-ε) (a + ε) ε hε)).2 _ hlt).mono fun t ht =>
      (window_taper_bounds ν hν a ε hε t).2.trans_lt ht

end BGW.Probability.KeyRenewalAuxBlackwell
