/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.StableTrees.IndexOne.LadderTimesAuxCenter
import all BGW.StableTrees.IndexOne.ArmendarizLoulakis
import BGW.StableTrees.IndexOne.FukNagaev
import BGW.Probability.RandomWalk.NegativeDriftHittingTail
import BGW.StableTrees.Attraction.TailTransfer
import Mathlib.MeasureTheory.Function.Floor

/-!
# Regular variation of the real Cauchy ladder rate

The absolute centering, interpolated by the natural floor, is regularly varying of
index one. The proof compares it through the monotone function `x / upperMean ν x`.
-/

open Filter MeasureTheory Set
open scoped Topology
open BGW.Analysis.RegularVariation BGW.Probability.RandomWalk
open BGW.StableTrees.Attraction.TailTransfer (slow_ratio_tendsto)

namespace BGW.StableTrees.IndexOne.LadderTimesAux

noncomputable section

variable {ν : Measure ℤ} [IsProbabilityMeasure ν] {a : ℕ → ℝ}

private theorem slowlyVarying_upperMean (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0)
    {L : ℝ → ℝ} (hLpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hLtail : Tendsto (fun x : ℝ => rightTail ν x / (L x / x)) atTop (𝓝 1)) :
    SlowlyVarying (upperMean ν) := by
  obtain ⟨C, A, _, hA, hAnn⟩ := hν.truncMean_sub_le_annular
  have hbig (c : ℝ) (hc : 1 ≤ c) :
      Tendsto (fun x => upperMean ν (c * x) / upperMean ν x) atTop (𝓝 1) := by
    have hbound := (scaled_strict_div_upperMean hν hLpos hLmeas hLsv hLtail).const_mul
      (C * Real.sqrt c)
    simp only [mul_zero] at hbound
    have hdiff : Tendsto (fun x =>
        (upperMean ν x - upperMean ν (c * x)) / upperMean ν x) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ hbound
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
        have hxy : x ≤ c * x := le_mul_of_one_le_left hx hc
        exact div_nonneg (sub_nonneg.mpr (upperMean_antitone hν hxy)) (upperMean_pos hν x).le
      · filter_upwards [eventually_ge_atTop A] with x hx
        have hx1 := hA.trans hx
        have hx0 := zero_lt_one.trans_le hx1
        have hxy : x ≤ c * x := le_mul_of_one_le_left hx0.le hc
        have hy1 := hx1.trans hxy
        have h := hAnn x (c * x) hx hxy
        rw [truncMean_eq_neg_upperMean hν hmean hx1,
          truncMean_eq_neg_upperMean hν hmean hy1, neg_sub_neg,
          mul_div_cancel_right₀ _ hx0.ne'] at h
        refine (div_le_div_of_nonneg_right h (upperMean_pos hν x).le).trans_eq ?_
        change _ = C * Real.sqrt c *
          ((x * ν.real {z : ℤ | x < (z : ℝ)}) / upperMean ν x)
        ring
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hdiff
    rw [sub_zero] at h
    apply h.congr'
    exact Eventually.of_forall fun x => by
      field_simp [(upperMean_pos hν x).ne']
      ring
  intro c hc
  by_cases hge : 1 ≤ c
  · exact hbig c hge
  · have hi : 1 ≤ c⁻¹ := (one_le_inv₀ hc).2 (le_of_not_ge hge)
    have h := ((hbig c⁻¹ hi).comp (tendsto_id.const_mul_atTop hc)).inv₀ one_ne_zero
    simpa only [Function.comp_def, id_eq, inv_div, inv_one, inv_mul_cancel_left₀ hc.ne'] using h

def realAbsCenter (ν : Measure ℤ) (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  max 1 (absCenter ν a ⌊x⌋₊)

omit [IsProbabilityMeasure ν] in
theorem realAbsCenter_measurable : Measurable (realAbsCenter ν a) :=
  measurable_const.max ((measurable_of_countable (absCenter ν a)).comp Nat.measurable_floor)

theorem realAbsCenter_atTop (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0)
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (a n)) atTop (𝓝 1)) :
    Tendsto (realAbsCenter ν a) atTop atTop :=
  tendsto_atTop_mono (fun _ => le_max_right _ _) ((absCenter_atTop hν hmean ha).comp
    tendsto_nat_floor_atTop)

theorem realAbsCenter_nat_eq (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0)
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (a n)) atTop (𝓝 1)) :
    (fun n : ℕ => realAbsCenter ν a n) =ᶠ[atTop] absCenter ν a := by
  filter_upwards [(absCenter_atTop hν hmean ha).eventually_ge_atTop 1] with n hn
  simp only [realAbsCenter, Nat.floor_natCast, max_eq_right hn]

private theorem inverse_ratio {F v w : ℝ → ℝ} (hF : Monotone F)
    (hFpos : ∀ x, 0 < x → 0 < F x)
    (hFreg : IsRegVaryAtTop F 1) (hv : Tendsto v atTop atTop) {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun x => F (w x) / F (v x)) atTop (𝓝 c)) :
    Tendsto (fun x => w x / v x) atTop (𝓝 c) := by
  rw [tendsto_order]
  constructor
  · intro l hl
    obtain ⟨d, hd, hdc⟩ := exists_between (max_lt hl hc)
    have hd0 := (le_max_right l 0).trans_lt hd
    have hdL := (le_max_left l 0).trans_lt hd
    have hd' : Tendsto (fun x => F (d * v x) / F (v x)) atTop (𝓝 d) := by
      simpa only [Real.rpow_one, Function.comp_def] using (hFreg d hd0).comp hv
    obtain ⟨s, hds, hsc⟩ := exists_between hdc
    filter_upwards [hv.eventually_gt_atTop 0, hd'.eventually_lt_const hds,
      h.eventually_const_lt hsc] with x hx hDx hWx
    have hlt : F (d * v x) < F (w x) :=
      (div_lt_div_iff_of_pos_right (hFpos _ hx)).1 (hDx.trans hWx)
    exact hdL.trans ((lt_div_iff₀ hx).2 (lt_of_not_ge fun hh => not_lt_of_ge (hF hh) hlt))
  · intro u hu
    obtain ⟨d, hcd, hdu⟩ := exists_between hu
    have hd' : Tendsto (fun x => F (d * v x) / F (v x)) atTop (𝓝 d) := by
      simpa only [Real.rpow_one, Function.comp_def] using (hFreg d (hc.trans hcd)).comp hv
    obtain ⟨s, hcs, hsd⟩ := exists_between hcd
    filter_upwards [hv.eventually_gt_atTop 0, h.eventually_lt_const hcs,
      hd'.eventually_const_lt hsd] with x hx hWx hDx
    have hlt : F (w x) < F (d * v x) :=
      (div_lt_div_iff_of_pos_right (hFpos _ hx)).1 (hWx.trans hDx)
    exact ((div_lt_iff₀ hx).2 (lt_of_not_ge fun hh => not_lt_of_ge (hF hh) hlt)).trans hdu

theorem realAbsCenter_regVary (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0)
    {L : ℝ → ℝ} (hLpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hLtail : Tendsto (fun x : ℝ => rightTail ν x / (L x / x)) atTop (𝓝 1))
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (a n)) atTop (𝓝 1)) :
    IsRegVaryAtTop (realAbsCenter ν a) 1 := by
  let F (x : ℝ) := max 0 x / upperMean ν x
  let b := realAbsCenter ν a
  have hM := slowlyVarying_upperMean hν hmean hLpos hLmeas hLsv hLtail
  have hF : Monotone F := by
    intro x y hxy
    exact (div_le_div_of_nonneg_right (max_le_max_left 0 hxy) (upperMean_pos hν x).le).trans
      (div_le_div_of_nonneg_left (le_max_left _ _) (upperMean_pos hν y)
        (upperMean_antitone hν hxy))
  have hFpos (x : ℝ) (hx : 0 < x) : 0 < F x := by
    dsimp [F]
    exact div_pos (hx.trans_le (le_max_right _ _)) (upperMean_pos hν x)
  have hFR : IsRegVaryAtTop F 1 := by
    intro c hc
    have h := (tendsto_const_nhds (x := c)).div (hM c hc) one_ne_zero
    simp only [Real.rpow_one, div_one] at *
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    change c / (upperMean ν (c * x) / upperMean ν x) = F (c * x) / F x
    rw [show F (c * x) / F x =
      (c * x / upperMean ν (c * x)) / (x / upperMean ν x) by
        simp only [F, max_eq_right hx.le, max_eq_right (mul_nonneg hc.le hx.le)]]
    field_simp [hx.ne', (upperMean_pos hν x).ne', (upperMean_pos hν (c * x)).ne']
  have hFb : Tendsto (fun n : ℕ => F (b n) / n) atTop (𝓝 1) := by
    have h := (upperMean_at_absCenter hν hmean ha).inv₀ one_ne_zero
    rw [inv_one] at h
    apply h.congr'
    filter_upwards [realAbsCenter_nat_eq hν hmean ha, center_calibration_basic hν hmean ha,
      eventually_gt_atTop (0 : ℕ)] with n hb hn hn0
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
    have hB : 0 ≤ absCenter ν a n := abs_nonneg _
    change b n = absCenter ν a n at hb
    rw [hb]
    change _ = (max 0 (absCenter ν a n) / upperMean ν (absCenter ν a n)) / n
    rw [max_eq_right hB]
    have hp := (upperMean_pos hν (absCenter ν a n)).ne'
    rw [show (absCenter ν a n / upperMean ν (absCenter ν a n)) / n =
      upperMean ν (a n) / upperMean ν (absCenter ν a n) by
        field_simp [hn', hp]
        exact hn.2]
    rw [inv_div]
  have hFx : Tendsto (fun x : ℝ => F (b x) / x) atTop (𝓝 1) := by
    have h := (hFb.comp tendsto_nat_floor_atTop).mul (tendsto_nat_floor_div_atTop (R := ℝ))
    rw [one_mul] at h
    apply h.congr'
    filter_upwards [tendsto_nat_floor_atTop.eventually_gt_atTop (0 : ℕ)] with x hx
    have hx' : (⌊x⌋₊ : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
    change F (b ((⌊x⌋₊ : ℕ) : ℝ)) / (⌊x⌋₊ : ℝ) * ((⌊x⌋₊ : ℝ) / x) = _
    rw [show b ((⌊x⌋₊ : ℕ) : ℝ) = b x by simp only [b, realAbsCenter, Nat.floor_natCast]]
    field_simp [hx']
  intro c hc
  rw [Real.rpow_one]
  apply inverse_ratio hF hFpos hFR (realAbsCenter_atTop hν hmean ha) hc
  have h := ((hFx.comp (tendsto_id.const_mul_atTop hc)).div hFx one_ne_zero).const_mul c
  simp only [id_eq, div_one, mul_one, Function.comp_def] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hb0 : 0 < b x := zero_lt_one.trans_le (le_max_left _ _)
  change c * ((F (b (c * x)) / (c * x)) / (F (b x) / x)) =
    F (b (c * x)) / F (b x)
  field_simp [hx.ne', hc.ne', (hFpos _ hb0).ne']

def bergerRate (ν : Measure ℤ) (L : ℝ → ℝ) (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  L (realAbsCenter ν a x) / upperMean ν (realAbsCenter ν a x)

theorem bergerRate_pos (hν : IsIndexOneStepLaw ν) {L : ℝ → ℝ}
    (hLpos : ∀ x : ℝ, 0 < x → 0 < L x) (x : ℝ) : 0 < bergerRate ν L a x :=
  div_pos (hLpos _ (zero_lt_one.trans_le (le_max_left _ _))) (upperMean_pos hν _)

omit [IsProbabilityMeasure ν] in
theorem bergerRate_measurable (hν : IsIndexOneStepLaw ν) {L : ℝ → ℝ}
    (hLmeas : Measurable L) : Measurable (bergerRate ν L a) :=
  (hLmeas.comp realAbsCenter_measurable).div
    ((upperMean_antitone hν).measurable.comp realAbsCenter_measurable)

theorem bergerRate_slowlyVarying (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0)
    {L : ℝ → ℝ} (hLpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hLtail : Tendsto (fun x : ℝ => rightTail ν x / (L x / x)) atTop (𝓝 1))
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (a n)) atTop (𝓝 1)) :
    SlowlyVarying (bergerRate ν L a) := by
  let b := realAbsCenter ν a
  intro c hc
  have hB := realAbsCenter_atTop hν hmean ha
  have hvar := realAbsCenter_regVary hν hmean hLpos hLmeas hLsv hLtail ha c hc
  rw [Real.rpow_one] at hvar
  have hL := slow_ratio_tendsto hLmeas (fun x hx => (hLpos x hx).le) hLsv hc hB hvar
  have hU := slow_ratio_tendsto (upperMean_antitone hν).measurable
    (fun x _ => (upperMean_pos hν x).le)
    (slowlyVarying_upperMean hν hmean hLpos hLmeas hLsv hLtail) hc hB hvar
  have h := hL.div hU one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [] with x
  have hx : 0 < b x := zero_lt_one.trans_le (le_max_left _ _)
  change (L (b (c * x) / b x * b x) / L (b x)) /
    (upperMean ν (b (c * x) / b x * b x) / upperMean ν (b x)) = _
  rw [div_mul_cancel₀ _ hx.ne']
  change (L (b (c * x)) / L (b x)) / (upperMean ν (b (c * x)) / upperMean ν (b x)) =
    (L (b (c * x)) / upperMean ν (b (c * x))) / (L (b x) / upperMean ν (b x))
  field_simp [(hLpos _ hx).ne', (upperMean_pos hν _).ne', (upperMean_pos hν (b (c * x))).ne']

theorem bergerRate_zero (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0)
    {L : ℝ → ℝ} (hLpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hLtail : Tendsto (fun x : ℝ => rightTail ν x / (L x / x)) atTop (𝓝 1))
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (a n)) atTop (𝓝 1)) :
    Tendsto (bergerRate ν L a) atTop (𝓝 0) := by
  have h := (local_div_integratedTail hν hLpos hLmeas hLsv hLtail).div
    (upperMean_div_integratedTail hν hLpos hLmeas hLsv hLtail) one_ne_zero
  rw [zero_div] at h
  apply (h.comp (realAbsCenter_atTop hν hmean ha)).congr'
  filter_upwards [] with x
  have hI := integratedTail_pos hLpos (integratedTail_summable hν hLpos hLtail)
    (realAbsCenter ν a x)
  change (L (realAbsCenter ν a x) / indexOneIntegratedTail L (realAbsCenter ν a x)) /
    (upperMean ν (realAbsCenter ν a x) / indexOneIntegratedTail L (realAbsCenter ν a x)) = _
  exact div_div_div_cancel_right₀ hI.ne' _ _

theorem bergerRate_calibration (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0)
    {L : ℝ → ℝ} (hLpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hLtail : Tendsto (fun x : ℝ => rightTail ν x / (L x / x)) atTop (𝓝 1))
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (a n)) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => bergerRate ν L a n /
      (L (absCenter ν a n) / indexOneIntegratedTail L (absCenter ν a n))) atTop (𝓝 1) := by
  have h := ((upperMean_div_integratedTail hν hLpos hLmeas hLsv hLtail).comp
    (absCenter_atTop hν hmean ha)).inv₀ one_ne_zero
  rw [inv_one] at h
  apply h.congr'
  filter_upwards [realAbsCenter_nat_eq hν hmean ha,
    (absCenter_atTop hν hmean ha).eventually_gt_atTop 0] with n hn hb
  change realAbsCenter ν a n = absCenter ν a n at hn
  simp only [bergerRate, hn, Function.comp_def, inv_div]
  field_simp [(hLpos _ hb).ne', (upperMean_pos hν _).ne']

end

end BGW.StableTrees.IndexOne.LadderTimesAux
