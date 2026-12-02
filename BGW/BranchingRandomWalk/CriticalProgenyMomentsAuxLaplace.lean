/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalProgenyMomentsAuxWalk
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The killed interval operator of the tilted Laplace walk
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval Topology

namespace BGW.BranchingRandomWalk.CriticalProgenyMoments

open BGW.LocallyFinite

/-- The critical spatial tilt. -/
private abbrev ρ := sharedShiftCriticalTilt 2

/-- The decay rate of the tilted Laplace step. -/
private abbrev a := (1 + sharedShiftCriticalRate 2) / 2

/-- The iid spine step law. -/
private abbrev Q := tiltedStepLaw sharedShiftCriticalBinaryLawAux ρ

private theorem rate_eq : sharedShiftCriticalRate 2 = 3 - 2 * Real.sqrt 2 := by
  norm_num [sharedShiftCriticalRate]

private theorem rho_pos : 0 < ρ := sharedShiftCriticalTilt_pos (by norm_num)
private theorem rho_lt_half : ρ < 1 / 2 := by
  rw [show ρ = (1 - sharedShiftCriticalRate 2) / 2 from sharedShiftCriticalTilt_eq _]
  linarith [sharedShiftCriticalRate_pos (d := 2) (by norm_num)]

private theorem a_eq : a = 1 - ρ := by
  rw [show ρ = (1 - sharedShiftCriticalRate 2) / 2 from sharedShiftCriticalTilt_eq _]
  change (1 + sharedShiftCriticalRate 2) / 2 = _
  ring

private theorem a_pos : 0 < a := by rw [a_eq]; linarith [rho_lt_half]

private theorem Q_eq_density :
    Q = volume.withDensity (fun u => ENNReal.ofReal (a / 2 * Real.exp (-a * |u|))) := by
  have hm : offspringMean (Measure.dirac (2 : ℕ)) = 2 := by simp [offspringMean]
  have hmean : 1 < (offspringMean (Measure.dirac (2 : ℕ))).toReal := by rw [hm]; norm_num
  have h := tiltedStepLaw_sharedShiftLaw_critical (Measure.dirac (2 : ℕ)) hmean
  simp only [hm] at h
  change Q = _ at h
  rw [h]
  congr 1
  funext u
  congr 1
  have hc : sharedShiftCriticalRate 2 * (2 : ℝ≥0∞).toReal / (1 + sharedShiftCriticalRate 2) =
      a / 2 := by
    have hp : 0 < 1 + sharedShiftCriticalRate 2 := by
      linarith [sharedShiftCriticalRate_pos (d := 2) (by norm_num)]
    change _ = (1 + sharedShiftCriticalRate 2) / 2 / 2
    field_simp [hp.ne']
    rw [rate_eq]
    norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hc]
  congr 2
  change -(1 + sharedShiftCriticalRate 2) * |u| / 2 =
    -((1 + sharedShiftCriticalRate 2) / 2) * |u|
  ring

private def avg (a L x : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ z in 0..L, (a / 2 * Real.exp (-a * |z - x|)) * f z

private theorem avg_sub_deriv
    {a L x : ℝ} (ha : a ≠ 0) (hx : 0 ≤ x) (hxL : x ≤ L)
    {f g h : ℝ → ℝ} (hf : ∀ z, HasDerivAt f (g z) z)
    (hg : ∀ z, HasDerivAt g (h z) z) (hh : Continuous h) :
    avg a L x (fun z => f z - h z / a ^ 2) =
      f x - Real.exp (-a * x) * (f 0 - g 0 / a) / 2 -
        Real.exp (-a * (L - x)) * (f L + g L / a) / 2 := by
  have hf' : Continuous f := continuous_iff_continuousAt.mpr fun z => (hf z).continuousAt
  have hleft : ∀ z, HasDerivAt
      (fun z => Real.exp (a * (z - x)) * (f z - g z / a) / 2)
      (a / 2 * Real.exp (a * (z - x)) * (f z - h z / a ^ 2)) z := by
    intro z
    have he := (((hasDerivAt_id z).sub_const x).const_mul a).exp
    convert (he.mul ((hf z).sub ((hg z).div_const a))).div_const 2 using 1
    · rfl
    · simp only [id_eq, Pi.sub_apply]
      field_simp [ha]
      ring
  have hright : ∀ z, HasDerivAt
      (fun z => -Real.exp (-a * (z - x)) * (f z + g z / a) / 2)
      (a / 2 * Real.exp (-a * (z - x)) * (f z - h z / a ^ 2)) z := by
    intro z
    have he := (((hasDerivAt_id z).sub_const x).const_mul (-a)).exp.neg
    convert (he.mul ((hf z).add ((hg z).div_const a))).div_const 2 using 1
    · rfl
    · simp only [id_eq, Pi.add_apply, Pi.neg_apply]
      field_simp [ha]
      ring
  have hl := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x)
    (fun z _ => hleft z) (by apply Continuous.intervalIntegrable; fun_prop)
  have hr := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := x) (b := L)
    (fun z _ => hright z) (by apply Continuous.intervalIntegrable; fun_prop)
  unfold avg
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (b := x) (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  rw [intervalIntegral.integral_congr (g := fun z =>
    a / 2 * Real.exp (a * (z - x)) * (f z - h z / a ^ 2)) (fun z hz => by
      rw [Set.uIcc_of_le hx] at hz
      rw [abs_of_nonpos (sub_nonpos.mpr hz.2), neg_mul, mul_neg, neg_neg])]
  rw [intervalIntegral.integral_congr (a := x) (b := L) (g := fun z =>
    a / 2 * Real.exp (-a * (z - x)) * (f z - h z / a ^ 2)) (fun z hz => by
      rw [Set.uIcc_of_le hxL] at hz
      rw [abs_of_nonneg (sub_nonneg.mpr hz.1)])]
  rw [hl, hr]
  simp only [sub_self, mul_zero, Real.exp_zero, one_mul, neg_mul, zero_sub, mul_neg]
  ring

private theorem lintegral_box_Q {L x : ℝ} (hL : 0 ≤ L)
    {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ z ∈ Icc 0 L, 0 ≤ f z) :
    (∫⁻ u, (Icc 0 L).indicator (fun z => ENNReal.ofReal (f z)) (x + u) ∂Q) =
      ENNReal.ofReal (avg a L x f) := by
  have hm : Measurable (fun u : ℝ =>
      (Icc 0 L).indicator (fun z => ENNReal.ofReal (f z)) (x + u)) :=
    (hf.measurable.ennreal_ofReal.indicator measurableSet_Icc).comp
      (measurable_const.add measurable_id)
  rw [Q_eq_density, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hm]
  have he : (fun u : ℝ => x + u ∈ Icc 0 L) = fun u => u ∈ Icc (-x) (L - x) := by
    funext u
    simp only [mem_Icc]
    exact propext ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
      fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  have hfun : (fun u : ℝ =>
      ENNReal.ofReal (a / 2 * Real.exp (-a * |u|)) *
        (Icc 0 L).indicator (fun z => ENNReal.ofReal (f z)) (x + u)) =
      (Icc (-x) (L - x)).indicator
        (fun u => ENNReal.ofReal (a / 2 * Real.exp (-a * |u|) * f (x + u))) := by
    funext u
    have hiff : x + u ∈ Icc 0 L ↔ u ∈ Icc (-x) (L - x) := Iff.of_eq (congrFun he u)
    by_cases hu : x + u ∈ Icc 0 L
    · rw [indicator_of_mem hu, indicator_of_mem (hiff.mp hu)]
      have := a_pos
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ a / 2 * Real.exp (-a * |u|))]
    · rw [indicator_of_notMem hu, indicator_of_notMem (mt hiff.mpr hu), mul_zero]
  simp only [Pi.mul_apply]
  rw [hfun, lintegral_indicator measurableSet_Icc]
  have hle : -x ≤ L - x := by linarith
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
    have hshift := intervalIntegral.integral_comp_add_right
      (a := -x) (b := L - x) (fun z => a / 2 * Real.exp (-a * |z - x|) * f z) x
    simpa [avg, add_comm x, sub_add_cancel] using hshift
  · exact (by fun_prop : Continuous (fun u : ℝ =>
      a / 2 * Real.exp (-a * |u|) * f (x + u))).integrableOn_Icc
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    have hfu : 0 ≤ f (x + u) := hf0 _ (by simpa only [congrFun he u] using hu)
    have := a_pos
    exact mul_nonneg (by positivity) hfu

private theorem Q_Ioi {u : ℝ} (hu : 0 ≤ u) :
    Q (Ioi u) = ENNReal.ofReal (Real.exp (-a * u) / 2) := by
  rw [Q_eq_density, withDensity_apply _ measurableSet_Ioi]
  have he : (fun z : ℝ => ENNReal.ofReal (a / 2 * Real.exp (-a * |z|))) =ᵐ[
      volume.restrict (Ioi u)] fun z => ENNReal.ofReal (a / 2 * Real.exp (-a * z)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    rw [abs_of_nonneg (hu.trans hz.le)]
  rw [lintegral_congr_ae he, ← ofReal_integral_eq_lintegral_ofReal,
    integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr a_pos)]
  · congr 1
    have hd : 1 + sharedShiftCriticalRate 2 ≠ 0 := by
      linarith [sharedShiftCriticalRate_pos (d := 2) (by norm_num)]
    field_simp [hd]
  · exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr a_pos) u).const_mul _
  · exact ae_of_all _ fun _ => by have := a_pos; positivity

/-- Affine upper-exit probability inside the interval. -/
private def upperProfile (L x : ℝ) : ℝ := (1 + a * x) / (2 + a * L)

/-- The upper-exit probability including starts outside the interval. -/
private def upperBoundary (L x : ℝ) : ℝ≥0∞ :=
  if x ∈ Icc 0 L then ENNReal.ofReal (upperProfile L x) else if L < x then 1 else 0

private theorem measurable_upperBoundary (L : ℝ) : Measurable (upperBoundary L) := by
  unfold upperBoundary upperProfile
  exact Measurable.ite measurableSet_Icc (by fun_prop)
    (Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const measurable_const)

private theorem lintegral_upperBoundary {L x : ℝ} (hx : x ∈ Icc 0 L) :
    (∫⁻ u, upperBoundary L (x + u) ∂Q) = ENNReal.ofReal (upperProfile L x) := by
  have hL := hx.1.trans hx.2
  have he : (fun u : ℝ => upperBoundary L (x + u)) = fun u =>
      (Icc 0 L).indicator (fun z => ENNReal.ofReal (upperProfile L z)) (x + u) +
        (Ioi (L - x)).indicator 1 u := by
    funext u
    by_cases hx' : x + u ∈ Icc 0 L
    · have hn : ¬ L - x < u := by linarith [hx'.2]
      have hn' : u ∉ Ioi (L - x) := hn
      simp [upperBoundary, hx', hn']
    · have hiff : L - x < u ↔ L < x + u := by constructor <;> intro h <;> linarith
      simp [upperBoundary, hx', indicator_apply, hiff]
  have hm : Measurable (fun u : ℝ =>
      (Icc 0 L).indicator (fun z => ENNReal.ofReal (upperProfile L z)) (x + u)) :=
    ((by unfold upperProfile; fun_prop : Measurable (fun z => ENNReal.ofReal
      (upperProfile L z))).indicator measurableSet_Icc).comp (measurable_const.add measurable_id)
  rw [he, lintegral_add_left hm,
    lintegral_indicator_one measurableSet_Ioi, Q_Ioi (sub_nonneg.mpr hx.2),
    lintegral_box_Q hL (by unfold upperProfile; fun_prop)
      (fun z hz => by unfold upperProfile; have := hz.1; have := a_pos; positivity)]
  have hnonneg : 0 ≤ avg a L x (upperProfile L) := by
    apply intervalIntegral.integral_nonneg hL
    intro z hz
    have := hz.1
    have := a_pos
    unfold upperProfile
    positivity
  rw [← ENNReal.ofReal_add hnonneg (by positivity)]
  congr 1
  have ha := a_pos.ne'
  have hd : 2 + a * L ≠ 0 := by have := a_pos; positivity
  have h₁ (z : ℝ) : HasDerivAt (upperProfile L) (a / (2 + a * L)) z := by
    unfold upperProfile
    convert ((hasDerivAt_const z (1 : ℝ)).add ((hasDerivAt_id z).const_mul a)).div_const
      (2 + a * L) using 1
    · rfl
    · ring
  have h₂ (z : ℝ) : HasDerivAt (fun _ => a / (2 + a * L)) 0 z := hasDerivAt_const _ _
  have h := avg_sub_deriv ha hx.1 hx.2 h₁ h₂ continuous_const
  simp only [zero_div, sub_zero] at h
  rw [h]
  have hratio (r d : ℝ) (hr : r ≠ 0) : r / d / r = 1 / d := by
    rw [div_right_comm, div_self hr]
  have hl : upperProfile L 0 - (a / (2 + a * L)) / a = 0 := by
    rw [hratio a _ ha]
    simp [upperProfile]
  have hr : upperProfile L L + (a / (2 + a * L)) / a = 1 := by
    rw [hratio a _ ha, upperProfile, ← add_div]
    convert div_self hd using 1
    ring
  rw [hl, hr]
  ring

end BGW.BranchingRandomWalk.CriticalProgenyMoments
