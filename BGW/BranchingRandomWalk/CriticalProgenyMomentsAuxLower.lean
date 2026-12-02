/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalProgenyMomentsAuxBounds
import all BGW.BranchingRandomWalk.CriticalProgenyMomentsAuxLaplace

/-!
# The first moment of all lower exits
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal Classical

namespace BGW.BranchingRandomWalk.CriticalProgenyMoments

private theorem rho_lt_a : ρ < a := by rw [a_eq]; linarith [rho_lt_half]

/-- The expected exponential weight of the tilted walk's lower overshoot. -/
private def overshootFactor : ℝ := a / (a - ρ)

private theorem overshootFactor_pos : 0 < overshootFactor :=
  div_pos a_pos (sub_pos.mpr rho_lt_a)

/-- The weighted lower-exit probability inside the interval. -/
private def lowerProfile (L z : ℝ) : ℝ := overshootFactor * upperProfile L (L - z)

private theorem lintegral_Q_lower_tail {x : ℝ} (hx : 0 ≤ x) :
    (∫⁻ u in Iio (-x), ENNReal.ofReal (Real.exp (-ρ * (x + u))) ∂Q) =
      ENNReal.ofReal (overshootFactor * Real.exp (-a * x) / 2) := by
  have ha := a_pos
  have hd := sub_pos.mpr rho_lt_a
  rw [Q_eq_density, restrict_withDensity measurableSet_Iio,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  have hfun : (fun u : ℝ => ENNReal.ofReal (a / 2 * Real.exp (-a * |u|)) *
      ENNReal.ofReal (Real.exp (-ρ * (x + u)))) =ᵐ[volume.restrict (Iio (-x))] fun u =>
        ENNReal.ofReal ((a / 2 * Real.exp (-ρ * x)) * Real.exp ((a - ρ) * u)) := by
    filter_upwards [ae_restrict_mem measurableSet_Iio] with u hu
    change u < -x at hu
    rw [abs_of_nonpos (by linarith : u ≤ 0),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ a / 2 * Real.exp (-a * -u))]
    congr 1
    rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp only [Pi.mul_apply]
  have hint : IntegrableOn (fun u : ℝ => Real.exp ((a - ρ) * u)) (Iio (-x)) :=
    (integrableOn_exp_mul_Iic hd (-x)).mono_set Iio_subset_Iic_self
  rw [lintegral_congr_ae hfun, ← ofReal_integral_eq_lintegral_ofReal,
    integral_const_mul, ← integral_Iic_eq_integral_Iio, integral_exp_mul_Iic hd]
  · congr 1
    rw [mul_div_assoc, ← mul_div_assoc, mul_assoc, ← Real.exp_add]
    have he : -ρ * x + (a - ρ) * -x = -a * x := by ring
    rw [he, overshootFactor]
    ring
  · exact hint.const_mul _
  · exact ae_of_all _ fun _ => by positivity

/-- The tilted lower-exit weight including starts outside the interval. -/
private def lowerBoundary (L z : ℝ) : ℝ≥0∞ :=
  if z ∈ Icc 0 L then ENNReal.ofReal (lowerProfile L z)
  else if z < 0 then ENNReal.ofReal (Real.exp (-ρ * z)) else 0

private theorem measurable_lowerBoundary (L : ℝ) : Measurable (lowerBoundary L) := by
  unfold lowerBoundary lowerProfile upperProfile
  exact Measurable.ite measurableSet_Icc (by fun_prop)
    (Measurable.ite (measurableSet_lt measurable_id measurable_const)
      (by fun_prop) measurable_const)

private theorem lintegral_lowerBoundary {L x : ℝ} (hx : x ∈ Icc 0 L) :
    (∫⁻ u, lowerBoundary L (x + u) ∂Q) = ENNReal.ofReal (lowerProfile L x) := by
  have hL := hx.1.trans hx.2
  have ha := a_pos
  have hc := overshootFactor_pos
  have hd : 0 < 2 + a * L := by positivity
  have hcont : Continuous (lowerProfile L) := by unfold lowerProfile upperProfile; fun_prop
  have hnonneg (z : ℝ) (hz : z ∈ Icc 0 L) : 0 ≤ lowerProfile L z := by
    have := sub_nonneg.mpr hz.2
    unfold lowerProfile upperProfile
    positivity
  have he : (fun u : ℝ => lowerBoundary L (x + u)) = fun u =>
      (Icc 0 L).indicator (fun z => ENNReal.ofReal (lowerProfile L z)) (x + u) +
        (Iio (-x)).indicator (fun u => ENNReal.ofReal (Real.exp (-ρ * (x + u)))) u := by
    funext u
    by_cases hx' : x + u ∈ Icc 0 L
    · have hn : u ∉ Iio (-x) := by
        change ¬u < -x
        linarith [hx'.1]
      simp [lowerBoundary, hx', hn]
    · have hiff : u < -x ↔ x + u < 0 := by constructor <;> intro h <;> linarith
      simp [lowerBoundary, hx', indicator_apply, hiff]
  have hm : Measurable (fun u : ℝ =>
      (Icc 0 L).indicator (fun z => ENNReal.ofReal (lowerProfile L z)) (x + u)) :=
    (hcont.measurable.ennreal_ofReal.indicator measurableSet_Icc).comp
      (measurable_const.add measurable_id)
  rw [he, lintegral_add_left hm, lintegral_indicator measurableSet_Iio,
    lintegral_Q_lower_tail hx.1, lintegral_box_Q hL hcont hnonneg]
  have hAvg : 0 ≤ avg a L x (lowerProfile L) := by
    apply intervalIntegral.integral_nonneg hL
    intro z hz
    exact mul_nonneg (by positivity) (hnonneg z hz)
  rw [← ENNReal.ofReal_add hAvg (by positivity)]
  congr 1
  let d := -overshootFactor * a / (2 + a * L)
  have h₁ (z : ℝ) : HasDerivAt (lowerProfile L) d z := by
    unfold lowerProfile upperProfile d
    have h := (hasDerivAt_const z L).sub (hasDerivAt_id z)
    convert (((hasDerivAt_const z (1 : ℝ)).add (h.const_mul a)).div_const
      (2 + a * L)).const_mul overshootFactor using 1
    · rfl
    · simp
      ring
  have h₂ (z : ℝ) : HasDerivAt (fun _ => d) 0 z := hasDerivAt_const _ _
  have h := avg_sub_deriv ha.ne' hx.1 hx.2 h₁ h₂ continuous_const
  simp only [zero_div, sub_zero] at h
  rw [h]
  have hdiv : d / a = -overshootFactor / (2 + a * L) := by
    unfold d
    rw [div_right_comm, mul_div_cancel_right₀ _ ha.ne']
  have hleft : lowerProfile L 0 - d / a = overshootFactor := by
    rw [hdiv, lowerProfile, upperProfile, sub_zero, ← mul_div_assoc, ← sub_div]
    rw [show overshootFactor * (1 + a * L) - -overshootFactor =
      overshootFactor * (2 + a * L) by ring, mul_div_cancel_right₀ _ hd.ne']
  have hright : lowerProfile L L + d / a = 0 := by
    rw [hdiv, lowerProfile, upperProfile, sub_self, mul_zero, add_zero, mul_one_div,
      neg_div, add_neg_cancel]
  rw [hleft, hright]
  ring

/-- The first-moment comparison function on real positions. -/
private def lowerMeanBound (L z : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (ρ * z)) * lowerBoundary L z

private theorem measurable_lowerMeanBound (L : ℝ) : Measurable (lowerMeanBound L) :=
  (by fun_prop : Measurable (fun z => ENNReal.ofReal (Real.exp (ρ * z)))).mul
    (measurable_lowerBoundary L)

private theorem lowerMeanBound_of_neg {L z : ℝ} (hz : z < 0) : lowerMeanBound L z = 1 := by
  have hn : z ∉ Icc 0 L := fun h => (not_le_of_gt hz) h.1
  unfold lowerMeanBound lowerBoundary
  simp only [ite_eq_right hn, ite_eq_left hz, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
    ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one]

private theorem lowerMeanBound_of_mem {L z : ℝ} (hz : z ∈ Icc 0 L) :
    lowerMeanBound L z = ENNReal.ofReal (Real.exp (ρ * z) * lowerProfile L z) := by
  simp only [lowerMeanBound, lowerBoundary, ite_eq_left hz,
    ENNReal.ofReal_mul (Real.exp_nonneg _)]

private theorem lintegral_lowerMeanBound {L x : ℝ} (hx : x ∈ Icc 0 L) :
    (∫⁻ u, lowerMeanBound L (x + u) ∂intensity sharedShiftCriticalBinaryLawAux) =
      lowerMeanBound L x := by
  have hm : Measurable (fun u => lowerBoundary L (x + u)) :=
    (measurable_lowerBoundary L).comp (measurable_const.add measurable_id)
  unfold lowerMeanBound
  rw [lintegral_tilted_step x hm, lintegral_lowerBoundary hx, lowerBoundary, ite_eq_left hx]

end BGW.BranchingRandomWalk.CriticalProgenyMoments
