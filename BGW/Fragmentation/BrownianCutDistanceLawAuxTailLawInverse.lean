/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Fragmentation.BrownianCutDistanceLawAuxInput
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Integrable inverse distance under the Rayleigh marginal
-/

@[expose] public section

namespace BGW.Fragmentation.BrownianCutDistanceLaw

open Set Filter MeasureTheory ProbabilityTheory
open BGW.ContinuumTrees
open scoped ENNReal NNReal

noncomputable section

private def rayleighDensity (x : ℝ) : ℝ := x * Real.exp (-x ^ 2 / 2)

private theorem measurable_rayleighDensity : Measurable rayleighDensity := by
  unfold rayleighDensity
  fun_prop

private theorem integral_rayleighDensity (x : ℝ) (hx : 0 ≤ x) :
    ∫ t in Ioc 0 x, rayleighDensity t = 1 - Real.exp (-x ^ 2 / 2) := by
  have hDeriv (t : ℝ) :
      HasDerivAt (fun s : ℝ => -Real.exp (-(s ^ 2) / 2)) (rayleighDensity t) t := by
    have h : HasDerivAt (fun s : ℝ => -(s ^ 2) / 2) (-t) t := by
      convert (((hasDerivAt_id t).pow 2).neg.div_const (2 : ℝ)) using 1
      · rfl
      · change -t = -(2 * t ^ (2 - 1) * 1) / 2
        ring
    convert h.exp.neg using 1
    unfold rayleighDensity
    ring
  rw [← intervalIntegral.integral_of_le hx,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hDeriv t)]
  · norm_num
    ring
  · have hc : Continuous rayleighDensity := by unfold rayleighDensity; fun_prop
    exact hc.intervalIntegrable _ _

private def rayleighMeasure : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (fun x => ENNReal.ofReal (rayleighDensity x))

private theorem rayleighMeasure_Iic (x : ℝ) (hx : 0 ≤ x) :
    rayleighMeasure (Iic x) = ENNReal.ofReal (1 - Real.exp (-x ^ 2 / 2)) := by
  rw [rayleighMeasure, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic,
    show Iic x ∩ Ioi 0 = Ioc 0 x from inter_comm _ _]
  have hfin : IntegrableOn rayleighDensity (Ioc 0 x) :=
    (show Continuous rayleighDensity by unfold rayleighDensity; fun_prop).integrableOn_Icc
      |>.mono_set Ioc_subset_Icc_self
  have hnn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioc 0 x)] rayleighDensity :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ ht =>
      mul_nonneg ht.1.le (Real.exp_pos _).le
  rw [← ofReal_integral_eq_lintegral_ofReal hfin hnn, integral_rayleighDensity x hx]

private theorem map_distance_eq_rayleigh (i : ℕ)
    (hcdf : ∀ x : ℝ, 0 ≤ x →
      (brownianProbeCoordinatesLaw.toMeasure.map (brownianDistanceToProbe i)).real (Iic x) =
        1 - Real.exp (-x ^ 2 / 2)) :
    brownianProbeCoordinatesLaw.toMeasure.map (brownianDistanceToProbe i) = rayleighMeasure := by
  let μ := brownianProbeCoordinatesLaw.toMeasure.map (brownianDistanceToProbe i)
  apply Measure.ext_of_Iic
  intro x
  by_cases hx : 0 ≤ x
  · rw [rayleighMeasure_Iic x hx, ← hcdf x hx, measureReal_def]
    exact (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
  · rw [Measure.map_apply (BrownianCutDistanceLaw.measurable_distanceToProbe i)
      measurableSet_Iic, show (brownianDistanceToProbe i) ⁻¹' Iic x = ∅ by
        ext z
        exact iff_of_false (fun h => hx (dist_nonneg.trans h)) (notMem_empty _),
      measure_empty, rayleighMeasure, withDensity_apply _ measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic,
      show Iic x ∩ Ioi (0 : ℝ) = ∅ by
        exact eq_empty_iff_forall_notMem.mpr fun _ ht => hx (ht.2.le.trans ht.1),
      Measure.restrict_empty, lintegral_zero_measure]

/-- The nonnegative probe distance is positive almost surely under its Rayleigh marginal. -/
theorem ae_distanceToProbe_pos_of_cdf (i : ℕ)
    (hzero : (brownianProbeCoordinatesLaw.toMeasure.map (brownianDistanceToProbe i)).real
      (Iic 0) = 0) :
    ∀ᵐ z ∂brownianProbeCoordinatesLaw.toMeasure, 0 < brownianDistanceToProbe i z := by
  have hzero' := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hzero
  rw [Measure.map_apply (BrownianCutDistanceLaw.measurable_distanceToProbe i)
    measurableSet_Iic] at hzero'
  apply ae_iff.mpr
  change brownianProbeCoordinatesLaw.toMeasure {z | brownianDistanceToProbe i z ≤ 0} = 0 at hzero'
  simpa only [not_lt] using hzero'

/-- The exponential tail divided by distance is integrable under the Rayleigh marginal. -/
theorem integrable_inverseDistanceTail_of_cdf (i : ℕ)
    (hcdf : ∀ x : ℝ, 0 ≤ x →
      (brownianProbeCoordinatesLaw.toMeasure.map (brownianDistanceToProbe i)).real (Iic x) =
        1 - Real.exp (-x ^ 2 / 2)) (T : ℝ≥0) :
    Integrable (brownianInverseDistanceTail i T) brownianProbeCoordinatesLaw.toMeasure := by
  let f := fun t : ℝ => Real.exp (-(T : ℝ) * t) / t
  have hf : Measurable f := by unfold f; fun_prop
  change Integrable (f ∘ brownianDistanceToProbe i) _
  rw [← integrable_map_measure hf.aestronglyMeasurable
    (BrownianCutDistanceLaw.measurable_distanceToProbe i).aemeasurable,
    map_distance_eq_rayleigh i hcdf, rayleighMeasure]
  apply (integrable_withDensity_iff_integrable_smul' measurable_rayleighDensity.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mpr
  have hG : Integrable (fun t : ℝ => Real.exp (-(2⁻¹ : ℝ) * t ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num)
  refine hG.integrableOn.mono' ?_ ?_
  · exact (measurable_rayleighDensity.ennreal_ofReal.ennreal_toReal.smul hf).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    have hnn : 0 ≤ rayleighDensity t := mul_nonneg ht'.le (Real.exp_pos _).le
    rw [ENNReal.toReal_ofReal hnn, smul_eq_mul]
    have hprod : rayleighDensity t * f t =
        Real.exp (-t ^ 2 / 2) * Real.exp (-(T : ℝ) * t) := by
      unfold rayleighDensity f
      field_simp
    rw [hprod, Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ Real.exp (-t ^ 2 / 2) * 1 := mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.mpr (by nlinarith [T.coe_nonneg])) (Real.exp_pos _).le
      _ = _ := by ring_nf

end

end BGW.Fragmentation.BrownianCutDistanceLaw
