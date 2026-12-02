/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.BranchingRandomWalk.CriticalProgenyMoments
import BGW.Probability.ExponentialSums
import Mathlib.Probability.Moments.IntegrableExpMul

/-!
# Auxiliary exponential-law calculations for the derivative-martingale leaf limit
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace BGW.BranchingRandomWalk

private theorem derivativeMartingaleLeaf_integral_expMeasure_eq_integral_Ioi
    {r : ℝ} (hr : 0 < r) (g : ℝ → ℝ) :
    (∫ x, g x ∂expMeasure r) = ∫ x in Set.Ioi 0, r * Real.exp (-(r * x)) * g x := by
  change (∫ x, g x ∂volume.withDensity (exponentialPDF r)) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    (show Measurable (exponentialPDF r) from
      (measurable_exponentialPDFReal r).ennreal_ofReal)
    (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  calc
    (∫ x, (exponentialPDF r x).toReal • g x) =
        ∫ x in Set.Ici 0, r * Real.exp (-(r * x)) * g x := by
      conv_rhs => rw [← integral_indicator measurableSet_Ici]
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : 0 ≤ x
      · rw [Set.indicator_of_mem (show x ∈ Set.Ici 0 from hx)]
        simp only [smul_eq_mul]
        rw [exponentialPDF_of_nonneg hx,
          ENNReal.toReal_ofReal (mul_nonneg hr.le (Real.exp_pos _).le)]
      · have hxneg : x < 0 := lt_of_not_ge hx
        rw [exponentialPDF_of_neg hxneg]
        simp [Set.indicator_of_notMem (show x ∉ Set.Ici 0 from hx)]
    _ = _ := integral_Ici_eq_integral_Ioi

private theorem derivativeMartingaleLeaf_memLp_id_expMeasure
    {r : ℝ} (hr : 0 < r) : MemLp id 2 (expMeasure r) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  exact integrable_pow_of_integrable_exp_mul (X := id) (t := r / 2) (by positivity)
    (by simpa using (BGW.Probability.integral_exp_mul_expMeasure hr (by linarith : r / 2 < r)).1)
    (by simpa using (BGW.Probability.integral_exp_mul_expMeasure hr
      (by linarith : -(r / 2) < r)).1) 2

private theorem derivativeMartingaleLeaf_integral_id_expMeasure
    {r : ℝ} (hr : 0 < r) : (∫ x, x ∂expMeasure r) = 1 / r := by
  rw [show (∫ x, x ∂expMeasure r) = ∫ x, id x ∂expMeasure r from rfl,
    derivativeMartingaleLeaf_integral_expMeasure_eq_integral_Ioi hr]
  calc
    (∫ x in Set.Ioi 0, r * Real.exp (-(r * x)) * id x) =
        r * ∫ x in Set.Ioi 0, x ^ ((2 : ℝ) - 1) * Real.exp (-(r * x)) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      simp only [id_eq]
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
      ring
    _ = r * ((1 / r) ^ (2 : ℝ) * Real.Gamma 2) := by
      rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hr]
    _ = 1 / r := by
      rw [show Real.Gamma 2 = 1 by norm_num [Real.Gamma_add_one, Real.Gamma_one]]
      rw [Real.rpow_two]
      field_simp

end BGW.BranchingRandomWalk
