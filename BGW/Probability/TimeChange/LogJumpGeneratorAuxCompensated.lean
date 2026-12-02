/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.TimeChange.LogJumpGeneratorAuxIntegrability
public import Mathlib.Analysis.Calculus.Taylor

import Mathlib.Analysis.Calculus.Deriv.Support

/-!
# The compensated quadratic bound and Lévy integrability

Taylor's first-order remainder bound controls small jumps, and compact support controls large
jumps. The valid Lévy moment condition then gives integrability of the compensated increment.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal NNReal Topology ProbabilityTheory ZeroAtInfty

namespace BGW.Probability.TimeChange

open BGW.Skorokhod BGW.Probability.Feller

namespace LogJumpApproximation

/-- A smooth compactly supported increment has a global compensated quadratic bound. -/
theorem exists_levyCompensated_quadratic_bound (f : ℝ → ℝ) (hf : f ∈ smoothCompactSupportTestSet) (x : ℝ) :
    ∃ C : ℝ, ∀ y,
      |f (x + y) - f x - Set.indicator (Icc (-1) 1) (fun z => deriv f x * z) y| ≤
        C * min 1 (y ^ 2) := by
  let f₀ : C₀(ℝ, ℝ) := {
    toFun := f
    continuous_toFun := hf.1.continuous
    zero_at_infty' := hf.2.is_zero_at_infty }
  obtain ⟨Cf, hCf⟩ := f₀.isBounded_range.subset_closedBall 0
  have hfbound (z : ℝ) : |f z| ≤ Cf := by
    simpa [f₀, Real.dist_eq] using Metric.mem_closedBall.1 (hCf ⟨z, rfl⟩)
  have hd2cont : Continuous (deriv (deriv f)) := by
    have h := contDiff_iff_iteratedDeriv.1 hf.1 |>.1 2 (by norm_num)
    simpa only [show 2 = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one,
      iteratedDeriv_zero] using h
  let d₂ : C₀(ℝ, ℝ) := {
    toFun := deriv (deriv f)
    continuous_toFun := hd2cont
    zero_at_infty' := hf.2.deriv.deriv.is_zero_at_infty }
  obtain ⟨C₂, hC₂⟩ := d₂.isBounded_range.subset_closedBall 0
  have hd2bound (z : ℝ) : |deriv (deriv f) z| ≤ C₂ := by
    simpa [d₂, Real.dist_eq] using Metric.mem_closedBall.1 (hC₂ ⟨z, rfl⟩)
  let C := max C₂ (2 * Cf)
  refine ⟨C, fun y => ?_⟩
  by_cases hy : y ∈ Icc (-1 : ℝ) 1
  · rw [Set.indicator_of_mem hy]
    by_cases hy0 : y = 0
    · simp [hy0]
    have hne : x ≠ x + y := by
      intro h
      apply hy0
      linarith
    have hcont1 : ContDiffOn ℝ 1 f (uIcc x (x + y)) := hf.1.contDiffOn.of_le (by norm_num)
    have hcont2 : ContDiffOn ℝ 2 f (uIcc x (x + y)) := hf.1.contDiffOn.of_le (by norm_num)
    have hdiff : DifferentiableOn ℝ (iteratedDerivWithin 1 f (uIcc x (x + y)))
        (uIoo x (x + y)) := by
      apply DifferentiableOn.mono _ uIoo_subset_uIcc_self
      exact hcont2.differentiableOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_uIcc hne)
    obtain ⟨z, hz, heq⟩ := taylor_mean_remainder_cauchy hne hcont1 hdiff
    have hxmem : x ∈ uIcc x (x + y) := by simp
    have hderiv : iteratedDerivWithin 1 f (uIcc x (x + y)) x = deriv f x := by
      have hf1 : ContDiff ℝ 1 f := hf.1.of_le (by norm_num)
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne) hf1.contDiffAt hxmem,
        iteratedDeriv_one]
    have htaylor : taylorWithinEval f 1 (uIcc x (x + y)) x (x + y) =
        f x + deriv f x * y := by
      rw [taylorWithinEval_succ, taylor_within_zero_eval]
      simp only [Nat.factorial_zero, Nat.cast_one, hderiv]
      ring
    rw [htaylor] at heq
    have hzmem : z ∈ uIcc x (x + y) := uIoo_subset_uIcc_self hz
    have hsecond : iteratedDerivWithin 2 f (uIcc x (x + y)) z = deriv (deriv f) z := by
      have hf2 : ContDiff ℝ 2 f := hf.1.of_le (by norm_num)
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne) hf2.contDiffAt hzmem]
      simp only [show 2 = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_zero]
    have hdist : |x + y - z| ≤ |y| := by
      calc
        |x + y - z| = dist z (x + y) := by rw [Real.dist_eq, abs_sub_comm]
        _ ≤ dist x (x + y) := Real.dist_right_le_of_mem_uIcc hzmem
        _ = |y| := by
          rw [Real.dist_eq, show x - (x + y) = -y by ring, abs_neg]
    have hnorm : ‖iteratedDerivWithin 2 f (uIcc x (x + y)) z‖ ≤ C := by
      rw [hsecond, Real.norm_eq_abs]
      exact (hd2bound z).trans (le_max_left _ _)
    have hC0 : 0 ≤ C := (norm_nonneg _).trans hnorm
    have hy2 : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
    calc
      |f (x + y) - f x - deriv f x * y| =
          |f (x + y) - (f x + deriv f x * y)| := by ring_nf
      _ =
          ‖iteratedDerivWithin 2 f (uIcc x (x + y)) z‖ * |x + y - z| * |y| := by
        rw [heq]
        simp [abs_mul, Real.norm_eq_abs]
      _ ≤ C * |y| * |y| := by gcongr
      _ = C * y ^ 2 := by rw [← sq_abs y]; ring
      _ ≤ C * min 1 (y ^ 2) := by rw [min_eq_right hy2]
  · rw [Set.indicator_of_notMem hy, sub_zero]
    have hyabs : 1 < |y| := by
      by_contra h
      exact hy (abs_le.1 (le_of_not_gt h))
    have hy2 : 1 < y ^ 2 := by
      have hsq : (1 : ℝ) ^ 2 < |y| ^ 2 := (sq_lt_sq₀ (by norm_num) (abs_nonneg y)).2 hyabs
      simpa [sq_abs] using hsq
    have hmin : min 1 (y ^ 2) = 1 := min_eq_left hy2.le
    calc
      |f (x + y) - f x| ≤ |f (x + y)| + |f x| := abs_sub _ _
      _ ≤ Cf + Cf := add_le_add (hfbound _) (hfbound _)
      _ ≤ C * min 1 (y ^ 2) := by
        rw [hmin, mul_one, ← two_mul]
        exact le_max_right _ _

/-- The compensated increment is integrable against every valid Lévy measure of
[BertoinKortchemski2016]. -/
theorem integrable_levy_compensated (data : LogJumpGeneratorData)
    (hdata : validLevyData data)
    (f : ℝ → ℝ) (hf : f ∈ smoothCompactSupportTestSet) (x : ℝ) :
    Integrable (fun y => f (x + y) - f x -
      Set.indicator (Icc (-1) 1) (fun z => deriv f x * z) y) data.Pi := by
  obtain ⟨C, hC⟩ := exists_levyCompensated_quadratic_bound f hf x
  have hmoment : Integrable (fun y => min 1 (y ^ 2)) data.Pi := hdata.2.2.2
  apply (hmoment.const_mul |C|).mono'
  · apply AEStronglyMeasurable.sub
    · exact ((hf.1.continuous.comp (continuous_const.add continuous_id)).sub
        continuous_const).aestronglyMeasurable
    · apply StronglyMeasurable.aestronglyMeasurable
      exact (continuous_const.mul continuous_id).stronglyMeasurable.indicator measurableSet_Icc
  · filter_upwards [] with y
    have hbound := (hC y).trans (mul_le_mul_of_nonneg_right (le_abs_self C)
      (le_min zero_le_one (sq_nonneg y)))
    simpa [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (sq_nonneg y))] using hbound

end LogJumpApproximation
end BGW.Probability.TimeChange
