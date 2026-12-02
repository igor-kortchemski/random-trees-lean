/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.ExpLogBounds
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.NumberTheory.Harmonic.GammaDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Auxiliary integrals for the index-one stable kernel

Proves the local and tail integrability and integral formulas needed for the Lévy–Khintchine
kernel,
including its normalization at parameter one.

Adapted from the formalization of arXiv:2503.07530 (Kortchemski–Vetter), modules
`SubcriticalCauchy/StableKernel.lean`, `SubcriticalCauchy/StableLaplaceAux.lean` (lines 1–341 and
745 to the end), and `SubcriticalCauchy/TruncatedExponentialAux.lean` through its new public BGW
estimate. Unnecessary Cauchy uniqueness, tightness, and measure-convergence imports were omitted.
The two kernel definitions and `stableKernelIntegral_one` are public; the remaining helper
declarations retain their source visibility. The proof that `(1 - exp (-x)) log x → 0` at `0`
uses `ring_nf` rather than `ring`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace BGW.StableTrees.IndexOne

noncomputable section

/-- The integrand kernel `e^{-s x} - 1 + s x 1_{x ≤ 1}`. -/
def stableKernel (s x : ℝ) : ℝ :=
  Real.exp (-s * x) - 1 + if x ≤ 1 then s * x else 0

/-- The Laplace exponent `∫_0^∞ stableKernel s x / x² dx`. -/
def stableKernelIntegral (s : ℝ) : ℝ :=
  ∫ x in Set.Ioi 0, stableKernel s x / x ^ 2


private lemma intervalIntegral_zero_one_eq_of_update
    {F G : ℝ → ℝ} (hzero : Tendsto F (𝓝[≠] 0) (𝓝 0))
    (hcont : ContinuousOn F (Set.Ioi 0))
    (hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (G x) x)
    (hG : IntervalIntegrable G volume 0 1) :
    ∫ x in (0 : ℝ)..1, G x = F 1 := by
  let U : ℝ → ℝ := Function.update F 0 0
  have hUzero : ContinuousAt U 0 := continuousAt_update_same.mpr hzero
  have hUcont : ContinuousOn U (Set.Icc 0 1) := by
    intro x hx
    by_cases hx0 : x = 0
    · subst x
      exact hUzero.continuousWithinAt
    · have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
      apply ContinuousAt.continuousWithinAt
      apply (hcont.continuousAt (Ioi_mem_nhds hxpos)).congr_of_eventuallyEq
        ((eventually_ne_nhds hx0).mono fun y hy => Function.update_of_ne hy 0 F)
  have hUderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt U (G x) x := by
    intro x hx
    apply (hderiv x hx).congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds hx.1.ne'] with y hy
    exact Function.update_of_ne hy 0 F
  have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one hUcont
    (fun x hx => (hUderiv x hx).hasDerivWithinAt) hG
  simpa [U, Function.update_of_ne zero_ne_one] using h

private lemma stable_g_hasDerivAt (x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.exp (-y) - 1 + y) (1 - Real.exp (-x)) x := by
  convert ((hasDerivAt_neg x).exp.sub_const 1).add (hasDerivAt_id x) using 1
  · funext y
    simp only [Pi.add_apply, id_eq]
  · ring

private lemma integrable_stableKernel_unit :
    IntegrableOn (fun x : ℝ => (Real.exp (-x) - 1 + x) / x ^ 2) (Set.Ioc 0 1) := by
  have hb : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioc 0 1) :=
    (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne) (hC := enorm_ne_top))
  apply hb.mono'
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioc
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx
    have hx0 : 0 < x := hx.1
    positivity
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx0 : 0 < x := hx.1
    have hx1 : x ≤ 1 := hx.2
    have hlo : 0 ≤ Real.exp (-x) - 1 + x := by
      linarith [Real.add_one_le_exp (-x)]
    have hup : Real.exp (-x) - 1 + x ≤ x ^ 2 := by
      have h := BGW.Probability.exp_le_one_add_add_sq_mul_exp_max (-x)
      rw [show max (-x) 0 = 0 from max_eq_right (by linarith), Real.exp_zero, mul_one] at h
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hlo (sq_nonneg x))]
    exact (div_le_one (sq_pos_of_pos hx0)).mpr hup

private lemma integrable_ein_unit :
    IntegrableOn (fun x : ℝ => (1 - Real.exp (-x)) / x) (Set.Ioc 0 1) := by
  have hb : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioc 0 1) :=
    (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne) (hC := enorm_ne_top))
  apply hb.mono'
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioc
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx
    have hx0 : 0 < x := hx.1
    positivity
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx0 : 0 < x := hx.1
    have hlo : 0 ≤ 1 - Real.exp (-x) := by
      linarith [Real.exp_le_one_iff.mpr (by linarith : -x ≤ 0)]
    have hup : 1 - Real.exp (-x) ≤ x := by linarith [Real.add_one_le_exp (-x)]
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hlo hx0.le)]
    exact (div_le_one hx0).mpr hup

private lemma integral_stableKernel_unit_formula :
    (∫ x in (0 : ℝ)..1, (Real.exp (-x) - 1 + x) / x ^ 2) =
      -Real.exp (-1) + ∫ x in (0 : ℝ)..1, (1 - Real.exp (-x)) / x := by
  have hzero : Tendsto (fun x : ℝ => (Real.exp (-x) - 1 + x) / x) (𝓝[≠] 0) (𝓝 0) := by
    have h := (hasDerivAt_iff_tendsto_slope.mp (stable_g_hasDerivAt 0))
    convert h using 1
    · ext x
      simp [slope]
      ring
    · norm_num
  have hcont : ContinuousOn (fun x : ℝ => (Real.exp (-x) - 1 + x) / x) (Set.Ioi 0) := by
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx
    exact ne_of_gt hx
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ => (Real.exp (-y) - 1 + y) / y)
        ((1 - Real.exp (-x)) / x - (Real.exp (-x) - 1 + x) / x ^ 2) x := by
    intro x hx
    have h := (stable_g_hasDerivAt x).div (hasDerivAt_id x) hx.1.ne'
    convert h using 1
    · funext y
      simp only [Pi.div_apply, id_eq]
    · dsimp [id]
      field_simp
  have hG : IntervalIntegrable (fun x : ℝ => (1 - Real.exp (-x)) / x -
      (Real.exp (-x) - 1 + x) / x ^ 2) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (integrable_ein_unit.sub integrable_stableKernel_unit)
  have h := intervalIntegral_zero_one_eq_of_update hzero hcont hderiv hG
  have hsplit : (∫ x in (0 : ℝ)..1, (1 - Real.exp (-x)) / x) -
      ∫ x in (0 : ℝ)..1, (Real.exp (-x) - 1 + x) / x ^ 2 = Real.exp (-1) := by
    calc
      (∫ x in (0 : ℝ)..1, (1 - Real.exp (-x)) / x) -
          ∫ x in (0 : ℝ)..1, (Real.exp (-x) - 1 + x) / x ^ 2 =
          ∫ x in (0 : ℝ)..1, ((1 - Real.exp (-x)) / x -
            (Real.exp (-x) - 1 + x) / x ^ 2) :=
        (intervalIntegral.integral_sub
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 integrable_ein_unit)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
            integrable_stableKernel_unit)).symm
      _ = (Real.exp (-1) - 1 + 1) / 1 := h
      _ = Real.exp (-1) := by norm_num
  linarith

private lemma integrableOn_exp_mul_log :
    IntegrableOn (fun x : ℝ => Real.exp (-x) * Real.log x) (Set.Ioi 0) := by
  apply Integrable.mono' (g := fun x : ℝ => (2 * x ^ (- (1 : ℝ) / 2) + x) * Real.exp (-x))
  · have hint := (integrableOn_rpow_mul_exp_neg_mul_rpow (s := -1 / 2) (p := 1) (b := 1)
      (by norm_num) one_pos one_pos).const_mul 2 |>.add
        (integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (b := 1)
          (by norm_num) one_pos one_pos)
    convert hint using 1
    ext x
    simp [Pi.add_apply, neg_mul, Real.rpow_one, add_mul, mul_assoc]
  · fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := hx
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-x))]
    rw [mul_comm (Real.exp (-x))]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos (-x)).le
    rw [abs_le]
    constructor
    · linarith [Real.neg_rpow_div_le_log hx0.le one_half_pos]
    · exact (Real.log_le_self hx0.le).trans (le_add_of_nonneg_left (by positivity))

private lemma integrableOn_exp_div_self_tail :
    IntegrableOn (fun x : ℝ => Real.exp (-x) / x) (Set.Ioi 1) := by
  apply (integrableOn_exp_neg_Ioi 1).mono'
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx
    exact ne_of_gt (zero_lt_one.trans hx)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : 1 < x := hx
    have hx0 : 0 < x := zero_lt_one.trans hx1
    rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) hx0)]
    rw [div_le_iff₀ hx0]
    nlinarith [Real.exp_pos (-x)]

private lemma integrableOn_exp_mul_log_tail :
    IntegrableOn (fun x : ℝ => Real.exp (-x) * Real.log x) (Set.Ioi 1) :=
  integrableOn_exp_mul_log.mono_set (Set.Ioi_subset_Ioi zero_le_one)

private lemma integrableOn_stableKernel_tail :
    IntegrableOn (fun x : ℝ => (Real.exp (-x) - 1) / x ^ 2) (Set.Ioi 1) := by
    have hp : IntegrableOn (fun x : ℝ => 2 * x ^ (-2 : ℝ)) (Set.Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul 2
    apply hp.mono'
    · have hc : ContinuousOn (fun x : ℝ => (Real.exp (-x) - 1) / x ^ 2) (Set.Ioi 1) := by
        apply ContinuousOn.div (by fun_prop) (by fun_prop)
        intro x hx
        exact pow_ne_zero _ (ne_of_gt (zero_lt_one.trans hx))
      exact hc.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx1 : 1 < x := hx
      have hx0 : 0 < x := zero_lt_one.trans hx1
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hx0)]
      have he : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hr : x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hx0.le, Real.rpow_natCast]
      rw [hr]
      calc
        |Real.exp (-x) - 1| / x ^ 2 ≤ 2 / x ^ 2 := by
          apply div_le_div_of_nonneg_right _ (sq_pos_of_pos hx0).le
          calc
            |Real.exp (-x) - 1| ≤ Real.exp (-x) + 1 := by
              simpa [abs_of_pos (Real.exp_pos (-x))] using abs_sub (Real.exp (-x)) 1
            _ ≤ 2 := by
              linarith
        _ = 2 * (x ^ 2)⁻¹ := by ring
private lemma integral_stableKernel_tail_formula :
    (∫ x in Set.Ioi 1, (Real.exp (-x) - 1) / x ^ 2) =
      (Real.exp (-1) - 1) - ∫ x in Set.Ioi 1, Real.exp (-x) / x := by
  have hI : IntegrableOn (fun x : ℝ => (Real.exp (-x) - 1) / x ^ 2) (Set.Ioi 1) := by
    have hp : IntegrableOn (fun x : ℝ => 2 * x ^ (-2 : ℝ)) (Set.Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul 2
    apply hp.mono'
    · have hc : ContinuousOn (fun x : ℝ => (Real.exp (-x) - 1) / x ^ 2) (Set.Ioi 1) := by
        apply ContinuousOn.div (by fun_prop) (by fun_prop)
        intro x hx
        exact pow_ne_zero _ (ne_of_gt (zero_lt_one.trans hx))
      exact hc.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx1 : 1 < x := hx
      have hx0 : 0 < x := zero_lt_one.trans hx1
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hx0)]
      have he : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hr : x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hx0.le, Real.rpow_natCast]
      rw [hr]
      calc
        |Real.exp (-x) - 1| / x ^ 2 ≤ 2 / x ^ 2 := by
          apply div_le_div_of_nonneg_right _ (sq_pos_of_pos hx0).le
          calc
            |Real.exp (-x) - 1| ≤ Real.exp (-x) + 1 := by
              simpa [abs_of_pos (Real.exp_pos (-x))] using abs_sub (Real.exp (-x)) 1
            _ ≤ 2 := by linarith
        _ = 2 * (x ^ 2)⁻¹ := by ring
  have hderiv : ∀ x ∈ Set.Ici (1 : ℝ),
      HasDerivAt (fun y : ℝ => -(Real.exp (-y) - 1) / y)
        ((Real.exp (-x) - 1) / x ^ 2 + Real.exp (-x) / x) x := by
    intro x hx
    have hx0 : 0 < x := zero_lt_one.trans_le hx
    have hg : HasDerivAt (fun y : ℝ => Real.exp (-y) - 1) (-Real.exp (-x)) x := by
      convert (hasDerivAt_neg x).exp.sub_const 1 using 1 ; ring
    have h := hg.neg.div (hasDerivAt_id x) hx0.ne'
    convert h using 1
    · funext y
      simp only [Pi.neg_apply, Pi.div_apply, id_eq]
    · dsimp [id]
      field_simp
      ring
  have hlim : Tendsto (fun x : ℝ => -(Real.exp (-x) - 1) / x) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.sub_const 1).div_atTop tendsto_id
    convert h.neg using 1
    · ext x
      simp only [id_eq]
      ring
    · simp
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (hI.add integrableOn_exp_div_self_tail) hlim
  rw [integral_add hI integrableOn_exp_div_self_tail] at h
  norm_num at h
  linarith

private lemma integral_ein_log_unit_formula :
    (∫ x in (0 : ℝ)..1, (1 - Real.exp (-x)) / x) =
      -(∫ x in (0 : ℝ)..1, Real.exp (-x) * Real.log x) := by
  have hzero : Tendsto (fun x : ℝ => (1 - Real.exp (-x)) * Real.log x)
      (𝓝[≠] 0) (𝓝 0) := by
    have hg : HasDerivAt (fun y : ℝ => 1 - Real.exp (-y)) (Real.exp 0) 0 := by
      convert hasDerivAt_const (x := 0) (c := (1 : ℝ)) |>.sub
        ((hasDerivAt_neg 0).exp) using 1
      ring_nf
    have hs := hasDerivAt_iff_tendsto_slope.mp hg
    have hlog : Tendsto (fun x : ℝ => x * Real.log x) (𝓝[≠] 0) (𝓝 0) :=
      by simpa using (Real.continuous_mul_log.tendsto 0).mono_left nhdsWithin_le_nhds
    have h := hs.mul hlog
    simp only [mul_zero] at h
    convert h using 1
    · ext x
      by_cases hx : x = 0
      · subst x
        simp
      · simp [slope]
        field_simp
  have hcont : ContinuousOn (fun x : ℝ => (1 - Real.exp (-x)) * Real.log x) (Set.Ioi 0) := by
    apply ContinuousOn.mul (by fun_prop)
    apply ContinuousOn.log (by fun_prop)
    intro x hx
    exact ne_of_gt hx
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ => (1 - Real.exp (-y)) * Real.log y)
        (Real.exp (-x) * Real.log x + (1 - Real.exp (-x)) / x) x := by
    intro x hx
    have hg : HasDerivAt (fun y : ℝ => 1 - Real.exp (-y)) (Real.exp (-x)) x := by
      convert hasDerivAt_const (x := x) (c := (1 : ℝ)) |>.sub
        ((hasDerivAt_neg x).exp) using 1
      ring
    convert hg.mul (Real.hasDerivAt_log hx.1.ne') using 1 ; field_simp
  have hG : IntervalIntegrable (fun x : ℝ => Real.exp (-x) * Real.log x +
      (1 - Real.exp (-x)) / x) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (integrableOn_exp_mul_log.mono_set Set.Ioc_subset_Ioi_self).add integrable_ein_unit
  have h := intervalIntegral_zero_one_eq_of_update hzero hcont hderiv hG
  rw [intervalIntegral.integral_add
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
      (integrableOn_exp_mul_log.mono_set Set.Ioc_subset_Ioi_self))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 integrable_ein_unit)] at h
  norm_num at h
  linarith

private lemma integral_exp_div_log_tail_formula :
    (∫ x in Set.Ioi 1, Real.exp (-x) / x) =
      ∫ x in Set.Ioi 1, Real.exp (-x) * Real.log x := by
  have hderiv : ∀ x ∈ Set.Ici (1 : ℝ),
      HasDerivAt (fun y : ℝ => -Real.exp (-y) * Real.log y)
        (Real.exp (-x) * Real.log x - Real.exp (-x) / x) x := by
    intro x hx
    have hx0 : 0 < x := zero_lt_one.trans_le hx
    convert ((hasDerivAt_neg x).exp.neg.mul (Real.hasDerivAt_log hx0.ne')) using 1
    simp only [Pi.neg_apply]
    ring
  have hexp : Tendsto (fun x : ℝ => Real.exp (-x) * Real.log x) atTop (𝓝 0) := by
    apply squeeze_zero' (g := fun x : ℝ => Real.exp (-x) * x)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      exact mul_nonneg (Real.exp_nonneg _) (Real.log_nonneg hx)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      exact mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (Real.exp_nonneg _)
    · simpa [Real.rpow_one, mul_comm] using
        tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 : ℝ) 1 one_pos
  have hlim : Tendsto (fun x : ℝ => -Real.exp (-x) * Real.log x) atTop (𝓝 0) := by
    simpa using hexp.neg
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_exp_mul_log_tail.sub integrableOn_exp_div_self_tail) hlim
  rw [integral_sub integrableOn_exp_mul_log_tail integrableOn_exp_div_self_tail] at h
  norm_num at h
  linarith

/-- The index-one stable kernel integral at parameter one equals Euler's constant minus one. -/
theorem stableKernelIntegral_one :
    stableKernelIntegral 1 = Real.eulerMascheroniConstant - 1 := by
  have hlocal : (∫ x in Set.Ioc 0 1, stableKernel 1 x / x ^ 2) =
      -Real.exp (-1) + ∫ x in Set.Ioc 0 1, (1 - Real.exp (-x)) / x := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    rw [← intervalIntegral.integral_of_le zero_le_one]
    calc
      (∫ x in (0 : ℝ)..1, stableKernel 1 x / x ^ 2) =
          ∫ x in (0 : ℝ)..1, (Real.exp (-x) - 1 + x) / x ^ 2 := by
        apply intervalIntegral.integral_congr
        intro x hx
        have hx1 : x ≤ 1 := by
          have hx' : x ∈ Set.Icc (0 : ℝ) 1 := by
            simpa [Set.uIcc_of_le zero_le_one] using hx
          exact hx'.2
        simp [stableKernel, hx1]
      _ = _ := integral_stableKernel_unit_formula
  have htail : (∫ x in Set.Ioi 1, stableKernel 1 x / x ^ 2) =
      (Real.exp (-1) - 1) - ∫ x in Set.Ioi 1, Real.exp (-x) / x := by
    calc
      (∫ x in Set.Ioi 1, stableKernel 1 x / x ^ 2) =
          ∫ x in Set.Ioi 1, (Real.exp (-x) - 1) / x ^ 2 := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        have hx1 : 1 < x := hx
        simp [stableKernel, not_le.mpr hx1]
      _ = _ := integral_stableKernel_tail_formula
  have hA : (∫ x in Set.Ioc 0 1, (1 - Real.exp (-x)) / x) =
      -(∫ x in Set.Ioc 0 1, Real.exp (-x) * Real.log x) := by
    rw [← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_of_le zero_le_one]
    exact integral_ein_log_unit_formula
  have hsplit : (∫ x in Set.Ioi 0, stableKernel 1 x / x ^ 2) =
      (∫ x in Set.Ioc 0 1, stableKernel 1 x / x ^ 2) +
        ∫ x in Set.Ioi 1, stableKernel 1 x / x ^ 2 := by
    rw [← intervalIntegral.integral_interval_add_Ioi'
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
        (integrable_stableKernel_unit.congr_fun (fun x hx => by simp [stableKernel, hx.2])
          measurableSet_Ioc))
      (integrableOn_stableKernel_tail.congr_fun (fun x hx => by
        have hx1 : 1 < x := hx
        simp [stableKernel, not_le.mpr hx1]) measurableSet_Ioi)]
    rw [intervalIntegral.integral_of_le zero_le_one]
  have hlogsplit : (∫ x in Set.Ioi 0, Real.exp (-x) * Real.log x) =
      (∫ x in Set.Ioc 0 1, Real.exp (-x) * Real.log x) +
        ∫ x in Set.Ioi 1, Real.exp (-x) * Real.log x := by
    rw [← intervalIntegral.integral_interval_add_Ioi'
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
        (integrableOn_exp_mul_log.mono_set Set.Ioc_subset_Ioi_self))
      integrableOn_exp_mul_log_tail]
    rw [intervalIntegral.integral_of_le zero_le_one]
  rw [stableKernelIntegral, hsplit, hlocal, htail, hA, integral_exp_div_log_tail_formula]
  have heuler := Real.eulerMascheroniConstant_eq_neg_integral_log
  rw [show (∫ t in Set.Ioi 0, Real.log t * Real.exp (-t)) =
      ∫ t in Set.Ioi 0, Real.exp (-t) * Real.log t by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    ring] at heuler
  rw [hlogsplit] at heuler
  linarith


end
end BGW.StableTrees.IndexOne
