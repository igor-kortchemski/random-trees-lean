/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.Levy.Convolution
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Private compensated-jump estimates for the Lévy generator. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal NNReal Topology ProbabilityTheory ZeroAtInfty

namespace BGW.Probability.Levy.LevyFellerConstruction

private noncomputable def jumpIntegrand (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  f (x + y) - f x - Set.indicator (Icc (-1) 1) (fun z => deriv f x * z) y

private theorem continuous_deriv_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    Continuous (deriv f) := by
  have h := contDiff_iff_iteratedDeriv.1 hf |>.1 1 (by norm_num)
  simpa only [iteratedDeriv_one, iteratedDeriv_zero] using h

private theorem continuous_secondDeriv_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    Continuous (deriv (deriv f)) := by
  have h := contDiff_iff_iteratedDeriv.1 hf |>.1 2 (by norm_num)
  simpa only [show 2 = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one,
    iteratedDeriv_zero] using h

private theorem compensated_quadratic_bound {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {Cf C₂ : ℝ} (hfb : ∀ z, |f z| ≤ Cf) (hdb : ∀ z, |deriv (deriv f) z| ≤ C₂)
    (x y : ℝ) : |jumpIntegrand f x y| ≤ max C₂ (2 * Cf) * min 1 (y ^ 2) := by
  let C := max C₂ (2 * Cf)
  by_cases hy : y ∈ Icc (-1 : ℝ) 1
  · rw [jumpIntegrand, Set.indicator_of_mem hy]
    by_cases hy0 : y = 0
    · simp [hy0]
    have hne : x ≠ x + y := by
      intro h
      apply hy0
      linarith
    have hcont1 : ContDiffOn ℝ 1 f (uIcc x (x + y)) := hf.contDiffOn.of_le (by norm_num)
    have hcont2 : ContDiffOn ℝ 2 f (uIcc x (x + y)) := hf.contDiffOn.of_le (by norm_num)
    have hdiff : DifferentiableOn ℝ (iteratedDerivWithin 1 f (uIcc x (x + y)))
        (uIoo x (x + y)) := by
      apply DifferentiableOn.mono _ uIoo_subset_uIcc_self
      exact hcont2.differentiableOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_uIcc hne)
    obtain ⟨z, hz, heq⟩ := taylor_mean_remainder_cauchy hne hcont1 hdiff
    have hxmem : x ∈ uIcc x (x + y) := by simp
    have hderiv : iteratedDerivWithin 1 f (uIcc x (x + y)) x = deriv f x := by
      have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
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
      have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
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
      exact (hdb z).trans (le_max_left _ _)
    have hC0 : 0 ≤ C := (norm_nonneg _).trans hnorm
    have hy2 : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
    calc
      |f (x + y) - f x - deriv f x * y| =
          |f (x + y) - (f x + deriv f x * y)| := by ring_nf
      _ = ‖iteratedDerivWithin 2 f (uIcc x (x + y)) z‖ * |x + y - z| * |y| := by
        rw [heq]
        simp [abs_mul, Real.norm_eq_abs]
      _ ≤ C * |y| * |y| := by gcongr
      _ = C * y ^ 2 := by rw [← sq_abs y]; ring
      _ ≤ C * min 1 (y ^ 2) := by rw [min_eq_right hy2]
  · rw [jumpIntegrand, Set.indicator_of_notMem hy, sub_zero]
    have hyabs : 1 < |y| := by
      by_contra h
      exact hy (abs_le.1 (le_of_not_gt h))
    have hy2 : 1 < y ^ 2 := by
      have h := sq_abs y
      nlinarith [sq_nonneg (|y| - 1)]
    have hmin : min 1 (y ^ 2) = 1 := min_eq_left hy2.le
    calc
      |f (x + y) - f x| ≤ |f (x + y)| + |f x| := abs_sub _ _
      _ ≤ Cf + Cf := add_le_add (hfb _) (hfb _)
      _ ≤ C * min 1 (y ^ 2) := by
        rw [hmin, mul_one, ← two_mul]
        exact le_max_right _ _

private theorem integrable_jumpIntegrand {f : ℝ → ℝ} (data : RealLevyTriple)
    (hdata : IsValidRealLevyTriple data) (hf : ContDiff ℝ ∞ f)
    {Cf C₂ : ℝ} (hfb : ∀ z, |f z| ≤ Cf) (hdb : ∀ z, |deriv (deriv f) z| ≤ C₂)
    (x : ℝ) : Integrable (jumpIntegrand f x) data.Pi := by
  have hmoment := hdata.2.2.2
  apply (hmoment.const_mul (max C₂ (2 * Cf))).mono'
  · apply AEStronglyMeasurable.sub
    · exact ((hf.continuous.comp (continuous_const.add continuous_id)).sub
        continuous_const).aestronglyMeasurable
    · apply StronglyMeasurable.aestronglyMeasurable
      exact (continuous_const.mul continuous_id).stronglyMeasurable.indicator measurableSet_Icc
  · filter_upwards [] with y
    simpa [Real.norm_eq_abs] using compensated_quadratic_bound hf hfb hdb x y

private theorem continuous_jumpIntegral {f : ℝ → ℝ} (data : RealLevyTriple)
    (hdata : IsValidRealLevyTriple data) (hf : ContDiff ℝ ∞ f)
    {Cf C₂ : ℝ} (hfb : ∀ z, |f z| ≤ Cf) (hdb : ∀ z, |deriv (deriv f) z| ≤ C₂) :
    Continuous (fun x => ∫ y, jumpIntegrand f x y ∂data.Pi) := by
  apply continuous_of_dominated (bound := fun y => max C₂ (2 * Cf) * min 1 (y ^ 2))
  · intro x
    exact (integrable_jumpIntegrand data hdata hf hfb hdb x).aestronglyMeasurable
  · intro x
    filter_upwards [] with y
    simpa [Real.norm_eq_abs] using compensated_quadratic_bound hf hfb hdb x y
  · exact hdata.2.2.2.const_mul _
  · filter_upwards [] with y
    by_cases hy : y ∈ Icc (-1 : ℝ) 1
    · simp only [jumpIntegrand, Set.indicator_of_mem hy]
      exact ((hf.continuous.comp (continuous_id.add continuous_const)).sub hf.continuous).sub
        ((continuous_deriv_of_contDiff hf).mul continuous_const)
    · simp only [jumpIntegrand, Set.indicator_of_notMem hy, sub_zero]
      exact (hf.continuous.comp (continuous_id.add continuous_const)).sub hf.continuous

private theorem zeroAtInfty_jumpIntegral {f : ℝ → ℝ} (data : RealLevyTriple)
    (hdata : IsValidRealLevyTriple data) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    {Cf C₂ : ℝ} (hfb : ∀ z, |f z| ≤ Cf) (hdb : ∀ z, |deriv (deriv f) z| ≤ C₂) :
    Tendsto (fun x => ∫ y, jumpIntegrand f x y ∂data.Pi) (cocompact ℝ) (𝓝 0) := by
  have hdc (l : Filter ℝ) [l.IsCountablyGenerated]
      (hf0 : Tendsto f l (𝓝 0)) (hdf0 : Tendsto (deriv f) l (𝓝 0))
      (hs : ∀ y, Tendsto (fun x => x + y) l l) :
      Tendsto (fun x => ∫ y, jumpIntegrand f x y ∂data.Pi) l (𝓝 0) := by
    have hlim : Tendsto (fun x => ∫ y, jumpIntegrand f x y ∂data.Pi) l
        (𝓝 (∫ _y, (0 : ℝ) ∂data.Pi)) := by
      apply tendsto_integral_filter_of_dominated_convergence
        (fun y => max C₂ (2 * Cf) * min 1 (y ^ 2))
      · filter_upwards [] with x
        exact (integrable_jumpIntegrand data hdata hf hfb hdb x).aestronglyMeasurable
      · exact Eventually.of_forall fun x => Eventually.of_forall fun y => by
          simpa [Real.norm_eq_abs] using compensated_quadratic_bound hf hfb hdb x y
      · exact hdata.2.2.2.const_mul _
      · filter_upwards [] with y
        have hfy := hf0.comp (hs y)
        have hcomp : Tendsto (fun x => Set.indicator (Icc (-1 : ℝ) 1)
            (fun z => deriv f x * z) y) l (𝓝 0) := by
          by_cases hy : y ∈ Icc (-1 : ℝ) 1
          · simpa [Set.indicator_of_mem hy] using hdf0.mul_const y
          · simp only [Set.indicator_of_notMem hy]
            exact tendsto_const_nhds
        simpa only [jumpIntegrand, Function.comp_apply, sub_zero] using (hfy.sub hf0).sub hcomp
    simpa using hlim
  rw [cocompact_eq_atBot_atTop]
  have hfat : Tendsto f (atBot ⊔ atTop) (𝓝 0) := by
    rw [← cocompact_eq_atBot_atTop]
    exact hfc.is_zero_at_infty
  have hdfat : Tendsto (deriv f) (atBot ⊔ atTop) (𝓝 0) := by
    rw [← cocompact_eq_atBot_atTop]
    exact hfc.deriv.is_zero_at_infty
  apply Tendsto.sup
  · exact hdc atBot (hfat.mono_left le_sup_left) (hdfat.mono_left le_sup_left) fun y =>
      tendsto_atBot_add_const_right _ y tendsto_id
  · exact hdc atTop (hfat.mono_left le_sup_right) (hdfat.mono_left le_sup_right) fun y =>
      tendsto_atTop_add_const_right _ y tendsto_id

private noncomputable def generatorValue (data : RealLevyTriple) (f : ℝ → ℝ)
    (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (data.σ : ℝ) ^ 2 * deriv (deriv f) x + data.b * deriv f x +
    ∫ y, jumpIntegrand f x y ∂data.Pi

private theorem continuous_generatorValue {f : ℝ → ℝ} (data : RealLevyTriple)
    (hdata : IsValidRealLevyTriple data) (hf : ContDiff ℝ ∞ f)
    {Cf C₂ : ℝ} (hfb : ∀ z, |f z| ≤ Cf) (hdb : ∀ z, |deriv (deriv f) z| ≤ C₂) :
    Continuous (generatorValue data f) := by
  exact (continuous_const.mul (continuous_secondDeriv_of_contDiff hf)).add
    (continuous_const.mul (continuous_deriv_of_contDiff hf)) |>.add
      (continuous_jumpIntegral data hdata hf hfb hdb)

private theorem zeroAtInfty_generatorValue {f : ℝ → ℝ} (data : RealLevyTriple)
    (hdata : IsValidRealLevyTriple data) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    {Cf C₂ : ℝ} (hfb : ∀ z, |f z| ≤ Cf) (hdb : ∀ z, |deriv (deriv f) z| ≤ C₂) :
    Tendsto (generatorValue data f) (cocompact ℝ) (𝓝 0) := by
  have hd := hfc.deriv.is_zero_at_infty
  have hd2 := hfc.deriv.deriv.is_zero_at_infty
  unfold generatorValue
  simpa only [mul_zero, add_zero] using
    ((tendsto_const_nhds.mul hd2).add (tendsto_const_nhds.mul hd)).add
      (zeroAtInfty_jumpIntegral data hdata hf hfc hfb hdb)

private noncomputable def generatorC0 {f : ℝ → ℝ} (data : RealLevyTriple)
    (hdata : IsValidRealLevyTriple data) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    {Cf C₂ : ℝ} (hfb : ∀ z, |f z| ≤ Cf) (hdb : ∀ z, |deriv (deriv f) z| ≤ C₂) :
    C₀(ℝ, ℝ) :=
  ⟨⟨generatorValue data f, continuous_generatorValue data hdata hf hfb hdb⟩,
    zeroAtInfty_generatorValue data hdata hf hfc hfb hdb⟩

end BGW.Probability.Levy.LevyFellerConstruction
