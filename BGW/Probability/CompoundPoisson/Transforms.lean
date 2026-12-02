/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.CompoundPoisson.Basic

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Laplace transforms of compound Poisson laws

Translations and Laplace transforms of compound Poisson laws supported on nonnegative
jumps.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal MeasureTheory

namespace BGW.Probability

/-- Translate the compound-Poisson law by the measurable map `x ↦ x + d`. -/
noncomputable def compoundPoissonShift (ν : FiniteMeasure ℝ) (d : ℝ) :
    ProbabilityMeasure ℝ :=
  (compoundPoisson ν).map (fun x : ℝ => x + d)

/-- The underlying measure of the translated law is the stated pushforward. -/
theorem coe_compoundPoissonShift (ν : FiniteMeasure ℝ) (d : ℝ) :
    (compoundPoissonShift ν d : Measure ℝ) =
      (compoundPoisson ν : Measure ℝ).map (fun x : ℝ => x + d) := by
  rfl

private theorem ae_nonneg_of_measure_Iio_zero {μ : Measure ℝ} (hμ : μ (Iio 0) = 0) :
    ∀ᵐ x ∂μ, 0 ≤ x := by
  rw [ae_iff]
  simp only [not_le]
  exact hμ

private theorem measure_Iio_zero_of_ae_nonneg {μ : Measure ℝ} (hμ : ∀ᵐ x ∂μ, 0 ≤ x) :
    μ (Iio 0) = 0 := by
  have h := ae_iff.mp hμ
  simp only [not_le] at h
  exact h

private theorem convPow_Iio_zero (ν : FiniteMeasure ℝ) (hν : (ν : Measure ℝ) (Iio 0) = 0)
    (k : ℕ) : convPow (ν : Measure ℝ) k (Iio 0) = 0 := by
  induction k with
  | zero => simp [convPow_zero]
  | succ k ih =>
      apply measure_Iio_zero_of_ae_nonneg
      rw [convPow_succ, Measure.conv, ae_map_iff (by fun_prop) measurableSet_Ici,
        Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const (by fun_prop))]
      filter_upwards [ae_nonneg_of_measure_Iio_zero ih] with x hx
      filter_upwards [ae_nonneg_of_measure_Iio_zero hν] with y hy
      exact add_nonneg hx hy

private theorem integrable_exp_of_nonneg (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : μ (Iio 0) = 0) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun x : ℝ => Real.exp (-(s * x))) μ := by
  have hbound : ∀ᵐ x ∂μ, ENNReal.ofReal (Real.exp (-(s * x))) ≤ 1 :=
    (ae_nonneg_of_measure_Iio_zero hμ).mono fun x hx => by
      apply ENNReal.ofReal_le_one.mpr
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs hx))
  refine ⟨by fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => Real.exp_nonneg _)]
  calc
    (∫⁻ x, ENNReal.ofReal (Real.exp (-(s * x))) ∂μ) ≤ ∫⁻ _, 1 ∂μ :=
      lintegral_mono_ae hbound
    _ = μ Set.univ := by simp
    _ < ∞ := IsFiniteMeasure.measure_univ_lt_top

private theorem lintegral_exp_convPow (ν : FiniteMeasure ℝ) (s : ℝ) (k : ℕ) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (-(s * x))) ∂convPow (ν : Measure ℝ) k) =
      (∫⁻ x, ENNReal.ofReal (Real.exp (-(s * x))) ∂(ν : Measure ℝ)) ^ k := by
  have hmul (x y : ℝ) : ENNReal.ofReal (Real.exp (-(s * (x + y)))) =
      ENNReal.ofReal (Real.exp (-(s * x))) * ENNReal.ofReal (Real.exp (-(s * y))) := by
    rw [show -(s * (x + y)) = -(s * x) + -(s * y) by ring, Real.exp_add,
      ENNReal.ofReal_mul (Real.exp_nonneg _)]
  have hf : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-(s * x)))) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  induction k with
  | zero => simp [convPow_zero]
  | succ k ih =>
      rw [convPow_succ, Measure.lintegral_conv hf]
      simp_rw [hmul, lintegral_const_mul _ hf]
      rw [lintegral_mul_const _ hf, ih, pow_succ]

private theorem integral_exp_convPow (ν : FiniteMeasure ℝ)
    (hν : (ν : Measure ℝ) (Iio 0) = 0) {s : ℝ} (hs : 0 ≤ s) (k : ℕ) :
    (∫ x, Real.exp (-(s * x)) ∂convPow (ν : Measure ℝ) k) =
      (∫ x, Real.exp (-(s * x)) ∂(ν : Measure ℝ)) ^ k := by
  have : IsFiniteMeasure (convPow (ν : Measure ℝ) k) := by
    induction k with
    | zero => rw [convPow_zero]; infer_instance
    | succ k ih => rw [convPow_succ]; infer_instance
  rw [← ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun _ => Real.exp_nonneg _)
    (pow_nonneg (integral_nonneg fun _ => Real.exp_nonneg _) k)]
  rw [ofReal_integral_eq_lintegral_ofReal
    (integrable_exp_of_nonneg _ (convPow_Iio_zero ν hν k) hs)
    (ae_of_all _ fun _ => Real.exp_nonneg _), lintegral_exp_convPow]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_exp_of_nonneg _ hν hs) (ae_of_all _ fun _ => Real.exp_nonneg _)]
  exact (ENNReal.ofReal_pow (integral_nonneg fun _ => Real.exp_nonneg _) k).symm

private theorem compoundPoisson_Iio_zero (ν : FiniteMeasure ℝ)
    (hν : (ν : Measure ℝ) (Iio 0) = 0) : (compoundPoisson ν : Measure ℝ) (Iio 0) = 0 := by
  rw [coe_compoundPoisson_eq_sum_convPow, Measure.sum_apply _ measurableSet_Iio]
  simp [convPow_Iio_zero ν hν]

private theorem integrable_exp_compoundPoisson (ν : FiniteMeasure ℝ)
    (hν : (ν : Measure ℝ) (Iio 0) = 0) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun x : ℝ => Real.exp (-(s * x))) (compoundPoisson ν : Measure ℝ) :=
  integrable_exp_of_nonneg _ (compoundPoisson_Iio_zero ν hν) hs

private theorem integral_exp_compoundPoisson (ν : FiniteMeasure ℝ)
    (hν : (ν : Measure ℝ) (Iio 0) = 0) {s : ℝ} (hs : 0 ≤ s) :
    (∫ x, Real.exp (-(s * x)) ∂(compoundPoisson ν : Measure ℝ)) =
      Real.exp (∫ x, (Real.exp (-(s * x)) - 1) ∂(ν : Measure ℝ)) := by
  have hInt : Integrable (fun x : ℝ => Real.exp (-(s * x)))
      (Measure.sum (fun k : ℕ =>
        ENNReal.ofReal (Real.exp (-(ν.mass : ℝ)) / (k.factorial : ℝ)) •
          convPow (ν : Measure ℝ) k)) := by
    rw [← coe_compoundPoisson_eq_sum_convPow]
    exact integrable_exp_compoundPoisson ν hν hs
  rw [coe_compoundPoisson_eq_sum_convPow, integral_sum_measure hInt]
  have hterm (k : ℕ) :
      (∫ x, Real.exp (-(s * x)) ∂
        (ENNReal.ofReal (Real.exp (-(ν.mass : ℝ)) / (k.factorial : ℝ)) •
          convPow (ν : Measure ℝ) k)) =
        (Real.exp (-(ν.mass : ℝ)) / (k.factorial : ℝ)) *
          (∫ x, Real.exp (-(s * x)) ∂(ν : Measure ℝ)) ^ k := by
    rw [integral_smul_measure, integral_exp_convPow ν hν hs]
    rw [ENNReal.toReal_ofReal (by positivity : 0 ≤
      Real.exp (-(ν.mass : ℝ)) / (k.factorial : ℝ))]
    rfl
  rw [tsum_congr hterm]
  let a : ℝ := ∫ x, Real.exp (-(s * x)) ∂(ν : Measure ℝ)
  have hseries : (∑' k : ℕ, (Real.exp (-(ν.mass : ℝ)) / (k.factorial : ℝ)) * a ^ k) =
      Real.exp (-(ν.mass : ℝ)) * Real.exp a := by
    calc
      (∑' k : ℕ, (Real.exp (-(ν.mass : ℝ)) / (k.factorial : ℝ)) * a ^ k) =
          ∑' k : ℕ, Real.exp (-(ν.mass : ℝ)) * (a ^ k / (k.factorial : ℝ)) := by
            congr 1
            funext k
            ring
      _ = Real.exp (-(ν.mass : ℝ)) * ∑' k : ℕ, a ^ k / (k.factorial : ℝ) := tsum_mul_left
      _ = Real.exp (-(ν.mass : ℝ)) * Real.exp a := by
        rw [(NormedSpace.expSeries_div_hasSum_exp a).tsum_eq, ← Real.exp_eq_exp_ℝ]
  change (∑' k : ℕ, (Real.exp (-(ν.mass : ℝ)) / (k.factorial : ℝ)) * a ^ k) = _
  rw [hseries, ← Real.exp_add]
  have hmass : (∫ _ : ℝ, (1 : ℝ) ∂(ν : Measure ℝ)) = (ν.mass : ℝ) := by
    rw [integral_const]
    simp [measureReal_def, ← FiniteMeasure.ennreal_mass]
  rw [integral_sub (integrable_exp_of_nonneg _ hν hs) (integrable_const 1), hmass]
  congr 1
  dsimp [a]
  ring

private theorem exp_shift_factor (s d x : ℝ) :
    Real.exp (-(s * (x + d))) = Real.exp (-(s * d)) * Real.exp (-(s * x)) := by
  rw [← Real.exp_add]
  congr 1
  ring

/-- For a finite measure supported on nonnegative jumps and `s ≥ 0`,
`x ↦ exp (-(s*x))` is integrable after every real translation. This includes `s = 0`
and assumes no finite first moment. -/
theorem integrable_exp_neg_mul_compoundPoissonShift (ν : FiniteMeasure ℝ)
    (hν : (ν : Measure ℝ) (Iio 0) = 0) (d : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun x : ℝ => Real.exp (-(s * x))) (compoundPoissonShift ν d : Measure ℝ) := by
  rw [coe_compoundPoissonShift]
  apply (integrable_map_measure (by fun_prop) (by fun_prop)).2
  change Integrable (fun x : ℝ => Real.exp (-(s * (x + d))))
    (compoundPoisson ν : Measure ℝ)
  simp_rw [exp_shift_factor]
  exact (integrable_exp_compoundPoisson ν hν hs).const_mul _

/-- Exact Laplace transform of the translated compound-Poisson law,
including intensity zero and `s = 0`. The real intensity enters through
`∫ (exp (-(s*x)) - 1) dν`, with no moment premise. -/
theorem integral_exp_neg_mul_compoundPoissonShift (ν : FiniteMeasure ℝ)
    (hν : (ν : Measure ℝ) (Iio 0) = 0) (d : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ∫ x, Real.exp (-(s * x)) ∂(compoundPoissonShift ν d : Measure ℝ) =
      Real.exp (-(s * d) +
        ∫ x, (Real.exp (-(s * x)) - 1) ∂(ν : Measure ℝ)) := by
  rw [coe_compoundPoissonShift, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [exp_shift_factor]
  rw [integral_const_mul, integral_exp_compoundPoisson ν hν hs, ← Real.exp_add]

end BGW.Probability
