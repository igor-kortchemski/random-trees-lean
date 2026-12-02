/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.FirstNegativeLineExpectationAux
public import BGW.BranchingRandomWalk.CriticalBinaryField
public import BGW.BranchingRandomWalk.CriticalUndershoot
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# First-negative line expectations: binary specializations

This module specializes the general first-negative line expectation to the critical binary
shared-shift law. Its three identities evaluate the count, exponential and square-exponential
weights through strict-undershoot moments of the tilted step walk, supplying the numerator and
denominator inputs of the Nerman ratio limit.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace BGW.BranchingRandomWalk.NermanRatiosAux

open BGW.LocallyFinite BGW.BranchingRandomWalk


private theorem exponentialIntensity_binary_aux :
    exponentialIntensity sharedShiftCriticalBinaryLaw criticalBinaryTilt = 1 := by
  have hmean : offspringMean (Measure.dirac (2 : ℕ)) = 2 := by simp [offspringMean]
  have hm : 1 < (offspringMean (Measure.dirac (2 : ℕ))).toReal := by
    rw [hmean]
    norm_num
  simpa only [criticalBinaryTilt, sharedShiftCriticalBinaryLaw, hmean] using
    exponentialIntensity_sharedShiftLaw_criticalTilt (Measure.dirac (2 : ℕ)) hm

private theorem ae_firstNegative_binary_aux :
    ∀ᵐ ξ : ℕ → ℝ ∂Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw),
      firstNegative (walkPositions 0 ξ) ≠ ⊤ := by
  have hmean : offspringMean (Measure.dirac (2 : ℕ)) = 2 := by simp [offspringMean]
  have hm : 1 < (offspringMean (Measure.dirac (2 : ℕ))).toReal := by
    rw [hmean]
    norm_num
  simpa only [criticalBinaryStepLaw, sharedShiftCriticalBinaryLaw, hmean] using
    critical_firstNegative_ne_top_ae (Measure.dirac (2 : ℕ)) hm (le_refl 0)

private theorem ae_undershoot_pos_aux :
    ∀ᵐ ξ : ℕ → ℝ ∂Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw),
      0 < firstNegativeUndershoot (walkPositions 0 ξ) := by
  filter_upwards [ae_firstNegative_binary_aux] with ξ hξ
  rw [firstNegativeUndershoot_of_ne_top hξ]
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hξ
  rw [← hn]
  have hmem := MeasureTheory.hittingAfter_mem_set_of_ne_top
    (u := fun k (_ : Unit) => walkPositions 0 ξ k)
    (s := Set.Iio (0 : ℝ)) (n := 0) (ω := ()) hξ
  have hneg : walkPositions 0 ξ n < 0 := by
    change walkPositions 0 ξ (firstNegative (walkPositions 0 ξ)).untopA < 0 at hmem
    rw [show firstNegative (walkPositions 0 ξ) = (n : ℕ∞) from hn.symm] at hmem
    simpa using hmem
  exact neg_pos.mpr hneg

private def lineWeightOne : ℝ → ℝ := fun x =>
  if x < 0 then 1 - Real.exp (criticalBinaryTilt * x) else 0

private def lineWeightLinear : ℝ → ℝ := fun x =>
  if x < 0 then -(criticalBinaryTilt * x) * Real.exp (criticalBinaryTilt * x) else 0

private def lineWeightSq : ℝ → ℝ := fun x =>
  (criticalBinaryTilt * x) ^ 2 / 2 * Real.exp (criticalBinaryTilt * x)

private theorem lineWeightOne_mel : Measurable lineWeightOne := by
  unfold lineWeightOne
  exact Measurable.ite measurableSet_Iio (by fun_prop) measurable_const

private theorem lineWeightLinear_mel : Measurable lineWeightLinear := by
  unfold lineWeightLinear
  exact Measurable.ite measurableSet_Iio (by fun_prop) measurable_const

private theorem lineWeightSq_mel : Measurable lineWeightSq := by
  unfold lineWeightSq
  fun_prop

private theorem lineWeightOne_zero : lineWeightOne 0 = 0 := by simp [lineWeightOne]
private theorem lineWeightLinear_zero : lineWeightLinear 0 = 0 := by simp [lineWeightLinear]
private theorem lineWeightSq_zero : lineWeightSq 0 = 0 := by simp [lineWeightSq]

private theorem lineWeightOne_nonneg (x : ℝ) : 0 ≤ lineWeightOne x := by
  unfold lineWeightOne
  by_cases hx : x < 0
  · simp only [hx, ite_true]
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
      criticalBinaryTilt_pos.le hx.le))
  · simp [hx]

private theorem lineWeightLinear_nonneg (x : ℝ) : 0 ≤ lineWeightLinear x := by
  unfold lineWeightLinear
  by_cases hx : x < 0
  · simp only [hx, ite_true]
    exact mul_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
      criticalBinaryTilt_pos.le hx.le)) (Real.exp_pos _).le
  · simp [hx]

private theorem lineWeightSq_nonneg (x : ℝ) : 0 ≤ lineWeightSq x := by
  unfold lineWeightSq
  positivity

private theorem lineWeightOne_exp_eq_ae :
    (fun ξ : ℕ → ℝ => lineWeightOne (-firstNegativeUndershoot (walkPositions 0 ξ)) *
      Real.exp (criticalBinaryTilt * firstNegativeUndershoot (walkPositions 0 ξ))) =ᵐ[
        Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw)]
      (fun ξ : ℕ → ℝ => Real.exp
        (criticalBinaryTilt * firstNegativeUndershoot (walkPositions 0 ξ)) - 1) := by
  filter_upwards [ae_undershoot_pos_aux] with ξ hξ
  have hneg : -firstNegativeUndershoot (walkPositions 0 ξ) < 0 := neg_neg_of_pos hξ
  simp only [lineWeightOne, hneg, ite_true]
  rw [show criticalBinaryTilt * -firstNegativeUndershoot (walkPositions 0 ξ) =
    -(criticalBinaryTilt * firstNegativeUndershoot (walkPositions 0 ξ)) by ring,
    Real.exp_neg]
  field_simp [Real.exp_ne_zero]

private theorem lineWeightLinear_exp_eq_ae :
    (fun ξ : ℕ → ℝ => lineWeightLinear (-firstNegativeUndershoot (walkPositions 0 ξ)) *
      Real.exp (criticalBinaryTilt * firstNegativeUndershoot (walkPositions 0 ξ))) =ᵐ[
        Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw)]
      (fun ξ : ℕ → ℝ => criticalBinaryTilt *
        firstNegativeUndershoot (walkPositions 0 ξ)) := by
  filter_upwards [ae_undershoot_pos_aux] with ξ hξ
  have hneg : -firstNegativeUndershoot (walkPositions 0 ξ) < 0 := neg_neg_of_pos hξ
  simp only [lineWeightLinear, hneg, ite_true]
  rw [show criticalBinaryTilt * -firstNegativeUndershoot (walkPositions 0 ξ) =
    -(criticalBinaryTilt * firstNegativeUndershoot (walkPositions 0 ξ)) by ring,
    Real.exp_neg]
  field_simp [Real.exp_ne_zero]

private theorem lineWeightSq_exp_eq_ae :
    (fun ξ : ℕ → ℝ => lineWeightSq (-firstNegativeUndershoot (walkPositions 0 ξ)) *
      Real.exp (criticalBinaryTilt * firstNegativeUndershoot (walkPositions 0 ξ))) =ᵐ[
        Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw)]
      (fun ξ : ℕ → ℝ => (criticalBinaryTilt ^ 2 / 2) *
        firstNegativeUndershoot (walkPositions 0 ξ) ^ 2) := by
  filter_upwards [ae_undershoot_pos_aux] with ξ hξ
  simp only [lineWeightSq]
  rw [show criticalBinaryTilt * -firstNegativeUndershoot (walkPositions 0 ξ) =
    -(criticalBinaryTilt * firstNegativeUndershoot (walkPositions 0 ξ)) by ring,
    Real.exp_neg]
  field_simp

/-- The critical-binary initial-line `1 - exp` expectation is the Nerman denominator. -/
theorem critical_line_one_sub_exp_aux :
    (∫ ω : ReproductionField, ∑' u : Address, (rawLine 0 ω).indicator (fun u =>
      1 - Real.exp (criticalBinaryTilt * position 0 ω u)) u
      ∂fieldLaw sharedShiftCriticalBinaryLaw) =
      (∫ ξ : ℕ → ℝ, Real.exp (criticalBinaryTilt *
        firstNegativeUndershoot (walkPositions 0 ξ))
        ∂Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw)) - 1 := by
  let _ : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
  have hint : Integrable (fun ξ : ℕ → ℝ =>
      lineWeightOne (-firstNegativeUndershoot (walkPositions 0 ξ)) *
        Real.exp (criticalBinaryTilt * firstNegativeUndershoot (walkPositions 0 ξ)))
      (Measure.infinitePi fun _ : ℕ => criticalBinaryStepLaw) := by
    apply (integrable_criticalHighStartExpUndershoot.sub (integrable_const 1)).congr
    exact lineWeightOne_exp_eq_ae.symm
  have h := (integral_firstNegativeLine_aux sharedShiftCriticalBinaryLaw criticalBinaryTilt
    exponentialIntensity_binary_aux (rawLine 0) (fun _ => rfl) lineWeightOne
    lineWeightOne_mel lineWeightOne_zero lineWeightOne_nonneg hint).2
  calc
    _ = ∫ ω : ReproductionField, ∑' u : Address, (rawLine 0 ω).indicator
        (fun u => lineWeightOne (position 0 ω u)) u ∂fieldLaw sharedShiftCriticalBinaryLaw := by
      apply integral_congr_ae
      filter_upwards [] with ω
      apply tsum_congr
      intro u
      by_cases hu : u ∈ rawLine 0 ω
      · simp [lineWeightOne, Set.indicator, hu, hu.2.2]
      · simp [Set.indicator, hu]
    _ = ∫ ξ : ℕ → ℝ, lineWeightOne (-firstNegativeUndershoot (walkPositions 0 ξ)) *
        Real.exp (criticalBinaryTilt * firstNegativeUndershoot (walkPositions 0 ξ))
        ∂Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw) := h
    _ = (∫ ξ : ℕ → ℝ, Real.exp (criticalBinaryTilt *
        firstNegativeUndershoot (walkPositions 0 ξ))
        ∂Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw)) - 1 := by
      rw [integral_congr_ae lineWeightOne_exp_eq_ae,
        integral_sub integrable_criticalHighStartExpUndershoot (integrable_const 1)]
      simp

/-- The critical-binary initial-line overshoot expectation is the Nerman numerator. -/
theorem critical_line_neg_tiltedPosition_mul_exp_aux :
    (∫ ω : ReproductionField, ∑' u : Address, (rawLine 0 ω).indicator (fun u =>
      -(criticalBinaryTilt * position 0 ω u) * Real.exp (criticalBinaryTilt * position 0 ω u)) u
      ∂fieldLaw sharedShiftCriticalBinaryLaw) = criticalBinaryTilt *
      ∫ ξ : ℕ → ℝ, firstNegativeUndershoot (walkPositions 0 ξ)
        ∂Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw) := by
  have hint : Integrable (fun ξ : ℕ → ℝ =>
      lineWeightLinear (-firstNegativeUndershoot (walkPositions 0 ξ)) *
        Real.exp (criticalBinaryTilt * firstNegativeUndershoot (walkPositions 0 ξ)))
      (Measure.infinitePi fun _ : ℕ => criticalBinaryStepLaw) := by
    apply integrable_criticalHighStartUndershoot.const_mul criticalBinaryTilt |>.congr
    exact lineWeightLinear_exp_eq_ae.symm
  have h := (integral_firstNegativeLine_aux sharedShiftCriticalBinaryLaw criticalBinaryTilt
    exponentialIntensity_binary_aux (rawLine 0) (fun _ => rfl) lineWeightLinear
    lineWeightLinear_mel lineWeightLinear_zero lineWeightLinear_nonneg hint).2
  calc
    _ = ∫ ω : ReproductionField, ∑' u : Address, (rawLine 0 ω).indicator
        (fun u => lineWeightLinear (position 0 ω u)) u
        ∂fieldLaw sharedShiftCriticalBinaryLaw := by
      apply integral_congr_ae
      filter_upwards [] with ω
      apply tsum_congr
      intro u
      by_cases hu : u ∈ rawLine 0 ω
      · simp [lineWeightLinear, Set.indicator, hu, hu.2.2]
      · simp [Set.indicator, hu]
    _ = ∫ ξ : ℕ → ℝ, lineWeightLinear (-firstNegativeUndershoot (walkPositions 0 ξ)) *
        Real.exp (criticalBinaryTilt * firstNegativeUndershoot (walkPositions 0 ξ))
        ∂Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw) := h
    _ = criticalBinaryTilt * ∫ ξ : ℕ → ℝ, firstNegativeUndershoot (walkPositions 0 ξ)
        ∂Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw) := by
      rw [integral_congr_ae lineWeightLinear_exp_eq_ae, integral_const_mul]

/-- The second initial-line overshoot moment is the Nerman remainder numerator. The supplied
second-moment premise keeps its probabilistic proof with the public undershoot API. -/
theorem critical_line_sq_tiltedPosition_mul_exp_aux
    (hintegrable : Integrable (fun ξ : ℕ → ℝ =>
      firstNegativeUndershoot (walkPositions 0 ξ) ^ 2)
      (Measure.infinitePi fun _ : ℕ => criticalBinaryStepLaw)) :
    (∫ ω : ReproductionField, ∑' u : Address, (rawLine 0 ω).indicator (fun u =>
      (criticalBinaryTilt * position 0 ω u) ^ 2 / 2 *
        Real.exp (criticalBinaryTilt * position 0 ω u)) u
      ∂fieldLaw sharedShiftCriticalBinaryLaw) = (criticalBinaryTilt ^ 2 / 2) *
      ∫ ξ : ℕ → ℝ, firstNegativeUndershoot (walkPositions 0 ξ) ^ 2
        ∂Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw) := by
  have hint : Integrable (fun ξ : ℕ → ℝ =>
      lineWeightSq (-firstNegativeUndershoot (walkPositions 0 ξ)) *
        Real.exp (criticalBinaryTilt * firstNegativeUndershoot (walkPositions 0 ξ)))
      (Measure.infinitePi fun _ : ℕ => criticalBinaryStepLaw) := by
    apply hintegrable.const_mul (criticalBinaryTilt ^ 2 / 2) |>.congr
    exact lineWeightSq_exp_eq_ae.symm
  have h := (integral_firstNegativeLine_aux sharedShiftCriticalBinaryLaw criticalBinaryTilt
    exponentialIntensity_binary_aux (rawLine 0) (fun _ => rfl) lineWeightSq
    lineWeightSq_mel lineWeightSq_zero lineWeightSq_nonneg hint).2
  calc
    _ = ∫ ξ : ℕ → ℝ, lineWeightSq (-firstNegativeUndershoot (walkPositions 0 ξ)) *
        Real.exp (criticalBinaryTilt * firstNegativeUndershoot (walkPositions 0 ξ))
        ∂Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw) := h
    _ = (criticalBinaryTilt ^ 2 / 2) * ∫ ξ : ℕ → ℝ,
        firstNegativeUndershoot (walkPositions 0 ξ) ^ 2
        ∂Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw) := by
      rw [integral_congr_ae lineWeightSq_exp_eq_ae, integral_const_mul]

end BGW.BranchingRandomWalk.NermanRatiosAux
