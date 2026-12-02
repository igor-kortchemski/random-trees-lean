/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.FirstNegativeLineExpectationAux
public import BGW.BranchingRandomWalk.CriticalDaryField
public import BGW.BranchingRandomWalk.CriticalDaryStoppedLine
public import BGW.BranchingRandomWalk.CriticalUndershoot
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# First-negative line expectations: `d`-ary specializations

This module specializes the general first-negative line expectation to the critical `d`-ary
shared-shift law. Its three identities evaluate the count, exponential and square-exponential
weights through strict-undershoot moments of the tilted step walk, supplying the numerator and
denominator inputs of the Nerman ratio limit.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace BGW.BranchingRandomWalk.CriticalDaryNermanRatiosAux

open BGW.LocallyFinite BGW.BranchingRandomWalk
open BGW.BranchingRandomWalk.NermanRatiosAux


private theorem exponentialIntensity_dary_aux (d : ℕ) (hd : 2 ≤ d) :
    exponentialIntensity (sharedShiftCriticalDaryLaw d hd) (sharedShiftCriticalTilt d) = 1 := by
  have hmean : offspringMean (Measure.dirac d) = (d : ℝ≥0∞) := by
      simp [offspringMean]
  have hm : 1 < (offspringMean (Measure.dirac d)).toReal := by
    rw [hmean]
    rw [ENNReal.toReal_natCast]
    exact_mod_cast (show 1 < d by omega)
  simpa only [sharedShiftCriticalTilt, sharedShiftCriticalDaryLaw, hmean] using
    exponentialIntensity_sharedShiftLaw_criticalTilt (Measure.dirac d) hm

private theorem ae_firstNegative_dary_aux (d : ℕ) (hd : 2 ≤ d) :
    ∀ᵐ ξ : ℕ → ℝ ∂Measure.infinitePi (fun _ : ℕ => (criticalDaryStepLaw d hd)),
      firstNegative (walkPositions 0 ξ) ≠ ⊤ := by
  have hmean : offspringMean (Measure.dirac d) = (d : ℝ≥0∞) := by
      simp [offspringMean]
  have hm : 1 < (offspringMean (Measure.dirac d)).toReal := by
    rw [hmean]
    rw [ENNReal.toReal_natCast]
    exact_mod_cast (show 1 < d by omega)
  simpa only [criticalDaryStepLaw, sharedShiftCriticalDaryLaw, hmean] using
    critical_firstNegative_ne_top_ae (Measure.dirac d) hm (le_refl 0)

private theorem ae_undershoot_pos_aux (d : ℕ) (hd : 2 ≤ d) :
    ∀ᵐ ξ : ℕ → ℝ ∂Measure.infinitePi (fun _ : ℕ => (criticalDaryStepLaw d hd)),
      0 < firstNegativeUndershoot (walkPositions 0 ξ) := by
  filter_upwards [ae_firstNegative_dary_aux d hd] with ξ hξ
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

private theorem dary_tilt_pos_aux (d : ℕ) (hd : 2 ≤ d) :
    0 < sharedShiftCriticalTilt d := by
  apply sharedShiftCriticalTilt_pos
  norm_num [offspringMean]
  exact_mod_cast (show 1 < d by omega)

private def lineWeightOne (d : ℕ) : ℝ → ℝ := fun x =>
  if x < 0 then 1 - Real.exp ((sharedShiftCriticalTilt d) * x) else 0

private def lineWeightLinear (d : ℕ) : ℝ → ℝ := fun x =>
  if x < 0 then -((sharedShiftCriticalTilt d) * x) *
    Real.exp ((sharedShiftCriticalTilt d) * x) else 0

private def lineWeightSq (d : ℕ) : ℝ → ℝ := fun x =>
  ((sharedShiftCriticalTilt d) * x) ^ 2 / 2 * Real.exp ((sharedShiftCriticalTilt d) * x)

private theorem lineWeightOne_mel (d : ℕ) (_hd : 2 ≤ d) : Measurable (lineWeightOne d) := by
  unfold lineWeightOne
  exact Measurable.ite measurableSet_Iio (by fun_prop) measurable_const

private theorem lineWeightLinear_mel (d : ℕ) (_hd : 2 ≤ d) :
    Measurable (lineWeightLinear d) := by
  unfold lineWeightLinear
  exact Measurable.ite measurableSet_Iio (by fun_prop) measurable_const

private theorem lineWeightSq_mel (d : ℕ) (_hd : 2 ≤ d) : Measurable (lineWeightSq d) := by
  unfold lineWeightSq
  fun_prop

private theorem lineWeightOne_zero (d : ℕ) (_hd : 2 ≤ d) : lineWeightOne d 0 = 0 := by
  simp [lineWeightOne]
private theorem lineWeightLinear_zero (d : ℕ) (_hd : 2 ≤ d) : lineWeightLinear d 0 = 0 := by
  simp [lineWeightLinear]
private theorem lineWeightSq_zero (d : ℕ) (_hd : 2 ≤ d) : lineWeightSq d 0 = 0 := by
  simp [lineWeightSq]

private theorem lineWeightOne_nonneg (d : ℕ) (hd : 2 ≤ d) (x : ℝ) :
    0 ≤ lineWeightOne d x := by
  unfold lineWeightOne
  by_cases hx : x < 0
  · simp only [hx, ite_true]
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
      (dary_tilt_pos_aux d hd).le hx.le))
  · simp [hx]

private theorem lineWeightLinear_nonneg (d : ℕ) (hd : 2 ≤ d) (x : ℝ) :
    0 ≤ lineWeightLinear d x := by
  unfold lineWeightLinear
  by_cases hx : x < 0
  · simp only [hx, ite_true]
    exact mul_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
      (dary_tilt_pos_aux d hd).le hx.le)) (Real.exp_pos _).le
  · simp [hx]

private theorem lineWeightSq_nonneg (d : ℕ) (_hd : 2 ≤ d) (x : ℝ) :
    0 ≤ lineWeightSq d x := by
  unfold lineWeightSq
  positivity

private theorem lineWeightOne_exp_eq_ae (d : ℕ) (hd : 2 ≤ d) :
    (fun ξ : ℕ → ℝ => lineWeightOne d (-firstNegativeUndershoot (walkPositions 0 ξ)) *
      Real.exp ((sharedShiftCriticalTilt d) * firstNegativeUndershoot (walkPositions 0 ξ))) =ᵐ[
        Measure.infinitePi (fun _ : ℕ => (criticalDaryStepLaw d hd))]
      (fun ξ : ℕ → ℝ => Real.exp
        ((sharedShiftCriticalTilt d) * firstNegativeUndershoot (walkPositions 0 ξ)) - 1) := by
  filter_upwards [ae_undershoot_pos_aux d hd] with ξ hξ
  have hneg : -firstNegativeUndershoot (walkPositions 0 ξ) < 0 := neg_neg_of_pos hξ
  simp only [lineWeightOne, hneg, ite_true]
  rw [show (sharedShiftCriticalTilt d) * -firstNegativeUndershoot (walkPositions 0 ξ) =
    -((sharedShiftCriticalTilt d) * firstNegativeUndershoot (walkPositions 0 ξ)) by ring,
    Real.exp_neg]
  field_simp [Real.exp_ne_zero]

private theorem lineWeightLinear_exp_eq_ae (d : ℕ) (hd : 2 ≤ d) :
    (fun ξ : ℕ → ℝ => lineWeightLinear d (-firstNegativeUndershoot (walkPositions 0 ξ)) *
      Real.exp ((sharedShiftCriticalTilt d) * firstNegativeUndershoot (walkPositions 0 ξ))) =ᵐ[
        Measure.infinitePi (fun _ : ℕ => (criticalDaryStepLaw d hd))]
      (fun ξ : ℕ → ℝ => (sharedShiftCriticalTilt d) *
        firstNegativeUndershoot (walkPositions 0 ξ)) := by
  filter_upwards [ae_undershoot_pos_aux d hd] with ξ hξ
  have hneg : -firstNegativeUndershoot (walkPositions 0 ξ) < 0 := neg_neg_of_pos hξ
  simp only [lineWeightLinear, hneg, ite_true]
  rw [show (sharedShiftCriticalTilt d) * -firstNegativeUndershoot (walkPositions 0 ξ) =
    -((sharedShiftCriticalTilt d) * firstNegativeUndershoot (walkPositions 0 ξ)) by ring,
    Real.exp_neg]
  field_simp [Real.exp_ne_zero]

private theorem lineWeightSq_exp_eq_ae (d : ℕ) (hd : 2 ≤ d) :
    (fun ξ : ℕ → ℝ => lineWeightSq d (-firstNegativeUndershoot (walkPositions 0 ξ)) *
      Real.exp ((sharedShiftCriticalTilt d) * firstNegativeUndershoot (walkPositions 0 ξ))) =ᵐ[
        Measure.infinitePi (fun _ : ℕ => (criticalDaryStepLaw d hd))]
      (fun ξ : ℕ → ℝ => ((sharedShiftCriticalTilt d) ^ 2 / 2) *
        firstNegativeUndershoot (walkPositions 0 ξ) ^ 2) := by
  filter_upwards [ae_undershoot_pos_aux d hd] with ξ hξ
  simp only [lineWeightSq]
  rw [show (sharedShiftCriticalTilt d) * -firstNegativeUndershoot (walkPositions 0 ξ) =
    -((sharedShiftCriticalTilt d) * firstNegativeUndershoot (walkPositions 0 ξ)) by ring,
    Real.exp_neg]
  field_simp

/-- The critical `d`-ary initial-line `1 - exp` expectation is the Nerman denominator. -/
theorem criticalDary_line_one_sub_exp_aux (d : ℕ) (hd : 2 ≤ d) :
    (∫ ω : ReproductionField, ∑' u : Address, (rawLine 0 ω).indicator (fun u =>
      1 - Real.exp ((sharedShiftCriticalTilt d) * position 0 ω u)) u
      ∂fieldLaw (sharedShiftCriticalDaryLaw d hd)) =
      (∫ ξ : ℕ → ℝ, Real.exp ((sharedShiftCriticalTilt d) *
        firstNegativeUndershoot (walkPositions 0 ξ))
        ∂Measure.infinitePi (fun _ : ℕ => (criticalDaryStepLaw d hd))) - 1 := by
  let _ : IsProbabilityMeasure (criticalDaryStepLaw d hd) := criticalDaryStepLaw_probability d hd
  have hint : Integrable (fun ξ : ℕ → ℝ =>
      lineWeightOne d (-firstNegativeUndershoot (walkPositions 0 ξ)) *
        Real.exp ((sharedShiftCriticalTilt d) * firstNegativeUndershoot (walkPositions 0 ξ)))
      (Measure.infinitePi fun _ : ℕ => (criticalDaryStepLaw d hd)) := by
    apply ((integrable_criticalDaryHighStartExpUndershoot d hd).sub (integrable_const 1)).congr
    exact (lineWeightOne_exp_eq_ae d hd).symm
  have h := (integral_firstNegativeLine_aux (sharedShiftCriticalDaryLaw d hd)
    (sharedShiftCriticalTilt d)
    (exponentialIntensity_dary_aux d hd) (rawLine 0) (fun _ => rfl) (lineWeightOne d)
    (lineWeightOne_mel d hd) (lineWeightOne_zero d hd) (lineWeightOne_nonneg d hd) hint).2
  calc
    _ = ∫ ω : ReproductionField, ∑' u : Address, (rawLine 0 ω).indicator
        (fun u => lineWeightOne d (position 0 ω u)) u
        ∂fieldLaw (sharedShiftCriticalDaryLaw d hd) := by
      apply integral_congr_ae
      filter_upwards [] with ω
      apply tsum_congr
      intro u
      by_cases hu : u ∈ rawLine 0 ω
      · simp [lineWeightOne, Set.indicator, hu, hu.2.2]
      · simp [Set.indicator, hu]
    _ = ∫ ξ : ℕ → ℝ, lineWeightOne d (-firstNegativeUndershoot (walkPositions 0 ξ)) *
        Real.exp ((sharedShiftCriticalTilt d) * firstNegativeUndershoot (walkPositions 0 ξ))
        ∂Measure.infinitePi (fun _ : ℕ => (criticalDaryStepLaw d hd)) := h
    _ = (∫ ξ : ℕ → ℝ, Real.exp ((sharedShiftCriticalTilt d) *
        firstNegativeUndershoot (walkPositions 0 ξ))
        ∂Measure.infinitePi (fun _ : ℕ => (criticalDaryStepLaw d hd))) - 1 := by
      rw [integral_congr_ae (lineWeightOne_exp_eq_ae d hd),
        integral_sub (integrable_criticalDaryHighStartExpUndershoot d hd) (integrable_const 1)]
      simp

/-- The critical `d`-ary initial-line overshoot expectation is the Nerman numerator. -/
theorem criticalDary_line_neg_tiltedPosition_mul_exp_aux (d : ℕ) (hd : 2 ≤ d) :
    (∫ ω : ReproductionField, ∑' u : Address, (rawLine 0 ω).indicator (fun u =>
      -((sharedShiftCriticalTilt d) * position 0 ω u) *
        Real.exp ((sharedShiftCriticalTilt d) * position 0 ω u)) u
      ∂fieldLaw (sharedShiftCriticalDaryLaw d hd)) = (sharedShiftCriticalTilt d) *
      ∫ ξ : ℕ → ℝ, firstNegativeUndershoot (walkPositions 0 ξ)
        ∂Measure.infinitePi (fun _ : ℕ => (criticalDaryStepLaw d hd)) := by
  have hint : Integrable (fun ξ : ℕ → ℝ =>
      lineWeightLinear d (-firstNegativeUndershoot (walkPositions 0 ξ)) *
        Real.exp ((sharedShiftCriticalTilt d) * firstNegativeUndershoot (walkPositions 0 ξ)))
      (Measure.infinitePi fun _ : ℕ => (criticalDaryStepLaw d hd)) := by
    apply ((integrable_criticalDaryHighStartUndershoot d hd).const_mul
      (sharedShiftCriticalTilt d)).congr
    exact (lineWeightLinear_exp_eq_ae d hd).symm
  have h := (integral_firstNegativeLine_aux (sharedShiftCriticalDaryLaw d hd)
    (sharedShiftCriticalTilt d)
    (exponentialIntensity_dary_aux d hd) (rawLine 0) (fun _ => rfl) (lineWeightLinear d)
    (lineWeightLinear_mel d hd) (lineWeightLinear_zero d hd) (lineWeightLinear_nonneg d hd) hint).2
  calc
    _ = ∫ ω : ReproductionField, ∑' u : Address, (rawLine 0 ω).indicator
        (fun u => lineWeightLinear d (position 0 ω u)) u
        ∂fieldLaw (sharedShiftCriticalDaryLaw d hd) := by
      apply integral_congr_ae
      filter_upwards [] with ω
      apply tsum_congr
      intro u
      by_cases hu : u ∈ rawLine 0 ω
      · simp [lineWeightLinear, Set.indicator, hu, hu.2.2]
      · simp [Set.indicator, hu]
    _ = ∫ ξ : ℕ → ℝ, lineWeightLinear d (-firstNegativeUndershoot (walkPositions 0 ξ)) *
        Real.exp ((sharedShiftCriticalTilt d) * firstNegativeUndershoot (walkPositions 0 ξ))
        ∂Measure.infinitePi (fun _ : ℕ => (criticalDaryStepLaw d hd)) := h
    _ = (sharedShiftCriticalTilt d) *
        ∫ ξ : ℕ → ℝ, firstNegativeUndershoot (walkPositions 0 ξ)
        ∂Measure.infinitePi (fun _ : ℕ => (criticalDaryStepLaw d hd)) := by
      rw [integral_congr_ae (lineWeightLinear_exp_eq_ae d hd), integral_const_mul]

/-- The second critical `d`-ary initial-line overshoot moment is the Nerman remainder numerator.
The supplied
second-moment premise keeps its probabilistic proof with the public undershoot API. -/
theorem criticalDary_line_sq_tiltedPosition_mul_exp_aux (d : ℕ) (hd : 2 ≤ d)
    (hintegrable : Integrable (fun ξ : ℕ → ℝ =>
      firstNegativeUndershoot (walkPositions 0 ξ) ^ 2)
      (Measure.infinitePi fun _ : ℕ => (criticalDaryStepLaw d hd))) :
    (∫ ω : ReproductionField, ∑' u : Address, (rawLine 0 ω).indicator (fun u =>
      ((sharedShiftCriticalTilt d) * position 0 ω u) ^ 2 / 2 *
        Real.exp ((sharedShiftCriticalTilt d) * position 0 ω u)) u
      ∂fieldLaw (sharedShiftCriticalDaryLaw d hd)) = ((sharedShiftCriticalTilt d) ^ 2 / 2) *
      ∫ ξ : ℕ → ℝ, firstNegativeUndershoot (walkPositions 0 ξ) ^ 2
        ∂Measure.infinitePi (fun _ : ℕ => (criticalDaryStepLaw d hd)) := by
  have hint : Integrable (fun ξ : ℕ → ℝ =>
      lineWeightSq d (-firstNegativeUndershoot (walkPositions 0 ξ)) *
        Real.exp ((sharedShiftCriticalTilt d) * firstNegativeUndershoot (walkPositions 0 ξ)))
      (Measure.infinitePi fun _ : ℕ => (criticalDaryStepLaw d hd)) := by
    apply hintegrable.const_mul ((sharedShiftCriticalTilt d) ^ 2 / 2) |>.congr
    exact (lineWeightSq_exp_eq_ae d hd).symm
  have h := (integral_firstNegativeLine_aux (sharedShiftCriticalDaryLaw d hd)
    (sharedShiftCriticalTilt d)
    (exponentialIntensity_dary_aux d hd) (rawLine 0) (fun _ => rfl) (lineWeightSq d)
    (lineWeightSq_mel d hd) (lineWeightSq_zero d hd) (lineWeightSq_nonneg d hd) hint).2
  calc
    _ = ∫ ξ : ℕ → ℝ, lineWeightSq d (-firstNegativeUndershoot (walkPositions 0 ξ)) *
        Real.exp ((sharedShiftCriticalTilt d) * firstNegativeUndershoot (walkPositions 0 ξ))
        ∂Measure.infinitePi (fun _ : ℕ => (criticalDaryStepLaw d hd)) := h
    _ = ((sharedShiftCriticalTilt d) ^ 2 / 2) * ∫ ξ : ℕ → ℝ,
        firstNegativeUndershoot (walkPositions 0 ξ) ^ 2
        ∂Measure.infinitePi (fun _ : ℕ => (criticalDaryStepLaw d hd)) := by
      rw [integral_congr_ae (lineWeightSq_exp_eq_ae d hd), integral_const_mul]

end BGW.BranchingRandomWalk.CriticalDaryNermanRatiosAux
