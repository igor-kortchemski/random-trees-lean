/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.TimeChange.LogJumpGeneratorAuxCore

import Mathlib.MeasureTheory.Function.Floor

/-!
# Continuity of the [BertoinKortchemski2016] truncated kernels

The cutoff coefficients are piecewise affine after applying the positive-part map underlying
`ENNReal.ofReal`. Their left and right limits agree at every integer interpolation point.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal NNReal Topology ProbabilityTheory ZeroAtInfty

namespace BGW.Probability.TimeChange

open BGW.Skorokhod BGW.Probability.Feller

private noncomputable def positivePartReal (z : ℝ) : ℝ := (ENNReal.ofReal z).toReal

private noncomputable def interpolatedBand (v : ℕ → ℝ × ℝ) (m : ℕ) (z : ℝ) : ℝ :=
  positivePartReal ((1 - (z - m)) * (v m).1) * (v m).2 +
    positivePartReal ((z - m) * (v (m + 1)).1) * (v (m + 1)).2

private noncomputable def interpolatedValue (v : ℕ → ℝ × ℝ) (z : ℝ) : ℝ :=
  interpolatedBand v ⌊z⌋₊ z

private theorem continuous_positivePartReal : Continuous positivePartReal := by
  apply ENNReal.continuousOn_toReal.comp_continuous ENNReal.continuous_ofReal
  intro z
  simp

private theorem continuous_interpolatedBand (v : ℕ → ℝ × ℝ) (m : ℕ) :
    Continuous (interpolatedBand v m) := by
  unfold interpolatedBand
  apply Continuous.add
  · exact (continuous_positivePartReal.comp (by fun_prop)).mul continuous_const
  · exact (continuous_positivePartReal.comp (by fun_prop)).mul continuous_const

private theorem continuous_interpolatedValue (v : ℕ → ℝ × ℝ) :
    Continuous (interpolatedValue v) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hzneg : z < 0
  · apply (continuous_interpolatedBand v 0).continuousAt.congr
    filter_upwards [Iio_mem_nhds hzneg] with w hw
    have hfloor : ⌊w⌋₊ = 0 := Nat.floor_eq_zero.2 (hw.trans zero_lt_one)
    simp [interpolatedValue, hfloor]
  · have hz0 : 0 ≤ z := le_of_not_gt hzneg
    let m := ⌊z⌋₊
    by_cases hfrac : z - (m : ℝ) = 0
    · by_cases hm : m = 0
      · have hzi : z = 0 := by
          rw [← sub_eq_zero]
          simpa [hm] using hfrac
        apply (continuous_interpolatedBand v 0).continuousAt.congr
        have hzlt : z < 1 := by simp [hzi]
        filter_upwards [Iio_mem_nhds hzlt] with w hw
        have hfloor : ⌊w⌋₊ = 0 := Nat.floor_eq_zero.2 hw
        simp [interpolatedValue, hfloor]
      · have hmpos : 1 ≤ m := Nat.one_le_iff_ne_zero.2 hm
        have hzi : z = (m : ℝ) := sub_eq_zero.1 hfrac
        have hlower : ((m - 1 : ℕ) : ℝ) < z := by
          rw [hzi, Nat.cast_sub hmpos]
          norm_num
        have hupper : z < ((m + 1 : ℕ) : ℝ) := by
          rw [hzi]
          norm_cast
          exact Nat.lt_succ_self m
        let F : ℝ → ℝ := fun w =>
          if w < (m : ℝ) then interpolatedBand v (m - 1) w else interpolatedBand v m w
        have hF : Continuous F := by
          apply Continuous.if _ (continuous_interpolatedBand v (m - 1)) (continuous_interpolatedBand v m)
          intro a ha
          have ham : a = (m : ℝ) := frontier_lt_subset_eq continuous_id continuous_const ha
          subst a
          simp [interpolatedBand, positivePartReal, Nat.sub_add_cancel hmpos]
          rw [Nat.cast_sub hmpos]
          norm_num
        apply hF.continuousAt.congr
        filter_upwards [Ioo_mem_nhds hlower hupper] with w hw
        by_cases hwleft : w < (m : ℝ)
        · have hfloor : ⌊w⌋₊ = m - 1 :=
            Nat.floor_eq_on_Ico (m - 1) w
              ⟨hw.1.le, by simpa [Nat.cast_sub hmpos] using hwleft⟩
          simp only [F, hwleft, ↓reduceIte, interpolatedValue, hfloor]
        · have hfloor : ⌊w⌋₊ = m :=
            Nat.floor_eq_on_Ico m w ⟨le_of_not_gt hwleft, by simpa using hw.2⟩
          simp only [F, hwleft, ↓reduceIte, interpolatedValue, hfloor]
    · have hlower : (m : ℝ) < z := by
        apply lt_of_le_of_ne _ (Ne.symm (sub_ne_zero.1 hfrac))
        exact Nat.floor_le hz0
      have hupper : z < ((m + 1 : ℕ) : ℝ) := by
        simpa [m] using Nat.lt_floor_add_one z
      apply (continuous_interpolatedBand v m).continuousAt.congr
      filter_upwards [Ioo_mem_nhds hlower hupper] with w hw
      have hfloor : ⌊w⌋₊ = m :=
        Nat.floor_eq_on_Ico m w ⟨hw.1.le, by simpa using hw.2⟩
      simp [interpolatedValue, hfloor]

/-- Fixed-`n` truncated kernels are weakly continuous against bounded continuous tests. -/
theorem truncatedJumpKernel_continuous (data : LogJumpGeneratorData) [IsMarkovKernel data.P]
    (n : ℕ) (f : C(ℝ, ℝ)) (hf : Bornology.IsBounded (Set.range f)) :
    Continuous (fun x => ∫ y, f y ∂truncatedJumpKernel data n x) := by
  classical
  obtain ⟨C, hC⟩ := hf.subset_closedBall 0
  have hfinite (j : ℕ) : IsFiniteMeasure (logRatioJumpLaw data.P j) := by
    by_cases hj : j = 0
    · simp only [logRatioJumpLaw, hj, ↓reduceIte]
      infer_instance
    · simp only [logRatioJumpLaw, hj, ↓reduceIte]
      infer_instance
  have hint (j : ℕ) : Integrable (fun y => f y) (logRatioJumpLaw data.P j) := by
    let _ := hfinite j
    apply (integrable_const (max C 0)).mono' f.continuous.aestronglyMeasurable
    filter_upwards [] with y
    have hy : ‖f y‖ ≤ C := by
      simpa [Real.dist_eq] using Metric.mem_closedBall.1 (hC ⟨y, rfl⟩)
    simpa [abs_of_nonneg (le_max_right C 0)] using hy.trans (le_max_left C 0)
  let v : ℕ → ℝ × ℝ := fun j =>
    (if j ≤ n ^ 2 then data.a j else 0, ∫ y, f y ∂logRatioJumpLaw data.P j)
  let u : ℝ → ℝ := fun x => (n : ℝ) * Real.exp x
  have heq : (fun x => ∫ y, f y ∂truncatedJumpKernel data n x) =
      interpolatedValue v ∘ u := by
    funext x
    change (∫ y, f y ∂truncatedJumpKernel data n x) = interpolatedValue v (u x)
    rw [truncatedJumpKernel, integral_add_measure
        ((hint _).smul_measure ENNReal.ofReal_ne_top)
        ((hint _).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure]
    rfl
  rw [heq]
  exact (continuous_interpolatedValue v).comp (by fun_prop)


namespace LogJumpApproximation

private theorem measurable_compoundGenerator (data : LogJumpGeneratorData) [IsMarkovKernel data.P]
    (f : ℝ → ℝ) (hf : f ∈ smoothCompactSupportTestSet) (j : ℕ) :
    Measurable (compoundGenerator data j f) := by
  let f₀ : C₀(ℝ, ℝ) := {
    toFun := f
    continuous_toFun := hf.1.continuous
    zero_at_infty' := hf.2.is_zero_at_infty }
  obtain ⟨C, hC⟩ := f₀.isBounded_range.subset_closedBall 0
  have hfbound (z : ℝ) : |f z| ≤ C := by
    simpa [f₀, Real.dist_eq] using Metric.mem_closedBall.1 (hC ⟨z, rfl⟩)
  have hfinite : IsFiniteMeasure (logRatioJumpLaw data.P j) := by
    by_cases hj : j = 0
    · simp only [logRatioJumpLaw, hj, ↓reduceIte]
      infer_instance
    · simp only [logRatioJumpLaw, hj, ↓reduceIte]
      infer_instance
  have hcont : Continuous (fun x => ∫ y, (f (x + y) - f x) ∂logRatioJumpLaw data.P j) := by
    apply continuous_of_dominated (bound := fun _ => 2 * C)
    · intro x
      exact ((hf.1.continuous.comp (continuous_const.add continuous_id)).sub
        continuous_const).aestronglyMeasurable
    · intro x
      filter_upwards [] with y
      rw [Real.norm_eq_abs]
      calc
        |f (x + y) - f x| ≤ |f (x + y)| + |f x| := abs_sub _ _
        _ ≤ C + C := add_le_add (hfbound _) (hfbound _)
        _ = 2 * C := by ring
    · exact integrable_const _
    · filter_upwards [] with y
      have hshift : Continuous (fun z : ℝ => f (z + y)) :=
        hf.1.continuous.comp (continuous_id.add continuous_const)
      exact hshift.sub hf.1.continuous
  exact (continuous_const.mul hcont).measurable

private theorem measurable_nat_dependent {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (g : α → ℕ) (v : ℕ → α → β) (hg : Measurable g)
    (hv : ∀ j, Measurable (v j)) : Measurable (fun x => v (g x) x) := by
  intro s hs
  have heq : (fun x => v (g x) x) ⁻¹' s =
      ⋃ j, (g ⁻¹' {j}) ∩ (v j ⁻¹' s) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun h => ⟨g x, rfl, h⟩, fun ⟨j, hj, hjx⟩ => hj ▸ hjx⟩
  rw [heq]
  exact MeasurableSet.iUnion fun j => (hg (measurableSet_singleton j)).inter (hv j hs)

/-- The interpolated generator is measurable in its spatial variable. -/
theorem interpGenerator_measurable (data : LogJumpGeneratorData) [IsMarkovKernel data.P]
    (n : ℕ) (f : ℝ → ℝ) (hf : f ∈ smoothCompactSupportTestSet) :
    Measurable (interpGenerator data n f) := by
  change Measurable (fun x => interpGenerator data n f x)
  have hfloor : Measurable (fun x => interpFloor n x) :=
    (by fun_prop : Measurable (fun x : ℝ => (n : ℝ) * Real.exp x)).nat_floor
  have hfrac : Measurable (interpFraction n) := by
    apply Measurable.sub (by fun_prop)
    exact (by fun_prop : Measurable (fun j : ℕ => (j : ℝ))).comp hfloor
  let v : ℕ → ℝ → ℝ := fun j x =>
    (1 - interpFraction n x) * compoundGenerator data j f x +
      interpFraction n x * compoundGenerator data (j + 1) f x
  have hv (j : ℕ) : Measurable (v j) :=
    (((measurable_const.sub hfrac).mul (measurable_compoundGenerator data f hf j)).add
      (hfrac.mul (measurable_compoundGenerator data f hf (j + 1))))
  simpa only [interpGenerator, v] using
    measurable_nat_dependent (fun x => interpFloor n x) v hfloor hv

end LogJumpApproximation

end BGW.Probability.TimeChange
