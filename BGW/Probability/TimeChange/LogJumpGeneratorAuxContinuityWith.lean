/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.TimeChange.LogJumpGeneratorAuxCore

/-!
# Continuity of interpolated weighted functions

The integer-boundary argument for interpolation also applies when the values are continuous
functions of the spatial parameter.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal NNReal Topology ProbabilityTheory ZeroAtInfty

namespace BGW.Probability.TimeChange

namespace LogJumpApproximation

private noncomputable def realPartU (z : ℝ) : ℝ := (ENNReal.ofReal z).toReal

private noncomputable def bandWithU (v : ℕ → ℝ) (g : ℕ → ℝ → ℝ) (m : ℕ) (z : ℝ) : ℝ :=
  realPartU ((1 - (z - m)) * v m) * g m z +
    realPartU ((z - m) * v (m + 1)) * g (m + 1) z

private noncomputable def interpolatedWithU (v : ℕ → ℝ) (g : ℕ → ℝ → ℝ) (z : ℝ) : ℝ :=
  bandWithU v g ⌊z⌋₊ z

private theorem continuous_realPartU : Continuous realPartU := by
  apply ENNReal.continuousOn_toReal.comp_continuous ENNReal.continuous_ofReal
  intro z
  simp

private theorem continuous_bandWithU (v : ℕ → ℝ) (g : ℕ → ℝ → ℝ)
    (hg : ∀ j, Continuous (g j)) (m : ℕ) : Continuous (bandWithU v g m) := by
  unfold bandWithU
  apply Continuous.add
  · exact (continuous_realPartU.comp (by fun_prop)).mul (hg m)
  · exact (continuous_realPartU.comp (by fun_prop)).mul (hg (m + 1))

private theorem continuous_interpolatedWithU (v : ℕ → ℝ) (g : ℕ → ℝ → ℝ)
    (hg : ∀ j, Continuous (g j)) : Continuous (interpolatedWithU v g) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hzneg : z < 0
  · apply (continuous_bandWithU v g hg 0).continuousAt.congr
    filter_upwards [Iio_mem_nhds hzneg] with w hw
    have hfloor : ⌊w⌋₊ = 0 := Nat.floor_eq_zero.2 (hw.trans zero_lt_one)
    simp [interpolatedWithU, hfloor]
  · have hz0 : 0 ≤ z := le_of_not_gt hzneg
    let m := ⌊z⌋₊
    by_cases hfrac : z - (m : ℝ) = 0
    · by_cases hm : m = 0
      · have hzi : z = 0 := by
          rw [← sub_eq_zero]
          simpa [hm] using hfrac
        apply (continuous_bandWithU v g hg 0).continuousAt.congr
        have hzlt : z < 1 := by simp [hzi]
        filter_upwards [Iio_mem_nhds hzlt] with w hw
        have hfloor : ⌊w⌋₊ = 0 := Nat.floor_eq_zero.2 hw
        simp [interpolatedWithU, hfloor]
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
          if w < (m : ℝ) then bandWithU v g (m - 1) w else bandWithU v g m w
        have hF : Continuous F := by
          apply Continuous.if _ (continuous_bandWithU v g hg (m - 1))
            (continuous_bandWithU v g hg m)
          intro a ha
          have ham : a = (m : ℝ) := frontier_lt_subset_eq continuous_id continuous_const ha
          subst a
          simp [bandWithU, realPartU, Nat.sub_add_cancel hmpos]
          rw [Nat.cast_sub hmpos]
          norm_num
        apply hF.continuousAt.congr
        filter_upwards [Ioo_mem_nhds hlower hupper] with w hw
        by_cases hwleft : w < (m : ℝ)
        · have hfloor : ⌊w⌋₊ = m - 1 :=
            Nat.floor_eq_on_Ico (m - 1) w
              ⟨hw.1.le, by simpa [Nat.cast_sub hmpos] using hwleft⟩
          simp only [F, hwleft, ↓reduceIte, interpolatedWithU, hfloor]
        · have hfloor : ⌊w⌋₊ = m :=
            Nat.floor_eq_on_Ico m w ⟨le_of_not_gt hwleft, by simpa using hw.2⟩
          simp only [F, hwleft, ↓reduceIte, interpolatedWithU, hfloor]
    · have hlower : (m : ℝ) < z := by
        apply lt_of_le_of_ne _ (Ne.symm (sub_ne_zero.1 hfrac))
        exact Nat.floor_le hz0
      have hupper : z < ((m + 1 : ℕ) : ℝ) := by
        simpa [m] using Nat.lt_floor_add_one z
      apply (continuous_bandWithU v g hg m).continuousAt.congr
      filter_upwards [Ioo_mem_nhds hlower hupper] with w hw
      have hfloor : ⌊w⌋₊ = m :=
        Nat.floor_eq_on_Ico m w ⟨hw.1.le, by simpa using hw.2⟩
      simp [interpolatedWithU, hfloor]

/-- Continuity of two interpolated weights times arbitrary continuous row values. -/
theorem continuous_interpolatedWith (v : ℕ → ℝ) (g : ℕ → ℝ → ℝ)
    (hg : ∀ j, Continuous (g j)) :
    Continuous (fun z : ℝ =>
      (ENNReal.ofReal ((1 - (z - ⌊z⌋₊)) * v ⌊z⌋₊)).toReal * g ⌊z⌋₊ z +
        (ENNReal.ofReal ((z - ⌊z⌋₊) * v (⌊z⌋₊ + 1))).toReal * g (⌊z⌋₊ + 1) z) := by
  exact continuous_interpolatedWithU v g hg

private noncomputable def bandPairU (v : ℕ → ℝ) (g : ℕ → (ℝ × ℝ) → ℝ)
    (m : ℕ) (q : ℝ × ℝ) : ℝ :=
  realPartU ((1 - (q.1 - m)) * v m) * g m q +
    realPartU ((q.1 - m) * v (m + 1)) * g (m + 1) q

private noncomputable def interpolatedPairU (v : ℕ → ℝ) (g : ℕ → (ℝ × ℝ) → ℝ)
    (q : ℝ × ℝ) : ℝ := bandPairU v g ⌊q.1⌋₊ q

private theorem continuous_bandPairU (v : ℕ → ℝ) (g : ℕ → (ℝ × ℝ) → ℝ)
    (hg : ∀ j, Continuous (g j)) (m : ℕ) : Continuous (bandPairU v g m) := by
  unfold bandPairU
  apply Continuous.add
  · exact (continuous_realPartU.comp (by fun_prop)).mul (hg m)
  · exact (continuous_realPartU.comp (by fun_prop)).mul (hg (m + 1))

private theorem continuous_interpolatedPairU (v : ℕ → ℝ) (g : ℕ → (ℝ × ℝ) → ℝ)
    (hg : ∀ j, Continuous (g j)) : Continuous (interpolatedPairU v g) := by
  rw [continuous_iff_continuousAt]
  intro q
  by_cases hzneg : q.1 < 0
  · apply (continuous_bandPairU v g hg 0).continuousAt.congr
    filter_upwards [(continuous_fst.continuousAt).eventually (Iio_mem_nhds hzneg)] with w hw
    have hfloor : ⌊w.1⌋₊ = 0 := Nat.floor_eq_zero.2 (hw.trans zero_lt_one)
    simp [interpolatedPairU, hfloor]
  · have hz0 : 0 ≤ q.1 := le_of_not_gt hzneg
    let m := ⌊q.1⌋₊
    by_cases hfrac : q.1 - (m : ℝ) = 0
    · by_cases hm : m = 0
      · have hzi : q.1 = 0 := by
          rw [← sub_eq_zero]
          simpa [hm] using hfrac
        apply (continuous_bandPairU v g hg 0).continuousAt.congr
        have hzlt : q.1 < 1 := by simp [hzi]
        filter_upwards [(continuous_fst.continuousAt).eventually (Iio_mem_nhds hzlt)] with w hw
        have hfloor : ⌊w.1⌋₊ = 0 := Nat.floor_eq_zero.2 hw
        simp [interpolatedPairU, hfloor]
      · have hmpos : 1 ≤ m := Nat.one_le_iff_ne_zero.2 hm
        have hzi : q.1 = (m : ℝ) := sub_eq_zero.1 hfrac
        have hlower : ((m - 1 : ℕ) : ℝ) < q.1 := by
          rw [hzi, Nat.cast_sub hmpos]
          norm_num
        have hupper : q.1 < ((m + 1 : ℕ) : ℝ) := by
          rw [hzi]
          norm_cast
          exact Nat.lt_succ_self m
        let F : (ℝ × ℝ) → ℝ := fun w =>
          if w.1 < (m : ℝ) then bandPairU v g (m - 1) w else bandPairU v g m w
        have hF : Continuous F := by
          apply Continuous.if _ (continuous_bandPairU v g hg (m - 1))
            (continuous_bandPairU v g hg m)
          intro a ha
          have ham : a.1 = (m : ℝ) := frontier_lt_subset_eq continuous_fst continuous_const ha
          simp [bandPairU, realPartU, ham, Nat.sub_add_cancel hmpos]
          rw [Nat.cast_sub hmpos]
          norm_num
        apply hF.continuousAt.congr
        filter_upwards [(continuous_fst.continuousAt).eventually
          (Ioo_mem_nhds hlower hupper)] with w hw
        by_cases hwleft : w.1 < (m : ℝ)
        · have hfloor : ⌊w.1⌋₊ = m - 1 :=
            Nat.floor_eq_on_Ico (m - 1) w.1
              ⟨hw.1.le, by simpa [Nat.cast_sub hmpos] using hwleft⟩
          simp only [F, hwleft, ↓reduceIte, interpolatedPairU, hfloor]
        · have hfloor : ⌊w.1⌋₊ = m :=
            Nat.floor_eq_on_Ico m w.1 ⟨le_of_not_gt hwleft, by simpa using hw.2⟩
          simp only [F, hwleft, ↓reduceIte, interpolatedPairU, hfloor]
    · have hlower : (m : ℝ) < q.1 := by
        apply lt_of_le_of_ne _ (Ne.symm (sub_ne_zero.1 hfrac))
        exact Nat.floor_le hz0
      have hupper : q.1 < ((m + 1 : ℕ) : ℝ) := by
        simpa [m] using Nat.lt_floor_add_one q.1
      apply (continuous_bandPairU v g hg m).continuousAt.congr
      filter_upwards [(continuous_fst.continuousAt).eventually
        (Ioo_mem_nhds hlower hupper)] with w hw
      have hfloor : ⌊w.1⌋₊ = m :=
        Nat.floor_eq_on_Ico m w.1 ⟨hw.1.le, by simpa using hw.2⟩
      simp [interpolatedPairU, hfloor]

/-- Interpolated weights transformed by `u`, with row values kept at the original input. -/
theorem continuous_interpolatedWith_comp (v : ℕ → ℝ) (g : ℕ → ℝ → ℝ)
    (hg : ∀ j, Continuous (g j)) (u : ℝ → ℝ) (hu : Continuous u) :
    Continuous (fun x : ℝ =>
      (ENNReal.ofReal ((1 - (u x - ⌊u x⌋₊)) * v ⌊u x⌋₊)).toReal * g ⌊u x⌋₊ x +
        (ENNReal.ofReal ((u x - ⌊u x⌋₊) * v (⌊u x⌋₊ + 1))).toReal *
          g (⌊u x⌋₊ + 1) x) := by
  let gp : ℕ → (ℝ × ℝ) → ℝ := fun j q => g j q.2
  have hgp : ∀ j, Continuous (gp j) := fun j => (hg j).comp continuous_snd
  have hp := (continuous_interpolatedPairU v gp hgp).comp (hu.prodMk continuous_id)
  exact hp


end LogJumpApproximation
end BGW.Probability.TimeChange
