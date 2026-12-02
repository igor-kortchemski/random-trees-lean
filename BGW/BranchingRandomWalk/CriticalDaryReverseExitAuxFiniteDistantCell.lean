/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalDaryReverseExitLhutEstimates
public import BGW.BranchingRandomWalk.CriticalBinaryReverseExitFiniteExits
import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxWindowFiniteness

/-! # Conditional upper exits from a d-ary sibling generation -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Classical

namespace BGW.BranchingRandomWalk.CriticalDaryReverseExitFinite

open BGW.LocallyFinite
open CriticalDaryProgenyEstimatesAux

variable (d : ℕ) (hd : 2 ≤ d)

private theorem measurableSet_lhutExit (L : ℝ) :
    MeasurableSet {p : ℝ × ReproductionField | absorbedAtLevel L p.1 p.2 ≠ 0} :=
  (measurableSet_eq_fun (measurable_absorbedAtLevel L) measurable_const).compl

private theorem measurableSet_lhutFieldExit (L y : ℝ) :
    MeasurableSet {ω : ReproductionField | absorbedAtLevel L y ω ≠ 0} := by
  have hm : Measurable (fun ω : ReproductionField => (y, ω)) :=
    measurable_const.prodMk measurable_id
  change MeasurableSet ((fun ω : ReproductionField => (y, ω)) ⁻¹'
    {p : ℝ × ReproductionField | absorbedAtLevel L p.1 p.2 ≠ 0})
  exact (measurableSet_lhutExit L).preimage hm

private theorem lhutExit_zero_of_neg {L y : ℝ} (hL : 0 ≤ L) (hy : y < 0)
    (ω : ReproductionField) : absorbedAtLevel L y ω = 0 := by
  unfold absorbedAtLevel
  apply ENNReal.tsum_eq_zero.mpr
  intro n
  have he : ((generation (tree ω) n).filter fun u =>
      (∀ k < u.length, position y ω (u.take k) ∈ Set.Icc 0 L) ∧
      L < position y ω u) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨_, hpath, hexit⟩ := Finset.mem_filter.mp hu
    cases u with
    | nil => exact (not_lt_of_ge (hy.le.trans hL)) (by simpa [position_nil] using hexit)
    | cons j u =>
      have hzero := (hpath 0 (by simp)).1
      simp [position_nil] at hzero
      exact (not_le_of_gt hy) hzero
  rw [he, Finset.card_empty, Nat.cast_zero]

private theorem one_le_lhutExit {L y : ℝ} {ω : ReproductionField}
    (h : absorbedAtLevel L y ω ≠ 0) : 1 ≤ absorbedAtLevel L y ω := by
  let f (n : ℕ) := ((generation (tree ω) n).filter fun u =>
    (∀ k < u.length, position y ω (u.take k) ∈ Set.Icc 0 L) ∧
      L < position y ω u).card
  change (∑' n, (f n : ℝ≥0∞)) ≠ 0 at h
  obtain ⟨n, hn⟩ := not_forall.mp (mt ENNReal.tsum_eq_zero.mpr h)
  have hn' : f n ≠ 0 := by intro hz; exact hn (by simp [hz])
  exact (show (1 : ℝ≥0∞) ≤ f n by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn').trans
    (ENNReal.le_tsum (f := fun k => (f k : ℝ≥0∞)) n)

private theorem exists_lhutField_exit_bound :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ L y : ℝ, 1 ≤ sharedShiftCriticalTilt d * L →
      fieldLaw (sharedShiftCriticalDaryLaw d hd) {ω | absorbedAtLevel L y ω ≠ 0} ≤
        ENNReal.ofReal c * ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt d * (y - L))) := by
  let C : ℝ := 1
  have hC : 0 < C := by norm_num [C]
  have hbound : ∀ L y : ℝ, 1 ≤ sharedShiftCriticalTilt d * L → 0 ≤ y → y ≤ L →
      (∫⁻ ω, absorbedAtLevel L y ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd)) ≤
        ENNReal.ofReal (C * (1 + sharedShiftCriticalTilt d * y) *
          Real.exp (sharedShiftCriticalTilt d * (y - L)) / (sharedShiftCriticalTilt d * L)) := by
    intro L y hL hy hyL
    simpa only [C, one_mul] using CriticalDaryProgenyEstimatesAux.upper_exit_bound
      (criticalDaryLaw_isCriticalLaw d hd)
      ⟨hy, hyL⟩ hL
  let ρ := sharedShiftCriticalTilt d
  have hρ : 0 < ρ := (criticalDaryLaw_isCriticalLaw d hd).params.rho_pos
  let c := max 1 (2 * C)
  have hc : 0 ≤ c := zero_le_one.trans (le_max_left _ _)
  refine ⟨c, hc, fun L y hL => ?_⟩
  have hL0 : 0 ≤ L := by
    by_contra! h
    exact (not_le_of_gt (mul_neg_of_pos_of_neg hρ h)) (zero_le_one.trans hL)
  by_cases hy : y < 0
  · simp [lhutExit_zero_of_neg hL0 hy]
  by_cases hyL : y ≤ L
  · let A : Set ReproductionField := {ω | absorbedAtLevel L y ω ≠ 0}
    have hA : MeasurableSet A := measurableSet_lhutFieldExit L y
    calc
      _ = ∫⁻ ω, A.indicator (fun _ => (1 : ℝ≥0∞)) ω
          ∂fieldLaw (sharedShiftCriticalDaryLaw d hd) := (lintegral_indicator_one hA).symm
      _ ≤ ∫⁻ ω, absorbedAtLevel L y ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd) := by
        apply lintegral_mono
        intro ω
        by_cases hω : ω ∈ A
        · rw [Set.indicator_of_mem hω]
          exact one_le_lhutExit hω
        · rw [Set.indicator_of_notMem hω]
          exact bot_le
      _ ≤ ENNReal.ofReal (C * (1 + ρ * y) * Real.exp (ρ * (y - L)) / (ρ * L)) :=
        hbound L y hL (le_of_not_gt hy) hyL
      _ ≤ ENNReal.ofReal c * ENNReal.ofReal (Real.exp (ρ * (y - L))) := by
        rw [← ENNReal.ofReal_mul hc]
        apply ENNReal.ofReal_le_ofReal
        rw [div_le_iff₀ (zero_lt_one.trans_le hL)]
        have hCy : C * (1 + ρ * y) ≤ c * (ρ * L) := by
          calc
            _ ≤ C * (2 * (ρ * L)) := by
              apply mul_le_mul_of_nonneg_left _ hC.le
              linarith [mul_le_mul_of_nonneg_left hyL hρ.le]
            _ = (2 * C) * (ρ * L) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hL)
        calc
          _ ≤ (c * (ρ * L)) * Real.exp (ρ * (y - L)) :=
            mul_le_mul_of_nonneg_right hCy (Real.exp_nonneg _)
          _ = _ := by ring
  · refine prob_le_one.trans ?_
    change 1 ≤ ENNReal.ofReal c * ENNReal.ofReal (Real.exp (ρ * (y - L)))
    rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    calc
      1 = 1 * 1 := by ring
      _ ≤ _ := mul_le_mul (le_max_left _ _) (Real.one_le_exp (by
        exact mul_nonneg hρ.le (sub_nonneg.mpr (le_of_not_ge hyL)))) zero_le_one hc

private abbrev LhutAttachment :=
  CriticalStoppedSpineData × ((ℕ × ℕ) → ReproductionField)

private def lhutExitCell (r L x : ℝ) (K k : ℕ) : Set LhutAttachment :=
  {p | k + K < p.1.1 ∧ r ≤ L - criticalStoppedSpinePosition x p.1 k ∧
    ∃ j : ℕ, criticalOffSpineSibling p.1 (k, j) ∧
      absorbedAtLevel L (criticalStoppedSiblingPosition x p.1 (k, j)) (p.2 (k, j)) ≠ 0}

private theorem measurableSet_lhutExitCell (r L x : ℝ) (K k : ℕ) :
    MeasurableSet (lhutExitCell r L x K k) := by
  have htime : Measurable (fun p : LhutAttachment => p.1.1) :=
    measurable_fst.comp measurable_fst
  have hpos : Measurable (fun p : LhutAttachment => criticalStoppedSpinePosition x p.1 k) :=
    (measurable_stoppedSpinePosition x k).comp measurable_fst
  have hcoord (j : ℕ) : Measurable (fun p : LhutAttachment =>
      (criticalStoppedSiblingPosition x p.1 (k, j), p.2 (k, j))) :=
    ((measurable_stoppedSiblingPosition x (k, j)).comp measurable_fst).prodMk
      ((measurable_pi_apply (k, j)).comp measurable_snd)
  have hcell (j : ℕ) : MeasurableSet {p : LhutAttachment |
      criticalOffSpineSibling p.1 (k, j) ∧
        absorbedAtLevel L (criticalStoppedSiblingPosition x p.1 (k, j)) (p.2 (k, j)) ≠ 0} := by
    change MeasurableSet
      (Prod.fst ⁻¹' {d : CriticalStoppedSpineData | criticalOffSpineSibling d (k, j)} ∩
        (fun p : LhutAttachment => (criticalStoppedSiblingPosition x p.1 (k, j), p.2 (k, j)))
          ⁻¹' {q : ℝ × ReproductionField | absorbedAtLevel L q.1 q.2 ≠ 0})
    exact ((binaryReverseExit_measurableSet_offSpineSibling (k, j)).preimage measurable_fst).inter
      ((measurableSet_lhutExit L).preimage (hcoord j))
  have he : lhutExitCell r L x K k = {p | k + K < p.1.1} ∩
      ({p | r ≤ L - criticalStoppedSpinePosition x p.1 k} ∩
        ⋃ j : ℕ, {p | criticalOffSpineSibling p.1 (k, j) ∧
          absorbedAtLevel L (criticalStoppedSiblingPosition x p.1 (k, j)) (p.2 (k, j)) ≠ 0}) :=
    by
      ext p
      simp only [lhutExitCell, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion]
  rw [he]
  exact (measurableSet_lt measurable_const htime).inter
    ((measurableSet_le measurable_const (measurable_const.sub hpos)).inter
      (MeasurableSet.iUnion hcell))

private theorem lhut_active_iff {L x : ℝ} {m : CriticalMarkedField} {k j : ℕ}
    (hk : k < criticalUpperSpineTime L x m) :
    criticalOffSpineSibling (criticalStoppedSpineData L x m) (k, j) ↔
      1 ≤ j ∧ j ≠ m.2 k ∧ j ≤ (m.1 (criticalSpineAddress m.2 k)).1 := by
  simp [criticalOffSpineSibling, criticalStoppedSpineData, hk, restrictActive_count]

private theorem lhut_sibling_position_add {L x : ℝ} {m : CriticalMarkedField}
    (hray : criticalIsMarkedRay m) {k : ℕ}
    (hk : k < criticalUpperSpineTime L x m)
    (i : Fin (m.1 (criticalSpineAddress m.2 k)).1) :
    criticalStoppedSiblingPosition x (criticalStoppedSpineData L x m) (k, i.val + 1) =
      criticalMarkedPosition x m k + active (m.1 (criticalSpineAddress m.2 k)) i := by
  unfold criticalStoppedSiblingPosition
  rw [stopped_spine_position L x m hray k hk.le]
  simp only [criticalStoppedSpineData, hk, ↓reduceIte, Nat.add_sub_cancel]
  rw [restrictActive_displacement, ite_eq_left i.isLt]
  rfl

private theorem lhut_attach_exit_le {c L x r : ℝ}
    (hfield : ∀ y,
      fieldLaw (sharedShiftCriticalDaryLaw d hd) {ω | absorbedAtLevel L y ω ≠ 0} ≤
      ENNReal.ofReal c * ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt d * (y - L))))
    (K k : ℕ) (m : CriticalMarkedField) (hray : criticalIsMarkedRay m)
    (hk : k < criticalUpperSpineTime L x m) :
    offSpineAttachLaw (sharedShiftCriticalDaryLaw d hd) (criticalStoppedSpineData L x m)
      (lhutExitCell r L x K k) ≤
      ENNReal.ofReal c * ENNReal.ofReal
        (Real.exp (sharedShiftCriticalTilt d * (criticalMarkedPosition x m k - L))) *
        (∑ i ∈ Finset.univ.filter
          (fun i : Fin (m.1 (criticalSpineAddress m.2 k)).1 => i.val + 1 ≠ m.2 k),
          ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt d *
            active (m.1 (criticalSpineAddress m.2 k)) i))) := by
  let data := criticalStoppedSpineData L x m
  let R := m.1 (criticalSpineAddress m.2 k)
  let s := Finset.univ.filter (fun i : Fin R.1 => i.val + 1 ≠ m.2 k)
  let B (i : Fin R.1) : Set ReproductionField :=
    {ω | absorbedAtLevel L (criticalStoppedSiblingPosition x data (k, i.val + 1)) ω ≠ 0}
  let A (i : Fin R.1) : Set ((ℕ × ℕ) → ReproductionField) :=
    (fun fields => fields (k, i.val + 1)) ⁻¹' B i
  have hcover : Prod.mk data ⁻¹' lhutExitCell r L x K k ⊆ ⋃ i ∈ s, A i := by
    rintro fields ⟨_, _, j, hj, hexit⟩
    obtain ⟨hpos, hne, hle⟩ := (lhut_active_iff hk).mp hj
    let i : Fin R.1 := ⟨j - 1, by dsimp [R]; omega⟩
    have hi : i.val + 1 = j := by dsimp [i]; omega
    exact Set.mem_iUnion₂.mpr ⟨i, by simp [s, hi, hne], by simpa [A, B, hi] using hexit⟩
  have hterm (i : Fin R.1) (hi : i ∈ s) :
      offSpineProductLaw (sharedShiftCriticalDaryLaw d hd) data (A i) ≤
        (ENNReal.ofReal c * ENNReal.ofReal
          (Real.exp (sharedShiftCriticalTilt d * (criticalMarkedPosition x m k - L)))) *
          ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt d * active R i)) := by
    have hact : criticalOffSpineSibling data (k, i.val + 1) := (lhut_active_iff hk).mpr
      ⟨by omega, (Finset.mem_filter.mp hi).2, i.isLt⟩
    have hB : MeasurableSet (B i) :=
      measurableSet_lhutFieldExit L (criticalStoppedSiblingPosition x data (k, i.val + 1))
    change offSpineProductLaw (sharedShiftCriticalDaryLaw d hd) data
      ((fun fields => fields (k, i.val + 1)) ⁻¹' B i) ≤ _
    have heval : Measurable (fun fields : (ℕ × ℕ) → ReproductionField =>
        fields (k, i.val + 1)) := measurable_pi_apply (k, i.val + 1)
    rw [← Measure.map_apply heval hB, offSpineProductLaw,
      Measure.infinitePi_map_eval, ite_eq_left hact]
    refine (hfield _).trans_eq ?_
    rw [lhut_sibling_position_add hray hk i, mul_assoc,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 3
    ring
  have hmk : Measurable (Prod.mk data : ((ℕ × ℕ) → ReproductionField) → LhutAttachment) :=
    measurable_const.prodMk measurable_id
  change ((offSpineProductLaw (sharedShiftCriticalDaryLaw d hd) data).map
    (Prod.mk data)) (lhutExitCell r L x K k) ≤ _
  rw [Measure.map_apply hmk (measurableSet_lhutExitCell r L x K k)]
  refine (measure_mono hcover).trans ((measure_biUnion_finset_le s A).trans ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum hterm

end BGW.BranchingRandomWalk.CriticalDaryReverseExitFinite
