/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalDaryStoppedLine

/-!
# Narrow checks for the critical `d`-ary stopped line

These examples check generation zero, empty generations, negative barriers, deterministic empty
and one-child fields, the strict boundary convention, translation at real parameters, `d = 2`
recovery, and finite-support summation on the common almost-sure finite-line event at `d = 3`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

private def zeroField : ReproductionField := fun _ => (0, fun _ => 0)

private def oneChildField : ReproductionField := fun u =>
  if u = [] then (1, fun _ => -2) else (0, fun _ => 0)

private theorem present_zeroField_iff (u : Address) :
    Present (tree zeroField) u ↔ u = [] := by
  cases u with
  | nil => simp
  | cons j u =>
    constructor
    · intro hu
      have hj0 := hu.1
      have hj := hu.2.1
      rw [degree_tree] at hj
      change j ≤ 0 at hj
      omega
    · intro h
      simp at h

private theorem present_oneChildField_iff (u : Address) :
    Present (tree oneChildField) u ↔ u = [] ∨ u = [1] := by
  constructor
  · intro hu
    cases u with
    | nil => exact Or.inl rfl
    | cons j u =>
      have hj : j = 1 := by
        have hj0 := hu.1
        have hj1 := hu.2.1
        rw [degree_tree] at hj1
        change j ≤ 1 at hj1
        omega
      subst j
      have hp := hu.2.2
      rw [child_tree_eq oneChildField (by norm_num [degree_tree, oneChildField])] at hp
      have hzero : subfield oneChildField 1 = zeroField := by
        funext v
        cases v <;> simp [subfield, oneChildField, zeroField]
      rw [hzero, present_zeroField_iff] at hp
      exact Or.inr (by rw [hp])
  · rintro (rfl | rfl)
    · simp
    · refine ⟨by norm_num, ?_, by simp⟩
      norm_num [degree_tree, oneChildField]

private theorem oneChildLine_one : criticalStoppedLine 1 oneChildField = {[1]} := by
  ext u
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hu
    rcases present_oneChildField_iff u |>.mp hu.1 with rfl | rfl
    · exfalso
      norm_num [criticalStoppedLine] at hu
    · rfl
  · rintro rfl
    refine ⟨present_oneChildField_iff [1] |>.mpr (Or.inr rfl), ?_, ?_⟩
    · intro k hk
      have hk0 : k = 0 := by simpa using hk
      subst k
      norm_num
    · norm_num [position, oneChildField]

private theorem oneChildLine_two : criticalStoppedLine 2 oneChildField = ∅ := by
  ext u
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hu
  rcases present_oneChildField_iff u |>.mp hu.1 with rfl | rfl
  · norm_num [criticalStoppedLine] at hu
  · have hendpoint := hu.2.2
    norm_num [position, oneChildField] at hendpoint

private theorem zeroFieldLine (t : ℝ) (ht : 0 ≤ t) : criticalStoppedLine t zeroField = ∅ := by
  ext u
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hu
  rcases present_zeroField_iff u |>.mp hu.1 with rfl
  have hendpoint := hu.2.2
  simp only [position_nil] at hendpoint
  linarith

example (ω : ReproductionField) : criticalDaryDerivativeMartingale 3 (by omega) 0 ω = 0 := by
  simp [criticalDaryDerivativeMartingale, generation]

example : criticalDaryDerivativeMartingale 3 (by omega) 1 zeroField = 0 := by
  have hempty : generation (tree zeroField) 1 = ∅ := by
    ext u
    simp only [Finset.notMem_empty, iff_false]
    intro hu
    have hpresent := (mem_generation (tree zeroField) 1 u).mp hu |>.1
    have hnil := present_zeroField_iff u |>.mp hpresent
    subst u
    have hlen := (mem_generation (tree zeroField) 1 []).mp hu |>.2
    simp at hlen
  simp [criticalDaryDerivativeMartingale, hempty]

example (t : ℝ) (ω : ReproductionField) :
    [] ∈ criticalStoppedLine t ω ↔ t < 0 := by
  simp [criticalStoppedLine]

example (t : ℝ) (ω : ReproductionField) (ht : t < 0) :
    criticalStoppedLine t ω = {[]} := by
  ext u
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hu
    cases u with
    | nil => rfl
    | cons j u =>
      have hroot := hu.2.1 0 (by simp)
      simp only [List.take_zero, position_nil] at hroot
      linarith
  · rintro rfl
    simp [criticalStoppedLine, ht]

example (t : ℝ) (ω : ReproductionField) (ht : t < 0) :
    criticalStoppedLineCount t ω = 1 := by
  rw [criticalStoppedLineCount_eq_firstNegativeProgeny, firstNegativeProgeny_eq_one_of_neg ht]

example (t : ℝ) (ht : 0 ≤ t) : criticalStoppedLineCount t zeroField = 0 := by
  simp [criticalStoppedLineCount, zeroFieldLine t ht]

example (t : ℝ) (ω : ReproductionField) (ht : t < 0) :
    criticalDaryStoppedDerivativeMartingale 3 (by omega) t ω = 0 := by
  rw [criticalDaryStoppedDerivativeMartingale]
  have hline : criticalStoppedLine t ω = {[]} := by
    ext u
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hu
      cases u with
      | nil => rfl
      | cons j u =>
        have hroot := hu.2.1 0 (by simp)
        simp only [List.take_zero, position_nil] at hroot
        linarith
    · rintro rfl
      simp [criticalStoppedLine, ht]
  simp [hline]

example (t : ℝ) (ht : 0 ≤ t) :
    criticalDaryStoppedDerivativeMartingale 3 (by omega) t zeroField = 0 := by
  simp [criticalDaryStoppedDerivativeMartingale, zeroFieldLine t ht]

example : criticalStoppedLineCount 1 oneChildField = 1 := by
  simp [criticalStoppedLineCount, oneChildLine_one]

example : criticalDaryStoppedDerivativeMartingale 3 (by omega) 1 oneChildField =
    2 * Real.exp (-2 * sharedShiftCriticalTilt 3) := by
  rw [criticalDaryStoppedDerivativeMartingale, oneChildLine_one]
  simp [position, oneChildField]
  ring

example : criticalDaryStoppedDerivativeMartingale 3 (by omega) 1 oneChildField ≠ 0 := by
  rw [show criticalDaryStoppedDerivativeMartingale 3 (by omega) 1 oneChildField =
    2 * Real.exp (-2 * sharedShiftCriticalTilt 3) by
      rw [criticalDaryStoppedDerivativeMartingale, oneChildLine_one]
      simp [position, oneChildField]
      ring]
  positivity

example : criticalStoppedLineCount 2 oneChildField = 0 := by
  simp [criticalStoppedLineCount, oneChildLine_two]

example : criticalDaryStoppedDerivativeMartingale 3 (by omega) 2 oneChildField = 0 := by
  simp [criticalDaryStoppedDerivativeMartingale, oneChildLine_two]

example (ω : ReproductionField) :
    criticalStoppedLineCount 1 ω = firstNegativeProgeny 1 ω := by
  rw [criticalStoppedLineCount_eq_firstNegativeProgeny]

example (ω : ReproductionField) :
    criticalStoppedLineCount 0 ω = firstNegativeProgeny 0 ω := by
  rw [criticalStoppedLineCount_eq_firstNegativeProgeny]

example (ω : ReproductionField) :
    criticalStoppedLineCount (-1) ω = firstNegativeProgeny (-1) ω := by
  rw [criticalStoppedLineCount_eq_firstNegativeProgeny]

example (ω : ReproductionField) : criticalStoppedLineCount (-1) ω = 1 := by
  rw [criticalStoppedLineCount_eq_firstNegativeProgeny,
    firstNegativeProgeny_eq_one_of_neg (by norm_num)]

example : sharedShiftCriticalTilt 2 = criticalBinaryTilt := rfl

example (n : ℕ) (ω : ReproductionField) :
    criticalDaryDerivativeMartingale 2 (by omega) n ω =
      criticalDerivativeMartingale n ω := rfl

example (ω : ReproductionField) :
    criticalDaryDerivativeMartingaleLimit 2 (by omega) ω =
      criticalDerivativeMartingaleLimit ω := rfl

example (t : ℝ) (ω : ReproductionField) :
    criticalDaryStoppedDerivativeMartingale 2 (by omega) t ω =
      criticalStoppedDerivativeMartingale t ω := rfl

example : ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
    Tendsto (fun n : ℕ => criticalDerivativeMartingale n ω) atTop
      (𝓝 (criticalDerivativeMartingaleLimit ω)) := by
  simpa only [sharedShiftCriticalDaryLaw_two, criticalDaryDerivativeMartingale,
    criticalDerivativeMartingale, criticalDaryDerivativeMartingaleLimit,
    criticalDerivativeMartingaleLimit, criticalBinaryTilt, Nat.cast_ofNat] using
    (ae_tendsto_criticalDaryDerivativeMartingale 2 (by omega))

example : ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
    ∀ t : ℝ, (criticalStoppedLine t ω).Finite := by
  simpa only [sharedShiftCriticalDaryLaw_two] using
    (ae_criticalDaryStoppedLine_finite 2 (by omega))

example : ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
    Tendsto (fun t : ℝ => criticalStoppedDerivativeMartingale t ω) atTop
      (𝓝 (criticalDerivativeMartingaleLimit ω)) := by
  simpa only [sharedShiftCriticalDaryLaw_two, criticalDaryStoppedDerivativeMartingale,
    criticalStoppedDerivativeMartingale, criticalDaryDerivativeMartingaleLimit,
    criticalDerivativeMartingaleLimit, criticalDaryDerivativeMartingale,
    criticalDerivativeMartingale, criticalBinaryTilt, Nat.cast_ofNat] using
    (ae_tendsto_criticalDaryStoppedDerivativeMartingale 2 (by omega))

example : (fieldLaw (sharedShiftCriticalDaryLaw 3 (by omega))) Set.univ = 1 := by
  rw [measure_univ]

example :
    ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw 3 (by omega)), ∀ t : ℝ,
      Summable (fun u : Address => (criticalStoppedLine t ω).indicator (fun u =>
        position 0 ω u * Real.exp (sharedShiftCriticalTilt 3 * position 0 ω u)) u) := by
  filter_upwards [ae_criticalDaryStoppedLine_finite 3 (by omega)] with ω hfinite
  intro t
  apply summable_of_hasFiniteSupport
  apply (hfinite t).subset
  intro u hu
  by_contra hline
  exact hu (Set.indicator_of_notMem hline _)

example :
    ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw 3 (by omega)), ∀ t : ℝ,
      ∃ s : Finset Address,
        (∑' u : Address, (criticalStoppedLine t ω).indicator (fun u =>
          position 0 ω u * Real.exp (sharedShiftCriticalTilt 3 * position 0 ω u)) u) =
        ∑ u ∈ s, (criticalStoppedLine t ω).indicator (fun u =>
          position 0 ω u * Real.exp (sharedShiftCriticalTilt 3 * position 0 ω u)) u := by
  filter_upwards [ae_criticalDaryStoppedLine_finite 3 (by omega)] with ω hfinite
  intro t
  let s := (hfinite t).toFinset
  refine ⟨s, ?_⟩
  apply tsum_eq_sum
  intro u hu
  apply Set.indicator_of_notMem
  intro hline
  exact hu ((hfinite t).mem_toFinset.mpr hline)

example :
    ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw 3 (by omega)),
      let L := criticalDaryDerivativeMartingaleLimit 3 (by omega) ω
      Tendsto (fun n : ℕ => criticalDaryDerivativeMartingale 3 (by omega) n ω) atTop (𝓝 L) ∧
        Tendsto (fun t : ℝ => criticalDaryStoppedDerivativeMartingale 3 (by omega) t ω)
          atTop (𝓝 L) := by
  filter_upwards [ae_tendsto_criticalDaryDerivativeMartingale 3 (by omega),
    ae_tendsto_criticalDaryStoppedDerivativeMartingale 3 (by omega)] with ω hgen hline
  exact ⟨hgen, hline⟩

end BGW.BranchingRandomWalk
