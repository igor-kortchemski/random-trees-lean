/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinaryStoppedLine

/-!
# Narrow checks for the critical binary stopped line

These examples check generation zero, empty generations, negative barriers, deterministic empty
and one-child fields, the strict boundary convention, translation at real parameters, and
finite-support summation on the common almost-sure finite-line event.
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

example (ω : ReproductionField) : criticalDerivativeMartingale 0 ω = 0 := by
  simp [criticalDerivativeMartingale, generation]

example : criticalDerivativeMartingale 1 zeroField = 0 := by
  have hempty : generation (tree zeroField) 1 = ∅ := by
    ext u
    simp only [Finset.notMem_empty, iff_false]
    intro hu
    have hpresent := (mem_generation (tree zeroField) 1 u).mp hu |>.1
    have hnil := present_zeroField_iff u |>.mp hpresent
    subst u
    have hlen := (mem_generation (tree zeroField) 1 []).mp hu |>.2
    simp at hlen
  simp [criticalDerivativeMartingale, hempty]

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

example (t : ℝ) (ht : 0 ≤ t) : criticalStoppedDerivativeMartingale t zeroField = 0 := by
  simp [criticalStoppedDerivativeMartingale, zeroFieldLine t ht]

example : criticalStoppedLineCount 1 oneChildField = 1 := by
  simp [criticalStoppedLineCount, oneChildLine_one]

example : criticalStoppedDerivativeMartingale 1 oneChildField =
    2 * Real.exp (-2 * criticalBinaryTilt) := by
  rw [criticalStoppedDerivativeMartingale, oneChildLine_one]
  simp [position, oneChildField]
  ring

example : criticalStoppedDerivativeMartingale 1 oneChildField ≠ 0 := by
  rw [show criticalStoppedDerivativeMartingale 1 oneChildField =
    2 * Real.exp (-2 * criticalBinaryTilt) by
      rw [criticalStoppedDerivativeMartingale, oneChildLine_one]
      simp [position, oneChildField]
      ring]
  positivity

example : criticalStoppedLineCount 2 oneChildField = 0 := by
  simp [criticalStoppedLineCount, oneChildLine_two]

example : criticalStoppedDerivativeMartingale 2 oneChildField = 0 := by
  simp [criticalStoppedDerivativeMartingale, oneChildLine_two]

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

example :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw, ∀ t : ℝ,
      Summable (fun u : Address => (criticalStoppedLine t ω).indicator (fun u =>
        position 0 ω u * Real.exp (criticalBinaryTilt * position 0 ω u)) u) := by
  filter_upwards [ae_criticalStoppedLine_finite] with ω hfinite
  intro t
  apply summable_of_hasFiniteSupport
  apply (hfinite t).subset
  intro u hu
  by_contra hline
  exact hu (Set.indicator_of_notMem hline _)

example :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw, ∀ t : ℝ,
      ∃ s : Finset Address,
        (∑' u : Address, (criticalStoppedLine t ω).indicator (fun u =>
          position 0 ω u * Real.exp (criticalBinaryTilt * position 0 ω u)) u) =
        ∑ u ∈ s, (criticalStoppedLine t ω).indicator (fun u =>
          position 0 ω u * Real.exp (criticalBinaryTilt * position 0 ω u)) u := by
  filter_upwards [ae_criticalStoppedLine_finite] with ω hfinite
  intro t
  let s := (hfinite t).toFinset
  refine ⟨s, ?_⟩
  apply tsum_eq_sum
  intro u hu
  apply Set.indicator_of_notMem
  intro hline
  exact hu ((hfinite t).mem_toFinset.mpr hline)

example :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
      let L := criticalDerivativeMartingaleLimit ω
      Tendsto (fun n : ℕ => criticalDerivativeMartingale n ω) atTop (𝓝 L) ∧
        Tendsto (fun t : ℝ => criticalStoppedDerivativeMartingale t ω) atTop (𝓝 L) := by
  filter_upwards [ae_tendsto_criticalDerivativeMartingale,
    ae_tendsto_criticalStoppedDerivativeMartingale] with ω hgen hline
  exact ⟨hgen, hline⟩

end BGW.BranchingRandomWalk
