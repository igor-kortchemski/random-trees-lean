/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.DeletedMaximumDensity
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Narrow checks for ordered maximum-deletion laws

These examples cover tied maxima, the empty word, singleton fallbacks, exact insertion preimages,
both position multiplicities, null conditioning, an order-sensitive residual event, and the
positioned atom on an empty residual. They are tests of the implemented definitions and theorems.
-/

@[expose] public section

namespace BGW.LocallyFinite

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
open BGW.Probability.WordStatistics

noncomputable section

attribute [local instance] Classical.propDecidable

private def emptyCounts : Fin 0 → ℕ := fun i => Fin.elim0 i

private def zeroOne : Fin 1 → ℕ := fun _ => 0

private def tiedTwo : Fin 2 → ℕ := fun i => if i = 0 then 1 else 0

private def tiedThree : Fin 3 → ℕ := ![0, 1, 1]

private def tiedFirstTwo : Fin 2 → ℕ := ![1, 0]

example : (List.ofFn tiedThree).idxOf 1 = 1 := by decide

example :
    BGW.countBridges 4 ∩
        deletedIncrements 4 ⁻¹' {fun j => (tiedThree j : ℤ) - 1} =
      {![1, 0, 1, 1], ![0, 1, 1, 1]} := by
  rw [(deletedIncrements_succ_preimage_of_le tiedThree 1 (by decide) (by decide)).1]
  ext ω
  constructor
  · rintro ⟨i, hi, rfl⟩
    fin_cases i <;> simp [tiedThree] at hi ⊢
    exact Or.inr (by decide)
  · intro hω
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hω
    rcases hω with rfl | rfl
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩

example :
    Set.InjOn (fun i : Fin 4 => Fin.insertNth i 1 tiedThree)
      {i | (i : ℕ) ≤ (List.ofFn tiedThree).idxOf 1} := by
  exact (deletedIncrements_succ_preimage_of_le tiedThree 1 (by decide) (by decide)).2

example (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    ((bridgeCountsLaw μ 4).map (deletedIncrements 4))
        {fun j => (tiedThree j : ℤ) - 1} =
      (2 : ℝ≥0∞) * μ {1} * (μ {0} * μ {1} * μ {1}) /
        Measure.pi (fun _ : Fin 4 => μ) (BGW.countBridges 4) := by
  have h := deletedIncrements_succ_law_atom_of_le μ tiedThree 1 (by decide) (by decide)
  simpa [tiedThree, Fin.prod_univ_three] using h

example : (List.ofFn tiedFirstTwo).idxOf 1 = 0 := by decide

example :
    BGW.countBridges 3 ∩
        deletedIncrements 3 ⁻¹' {fun j => (tiedFirstTwo j : ℤ) - 1} =
      {![1, 1, 0]} := by
  rw [(deletedIncrements_succ_preimage_of_le tiedFirstTwo 1 (by decide) (by decide)).1]
  ext ω
  constructor
  · rintro ⟨i, hi, rfl⟩
    fin_cases i <;> simp [tiedFirstTwo] at hi ⊢
  · intro hω
    rw [Set.mem_singleton_iff] at hω
    subst ω
    exact ⟨0, by decide, by decide⟩

example (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    ((bridgeCountsLaw μ 3).map (deletedIncrements 3))
        {fun j => (tiedFirstTwo j : ℤ) - 1} =
      μ {1} * (μ {1} * μ {0}) / Measure.pi (fun _ : Fin 3 => μ) (BGW.countBridges 3) := by
  have h := deletedIncrements_succ_law_atom_of_le μ tiedFirstTwo 1 (by decide) (by decide)
  simpa [tiedFirstTwo, Fin.prod_univ_two] using h

example : deleteMaxCounts [2, 4, 1, 4, 3] = [2, 1, 4, 3] := by decide

example : rotateAfterFirstMax [2, 4, 1, 4, 3] = [2, 4, 4, 3, 1] := by decide

example : swapFirstMaxToLast (rotateAfterFirstMax [2, 4, 1, 4, 3]) =
    [2, 1, 4, 3, 4] := by decide

example : (swapFirstMaxToLast (rotateAfterFirstMax [2, 4, 1, 4, 3])).dropLast =
    deleteMaxCounts [2, 4, 1, 4, 3] := by decide

example : deleteMaxCounts [] = [] := by simp [deleteMaxCounts, listMaxDegree]

example : rotateAfterFirstMax [] = [] := by simp [rotateAfterFirstMax, mapAfterFirst]

example : unrotateAfterFirstMax [] = [] := by simp [unrotateAfterFirstMax, mapAfterFirst]

example : swapFirstMaxToLast [] = [] := by
  simp [swapFirstMaxToLast, swapFirstLast]

example (r : ℕ) : rotateAfterFirstMax [r] = [r] := by
  simp [rotateAfterFirstMax, mapAfterFirst, rotateOneEquiv]

example (r : ℕ) : swapFirstMaxToLast [r] = [r] := by
  simp [swapFirstMaxToLast, swapFirstLast, swapHeadLast, listMaxDegree]

example (r : ℕ) : (swapFirstMaxToLast (rotateAfterFirstMax [r])).take 0 = [] := by simp

example (r : ℕ) : deleteMaxCounts [r, r] = [r] := by
  simp [deleteMaxCounts, listMaxDegree]

example (r : ℕ) : firstMaxIndex [r, r] = 0 := by
  simp [firstMaxIndex, listMaxDegree]

example (r : ℕ) : (List.ofFn (fun _ : Fin 1 => r)).idxOf r = 0 := by simp

example :
    BGW.countBridges 1 ∩
        deletedIncrements 1 ⁻¹' {fun j => (emptyCounts j : ℤ) - 1} =
      Set.range (fun i : Fin 1 => Fin.insertNth i 0 emptyCounts) := by
  apply deletedIncrements_succ_preimage emptyCounts 0
  · intro j
    exact Fin.elim0 j
  · simp [emptyCounts]

example :
    BGW.countBridges 1 ∩
        deletionWithPosition 1 ⁻¹'
          {((0 : ℕ), fun j => (emptyCounts j : ℤ) - 1)} =
      {Fin.insertNth (0 : Fin 1) 0 emptyCounts} := by
  apply deletionWithPosition_succ_preimage (0 : Fin 1) emptyCounts 0
  · intro j
    exact Fin.elim0 j
  · simp

example : Fin.insertNth (0 : Fin 1) 0 emptyCounts = fun _ => 0 := by
  funext i
  obtain rfl : i = 0 := Fin.eq_zero i
  simp

private theorem pi_countBridges_one (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    Measure.pi (fun _ : Fin 1 => μ) (BGW.countBridges 1) = μ {0} := by
  let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℕ)
  have hset : BGW.countBridges 1 = e ⁻¹' {0} := by
    ext ω
    change (∑ i, ω i) + 1 = 1 ↔ ω 0 = 0
    simp
  rw [hset, ← Measure.map_apply e.measurable (measurableSet_singleton 0)]
  exact congrArg (fun ν : Measure ℕ => ν {0})
    (MeasureTheory.measurePreserving_piUnique (fun _ : Fin 1 => μ)).map_eq

private theorem empty_residual_atom (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    ((bridgeCountsLaw μ 1).map (deletedIncrements 1))
        {fun j => (emptyCounts j : ℤ) - 1} = μ {0} / μ {0} := by
  have h := deletedIncrements_succ_law_atom_of_sum μ emptyCounts 0
    (fun j => Fin.elim0 j) (by simp)
  rw [pi_countBridges_one] at h
  simpa [emptyCounts] using h

example (μ : Measure ℕ) [IsProbabilityMeasure μ] (hμ : μ {0} ≠ 0) :
    ((bridgeCountsLaw μ 1).map (deletedIncrements 1))
        {fun j => (emptyCounts j : ℤ) - 1} = 1 := by
  rw [empty_residual_atom]
  exact ENNReal.div_self hμ (measure_ne_top _ _)

example (μ : Measure ℕ) [IsProbabilityMeasure μ] (hμ : μ {0} = 0) :
    ((bridgeCountsLaw μ 1).map (deletedIncrements 1))
        {fun j => (emptyCounts j : ℤ) - 1} = 0 := by
  rw [empty_residual_atom, hμ]
  simp

example : uniformInsertionPosition 1 {(0 : ℕ)} = 1 := by
  simpa using uniformInsertionPosition_succ_atom (m := 0) (0 : Fin 1)

example : IsProbabilityMeasure (uniformInsertionPosition 1) := by
  simpa using uniformInsertionPosition_succ_isProbability 0

example (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    ((bridgeCountsLaw μ 2).map (deletedIncrements 2))
        {fun j => (zeroOne j : ℤ) - 1} =
      (2 : ℝ≥0∞) * μ {1} * μ {0} /
        Measure.pi (fun _ : Fin 2 => μ) (BGW.countBridges 2) := by
  have h := deletedIncrements_succ_law_atom_of_sum μ zeroOne 1
    (by intro j; simp [zeroOne]) (by simp [zeroOne])
  simpa [zeroOne] using h

example (μ : Measure ℕ) [IsProbabilityMeasure μ] (i : Fin 2) :
    ((bridgeCountsLaw μ 2).map (deletionWithPosition 2))
        {((i : ℕ), fun j => (zeroOne j : ℤ) - 1)} =
      μ {1} * μ {0} / Measure.pi (fun _ : Fin 2 => μ) (BGW.countBridges 2) := by
  have h := deletionWithPosition_succ_atom μ i zeroOne 1
    (by intro j; simp [zeroOne]) (by simp [zeroOne])
  simpa [zeroOne] using h

example (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    ((bridgeCountsLaw μ 3).map (deletedIncrements 3))
        {fun j => (tiedTwo j : ℤ) - 1} =
      μ {1} * (μ {1} * μ {0}) / Measure.pi (fun _ : Fin 3 => μ) (BGW.countBridges 3) := by
  have h := deletedIncrements_succ_law_atom_of_le μ tiedTwo 1 (by decide) (by decide)
  simpa [tiedTwo, Fin.sum_univ_two] using h

private theorem null_bridge_mass :
    Measure.pi (fun _ : Fin 2 => Measure.dirac (1 : ℕ)) (BGW.countBridges 2) = 0 := by
  rw [BGW.pi_eq_tsum_indicator, ENNReal.tsum_eq_zero]
  intro ω
  by_cases hω : ω ∈ BGW.countBridges 2
  · rw [Set.indicator_of_mem hω]
    have hex : ∃ i, ω i ≠ 1 := by
      by_contra h
      simp only [not_exists, not_not] at h
      change (∑ i, ω i) + 1 = 2 at hω
      have hsum : (∑ i : Fin 2, ω i) + 1 = 3 := by simp [h]
      omega
    obtain ⟨i, hi⟩ := hex
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]
  · rw [Set.indicator_of_notMem hω]

private theorem null_bridge_law : bridgeCountsLaw (Measure.dirac (1 : ℕ)) 2 = 0 := by
  ext A hA
  rw [bridgeCountsLaw, cond_apply (Set.to_countable (BGW.countBridges 2)).measurableSet,
    null_bridge_mass]
  have hnum : Measure.pi (fun _ : Fin 2 => Measure.dirac (1 : ℕ))
      (BGW.countBridges 2 ∩ A) = 0 :=
    measure_mono_null Set.inter_subset_left null_bridge_mass
  simp [hnum]

example : (bridgeCountsLaw (Measure.dirac (1 : ℕ)) 2).map (countRotationEquiv 2) = 0 := by
  rw [bridgeCountsLaw_map_rotation, null_bridge_law]

example :
    ((bridgeCountsLaw (Measure.dirac (1 : ℕ)) 2).map (deletedIncrements 2))
        {fun j => (zeroOne j : ℤ) - 1} = 0 := by
  rw [null_bridge_law]
  simp

example :
    ((bridgeCountsLaw (Measure.dirac (1 : ℕ)) 2).map (deletionWithPosition 2))
        {((0 : ℕ), fun j => (zeroOne j : ℤ) - 1)} = 0 := by
  rw [null_bridge_law]
  simp


local instance : MeasurableSpace (List ℕ) := ⊤

example : [0, 1] ≠ [1, 0] := by decide

example (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    ((bridgeCountsLaw μ 3).map
        (fun ω => (swapFirstMaxToLast (List.ofFn ω)).take (3 - 1))) {[0, 1]} =
      ((bridgeCountsLaw μ 3).map (fun ω => deleteMaxCounts (List.ofFn ω))) {[0, 1]} := by
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  exact swap_take_event_eq_delete_event μ (by omega) (fun ds => ds = [0, 1])

example (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    (bridgeCountsLaw μ 3).map
        (fun ω => (swapFirstMaxToLast (List.ofFn ω)).take (3 - 1)) =
      (bridgeCountsLaw μ 3).map (fun ω => deleteMaxCounts (List.ofFn ω)) := by
  exact map_swap_take_eq_map_delete μ (by omega)

example (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    ((bridgeCountsLaw μ 1).map (deletionWithPosition 1))
        {((0 : ℕ), fun j => (emptyCounts j : ℤ) - 1)} = μ {0} / μ {0} := by
  have h := deletionWithPosition_succ_atom μ (0 : Fin 1) emptyCounts 0
    (fun j => Fin.elim0 j) (by simp)
  rw [pi_countBridges_one] at h
  simpa [emptyCounts] using h

example (μ : Measure ℕ) [IsProbabilityMeasure μ] (i : Fin 2) :
    ((bridgeCountsLaw μ 2).map (deletionWithPosition 2))
        {((i : ℕ), fun j => (zeroOne j : ℤ) - 1)} =
      uniformInsertionPosition 2 {(i : ℕ)} *
        ((bridgeCountsLaw μ 2).map (deletedIncrements 2))
          {fun j => (zeroOne j : ℤ) - 1} := by
  exact deletionWithPosition_succ_atom_eq_uniform_mul_residual μ i zeroOne 1
    (by intro j; simp [zeroOne]) (by simp [zeroOne])

end

end BGW.LocallyFinite
