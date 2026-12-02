/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.LocallyFinite.NongenericLocationAuxTransport
import all BGW.LocallyFinite.NongenericLocationAuxInsertion
import BGW.LocallyFinite.DeletedMaximumDensity
import BGW.LocallyFinite.ExcursionLaw

/-!
# The ordered residual and first-maximum position

The strict insertion fibres transfer the conditioned tree event to the ordered bridge residual.
-/

@[expose] public section

namespace BGW.LocallyFinite

open MeasureTheory Filter ProbabilityTheory
open scoped Topology BigOperators ENNReal
open BGW.Probability.WordStatistics

noncomputable section

attribute [local instance] Classical.propDecidable

private def uniqueMaximum (ds : List ℕ) : Prop :=
  ds.countP (fun d => d = listMaxDegree ds) = 1

private abbrev offspringSteps {m : ℕ} (z : Fin m → ℕ) : Fin m → ℤ :=
  fun j => (z j : ℤ) - 1

private def strictResidual (m : ℕ) : Set (Fin m → ℤ) :=
  {y | ∃ z : Fin m → ℕ, ∃ r : ℕ, r + ∑ j, z j = m ∧
    (∀ j, z j < r) ∧ offspringSteps z = y}

private theorem offspringSteps_injective (m : ℕ) :
    Function.Injective (offspringSteps (m := m)) := by
  intro a b hab
  funext j
  have hj := congrFun hab j
  dsimp [offspringSteps] at hj
  omega

private theorem countP_max_insert {m : ℕ} (j : Fin (m + 1)) (z : Fin m → ℕ)
    (r : ℕ) (hr : ∀ k, z k < r) :
    uniqueMaximum (List.ofFn (Fin.insertNth j r z)) := by
  unfold uniqueMaximum
  rw [listMaxDegree_insertNth j r z hr]
  have hdel := deleteMaxCounts_insertNth j r z hr
  unfold deleteMaxCounts at hdel
  rw [listMaxDegree_insertNth j r z hr] at hdel
  have hcount := congrArg (List.countP (fun d => decide (d = r))) hdel
  rw [List.countP_erase] at hcount
  have hmem : r ∈ List.ofFn (Fin.insertNth j r z) :=
    List.mem_ofFn.mpr ⟨j, by simp⟩
  have hzero : (List.ofFn z).countP (fun d => d = r) = 0 := by
    simpa [List.countP_eq_zero] using fun k => (hr k).ne
  simp only [hmem, decide_true, true_and, ↓reduceIte, hzero] at hcount
  have hpos : 0 < (List.ofFn (Fin.insertNth j r z)).countP (fun d => d = r) :=
    List.countP_pos_iff.mpr ⟨r, hmem, by simp⟩
  omega

private theorem strictResidual_iff_unique {m : ℕ} {ω : Fin (m + 1) → ℕ}
    (hb : ω ∈ countBridges (m + 1)) :
    deletedIncrements (m + 1) ω ∈ strictResidual m ↔ uniqueMaximum (List.ofFn ω) := by
  constructor
  · rintro ⟨z, r, hsum, hlt, hz⟩
    have hω : ω ∈ countBridges (m + 1) ∩
        deletedIncrements (m + 1) ⁻¹' {offspringSteps z} := ⟨hb, hz.symm⟩
    rw [deletedIncrements_succ_preimage z r hlt hsum] at hω
    obtain ⟨j, rfl⟩ := hω
    exact countP_max_insert j z r hlt
  · intro hu
    let ds := List.ofFn ω
    let r := listMaxDegree ds
    let xs := deleteMaxCounts ds
    have hne : ds ≠ [] := by simp [ds]
    have hlen : xs.length = m := by
      rw [show xs = deleteMaxCounts ds from rfl, length_deleteMaxCounts hne]
      simp [ds]
    let z : Fin m → ℕ := fun j => xs.get (Fin.cast hlen.symm j)
    have hz : List.ofFn z = xs := by
      apply List.ext_getElem (by simpa using hlen.symm)
      intro j hj hk
      simp [z]
    have hrmem : r ∈ ds := listMaxDegree_mem hne
    have hnot : r ∉ xs := by
      have hc : xs.countP (fun d => d = r) = 0 := by
        change (ds.erase r).countP (fun d => d = r) = 0
        rw [List.countP_erase]
        simp [hrmem, show ds.countP (fun d => d = r) = 1 from hu]
      intro hm
      have hpos : 0 < xs.countP (fun d => d = r) :=
        List.countP_pos_iff.mpr ⟨r, hm, decide_eq_true rfl⟩
      omega
    refine ⟨z, r, ?_, ?_, ?_⟩
    · have hs := sum_deleteMaxCounts hne
      change r + xs.sum = ds.sum at hs
      rw [← hz, List.sum_ofFn] at hs
      change (∑ j, ω j) + 1 = m + 1 at hb
      simp only [ds, List.sum_ofFn] at hs
      omega
    · intro k
      have hmem : z k ∈ xs := hz ▸ List.mem_ofFn.mpr ⟨k, rfl⟩
      have hle : z k ≤ r := Finset.le_sup (f := id)
        (List.mem_toFinset.mpr (List.mem_of_mem_erase hmem))
      exact lt_of_le_of_ne hle (fun he => hnot (he ▸ hmem))
    · funext j
      have hw : deletedMaximumWord ds = List.ofFn (offspringSteps z) := by
        simp only [deletedMaximumWord, ← hz, List.map_ofFn, xs]
        rfl
      change offspringSteps z j = (deletedMaximumWord ds).getD j 0
      rw [hw, List.getD_eq_getElem _ _ (by simp)]
      simp

private def positionResidual {m : ℕ} (i : ℕ) (y : Fin m → ℤ) : Prop :=
  (∀ k ≤ i, 0 ≤ ((List.ofFn y).take k).sum) ∧
    ∀ k < m - i, (((List.ofFn y).drop i).reverse.take (k + 1)).sum < 0

private theorem excursion_insert_iff {m : ℕ} (i : Fin (m + 1)) (z : Fin m → ℕ) (r : ℕ)
    (hs : r + ∑ j, z j = m) :
    IsTreeExcursion (stepWord (Fin.insertNth i r z)) ↔
      positionResidual i (offspringSteps z) := by
  let ds := List.ofFn z
  have hip : (i : ℕ) ≤ ds.length := by simpa [ds, Nat.lt_succ_iff] using i.isLt
  have hlen : (ds.take i).length = (i : ℕ) := by simp [List.length_take, min_eq_left hip]
  have hw : List.ofFn (Fin.insertNth i r z) = ds.take i ++ [r] ++ ds.drop i := by
    rw [ofFn_insertNth]
    change ds.insertIdx i r = _
    calc
      _ = (ds.take i ++ ds.drop i).insertIdx (ds.take i).length r := by
        rw [List.take_append_drop, hlen]
      _ = _ := by
        simpa only [List.append_assoc, List.singleton_append] using
          insertIdx_length_append (ds.take i) (ds.drop i) r
  have hm (w : Fin (m + 1) → ℕ) : stepWord w = degreeSteps (List.ofFn w) := by
    simp [stepWord, degreeSteps, List.map_ofFn, Function.comp_def]
  have hb : (List.ofFn (Fin.insertNth i r z)).sum + 1 =
      (List.ofFn (Fin.insertNth i r z)).length := by
    rw [List.sum_ofFn, List.length_ofFn, Fin.sum_insertNth, hs]
  rw [hw] at hb
  rw [hm, hw, treeExcursion_insert_of_bridge _ _ _ hb]
  have hz : List.ofFn (offspringSteps z) = degreeSteps ds := by
    simp only [degreeSteps, ds, List.map_ofFn]
    rfl
  simp only [positionResidual, hz, nonnegativePrefix, negativeReversed, degreeSteps,
    List.map_take, List.map_drop, List.map_reverse, hlen, List.length_drop, ds, List.length_ofFn]
  apply and_congr_left'
  constructor <;> intro h k hk
  · simpa only [List.take_take, min_eq_left hk] using h k hk
  · simpa only [List.take_take, min_eq_left hk] using h k hk

private theorem positioned_excursion_fibre {m : ℕ} (i : Fin (m + 1))
    (ω : Fin (m + 1) → ℕ) (hb : ω ∈ countBridges (m + 1)) :
    (firstMaxIndex (List.ofFn ω) = i ∧ uniqueMaximum (List.ofFn ω) ∧
        IsTreeExcursion (stepWord ω)) ↔
      (deletionWithPosition (m + 1) ω ∈
        {p | p.1 = (i : ℕ) ∧ p.2 ∈ strictResidual m ∧ positionResidual i p.2}) := by
  have hex (hs : deletedIncrements (m + 1) ω ∈ strictResidual m)
      (hi : firstMaxIndex (List.ofFn ω) = i) :
      IsTreeExcursion (stepWord ω) ↔ positionResidual i (deletedIncrements (m + 1) ω) := by
    obtain ⟨z, r, hsum, hlt, hz⟩ := hs
    have hw : ω ∈ countBridges (m + 1) ∩ deletionWithPosition (m + 1) ⁻¹'
        {((i : ℕ), offspringSteps z)} := ⟨hb, Prod.ext hi hz.symm⟩
    rw [deletionWithPosition_succ_preimage i z r hlt hsum] at hw
    have hω := Set.mem_singleton_iff.mp hw
    rw [← hz, hω]
    exact excursion_insert_iff i z r hsum
  constructor
  · rintro ⟨hi, hu, he⟩
    have hs := (strictResidual_iff_unique hb).2 hu
    exact ⟨hi, hs, (hex hs hi).1 he⟩
  · rintro ⟨hi, hs, he⟩
    exact ⟨hi, (strictResidual_iff_unique hb).1 hs, (hex hs hi).2 he⟩

private theorem positioned_residual_mass (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {m : ℕ} (i : Fin (m + 1)) (A : Set (Fin m → ℤ)) (hA : A ⊆ strictResidual m) :
    (↑(m + 1 : ℕ) : ℝ≥0∞) *
        ((bridgeCountsLaw μ (m + 1)).map (deletionWithPosition (m + 1)))
          ({(i : ℕ)} ×ˢ A) =
      ((bridgeCountsLaw μ (m + 1)).map (deletedIncrements (m + 1))) A := by
  let P := (bridgeCountsLaw μ (m + 1)).map (deletionWithPosition (m + 1))
  let R := (bridgeCountsLaw μ (m + 1)).map (deletedIncrements (m + 1))
  let f : (Fin m → ℤ) → ℕ × (Fin m → ℤ) := fun y => (i, y)
  change (↑(m + 1 : ℕ) : ℝ≥0∞) * P ({(i : ℕ)} ×ˢ A) = R A
  rw [← Measure.tsum_indicator_apply_singleton P _ (Set.to_countable _).measurableSet,
    ← Measure.tsum_indicator_apply_singleton R _ (Set.to_countable _).measurableSet]
  have hs : Function.support (({(i : ℕ)} ×ˢ A).indicator (fun p => P {p})) ⊆ Set.range f := by
    intro p hp
    by_contra hn
    apply hp
    apply Set.indicator_of_notMem
    intro hm
    exact hn ⟨p.2, Prod.ext (Set.mem_singleton_iff.mp hm.1).symm rfl⟩
  have hf : Function.Injective f := fun _ _ h => congrArg Prod.snd h
  change (↑(m + 1 : ℕ) : ℝ≥0∞) *
    (∑' p : ℕ × (Fin m → ℤ), ({(i : ℕ)} ×ˢ A).indicator (fun p => P {p}) p) =
      ∑' y : Fin m → ℤ, A.indicator (fun y => R {y}) y
  rw [← hf.tsum_eq hs, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro y
  by_cases hy : y ∈ A
  · have hy' : f y ∈ {(i : ℕ)} ×ˢ A := ⟨rfl, hy⟩
    rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy']
    obtain ⟨z, r, hr, hlt, rfl⟩ := hA hy
    change (↑(m + 1 : ℕ) : ℝ≥0∞) *
      ((bridgeCountsLaw μ (m + 1)).map (deletionWithPosition (m + 1)))
        {((i : ℕ), offspringSteps z)} = R {offspringSteps z}
    rw [deletionWithPosition_succ_atom_eq_uniform_mul_residual μ i z r hlt hr,
      uniformInsertionPosition_succ_atom, ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp),
      one_mul]
  · have hy' : f y ∉ {(i : ℕ)} ×ˢ A := fun h => hy h.2
    rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy', mul_zero]

private theorem conditioned_position_eq_strict_residual (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {m : ℕ} (i : Fin (m + 1)) :
    ((bienaymeLaw μ)[|sizeEvent (m + 1)]).real
      (finiteDegreeEvent fun ds => firstMaxIndex ds = i ∧ uniqueMaximum ds) =
    ((bridgeCountsLaw μ (m + 1)).map (deletedIncrements (m + 1))).real
      {y | y ∈ strictResidual m ∧ positionResidual i y} := by
  let A : Set (Fin m → ℤ) := {y | y ∈ strictResidual m ∧ positionResidual i y}
  let Q : List ℕ → Prop := fun ds => firstMaxIndex ds = i ∧ uniqueMaximum ds
  have hmeasure : bridgeCountsLaw μ (m + 1) {ω | Q (List.ofFn ω) ∧
        IsTreeExcursion (stepWord ω)} =
      ((bridgeCountsLaw μ (m + 1)).map (deletionWithPosition (m + 1))) ({(i : ℕ)} ×ˢ A) := by
    rw [Measure.map_apply (measurable_of_countable _) (Set.to_countable _).measurableSet]
    apply measure_congr
    filter_upwards [ProbabilityTheory.ae_cond_mem
      (μ := Measure.pi fun _ : Fin (m + 1) => μ)
      (Set.to_countable (countBridges (m + 1))).measurableSet] with ω hb
    simpa [Q, A, and_assoc] using positioned_excursion_fibre i ω hb
  have ht := conditioned_degree_eq_mul_bridge μ (m + 1) Q
  change (bienaymeLaw μ)[|sizeEvent (m + 1)] (finiteDegreeEvent Q) =
    (↑(m + 1 : ℕ) : ℝ≥0∞) * bridgeCountsLaw μ (m + 1)
      {ω | Q (List.ofFn ω) ∧ IsTreeExcursion (stepWord ω)} at ht
  rw [hmeasure, positioned_residual_mass μ i A (fun _ hy => hy.1)] at ht
  exact congrArg ENNReal.toReal ht

end

end BGW.LocallyFinite
