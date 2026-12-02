/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Combinatorics.NonCrossing.GeodesicKreweras
import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-! Narrow test examples for geodesic permutations and Kreweras complements. -/

@[expose] public section

open BGW BGW.Combinatorics
open BGW.Combinatorics.NonCrossingPartition
open scoped BigOperators

namespace BGW.Combinatorics.NonCrossing

noncomputable section

open scoped BGW.Combinatorics.NonCrossing

private lemma formPerm_finRange_narrow (n : ℕ) :
    (List.finRange n).formPerm = finRotate n := by
  ext i
  have hi : i.val < (List.finRange n).length := by simp
  have hget : (List.finRange n)[i.val] = i := by simp
  rw [← hget, List.formPerm_apply_getElem _ (List.nodup_finRange n) i.val hi]
  simp [Fin.val_add]

private lemma cyclePartition_finRotate_three :
    cyclePartition (finRotate 3) =
      Finpartition.indiscrete (Finset.univ_nonempty.ne_empty) := by
  let R : Finpartition (Finset.univ : Finset (Fin 3)) :=
    Finpartition.indiscrete Finset.univ_nonempty.ne_empty
  have hi : increasingCyclePerm R = finRotate 3 := by
    change (R.parts.toList.map fun B => List.formPerm (B.sort (· ≤ ·))).prod = finRotate 3
    simpa only [R, Finpartition.indiscrete_parts, Finset.toList_singleton, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one, Fin.sort_univ] using
      formPerm_finRange_narrow 3
  have h := cyclePartition_increasingCyclePerm R
  rw [hi] at h
  exact h

private theorem geodesicExplicitFactorization3_exists :
    ∃ f : MinimalFactorization (finRotate 3),
      f.1.1 = [Equiv.swap 0 1, Equiv.swap 0 2] := by
  have hc := cyclePartition_finRotate_three
  have hlen : [Equiv.swap (0 : Fin 3) 1, Equiv.swap 0 2].length =
      3 - (cyclePartition (finRotate 3)).parts.card := by rw [hc]; rfl
  refine ⟨⟨⟨[Equiv.swap 0 1, Equiv.swap 0 2], hlen⟩, ?_, ?_⟩, rfl⟩
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact ⟨0, 1, by decide, rfl⟩
    · exact ⟨0, 2, by decide, rfl⟩
  · change Equiv.swap 0 2 * Equiv.swap 0 1 = finRotate 3
    decide

private noncomputable def geodesicExplicitFactorization3 :
    MinimalFactorization (finRotate 3) :=
  geodesicExplicitFactorization3_exists.choose

private lemma explicitFactorization3_word :
    geodesicExplicitFactorization3.1.1 = [Equiv.swap 0 1, Equiv.swap 0 2] :=
  geodesicExplicitFactorization3_exists.choose_spec

private lemma isGeodesic_swap01 : IsGeodesic (Equiv.swap (0 : Fin 3) 1) := by
  have h := isGeodesic_prefixProduct 3 1 geodesicExplicitFactorization3
  simpa [explicitFactorization3_word] using h

private lemma isGeodesic_finRotate3 : IsGeodesic (finRotate 3) := by
  refine ⟨geodesicExplicitFactorization3, ?_⟩
  have hlen : geodesicExplicitFactorization3.1.1.length =
      3 - (cyclePartition (finRotate 3)).parts.card := geodesicExplicitFactorization3.1.2
  have htake : geodesicExplicitFactorization3.1.1.take
      (3 - (cyclePartition (finRotate 3)).parts.card) = geodesicExplicitFactorization3.1.1 :=
    List.take_of_length_le hlen.le
  exact (congrArg (fun u : List (Equiv.Perm (Fin 3)) => u.reverse.prod) htake).trans
    geodesicExplicitFactorization3.2.2

private noncomputable def geodesicFixture01_2 : NonCrossingPartition 3 :=
  ⟨cyclePartition (Equiv.swap 0 1),
    isNonCrossing_cyclePartition_of_isGeodesic isGeodesic_swap01⟩

private lemma geodesicFixture0_12_raw_eq :
    (krewerasComplement geodesicFixture01_2).1 =
      cyclePartition (Equiv.swap (1 : Fin 3) 2) := by
  rw [krewerasComplement_eq_cyclePartition]
  have hi := increasingCyclePerm_cyclePartition isGeodesic_swap01
  change cyclePartition (krewerasPerm (increasingCyclePerm geodesicFixture01_2.1)) = _
  rw [show increasingCyclePerm geodesicFixture01_2.1 = Equiv.swap 0 1 from hi]
  congr 1
  decide

private lemma isNonCrossing_geodesicFixture0_12 :
    IsNonCrossing (cyclePartition (Equiv.swap (1 : Fin 3) 2)) := by
  rw [← geodesicFixture0_12_raw_eq]
  exact (krewerasComplement geodesicFixture01_2).2

private noncomputable def geodesicFixture0_12 : NonCrossingPartition 3 :=
  ⟨cyclePartition (Equiv.swap 1 2), isNonCrossing_geodesicFixture0_12⟩

private lemma cyclePartition_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    cyclePartition σ.symm = cyclePartition σ := by
  unfold cyclePartition
  congr 1
  ext i j
  exact Equiv.Perm.sameCycle_inv

private lemma cyclePartition_parts_of_isCycle {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hc : σ.IsCycle) :
    (cyclePartition σ).parts = insert σ.support ((Finset.univ \ σ.support).image singleton) := by
  classical
  have hpart (i : Fin n) :
      (cyclePartition σ).part i = if i ∈ σ.support then σ.support else {i} := by
    by_cases hi : i ∈ σ.support
    · ext j
      simp only [hi, mem_cyclePartition_part_iff, ↓reduceIte]
      constructor
      · intro hij
        by_contra hj
        exact hj (hij.eq_of_right (Equiv.Perm.notMem_support.mp hj) ▸ hi)
      · intro hj
        exact hc.sameCycle (Equiv.Perm.mem_support.mp hi) (Equiv.Perm.mem_support.mp hj)
    · ext j
      simp only [hi, mem_cyclePartition_part_iff, ↓reduceIte, Finset.mem_singleton]
      constructor
      · exact fun hij => (hij.eq_of_left (Equiv.Perm.notMem_support.mp hi)).symm
      · rintro rfl
        exact Equiv.Perm.SameCycle.refl σ _
  have hsne : σ.support.Nonempty := hc.nonempty_support
  apply Finset.ext
  intro B
  constructor
  · intro hB
    obtain ⟨i, hi⟩ := (cyclePartition σ).nonempty_of_mem_parts hB
    rw [← (cyclePartition σ).part_eq_of_mem hB hi, hpart]
    by_cases hiS : i ∈ σ.support
    · simp [hiS]
    · apply Finset.mem_insert_of_mem
      apply Finset.mem_image.mpr
      exact ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiS⟩, by simp [hiS]⟩
  · intro hB
    rcases Finset.mem_insert.mp hB with rfl | hB
    · obtain ⟨i, hi⟩ := hsne
      have hiP := hpart i
      simp only [hi, ↓reduceIte] at hiP
      rw [← hiP]
      exact (cyclePartition σ).part_mem.mpr (Finset.mem_univ i)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hB
      have hiS : i ∉ σ.support := (Finset.mem_sdiff.mp hi).2
      have hiP := hpart i
      simp only [hiS, ↓reduceIte] at hiP
      rw [← hiP]
      exact (cyclePartition σ).part_mem.mpr (Finset.mem_univ i)

example :
    (prefixPartition 3 0 geodesicExplicitFactorization3).1 =
        cyclePartition (1 : Equiv.Perm (Fin 3)) ∧
      (prefixPartition 3 2 geodesicExplicitFactorization3).1 =
        cyclePartition (finRotate 3) ∧
      prefixPartition 3 3 geodesicExplicitFactorization3 =
        prefixPartition 3 2 geodesicExplicitFactorization3 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [prefixPartition_eq_cyclePartition, explicitFactorization3_word,
      List.take_zero, List.reverse_nil, List.prod_nil]
  · simp only [prefixPartition_eq_cyclePartition, explicitFactorization3_word]
    norm_num
    congr 1
    decide
  · apply Subtype.ext
    simp [prefixPartition_eq_cyclePartition, explicitFactorization3_word]

example :
    increasingCyclePerm (cyclePartition
      (geodesicExplicitFactorization3.1.1.take 1).reverse.prod) = Equiv.swap 0 1 := by
  simpa [explicitFactorization3_word] using
    increasingCyclePerm_cyclePartition isGeodesic_swap01

example : increasingCyclePerm (cyclePartition (finRotate 3)) = finRotate 3 := by
  exact increasingCyclePerm_cyclePartition isGeodesic_finRotate3

example : ¬ IsGeodesic (finRotate 3).symm := by
  intro h
  have hi := increasingCyclePerm_cyclePartition h
  rw [cyclePartition_symm] at hi
  have hc := increasingCyclePerm_cyclePartition isGeodesic_finRotate3
  have heq : finRotate 3 = (finRotate 3).symm := hc.symm.trans hi
  exact (by decide : finRotate 3 ≠ (finRotate 3).symm) heq

example :
    krewerasComplement geodesicFixture01_2 = geodesicFixture0_12 ∧
      (krewerasComplement geodesicFixture01_2).1 =
        cyclePartition (krewerasPerm (increasingCyclePerm geodesicFixture01_2.1)) ∧
      blockCount geodesicFixture01_2 +
        blockCount (krewerasComplement geodesicFixture01_2) = 4 := by
  have hc : krewerasComplement geodesicFixture01_2 = geodesicFixture0_12 := by
    apply Subtype.ext
    exact geodesicFixture0_12_raw_eq
  refine ⟨hc, krewerasComplement_eq_cyclePartition _, ?_⟩
  exact blockCount_krewerasComplement (by decide) geodesicFixture01_2

example :
    (geodesicExplicitFactorization3.1.1.drop 1).reverse.prod =
        finRotate 3 * (Equiv.swap (0 : Fin 3) (1 : Fin 3)).symm ∧
      finRotate 3 * (Equiv.swap (0 : Fin 3) (1 : Fin 3)).symm =
        Equiv.swap 0 2 ∧
      krewerasPerm (Equiv.swap (0 : Fin 3) (1 : Fin 3)) =
        Equiv.swap 1 2 ∧
      Fintype.card (MinimalFactorization
        (finRotate 3 * (Equiv.swap (0 : Fin 3) (1 : Fin 3)).symm)) = 1 ∧
      Fintype.card (MinimalFactorization
        (krewerasPerm (Equiv.swap (0 : Fin 3) (1 : Fin 3)))) = 1 := by
  refine ⟨?_, by decide, by decide, ?_, ?_⟩
  · simp only [explicitFactorization3_word, List.drop_one]
    decide
  · rw [show finRotate 3 * (Equiv.swap (0 : Fin 3) (1 : Fin 3)).symm =
      Equiv.swap 0 2 by decide]
    have hc := Equiv.Perm.isCycle_swap (show (0 : Fin 3) ≠ 2 by decide)
    rw [card_minimalFactorization_eq_multinomial_mul_prod,
      cyclePartition_parts_of_isCycle hc, Equiv.Perm.support_swap (by decide)]
    norm_num [Nat.multinomial]; decide
  · rw [show krewerasPerm (Equiv.swap (0 : Fin 3) (1 : Fin 3)) =
      Equiv.swap 1 2 by decide]
    have hc := Equiv.Perm.isCycle_swap (show (1 : Fin 3) ≠ 2 by decide)
    rw [card_minimalFactorization_eq_multinomial_mul_prod,
      cyclePartition_parts_of_isCycle hc, Equiv.Perm.support_swap (by decide)]
    norm_num [Nat.multinomial]; decide

example :
    Fintype.card (MinimalFactorization
        (finRotate 4 * (Equiv.swap (0 : Fin 4) (1 : Fin 4)).symm)) = 3 ∧
      Fintype.card (MinimalFactorization
        (krewerasPerm (Equiv.swap (0 : Fin 4) (1 : Fin 4)))) = 3 := by
  constructor
  · have hc := List.isCycle_formPerm (l := [(0 : Fin 4), 2, 3]) (by decide) (by simp)
    have hs := List.support_formPerm_of_nodup [(0 : Fin 4), 2, 3] (by decide) (by simp)
    rw [show finRotate 4 * (Equiv.swap (0 : Fin 4) (1 : Fin 4)).symm =
      [(0 : Fin 4), 2, 3].formPerm by decide, card_minimalFactorization_eq_multinomial_mul_prod,
      cyclePartition_parts_of_isCycle hc, hs]
    norm_num [Nat.multinomial]; decide
  · have hc := List.isCycle_formPerm (l := [(1 : Fin 4), 2, 3]) (by decide) (by simp)
    have hs := List.support_formPerm_of_nodup [(1 : Fin 4), 2, 3] (by decide) (by simp)
    rw [show krewerasPerm (Equiv.swap (0 : Fin 4) (1 : Fin 4)) =
      [(1 : Fin 4), 2, 3].formPerm by decide, card_minimalFactorization_eq_multinomial_mul_prod,
      cyclePartition_parts_of_isCycle hc, hs]
    norm_num [Nat.multinomial]; decide

example :
    Fintype.card (MinimalFactorization
      (finRotate 3 * (Equiv.swap (0 : Fin 3) (1 : Fin 3)).symm)) =
        Fintype.card (MinimalFactorization
          (krewerasPerm (Equiv.swap (0 : Fin 3) (1 : Fin 3)))) := by
  exact card_minimalFactorization_finRotate_mul_symm _

end

end BGW.Combinatorics.NonCrossing
