/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Combinatorics.MinimalTranspositionFactorization

/-! Ordinary-import checks for minimal transposition factorizations. -/

namespace BGW.Combinatorics

open scoped BigOperators NNReal BGW.Combinatorics BGW.Combinatorics.NonCrossing

namespace NonCrossing

noncomputable section

/-- Private test fixture: the totalized block factor is one at sizes zero, one and two. -/
private theorem acceptance_factorizationWeight_boundaries :
    factorizationWeight 0 = 1 ∧ factorizationWeight 1 = 1 ∧ factorizationWeight 2 = 1 := by
  norm_num [factorizationWeight]

/-- Private test fixture: the natural multinomial formula on cycle type `(2,2)`. -/
private theorem acceptance_natural_cycleType_two_two :
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
    σ.cycleType = {2, 2} ∧
      Fintype.card (MinimalFactorization σ) =
        Nat.multinomial (cyclePartition σ).parts (fun B => B.card - 1) *
          ∏ B ∈ (cyclePartition σ).parts, B.card ^ (B.card - 2) ∧
      Fintype.card (MinimalFactorization σ) = 2 := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  change σ.cycleType = {2, 2} ∧
    Fintype.card (MinimalFactorization σ) =
      Nat.multinomial (cyclePartition σ).parts (fun B => B.card - 1) *
        ∏ B ∈ (cyclePartition σ).parts, B.card ^ (B.card - 2) ∧
    Fintype.card (MinimalFactorization σ) = 2
  have hσ : σ.cycleType = {2, 2} := by
    exact Equiv.Perm.cycleType_swap_mul_swap_of_nodup (by decide)
  have hp0 : (cyclePartition σ).part 0 = {0, 1} := by
    ext j
    rw [mem_cyclePartition_part_iff]
    fin_cases j <;> decide
  have hp1 : (cyclePartition σ).part 1 = {0, 1} := by
    ext j
    rw [mem_cyclePartition_part_iff]
    fin_cases j <;> decide
  have hp2 : (cyclePartition σ).part 2 = {2, 3} := by
    ext j
    rw [mem_cyclePartition_part_iff]
    fin_cases j <;> decide
  have hp3 : (cyclePartition σ).part 3 = {2, 3} := by
    ext j
    rw [mem_cyclePartition_part_iff]
    fin_cases j <;> decide
  have hP : (cyclePartition σ).parts = {{0, 1}, {2, 3}} := by
    ext B
    constructor
    · intro hB
      obtain ⟨i, hi⟩ := (cyclePartition σ).nonempty_of_mem_parts hB
      have hBi := (cyclePartition σ).part_eq_of_mem hB hi
      rw [← hBi]
      fin_cases i <;> simp [hp0, hp1, hp2, hp3]
    · intro hB
      simp only [Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with rfl | rfl
      · rw [← hp0]
        exact (cyclePartition σ).part_mem.mpr (Finset.mem_univ 0)
      · rw [← hp2]
        exact (cyclePartition σ).part_mem.mpr (Finset.mem_univ 2)
  refine ⟨hσ, card_minimalFactorization_eq_multinomial_mul_prod σ, ?_⟩
  rw [card_minimalFactorization_eq_multinomial_mul_prod σ, hP]
  norm_num [Nat.multinomial]
  decide

/-- Private test fixture: the natural multinomial formula on cycle type `(3,1)` (fixed points
counted, as in `Equiv.Perm.partition`; Mathlib's `cycleType` of this permutation is `{3}`). -/
private theorem acceptance_natural_cycleType_three_one :
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2
    σ.partition.parts = {3, 1} ∧
      Fintype.card (MinimalFactorization σ) =
        Nat.multinomial (cyclePartition σ).parts (fun B => B.card - 1) *
          ∏ B ∈ (cyclePartition σ).parts, B.card ^ (B.card - 2) ∧
      Fintype.card (MinimalFactorization σ) = 3 := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2
  change σ.partition.parts = {3, 1} ∧
    Fintype.card (MinimalFactorization σ) =
      Nat.multinomial (cyclePartition σ).parts (fun B => B.card - 1) *
        ∏ B ∈ (cyclePartition σ).parts, B.card ^ (B.card - 2) ∧
    Fintype.card (MinimalFactorization σ) = 3
  have hthree : σ.IsThreeCycle := by
    change (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)).IsThreeCycle
    rw [Equiv.swap_comm (0 : Fin 4) 1]
    exact Equiv.Perm.isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)
  have hσ : σ.partition.parts = {3, 1} := by
    rw [Equiv.Perm.parts_partition, hthree.cycleType, hthree.card_support]
    norm_num
  have hp0 : (cyclePartition σ).part 0 = {0, 1, 2} := by
    ext j
    rw [mem_cyclePartition_part_iff]
    fin_cases j <;> decide
  have hp1 : (cyclePartition σ).part 1 = {0, 1, 2} := by
    ext j
    rw [mem_cyclePartition_part_iff]
    fin_cases j <;> decide
  have hp2 : (cyclePartition σ).part 2 = {0, 1, 2} := by
    ext j
    rw [mem_cyclePartition_part_iff]
    fin_cases j <;> decide
  have hp3 : (cyclePartition σ).part 3 = {3} := by
    ext j
    rw [mem_cyclePartition_part_iff]
    fin_cases j <;> decide
  have hP : (cyclePartition σ).parts = {{0, 1, 2}, {3}} := by
    ext B
    constructor
    · intro hB
      obtain ⟨i, hi⟩ := (cyclePartition σ).nonempty_of_mem_parts hB
      have hBi := (cyclePartition σ).part_eq_of_mem hB hi
      rw [← hBi]
      fin_cases i <;> simp [hp0, hp1, hp2, hp3]
    · intro hB
      simp only [Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with rfl | rfl
      · rw [← hp0]
        exact (cyclePartition σ).part_mem.mpr (Finset.mem_univ 0)
      · rw [← hp3]
        exact (cyclePartition σ).part_mem.mpr (Finset.mem_univ 3)
  refine ⟨hσ, card_minimalFactorization_eq_multinomial_mul_prod σ, ?_⟩
  rw [card_minimalFactorization_eq_multinomial_mul_prod σ, hP]
  norm_num [Nat.multinomial]
  decide

/-- Private test fixture: both forms of Dénes' count on four labels give sixteen. -/
private theorem acceptance_denes_four :
    Fintype.card (MinimalFactorization (finRotate 4)) = 4 ^ (4 - 2) ∧
      (Fintype.card (MinimalFactorization (finRotate 4)) : ℝ≥0) =
        (4 : ℝ≥0) ^ (4 - 2) ∧
      (Fintype.card (MinimalFactorization (finRotate 4)) = 16 ∧
        (Fintype.card (MinimalFactorization (finRotate 4)) : ℝ≥0) = 16) := by
  have hnat := card_minimalFactorization_of_cycleType_eq_singleton (finRotate 4)
    cycleType_finRotate
  have hreal := card_longCycleFactorization (n := 4)
  norm_num at hnat hreal ⊢
  exact ⟨hnat, hreal, hnat, hreal⟩

/-- Private test fixture: the general `ℝ≥0` formula on the identity. -/
private theorem acceptance_general_formula_identity :
    (Fintype.card (MinimalFactorization (1 : Equiv.Perm (Fin 4))) : ℝ≥0) =
      (Nat.factorial (4 - (cyclePartition (1 : Equiv.Perm (Fin 4))).parts.card) : ℝ≥0) *
        ∏ B ∈ (cyclePartition (1 : Equiv.Perm (Fin 4))).parts, factorizationWeight B.card := by
  exact card_minimalFactorization _

/-- Private test fixture: the general `ℝ≥0` formula on a transposition, whose unique
minimal factorization consists of that transposition. -/
private theorem acceptance_general_formula_transposition :
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
    (Fintype.card (MinimalFactorization σ) : ℝ≥0) =
      (Nat.factorial (4 - (cyclePartition σ).parts.card) : ℝ≥0) *
        ∏ B ∈ (cyclePartition σ).parts, factorizationWeight B.card ∧
      Fintype.card (MinimalFactorization σ) = 1 := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  change (Fintype.card (MinimalFactorization σ) : ℝ≥0) =
      (Nat.factorial (4 - (cyclePartition σ).parts.card) : ℝ≥0) *
        ∏ B ∈ (cyclePartition σ).parts, factorizationWeight B.card ∧
    Fintype.card (MinimalFactorization σ) = 1
  have hp0 : (cyclePartition σ).part 0 = {0, 1} := by
    ext j
    rw [mem_cyclePartition_part_iff]
    fin_cases j <;> decide
  have hp1 : (cyclePartition σ).part 1 = {0, 1} := by
    ext j
    rw [mem_cyclePartition_part_iff]
    fin_cases j <;> decide
  have hp2 : (cyclePartition σ).part 2 = {2} := by
    ext j
    rw [mem_cyclePartition_part_iff]
    fin_cases j <;> decide
  have hp3 : (cyclePartition σ).part 3 = {3} := by
    ext j
    rw [mem_cyclePartition_part_iff]
    fin_cases j <;> decide
  have hP : (cyclePartition σ).parts = {{0, 1}, {2}, {3}} := by
    ext B
    constructor
    · intro hB
      obtain ⟨i, hi⟩ := (cyclePartition σ).nonempty_of_mem_parts hB
      have hBi := (cyclePartition σ).part_eq_of_mem hB hi
      rw [← hBi]
      fin_cases i <;> simp [hp0, hp1, hp2, hp3]
    · intro hB
      simp only [Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with rfl | rfl | rfl
      · rw [← hp0]
        exact (cyclePartition σ).part_mem.mpr (Finset.mem_univ 0)
      · rw [← hp2]
        exact (cyclePartition σ).part_mem.mpr (Finset.mem_univ 2)
      · rw [← hp3]
        exact (cyclePartition σ).part_mem.mpr (Finset.mem_univ 3)
  refine ⟨card_minimalFactorization σ, ?_⟩
  rw [card_minimalFactorization_eq_multinomial_mul_prod σ, hP]
  norm_num [Nat.multinomial]
  decide

/-- Six ordered trees on three labels. -/
example : Fintype.card (OrderedTranspositionTree 3) = 6 := by
  rw [card_orderedTranspositionTree (by omega)]
  norm_num

/-- Two full cycles on three labels and six on four labels. -/
example : Fintype.card {σ : Equiv.Perm (Fin 3) // σ.cycleType = {3}} = 2 := by
  rw [card_longCycles (by omega)]
  norm_num [Nat.factorial]

example : Fintype.card {σ : Equiv.Perm (Fin 4) // σ.cycleType = {4}} = 6 := by
  rw [card_longCycles (by omega)]
  norm_num [Nat.factorial]

/-- Private test fixture: the size-three total space has `2 * 3 = 6` words, matching the
ordered transposition trees. -/
private theorem acceptance_sigma_total_three :
    Fintype.card (Σ σ : {σ : Equiv.Perm (Fin 3) // σ.cycleType = {3}},
        MinimalFactorization σ.1) = 2 * 3 ∧
      2 * 3 = 6 ∧ 6 = Fintype.card (OrderedTranspositionTree 3) := by
  have hordered : Fintype.card (OrderedTranspositionTree 3) = 6 := by
    rw [card_orderedTranspositionTree (by omega)]
    norm_num [Nat.factorial]
  have htotal := Fintype.card_congr
    (nonempty_sigmaMinimalFactorizationEquiv_orderedTranspositionTree (by omega : 2 ≤ 3)).some.1
  refine ⟨htotal.trans (by omega), by norm_num, hordered.symm⟩

/-- Private test fixture: the total-space equivalence preserves the noncommuting word
`[(01),(02)]`. -/
private theorem acceptance_sigma_word_projection :
    ∃ e : (Σ σ : {σ : Equiv.Perm (Fin 3) // σ.cycleType = {3}},
        MinimalFactorization σ.1) ≃ OrderedTranspositionTree 3,
      ∃ f : Σ σ : {σ : Equiv.Perm (Fin 3) // σ.cycleType = {3}},
        MinimalFactorization σ.1,
        f.2.1.1 = [Equiv.swap 0 1, Equiv.swap 0 2] ∧
          (e f).1.1 = [Equiv.swap 0 1, Equiv.swap 0 2] := by
  let l : List (Equiv.Perm (Fin 3)) := [Equiv.swap 0 1, Equiv.swap 0 2]
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 0 1
  have hprod : l.reverse.prod = σ := by simp [l, σ]
  have hσ : σ.cycleType = {3} := by
    exact Equiv.Perm.isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)
  have hp (i : Fin 3) : (cyclePartition σ).part i = Finset.univ := by
    ext j
    rw [mem_cyclePartition_part_iff]
    simp only [Finset.mem_univ, iff_true]
    fin_cases i <;> fin_cases j <;> decide
  have hP : (cyclePartition σ).parts = {Finset.univ} := by
    ext B
    constructor
    · intro hB
      obtain ⟨i, hi⟩ := (cyclePartition σ).nonempty_of_mem_parts hB
      have hBi := (cyclePartition σ).part_eq_of_mem hB hi
      rw [← hBi, hp i]
      simp
    · intro hB
      rw [Finset.mem_singleton] at hB
      subst B
      have hm := (cyclePartition σ).part_mem.mpr (Finset.mem_univ 0)
      rwa [hp 0] at hm
  have hlen : l.length = 3 - (cyclePartition σ).parts.card := by
    rw [hP]
    simp [l]
  let f : Σ σ : {σ : Equiv.Perm (Fin 3) // σ.cycleType = {3}},
      MinimalFactorization σ.1 := by
    refine ⟨⟨σ, hσ⟩, ⟨⟨l, hlen⟩, ?_, hprod⟩⟩
    intro τ hτ
    simp [l] at hτ
    rcases hτ with rfl | rfl <;>
      exact Equiv.Perm.swap_isSwap_iff.mpr (by decide)
  let E := (nonempty_sigmaMinimalFactorizationEquiv_orderedTranspositionTree
    (by omega : 2 ≤ 3)).some
  refine ⟨E.1, f, by rfl, ?_⟩
  simpa [f, l] using E.2 f

/-- Private test fixture: every ordered transposition tree at size one has the empty word. -/
private theorem acceptance_orderedTree_one_empty :
    ∀ f : OrderedTranspositionTree 1, f.1.1 = [] := by
  intro f
  apply List.length_eq_zero_iff.mp
  exact f.1.2

/-- A nonspanning swap is an `IsCycle`, but not a full cycle, and has the unique one-swap
minimal factorization. -/
private theorem acceptance_nonspanning_swap_three :
    (Equiv.swap 0 1 : Equiv.Perm (Fin 3)).IsCycle ∧
      (Equiv.swap 0 1 : Equiv.Perm (Fin 3)).cycleType ≠ {3} ∧
      Fintype.card (MinimalFactorization (Equiv.swap 0 1 : Equiv.Perm (Fin 3))) = 1 := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  change σ.IsCycle ∧ σ.cycleType ≠ {3} ∧ Fintype.card (MinimalFactorization σ) = 1
  have hp0 : (cyclePartition σ).part 0 = {0, 1} := by
    ext j
    rw [mem_cyclePartition_part_iff]
    fin_cases j <;> decide
  have hp1 : (cyclePartition σ).part 1 = {0, 1} := by
    ext j
    rw [mem_cyclePartition_part_iff]
    fin_cases j <;> decide
  have hp2 : (cyclePartition σ).part 2 = {2} := by
    ext j
    rw [mem_cyclePartition_part_iff]
    fin_cases j <;> decide
  have hP : (cyclePartition σ).parts = {{0, 1}, {2}} := by
    ext B
    constructor
    · intro hB
      obtain ⟨i, hi⟩ := (cyclePartition σ).nonempty_of_mem_parts hB
      have hBi := (cyclePartition σ).part_eq_of_mem hB hi
      rw [← hBi]
      fin_cases i <;> simp [hp0, hp1, hp2]
    · intro hB
      simp only [Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with rfl | rfl
      · rw [← hp0]
        exact (cyclePartition σ).part_mem.mpr (Finset.mem_univ 0)
      · rw [← hp2]
        exact (cyclePartition σ).part_mem.mpr (Finset.mem_univ 2)
  refine ⟨Equiv.Perm.isCycle_swap (by decide), ?_, ?_⟩
  · rw [Equiv.Perm.isSwap_iff_cycleType.mp
      (Equiv.Perm.swap_isSwap_iff.mpr (by decide : (0 : Fin 3) ≠ 1))]
    norm_num
  · rw [card_minimalFactorization_eq_multinomial_mul_prod σ, hP]
    norm_num [Nat.multinomial]
    decide

/-- Identity words at both required boundary sizes. -/
example : Fintype.card (MinimalFactorization (1 : Equiv.Perm (Fin 0))) = 1 := by
  exact card_minimalFactorization_one 0

example : Fintype.card (MinimalFactorization (1 : Equiv.Perm (Fin 4))) = 1 := by
  exact card_minimalFactorization_one 4

/-- Three words for a full three-cycle and sixteen for a full four-cycle. -/
example : Fintype.card (MinimalFactorization (finRotate 3)) = 3 := by
  exact card_minimalFactorization_of_cycleType_eq_singleton _ cycleType_finRotate

example : Fintype.card (MinimalFactorization (finRotate 4)) = 16 := by
  have h : Fintype.card (MinimalFactorization (finRotate 4)) = 4 ^ (4 - 2) :=
    card_minimalFactorization_of_cycleType_eq_singleton (finRotate 4) cycleType_finRotate
  norm_num at h ⊢
  exact h

/-- The two distinct size-four words have the same tree and the same full-cycle product. -/
private def collisionWordOne : List (Equiv.Perm (Fin 4)) :=
  [Equiv.swap 0 2, Equiv.swap 0 3, Equiv.swap 1 2]

private def collisionWordTwo : List (Equiv.Perm (Fin 4)) :=
  [Equiv.swap 0 2, Equiv.swap 1 2, Equiv.swap 0 3]

private theorem acceptance_size_four_collision :
    collisionWordOne ≠ collisionWordTwo ∧
      transpositionGraph collisionWordOne = transpositionGraph collisionWordTwo ∧
      (transpositionGraph collisionWordOne).IsTree ∧
      collisionWordOne.reverse.prod = finRotate 4 ∧
      collisionWordTwo.reverse.prod = finRotate 4 := by
  refine ⟨by decide, ?_, ?_, by decide, by decide⟩
  · ext i j
    change (i ≠ j ∧ Equiv.swap i j ∈ collisionWordOne) ↔
      (i ≠ j ∧ Equiv.swap i j ∈ collisionWordTwo)
    fin_cases i <;> fin_cases j <;> decide
  · let e : Fin 4 ≃ Fin 4 := Equiv.ofBijective ![1, 3, 2, 0] (by decide)
    let iso : transpositionGraph collisionWordOne ≃g SimpleGraph.pathGraph 4 :=
      { toEquiv := e
        map_rel_iff' := by
          intro i j
          rw [SimpleGraph.pathGraph_adj]
          change _ ↔ (i ≠ j ∧ Equiv.swap i j ∈ collisionWordOne)
          fin_cases i <;> fin_cases j <;> decide }
    exact iso.isTree_iff.mpr (SimpleGraph.isTree_pathGraph_add_one 3)

end

end NonCrossing

end BGW.Combinatorics
