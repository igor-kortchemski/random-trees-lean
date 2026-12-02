/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.NonCrossing.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max

/-!
# Block-minimum words

The word records all block sizes at their minima. Its prefixes cover the corresponding
initial labels. For non-crossing partitions the word also determines the partition:
a discrepancy in the assignment of a label forces an alternating quadruple.
-/

@[expose] public section

namespace BGW.Combinatorics

private def blockMin {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (j : Fin n) : Fin n :=
  (P.part j).min' (P.part_nonempty.mpr (Finset.mem_univ j))

private lemma blockMin_mem {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (j : Fin n) : blockMin P j ∈ P.part j :=
  Finset.min'_mem _ _

private lemma blockMin_le {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (j : Fin n) : blockMin P j ≤ j :=
  Finset.min'_le _ _ (P.mem_part (Finset.mem_univ j))

private lemma part_blockMin {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (j : Fin n) : P.part (blockMin P j) = P.part j :=
  P.part_eq_of_mem (P.part_mem.mpr (Finset.mem_univ j)) (blockMin_mem P j)

private lemma blockMin_eq_of_part_eq {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) {i j : Fin n}
    (h : P.part i = P.part j) : blockMin P i = blockMin P j := by
  unfold blockMin
  congr 1

private lemma mem_part_iff_blockMin_eq {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (i j : Fin n) :
    i ∈ P.part j ↔ blockMin P i = blockMin P j := by
  constructor
  · intro h
    exact blockMin_eq_of_part_eq P
      (P.part_eq_of_mem (P.part_mem.mpr (Finset.mem_univ j)) h)
  · intro h
    have hp : P.part i = P.part j := by
      rw [← part_blockMin P i, ← part_blockMin P j, h]
    rw [← hp]
    exact P.mem_part (Finset.mem_univ i)

private lemma blockMin_idem {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (j : Fin n) :
    blockMin P (blockMin P j) = blockMin P j :=
  blockMin_eq_of_part_eq P (part_blockMin P j)

private lemma is_min_iff {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (i : Fin n) : (∀ j ∈ P.part i, i ≤ j) ↔ blockMin P i = i := by
  constructor
  · intro h
    exact le_antisymm (blockMin_le P i) (h _ (blockMin_mem P i))
  · intro h j hj
    rw [← h]
    exact Finset.min'_le _ _ hj

private def wordEntry {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (i : Fin n) : ℕ :=
  if ∀ j ∈ P.part i, i ≤ j then (P.part i).card else 0

private lemma wordEntry_eq_card {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (i : Fin n) :
    wordEntry P i = (Finset.univ.filter (fun j => blockMin P j = i)).card := by
  classical
  unfold wordEntry
  split_ifs with hi
  · congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [mem_part_iff_blockMin_eq, (is_min_iff P i).mp hi]
  · symm
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    apply hi
    apply (is_min_iff P i).mpr
    rw [← hj', blockMin_idem]

/-- The block-minimum word has `n + 1` entries. -/
theorem length_blockWord {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    (blockWord P).length = n + 1 := by
  simp [blockWord]

/-- The entries of the block-minimum word sum to `n`. -/
theorem sum_blockWord {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    (blockWord P).sum = n := by
  classical
  change (List.ofFn (wordEntry P) ++ [0]).sum = n
  simp only [List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero, List.sum_ofFn]
  simp_rw [wordEntry_eq_card]
  simpa using Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset (Fin n)) Finset.univ (blockMin P)

/-- Prefix bound: for `i ≤ n`, the first `i` entries sum to at least `i` (blocks whose minimum is among the first `i`
labels cover those labels). -/
theorem le_sum_take_blockWord {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) {i : ℕ} (hi : i ≤ n) :
    i ≤ ((blockWord P).take i).sum := by
  classical
  change i ≤ ((List.ofFn (wordEntry P) ++ [0]).take i).sum
  rw [List.take_append_of_le_length (by simpa using hi), List.sum_take_ofFn]
  simp_rw [wordEntry_eq_card]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hcard : (Finset.univ.filter (fun j : Fin n => j.val < i)).card = i := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_fin_lt_of_le hi
  calc
    i = (Finset.univ.filter (fun j : Fin n => j.val < i)).card := hcard.symm
    _ ≤ _ := Finset.card_le_card (by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact lt_of_le_of_lt (blockMin_le P j) hj)

private lemma wordEntry_eq_of_word_eq {n : ℕ}
    {P Q : Finpartition (Finset.univ : Finset (Fin n))}
    (h : blockWord P = blockWord Q) (i : Fin n) : wordEntry P i = wordEntry Q i := by
  change List.ofFn (wordEntry P) ++ [0] = List.ofFn (wordEntry Q) ++ [0] at h
  exact congrFun (List.ofFn_injective (List.append_cancel_right h)) i

private lemma min_and_card_eq {n : ℕ}
    {P Q : Finpartition (Finset.univ : Finset (Fin n))}
    (h : blockWord P = blockWord Q) {i : Fin n} (hi : blockMin P i = i) :
    blockMin Q i = i ∧ (P.part i).card = (Q.part i).card := by
  have he := wordEntry_eq_of_word_eq h i
  have hq : blockMin Q i = i := by
    by_contra hq
    simp [wordEntry, is_min_iff, hi, hq] at he
  exact ⟨hq, by simpa [wordEntry, is_min_iff, hi, hq] using he⟩

-- If the two assignments disagree, the later minimum has an unused future member.
-- That future member creates a crossing in the partition with the earlier minimum.
private lemma blockMin_not_lt {n : ℕ}
    {P Q : Finpartition (Finset.univ : Finset (Fin n))}
    (hP : IsNonCrossing P) (h : blockWord P = blockWord Q) (j : Fin n)
    (ih : ∀ k < j, blockMin P k = blockMin Q k) :
    ¬ blockMin P j < blockMin Q j := by
  intro hab
  let a := blockMin P j
  let b := blockMin Q j
  have hbminQ : blockMin Q b = b := blockMin_idem Q j
  have hbj : b < j := by
    have hle : b ≤ j := blockMin_le Q j
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hm := (min_and_card_eq h.symm (heq ▸ hbminQ)).1
    have : a = j := hm
    exact (ne_of_lt hab) (this.trans heq.symm)
  have hbminP : blockMin P b = b := (ih b hbj).trans hbminQ
  have hc : (P.part b).card = (Q.part b).card := (min_and_card_eq h hbminP).2
  have hjQ : j ∈ Q.part b := by
    rw [mem_part_iff_blockMin_eq, hbminQ]
  have hjP : j ∉ P.part b := by
    rw [mem_part_iff_blockMin_eq, hbminP]
    exact ne_of_lt hab
  obtain ⟨x, hxP, hxQ⟩ : ∃ x, x ∈ P.part b ∧ x ∉ Q.part b := by
    by_contra hex
    have hsub : P.part b ⊆ Q.part b := by
      intro x hx
      by_contra hn
      exact hex ⟨x, hx, hn⟩
    have heq := Finset.eq_of_subset_of_card_le hsub hc.ge
    exact hjP (heq ▸ hjQ)
  have hjx : j < x := by
    by_contra hn
    have hxj : x ≤ j := le_of_not_gt hn
    rcases lt_or_eq_of_le hxj with hlt | rfl
    · apply hxQ
      rw [mem_part_iff_blockMin_eq, hbminQ, ← ih x hlt]
      exact (mem_part_iff_blockMin_eq P x b).mp hxP |>.trans hbminP
    · exact hjP hxP
  have heq : P.part j = P.part b :=
    hP _ (P.part_mem.mpr (Finset.mem_univ j))
      _ (P.part_mem.mpr (Finset.mem_univ b)) a b j x hab hbj hjx
      (blockMin_mem P j) (P.mem_part (Finset.mem_univ j))
      (P.mem_part (Finset.mem_univ b)) hxP
  exact hjP (heq ▸ P.mem_part (Finset.mem_univ j))

/-- **Reconstruction.** A non-crossing partition is determined by its block-minimum word. -/
theorem blockWord_injective {n : ℕ} :
    Function.Injective (fun P : NonCrossingPartition n => blockWord P.1) := by
  intro P Q h
  have hm : ∀ j : Fin n, blockMin P.1 j = blockMin Q.1 j := by
    intro j
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      apply le_antisymm
      · exact le_of_not_gt (blockMin_not_lt Q.2 h.symm j (fun k hk => (ih k hk).symm))
      · exact le_of_not_gt (blockMin_not_lt P.2 h j ih)
  apply Subtype.ext
  apply Finpartition.ext
  apply Finset.ext
  intro B
  constructor
  · intro hB
    obtain ⟨j, hj⟩ := P.1.nonempty_of_mem_parts hB
    have hp : P.1.part j = B := P.1.part_eq_of_mem hB hj
    have he : P.1.part j = Q.1.part j := by
      ext k
      simp only [mem_part_iff_blockMin_eq, hm]
    rw [← hp, he]
    exact Q.1.part_mem.mpr (Finset.mem_univ j)
  · intro hB
    obtain ⟨j, hj⟩ := Q.1.nonempty_of_mem_parts hB
    have hp : Q.1.part j = B := Q.1.part_eq_of_mem hB hj
    have he : P.1.part j = Q.1.part j := by
      ext k
      simp only [mem_part_iff_blockMin_eq, hm]
    rw [← hp, ← he]
    exact P.1.part_mem.mpr (Finset.mem_univ j)

end BGW.Combinatorics
