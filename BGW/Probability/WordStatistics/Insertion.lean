/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.WordStatistics.DeleteMaximum
public import Mathlib.Data.List.InsertIdx
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Insertion of a strict maximum

These combinatorial lemmas identify first-maximum deletion with removal of an inserted entry
which strictly exceeds every residual entry.

Provenance: donor `arXiv-2503.07530v2`.
Revision: `a406f0387164ec7ce22108a97aa634c129b6b8c8`.
Sources:
`SubcriticalCauchy/InsertionCombinatorics.lean`.
-/

@[expose] public section

namespace BGW.Probability.WordStatistics

/-- `Fin.insertNth` becomes list insertion under `List.ofFn`. -/
theorem ofFn_insertNth {m : ℕ} (i : Fin (m + 1)) (r : ℕ) (z : Fin m → ℕ) :
    List.ofFn (Fin.insertNth i r z) = (List.ofFn z).insertIdx i r := by
  induction m with
  | zero =>
      have hi : i = 0 := Fin.eq_zero i
      subst i
      simp
  | succ m ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · obtain ⟨a, z, rfl⟩ := Fin.exists_cons z
        rw [Fin.insertNth_succ_cons]
        simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
        simpa only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_succ,
          List.insertIdx_succ_cons] using congrArg (List.cons a) (ih j z)

/-- An entry strictly larger than every residual entry is the maximum after insertion. -/
theorem listMaxDegree_insertNth {m : ℕ} (i : Fin (m + 1)) (r : ℕ) (z : Fin m → ℕ)
    (hr : ∀ j, z j < r) :
    listMaxDegree (List.ofFn (Fin.insertNth i r z)) = r := by
  apply le_antisymm
  · apply listMaxDegree_le_of_forall
    intro d hd
    rw [ofFn_insertNth] at hd
    rcases List.eq_or_mem_of_mem_insertIdx hd with rfl | hd
    · exact le_rfl
    · obtain ⟨j, _, rfl⟩ := List.mem_ofFn.mp hd
      exact (hr j).le
  · apply Finset.le_sup (f := id)
    apply List.mem_toFinset.mpr
    rw [ofFn_insertNth]
    apply (List.mem_insertIdx (Nat.le_of_lt_succ (by simp))).mpr
    exact Or.inl rfl

/-- Erasing the strict maximum after insertion recovers the residual vector. -/
theorem deleteMaxCounts_insertNth {m : ℕ} (i : Fin (m + 1)) (r : ℕ) (z : Fin m → ℕ)
    (hr : ∀ j, z j < r) :
    deleteMaxCounts (List.ofFn (Fin.insertNth i r z)) = List.ofFn z := by
  rw [deleteMaxCounts, listMaxDegree_insertNth i r z hr]
  rw [ofFn_insertNth]
  induction m with
  | zero =>
      have hi : i = 0 := Fin.eq_zero i
      subst i
      simp
  | succ m ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · obtain ⟨a, z, rfl⟩ := Fin.exists_cons z
        have ha : a ≠ r := ne_of_lt (hr 0)
        simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
        have hih := ih j z (fun k => hr k.succ)
        simpa [ha] using congrArg (List.cons a) hih

/-- The position of a strict-maximum insertion is determined by the inserted vector. -/
theorem insertNth_injective_left_of_lt {m : ℕ} (r : ℕ) (z : Fin m → ℕ)
    (hr : ∀ j, z j < r) :
    Function.Injective (fun i : Fin (m + 1) => Fin.insertNth i r z) := by
  intro i j hij
  by_contra hne
  obtain ⟨k, rfl⟩ := (Fin.eq_self_or_eq_succAbove i j).resolve_left (fun h => hne h.symm)
  have h := congrFun hij (i.succAbove k)
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at h
  exact (ne_of_gt (hr k)) h.symm

/-- Insertion at a prefix length splits the word into prefix, inserted entry and suffix. -/
theorem insertIdx_length_append (pre post : List ℕ) (r : ℕ) :
    (pre ++ post).insertIdx pre.length r = pre ++ r :: post := by
  induction pre with
  | nil => simp
  | cons a pre ih => simp [ih]

end BGW.Probability.WordStatistics
