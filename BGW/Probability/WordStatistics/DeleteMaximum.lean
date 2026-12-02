/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.WordStatistics.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Cast.Order.Ring
import Lean.Elab.Tactic.Omega

/-!
# Deletion of the first maximum

`deleteMaxCounts` erases the first occurrence of the maximum and preserves the relative order of
all residual entries. `deletedMaximumWord` converts each residual count to an integer increment.
The bridge convention is `ds.sum + 1 = ds.length`.

Provenance: donor `arXiv-2503.07530v2`.
Revision: `a406f0387164ec7ce22108a97aa634c129b6b8c8`.
Sources:
`SubcriticalCauchy/DeleteMaximum.lean`.
`SubcriticalCauchy/DegreeStatistics.lean`.
-/

@[expose] public section

namespace BGW.Probability.WordStatistics

/-- The largest count of a nonempty word is one of its entries. -/
theorem listMaxDegree_mem {ds : List ℕ} (hne : ds ≠ []) : listMaxDegree ds ∈ ds := by
  have hmax : listMaxDegree ds ∈ id '' ds.toFinset :=
    Finset.sup_mem_of_nonempty ((List.toFinset_nonempty_iff ds).mpr hne)
  obtain ⟨d, hd, hdm⟩ := hmax
  have heq : d = listMaxDegree ds := hdm
  rw [← heq]
  exact List.mem_toFinset.mp hd

/-- Delete exactly the first occurrence of the maximum count. -/
def deleteMaxCounts (ds : List ℕ) : List ℕ := ds.erase (listMaxDegree ds)

private theorem erase_first {a : ℕ} {ds : List ℕ} (ha : a ∈ ds) :
    ∃ pre post : List ℕ, a ∉ pre ∧ ds = pre ++ a :: post ∧ ds.erase a = pre ++ post := by
  induction ds with
  | nil => simp at ha
  | cons d ds ih =>
    by_cases had : a = d
    · subst d
      exact ⟨[], ds, by simp, by simp, by simp⟩
    · have ha' : a ∈ ds := (List.mem_cons.mp ha).resolve_left had
      obtain ⟨pre, post, hnot, hds, herase⟩ := ih ha'
      refine ⟨d :: pre, post, by simp [had, hnot], by simp [hds], ?_⟩
      have hda : d ≠ a := Ne.symm had
      simp [hda, herase]

/-- First-maximum erasure splits the word at an occurrence absent from the prefix. -/
theorem deleteMaxCounts_first {ds : List ℕ} (hne : ds ≠ []) :
    ∃ pre post : List ℕ, listMaxDegree ds ∉ pre ∧
      ds = pre ++ listMaxDegree ds :: post ∧ deleteMaxCounts ds = pre ++ post := by
  exact erase_first (listMaxDegree_mem hne)

/-- Deleting the first maximum from a nonempty word decreases its length by one. -/
theorem length_deleteMaxCounts {ds : List ℕ} (hne : ds ≠ []) :
    (deleteMaxCounts ds).length = ds.length - 1 := by
  have hlen := List.length_erase_add_one (listMaxDegree_mem hne)
  unfold deleteMaxCounts
  omega

/-- The maximum and the residual counts sum to the original count sum. -/
theorem sum_deleteMaxCounts {ds : List ℕ} (hne : ds ≠ []) :
    listMaxDegree ds + (deleteMaxCounts ds).sum = ds.sum := by
  have hperm := List.perm_cons_erase (listMaxDegree_mem hne)
  simpa [deleteMaxCounts] using hperm.sum_eq.symm

/-- The residual source increments, in their original relative order. -/
def deletedMaximumWord (ds : List ℕ) : List ℤ :=
  (deleteMaxCounts ds).map (fun d : ℕ => (d : ℤ) - 1)

/-- Count erasure is first-maximum erasure on the corresponding increment word. -/
theorem deletedMaximumWord_eq_erase (ds : List ℕ) :
    deletedMaximumWord ds =
      (ds.map (fun d : ℕ => (d : ℤ) - 1)).erase ((listMaxDegree ds : ℤ) - 1) := by
  exact List.map_erase (fun _ _ h => by omega) ds

/-- The residual increment word of a nonempty count word has one fewer entry. -/
theorem length_deletedMaximumWord {ds : List ℕ} (hne : ds ≠ []) :
    (deletedMaximumWord ds).length = ds.length - 1 := by
  simp [deletedMaximumWord, length_deleteMaxCounts hne]

/-- Count increments sum to the integer count sum minus the integer word length. -/
theorem sum_count_increments (ds : List ℕ) :
    (ds.map (fun d : ℕ => (d : ℤ) - 1)).sum = (ds.sum : ℤ) - (ds.length : ℤ) := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add,
      Int.natCast_one, ih]
    omega

/-- At bridge endpoint `-1`, the maximum count is the negated residual increment sum. -/
theorem maxDegree_eq_neg_deleted_sum {ds : List ℕ} (hbridge : ds.sum + 1 = ds.length) :
    (listMaxDegree ds : ℤ) = -(deletedMaximumWord ds).sum := by
  have hne : ds ≠ [] := by
    intro hnil
    subst ds
    simp at hbridge
  have hsum := sum_deleteMaxCounts hne
  have hlen := length_deleteMaxCounts hne
  rw [deletedMaximumWord, sum_count_increments]
  omega

/-- Maximum of integer increments when every entry is at least `-1`, as for count increments.
In general the value is the maximum of `-1` and the entries, with `-1` on the empty list. -/
def incrementMaximum (x : List ℤ) : ℤ := x.foldr max (-1)

/-- On a count increment word, the increment maximum is the count maximum minus one. -/
theorem incrementMaximum_count_word (ds : List ℕ) :
    incrementMaximum (ds.map (fun d : ℕ => (d : ℤ) - 1)) = (listMaxDegree ds : ℤ) - 1 := by
  induction ds with
  | nil => simp [incrementMaximum, listMaxDegree]
  | cons d ds ih =>
    simp only [List.map_cons, incrementMaximum, List.foldr_cons] at ih ⊢
    rw [ih]
    simp only [listMaxDegree, List.toFinset_cons, Finset.sup_insert, id_eq]
    omega

/-- After first-maximum deletion, the increment maximum is the second-largest count minus one. -/
theorem incrementMaximum_deleted_word (ds : List ℕ) :
    incrementMaximum (deletedMaximumWord ds) = (listSecondMaxDegree ds : ℤ) - 1 := by
  simpa [deletedMaximumWord, listSecondMaxDegree, deleteMaxCounts] using
    incrementMaximum_count_word (deleteMaxCounts ds)

end BGW.Probability.WordStatistics
