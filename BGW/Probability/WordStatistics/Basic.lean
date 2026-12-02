/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Data.List.Rotate
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Maximum and second maximum of a list

The maximum is the finset supremum of the entries, hence zero on the empty list. The second
maximum erases exactly one occurrence of the maximum, so multiplicities at tied maxima survive.

Provenance: donor `arXiv-2503.07530v2`.
Revision: `a406f0387164ec7ce22108a97aa634c129b6b8c8`.
Sources:
`SubcriticalCauchy/DegreeStatistics.lean`.
-/

@[expose] public section

namespace BGW.Probability.WordStatistics

/-- Largest natural count in a word, with value zero for an empty word. -/
def listMaxDegree (ds : List ℕ) : ℕ := ds.toFinset.sup id

/-- Second largest count, retaining multiplicities. A missing second entry has value zero. -/
def listSecondMaxDegree (ds : List ℕ) : ℕ := listMaxDegree (ds.erase (listMaxDegree ds))

/-- A word bounded above by `r` has maximum at most `r`. -/
theorem listMaxDegree_le_of_forall {ds : List ℕ} {r : ℕ} (h : ∀ d ∈ ds, d ≤ r) :
    listMaxDegree ds ≤ r := by
  apply Finset.sup_le
  intro d hd
  exact h d (List.mem_toFinset.mp hd)

/-- Permuting a word does not change its largest count. -/
theorem listMaxDegree_perm {ds es : List ℕ} (h : ds.Perm es) :
    listMaxDegree ds = listMaxDegree es := by
  unfold listMaxDegree
  rw [List.toFinset_eq_of_perm _ _ h]

/-- Permuting a word does not change its multiplicity-preserving second-largest count. -/
theorem listSecondMaxDegree_perm {ds es : List ℕ} (h : ds.Perm es) :
    listSecondMaxDegree ds = listSecondMaxDegree es := by
  unfold listSecondMaxDegree
  rw [listMaxDegree_perm h]
  exact listMaxDegree_perm (h.erase _)

/-- Rotating a word does not change its largest count. -/
theorem listMaxDegree_rotate (ds : List ℕ) (i : ℕ) :
    listMaxDegree (ds.rotate i) = listMaxDegree ds := by
  exact listMaxDegree_perm (List.rotate_perm ds i)

/-- Rotating a word does not change its multiplicity-preserving second-largest count. -/
theorem listSecondMaxDegree_rotate (ds : List ℕ) (i : ℕ) :
    listSecondMaxDegree (ds.rotate i) = listSecondMaxDegree ds := by
  exact listSecondMaxDegree_perm (List.rotate_perm ds i)

/-- The second-largest count is at most the largest count. -/
theorem listSecondMaxDegree_le (ds : List ℕ) : listSecondMaxDegree ds ≤ listMaxDegree ds := by
  simp only [listSecondMaxDegree, listMaxDegree]
  apply Finset.sup_le
  intro d hd
  apply Finset.le_sup (f := id)
  exact List.mem_toFinset.mpr (List.mem_of_mem_erase (List.mem_toFinset.mp hd))

/-- The empty word has second-largest count zero. -/
@[simp] theorem listSecondMaxDegree_nil : listSecondMaxDegree [] = 0 := by
  simp [listSecondMaxDegree, listMaxDegree]

/-- A singleton word has no second entry, so its second-largest count is zero. -/
@[simp] theorem listSecondMaxDegree_singleton (d : ℕ) : listSecondMaxDegree [d] = 0 := by
  simp [listSecondMaxDegree, listMaxDegree]

/-- Every word of length at most one has second-largest count zero. -/
theorem listSecondMaxDegree_eq_zero_of_length_le_one {ds : List ℕ} (h : ds.length ≤ 1) :
    listSecondMaxDegree ds = 0 := by
  cases ds with
  | nil => exact listSecondMaxDegree_nil
  | cons d ds =>
    have hnil : ds = [] := List.length_eq_zero_iff.mp (by simpa using h)
    subst ds
    exact listSecondMaxDegree_singleton d

/-- The largest count is at most `k` exactly when every entry is at most `k`. -/
theorem listMaxDegree_le_iff {ds : List ℕ} {k : ℕ} :
    listMaxDegree ds ≤ k ↔ ∀ d ∈ ds, d ≤ k := by
  simp [listMaxDegree, Finset.sup_le_iff]

/-- Every entry is at most the largest count in the word. -/
theorem le_listMaxDegree_of_mem {ds : List ℕ} {d : ℕ} (hd : d ∈ ds) :
    d ≤ listMaxDegree ds := by
  apply Finset.le_sup (f := id)
  exact List.mem_toFinset.mpr hd

end BGW.Probability.WordStatistics
