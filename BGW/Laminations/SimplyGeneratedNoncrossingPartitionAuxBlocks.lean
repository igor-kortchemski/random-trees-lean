/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.SimplyGeneratedNoncrossingPartitionAuxFinite
public import BGW.Laminations.Finite

/-!
# Cyclic successor in a sibling block

The labels in a sibling block increase with the corresponding child numbers.
-/

namespace BGW.Laminations.SimplyGeneratedNoncrossingPartition

open PlaneTree
open BGW.Combinatorics

/-- Child label in the nonroot DFS labelling. -/
@[expose] public def childLabel {n : ℕ} {t s : PlaneTree} {u : List ℕ} {j : ℕ}
    (ht : t.size = n + 1) (hj : t.vertices[j]? = some u) (hs : t.fringe? u = some s)
    (r : Fin s.rootDegree) : Fin n :=
  ⟨childIndex j s (r.val + 1) - 1, by
    have hh := (List.getElem?_eq_some_iff.mp
      (child_lookup hj hs (Nat.succ_pos _) r.isLt)).1
    rw [length_vertices, ht] at hh
    change childIndex j s (r.val + 1) < n + 1 at hh
    have hp : 0 < childIndex j s (r.val + 1) := by unfold childIndex; omega
    omega⟩

/-- The nonroot label converts back to the original child index. -/
public theorem childLabel_succ {n : ℕ} {t s : PlaneTree} {u : List ℕ} {j : ℕ}
    (ht : t.size = n + 1) (hj : t.vertices[j]? = some u) (hs : t.fringe? u = some s)
    (r : Fin s.rootDegree) :
    (childLabel ht hj hs r).val + 1 = childIndex j s (r.val + 1) := by
  change childIndex j s (r.val + 1) - 1 + 1 = _
  unfold childIndex
  omega

/-- The nonroot label reads the child address. -/
public theorem childLabel_lookup {n : ℕ} {t s : PlaneTree} {u : List ℕ} {j : ℕ}
    (ht : t.size = n + 1) (hj : t.vertices[j]? = some u) (hs : t.fringe? u = some s)
    (r : Fin s.rootDegree) :
    t.vertices[(childLabel ht hj hs r).val + 1]? = some (u ++ [r.val]) := by
  rw [childLabel_succ]
  have h := child_lookup hj hs (j := r.val + 1) (Nat.succ_pos r.val) r.isLt
  simpa only [Nat.add_sub_cancel] using h

/-- Every vertex with the given parent address has the corresponding child label. -/
public theorem label_of_lookup {n : ℕ} {t s : PlaneTree} {u : List ℕ} {j : ℕ}
    (ht : t.size = n + 1) (hj : t.vertices[j]? = some u) (hs : t.fringe? u = some s)
    {a : Fin n} {v : List ℕ} (ha : t.vertices[a.val + 1]? = some v) (hp : v.dropLast = u) :
    ∃ r : Fin s.rootDegree, childLabel ht hj hs r = a := by
  have hn := nonroot_ne_nil ha (Nat.succ_pos _)
  have he : u ++ [v.getLast hn] = v := by
    rw [← hp, List.dropLast_append_getLast hn]
  have hv : t.IsVertex v := (mem_vertices_iff t _).mp (List.mem_of_getElem? ha)
  have hV : t.IsVertex (u ++ [v.getLast hn]) := by rwa [he]
  let r : Fin s.rootDegree := ⟨v.getLast hn, (isVertex_append_singleton_iff hs _).mp hV⟩
  have hr := childLabel_lookup ht hj hs r
  change t.vertices[(childLabel ht hj hs r).val + 1]? = some (u ++ [v.getLast hn]) at hr
  rw [he] at hr
  have heq := (nodup_vertices t).eq_of_getElem?_eq
    (List.getElem?_eq_some_iff.mp hr).1 (hr.trans ha.symm)
  exact ⟨r, Fin.ext (by omega)⟩

/-- Every nonroot label arises at a child of its parent. -/
public theorem exists_childLabel {n : ℕ} {t : PlaneTree} (ht : t.size = n + 1) (a : Fin n) :
    ∃ (j : ℕ) (u : List ℕ) (s : PlaneTree)
      (hj : t.vertices[j]? = some u) (hs : t.fringe? u = some s) (r : Fin s.rootDegree),
      childLabel ht hj hs r = a := by
  have hb : a.val + 1 < t.vertices.length := by rw [length_vertices, ht]; omega
  let v := t.vertices[a.val + 1]
  have ha : t.vertices[a.val + 1]? = some v := List.getElem?_eq_getElem hb
  have hv : t.IsVertex v := (mem_vertices_iff t _).mp (List.mem_of_getElem? ha)
  obtain ⟨w, hw⟩ := List.dropLast_prefix v
  obtain ⟨s, hs⟩ := IsVertex.prefix (hw ▸ hv)
  obtain ⟨j, hj⟩ := List.getElem?_of_mem ((mem_vertices_iff t _).mpr ⟨s, hs⟩)
  obtain ⟨r, hr⟩ := label_of_lookup ht hj hs ha rfl
  exact ⟨j, _, s, hj, hs, r, hr⟩

private theorem childLabel_strictMono {n : ℕ} {t s : PlaneTree} {u : List ℕ} {j : ℕ}
    (ht : t.size = n + 1) (hj : t.vertices[j]? = some u) (hs : t.fringe? u = some s) :
    StrictMono (childLabel ht hj hs) := by
  intro a b hab
  have hh := childIndex_lt hj hs (a := a.val + 1) (b := b.val + 1) (Nat.succ_pos a.val)
    (Nat.succ_lt_succ hab) b.isLt
  rw [← childLabel_succ ht hj hs a, ← childLabel_succ ht hj hs b] at hh
  exact Nat.lt_of_succ_lt_succ hh

/-- The next child label is cyclically consecutive in its sibling block. -/
public theorem cyclicSuccessor_of_childLabels {n : ℕ} {t s : PlaneTree} {u : List ℕ} {j : ℕ}
    (ht : t.size = n + 1) (hj : t.vertices[j]? = some u) (hs : t.fringe? u = some s)
    (r : Fin s.rootDegree) (S : Finset (Fin n))
    (hmem : ∀ a, a ∈ S ↔ ∃ b : Fin s.rootDegree, childLabel ht hj hs b = a) :
    cyclicSuccessor S (childLabel ht hj hs r) =
      childLabel ht hj hs (if h : r.val + 1 < s.rootDegree then ⟨r.val + 1, h⟩
        else ⟨0, Nat.zero_lt_of_lt r.isLt⟩) := by
  let f := childLabel ht hj hs
  have hmono := childLabel_strictMono ht hj hs
  by_cases h : r.val + 1 < s.rootDegree
  · rw [dite_eq_left h]
    let r' : Fin s.rootDegree := ⟨r.val + 1, h⟩
    have hin : f r' ∈ S.filter (fun a => f r < a) :=
      Finset.mem_filter.mpr ⟨(hmem _).mpr ⟨r', rfl⟩, hmono (Nat.lt_succ_self _)⟩
    rw [cyclicSuccessor_of_exists_gt ⟨_, hin⟩]
    apply (Finset.min'_eq_iff _ _ _).mpr
    refine ⟨hin, ?_⟩
    intro b hb
    obtain ⟨hbS, hrb⟩ := Finset.mem_filter.mp hb
    obtain ⟨a, rfl⟩ := (hmem _).mp hbS
    exact hmono.monotone (show r' ≤ a from Nat.succ_le_of_lt (hmono.lt_iff_lt.mp hrb))
  · rw [dite_eq_right h]
    have hS : S.Nonempty := ⟨_, (hmem _).mpr ⟨r, rfl⟩⟩
    have hf : ¬(S.filter (fun a => f r < a)).Nonempty := by
      rintro ⟨b, hb⟩
      obtain ⟨hbS, hrb⟩ := Finset.mem_filter.mp hb
      obtain ⟨a, rfl⟩ := (hmem _).mp hbS
      have hh : r.val < a.val := hmono.lt_iff_lt.mp hrb
      exact h (by omega)
    rw [cyclicSuccessor_of_not_exists_gt hS hf]
    apply (Finset.min'_eq_iff _ _ _).mpr
    refine ⟨(hmem _).mpr ⟨_, rfl⟩, ?_⟩
    intro b hb
    obtain ⟨a, rfl⟩ := (hmem _).mp hb
    exact hmono.monotone (Nat.zero_le _)

end BGW.Laminations.SimplyGeneratedNoncrossingPartition
