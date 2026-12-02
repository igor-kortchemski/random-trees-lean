/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Tree.Height

/-!
# Auxiliary depth-first interval lemmas for noncrossing trees

Root children have explicit depth-first indices, determined by the sizes of preceding siblings.
-/

@[expose] public section

namespace BGW.Combinatorics.NonCrossingTree

open BGW

private def dfBlocks (start : ℕ) (ts : List PlaneTree) : List (List (List ℕ)) :=
  ts.mapIdx fun i t => t.vertices.map fun u => (start + i) :: u

private theorem getElem?_flatten_dfBlocks (start : ℕ) (ts : List PlaneTree) (a : ℕ)
    (ha : a < ts.length) :
    (dfBlocks start ts).flatten[((ts.take a).map PlaneTree.size).sum]? =
      some [start + a] := by
  induction ts generalizing start a with
  | nil => simp at ha
  | cons t ts ih =>
    cases a with
    | zero =>
      cases t with
      | node us => simp [dfBlocks, List.mapIdx_cons]
    | succ a =>
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, dfBlocks,
        List.mapIdx_cons, List.flatten_cons]
      rw [show t.size + ((ts.take a).map PlaneTree.size).sum =
        (t.vertices.map fun u => start :: u).length +
          ((ts.take a).map PlaneTree.size).sum by simp]
      rw [List.getElem?_append_right (by simp)]
      simpa [dfBlocks, Nat.add_assoc, Nat.add_comm 1] using
        ih (start + 1) a (by simpa using ha)

/-- The subtree of a root child starts after all preceding child subtrees. -/
private theorem getElem?_vertices_root_child (ts : List PlaneTree) (a : ℕ)
    (ha : a < ts.length) :
    (PlaneTree.node ts).vertices[1 + ((ts.take a).map PlaneTree.size).sum]? =
      some [a] := by
  rw [PlaneTree.vertices_node]
  rw [show 1 + ((ts.take a).map PlaneTree.size).sum =
    ((ts.take a).map PlaneTree.size).sum + 1 by omega, List.getElem?_cons_succ]
  simpa [dfBlocks] using getElem?_flatten_dfBlocks 0 ts a ha

private theorem getElem?_of_prefix {α : Type*} {xs ys : List α}
    (hp : xs <+: ys) {k : ℕ} (hk : k < xs.length) : xs[k]? = ys[k]? := by
  obtain ⟨rest, rfl⟩ := hp
  exact (List.getElem?_append_left hk).symm

private theorem child_index_eq {t : PlaneTree} {u : List ℕ} {i j a : ℕ}
    {ts : List PlaneTree} (hu : t.vertices[i]? = some u)
    (hv : t.vertices[j]? = some (u ++ [a]))
    (hs : t.fringe? u = some (PlaneTree.node ts)) :
    j = i + 1 + ((ts.take a).map PlaneTree.size).sum := by
  obtain ⟨q, hq⟩ := (PlaneTree.mem_vertices_iff t (u ++ [a])).mp
    (List.mem_of_getElem? hv)
  have ha : a < ts.length := by
    by_contra ha
    have hn : ts[a]? = none := List.getElem?_eq_none (by simpa using ha)
    rw [PlaneTree.fringe?_append, hs] at hq
    simp [hn] at hq
  let k := 1 + ((ts.take a).map PlaneTree.size).sum
  have hk : k < ((PlaneTree.node ts).vertices.map fun v => u ++ v).length := by
    have hr := getElem?_vertices_root_child ts a ha
    simpa only [List.length_map, PlaneTree.length_vertices, k] using
      (List.getElem?_eq_some_iff.mp hr).1
  have hroot : ((PlaneTree.node ts).vertices.map fun v => u ++ v)[k]? =
      some (u ++ [a]) := by
    rw [List.getElem?_map]
    rw [show (PlaneTree.node ts).vertices[k]? = some [a] from
      getElem?_vertices_root_child ts a ha]
    rfl
  have hp := PlaneTree.vertices_fringe_prefix hu hs
  have hdrop := (getElem?_of_prefix hp hk).symm.trans hroot
  rw [List.getElem?_drop] at hdrop
  have hij : j = i + k := (PlaneTree.nodup_vertices t).eq_of_getElem?_eq
    (List.getElem?_eq_some_iff.mp hv).1 (hv.trans hdrop.symm)
  simp only [k] at hij
  omega

private theorem address_length_le_index {t : PlaneTree} {u : List ℕ} {i : ℕ}
    (hu : t.vertices[i]? = some u) : u.length ≤ i := by
  classical
  rw [PlaneTree.length_eq_card_recordMin_of_getElem?_vertices hu]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range i)

private theorem address_ne_nil_of_index_ne_zero {t : PlaneTree} {u : List ℕ} {i : ℕ}
    (hu : t.vertices[i]? = some u) (hi : i ≠ 0) : u ≠ [] := by
  intro hu0
  have hroot : t.vertices[0]? = some [] := by
    cases t with
    | node ts => simp [PlaneTree.vertices_node]
  subst u
  have hi0 : i = 0 := (PlaneTree.nodup_vertices t).eq_of_getElem?_eq
    (List.getElem?_eq_some_iff.mp hu).1 (hu.trans hroot.symm)
  exact hi hi0

end BGW.Combinatorics.NonCrossingTree
