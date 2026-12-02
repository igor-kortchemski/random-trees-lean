/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.TreeDissection

/-!
# Child indices in depth-first order

The sizes of the preceding child subtrees determine the child indices and the
first visits to their walk levels.
-/

namespace BGW.Laminations.SimplyGeneratedNoncrossingPartition

open PlaneTree

/-- The index of child number `r`, counted from one. This represents a child only
for `1 ≤ r ≤ s.rootDegree`. -/
@[expose] public def childIndex (i : ℕ) (s : PlaneTree) (r : ℕ) : ℕ :=
  i + 1 + ((s.children.take (r - 1)).map PlaneTree.size).sum

private theorem getElem?_vertices_child (s : PlaneTree) {q : ℕ} (hq : q < s.rootDegree) :
    s.vertices[1 + ((s.children.take q).map PlaneTree.size).sum]? = some [q] := by
  cases s with
  | node ts =>
    induction ts generalizing q with
    | nil => simp at hq
    | cons c cs ih =>
      cases q with
      | zero =>
        cases c with
        | node rs => simp [PlaneTree.vertices_node]
      | succ q =>
        have hq' : q < cs.length := by simpa using hq
        specialize ih (by simpa only [PlaneTree.rootDegree, PlaneTree.children_node] using hq')
        simp only [PlaneTree.rootDegree, PlaneTree.children_node, List.length_cons,
          Nat.add_lt_add_iff_right] at hq
        simp only [PlaneTree.children_node, List.take_succ_cons, List.map_cons, List.sum_cons,
          PlaneTree.vertices_node, List.mapIdx_cons, List.flatten_cons]
        rw [show c.size + ((cs.take q).map PlaneTree.size).sum =
          (c.vertices.map (fun u => 0 :: u)).length +
            ((cs.take q).map PlaneTree.size).sum by simp]
        rw [show 1 + ((c.vertices.map (fun u => 0 :: u)).length +
            ((cs.take q).map PlaneTree.size).sum) =
          (c.vertices.map (fun u => 0 :: u)).length +
            (((cs.take q).map PlaneTree.size).sum + 1) by
              simp only [List.length_map, PlaneTree.length_vertices]
              omega]
        rw [show (c.vertices.map (fun u => 0 :: u)).length +
            (((cs.take q).map PlaneTree.size).sum + 1) =
          ((c.vertices.map (fun u => 0 :: u)).length +
            ((cs.take q).map PlaneTree.size).sum) + 1 by omega]
        rw [List.getElem?_cons_succ]
        rw [List.getElem?_append_right (by simp)]
        have hblocks :
            (cs.mapIdx (fun i t => t.vertices.map (fun u => (i + 1) :: u))) =
            (cs.mapIdx (fun i t => t.vertices.map (fun u => i :: u))).map
              (List.map (List.modifyHead (· + 1))) := by
          apply List.ext_getElem (by simp)
          intro b hb₁ hb₂
          simp only [List.getElem_mapIdx, List.getElem_map, List.map_map, Function.comp_def]
          apply List.map_congr_left
          intro a ha
          cases a <;> rfl
        have hshift :
            (cs.mapIdx (fun i t => t.vertices.map (fun u => (i + 1) :: u))).flatten =
            ((cs.mapIdx (fun i t => t.vertices.map (fun u => i :: u))).flatten).map
              (List.modifyHead (· + 1)) := by
          rw [List.map_flatten, ← hblocks]
        simp only [Nat.add_sub_cancel_left]
        rw [hshift, List.getElem?_map]
        have ih' : (cs.mapIdx (fun i t => t.vertices.map (fun u => i :: u))).flatten[
            ((cs.take q).map PlaneTree.size).sum]? = some [q] := by
          simp only [PlaneTree.children_node] at ih
          rw [show 1 + ((cs.take q).map PlaneTree.size).sum =
            ((cs.take q).map PlaneTree.size).sum + 1 by omega] at ih
          simpa only [PlaneTree.vertices_node, PlaneTree.children_node,
            List.getElem?_cons_succ] using ih
        rw [ih']
        rfl

private theorem getElem?_fringe_child {t s c : PlaneTree} {u : List ℕ} {q : ℕ}
    (hs : t.fringe? u = some s) (hc : s.children[q]? = some c) :
    t.fringe? (u ++ [q]) = some c := by
  rw [PlaneTree.fringe?_append, hs, Option.bind_some]
  cases s with
  | node ts =>
    simp only [PlaneTree.children_node] at hc
    simp only [PlaneTree.fringe?_node_cons, hc, Option.bind_some, PlaneTree.fringe?_nil]

public theorem child_lookup {t s : PlaneTree} {u : List ℕ} {i j : ℕ}
    (hi : t.vertices[i]? = some u) (hs : t.fringe? u = some s) (hj : 1 ≤ j)
    (hjk : j ≤ s.rootDegree) :
    t.vertices[childIndex i s j]? = some (u ++ [j - 1]) := by
  let q := j - 1
  have hq : q < s.rootDegree := by omega
  have hp := PlaneTree.vertices_fringe_prefix hi hs
  have hlocal := getElem?_vertices_child s hq
  have hmap : (s.vertices.map (fun v => u ++ v))[1 +
      ((s.children.take q).map PlaneTree.size).sum]? = some (u ++ [q]) := by
    rw [List.getElem?_map, hlocal]
    rfl
  obtain ⟨rest, hrest⟩ := hp
  have hbound : 1 + ((s.children.take q).map PlaneTree.size).sum < s.vertices.length := by
    exact (List.getElem?_eq_some_iff.mp hlocal).1
  have hglobal : (t.vertices.drop i)[1 +
      ((s.children.take q).map PlaneTree.size).sum]? = some (u ++ [q]) := by
    rw [← hrest, List.getElem?_append_left (by simpa using hbound)]
    exact hmap
  rw [List.getElem?_drop] at hglobal
  simpa only [childIndex, Nat.add_assoc] using hglobal

public theorem parent_increment {t s : PlaneTree} {u : List ℕ} {i : ℕ}
    (hi : t.vertices[i]? = some u) (hs : t.fringe? u = some s) :
    t.increments[i]? = some ((s.rootDegree : ℤ) - 1) := by
  have hmap := congrArg (fun l => l[i]?)
    (PlaneTree.map_fringe?_vertices_rootDegree t)
  simp only [List.getElem?_map, hi, hs, Option.map_some] at hmap
  have hd : t.degrees[i]? = some s.rootDegree := by
    simpa using hmap.symm
  rw [PlaneTree.increments, List.getElem?_map, hd]
  rfl


/-- Two consecutive children are separated by the size of the first child's fringe. -/
private theorem childIndex_succ {s c : PlaneTree} {i r : ℕ} (hr : 1 ≤ r)
    (hc : s.children[r - 1]? = some c) :
    childIndex i s (r + 1) = childIndex i s r + c.size := by
  obtain ⟨hb, hget⟩ := List.getElem?_eq_some_iff.mp hc
  have ht : s.children.take r = s.children.take (r - 1) ++ [c] := by
    conv_lhs => rw [show r = r - 1 + 1 by omega]
    rw [List.take_succ_eq_append_getElem hb, hget]
  simp only [childIndex, Nat.add_sub_cancel, ht, List.map_append, List.map_singleton,
    List.sum_append, List.sum_singleton, Nat.add_assoc]

/-- Every child first attains its walk level at its own index. -/
public theorem child_level {t s : PlaneTree} {u : List ℕ} {j r : ℕ}
    (hj : t.vertices[j]? = some u) (hs : t.fringe? u = some s)
    (hr : 1 ≤ r) (hk : r ≤ s.rootDegree) :
    t.lukasiewicz (childIndex j s r) = t.lukasiewicz (j + 1) - (r - 1 : ℕ) ∧
      ∀ m, j + 1 ≤ m → m < childIndex j s r →
        t.lukasiewicz (j + 1) - (r - 1 : ℕ) < t.lukasiewicz m := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hz : r = 0
    · subst r
      simp [childIndex]
      omega
    have hr' : 1 ≤ r := by omega
    obtain ⟨he, hne⟩ := ih hr' (by omega)
    have hq : r - 1 < s.children.length := by
      change r + 1 ≤ s.children.length at hk
      omega
    let c := s.children[r - 1]
    have hc : s.children[r - 1]? = some c := List.getElem?_eq_getElem hq
    have hu := child_lookup hj hs hr' (show r ≤ s.rootDegree by omega)
    have hsc := getElem?_fringe_child hs hc
    rw [childIndex_succ hr' hc]
    refine ⟨?_, ?_⟩
    · rw [lukasiewicz_fringe_end hu hsc, he]
      push_cast
      omega
    · intro m hm hml
      rcases lt_or_ge m (childIndex j s r) with h | h
      · have hv := hne m hm h
        push_cast
        omega
      · have hv := lukasiewicz_ge_at_fringe hu hsc h hml
        rw [he] at hv
        push_cast
        omega

/-- Distinct child numbers follow the same order as their DFS indices. -/
public theorem childIndex_lt {t s : PlaneTree} {u : List ℕ} {j a b : ℕ}
    (hj : t.vertices[j]? = some u) (hs : t.fringe? u = some s)
    (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ s.rootDegree) :
    childIndex j s a < childIndex j s b := by
  have hjb : j + 1 ≤ childIndex j s b := by simp [childIndex]
  have ⟨he, hlt⟩ := child_level hj hs ha (hab.le.trans hb)
  obtain ⟨he', _⟩ := child_level hj hs (by omega) hb
  by_contra! h
  rcases h.lt_or_eq with h | h
  · have hh := hlt (childIndex j s b) hjb h
    rw [he'] at hh
    omega
  · rw [h, he] at he'
    omega

/-- Positive DFS indices are nonroot vertices. -/
public theorem nonroot_ne_nil {t : PlaneTree} {i : ℕ} {u : List ℕ}
    (hi : t.vertices[i]? = some u) (hi0 : 0 < i) : u ≠ [] := by
  intro hu
  have hzero : t.vertices[0]? = some [] := by cases t; simp
  have heq := (nodup_vertices t).eq_of_getElem?_eq
    (List.getElem?_eq_some_iff.mp hi).1 (hi.trans (hu ▸ hzero).symm)
  omega


end BGW.Laminations.SimplyGeneratedNoncrossingPartition
