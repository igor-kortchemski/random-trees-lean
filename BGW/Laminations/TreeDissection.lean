/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.CadlagApproximation
public import BGW.Combinatorics.Dissection.Basic
public import BGW.Tree.FringeWalk
public import BGW.Tree.Height
public import Mathlib.Topology.Sets.Compacts
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Probability.Notation
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import BGW.Laminations.CadlagAux
import BGW.Laminations.TreeDissectionBridgeAux

/-!
# Tree dissections

This module codes a finite plane tree by the face-successor chords of its dual dissection and
compares that coding with the symmetric level-successor coding. It also records the finite
Boltzmann weights associated with the resulting polygon dissections.
-/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open BGW BGW.Skorokhod BGW.Combinatorics.Dissection
open scoped ENNReal NNReal Topology BGW.Laminations

namespace BGW.Laminations

noncomputable section

/-- The DFS index occurring at position `j` around the face dual to vertex `u`. Positions
`1, ..., k` are the starts of the `k` children, position `k + 1` is the fringe end, and
position `k + 2` returns to the first child. Position zero is the vertex `u` itself; positions
above `k + 2` are totalized to the first child. Neither occurs in `treeChordRelation`. The
`Option.getD` fallback is inert when `u ∈ t.vertices`. -/
private def treeFaceIndex (t : PlaneTree) (u : List ℕ) (j : ℕ) : ℕ :=
  let s := (t.fringe? u).getD PlaneTree.leaf
  let k := s.children.length
  if j = 0 then t.vertices.idxOf u
  else if j ≤ k then
    t.vertices.idxOf u + 1 + ((s.children.take (j - 1)).map PlaneTree.size).sum
  else if j = k + 1 then t.vertices.idxOf u + s.size
  else t.vertices.idxOf u + 1

/-- The direct oriented [Kortchemski2014] face-successor relation of a plane tree. Each internal
vertex of
outdegree `k` contributes `k + 1` consecutive pairs. The one-vertex tree contributes nothing.
The body is not exposed because its arithmetic helper is private. -/
@[no_expose]
def treeChordRelation (t : PlaneTree) : Set (unitInterval × unitInterval) :=
  {p | ∃ u ∈ t.vertices, ∃ s : PlaneTree, t.fringe? u = some s ∧ 0 < s.rootDegree ∧
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ s.rootDegree + 1 ∧
      p = (excursionLeafTime t.increments (treeFaceIndex t u j),
        excursionLeafTime t.increments (treeFaceIndex t u (j + 1)))}

/-- Membership characterization of the public face-successor relation. For `1 ≤ j ≤ k + 1`,
`j ≤ k` gives a child start, `j = k + 1` the fringe end, and larger `j` the first child. -/
theorem mem_treeChordRelation {t : PlaneTree} {p : unitInterval × unitInterval} :
    p ∈ treeChordRelation t ↔
      ∃ u ∈ t.vertices, ∃ s : PlaneTree, t.fringe? u = some s ∧ 0 < s.rootDegree ∧
        ∃ j : ℕ, 1 ≤ j ∧ j ≤ s.rootDegree + 1 ∧
          let i := fun j =>
            if j ≤ s.rootDegree then
              t.vertices.idxOf u + 1 +
                ((s.children.take (j - 1)).map PlaneTree.size).sum
            else if j = s.rootDegree + 1 then t.vertices.idxOf u + s.size
            else t.vertices.idxOf u + 1
          p = (excursionLeafTime t.increments (i j),
            excursionLeafTime t.increments (i (j + 1))) := by
  constructor
  · rintro ⟨u, hu, s, hs, hk, j, hj, hjk, hp⟩
    refine ⟨u, hu, s, hs, hk, j, hj, hjk, ?_⟩
    dsimp only at hp ⊢
    simp only [treeFaceIndex, hs, Option.getD_some, ite_eq_right (show j ≠ 0 by omega),
      ite_eq_right (show j + 1 ≠ 0 by omega)] at hp
    convert hp using 1
    simp only [PlaneTree.rootDegree]
    rfl
  · rintro ⟨u, hu, s, hs, hk, j, hj, hjk, hp⟩
    refine ⟨u, hu, s, hs, hk, j, hj, hjk, ?_⟩
    dsimp only at hp ⊢
    simp only [treeFaceIndex, hs, Option.getD_some, ite_eq_right (show j ≠ 0 by omega),
      ite_eq_right (show j + 1 ≠ 0 by omega)]
    convert hp using 1
    simp only [PlaneTree.rootDegree]
    rfl

open Classical in
/-- The dissection coded directly by the face successors of a finite plane tree. The excluded
one-vertex source case is assigned the diameter `walkCompacts [-1]`; every other tree uses the
total compact coding of its direct face relation. -/
def treeDissection (t : PlaneTree) : NonemptyCompacts ClosedDisk :=
  if t = PlaneTree.leaf then walkCompacts [-1]
  else codedCompactsOfRelation (treeChordRelation t)

/-- The one-vertex dissection is the diameter coded by `[-1]`. -/
@[simp] theorem treeDissection_leaf : treeDissection PlaneTree.leaf = walkCompacts [-1] := by
  simp [treeDissection]

/-- Away from the one-vertex tree, dissection is the total coding of the direct face relation. -/
theorem treeDissection_of_ne {t : PlaneTree} (ht : t ≠ PlaneTree.leaf) :
    treeDissection t = codedCompactsOfRelation (treeChordRelation t) := by
  simp [treeDissection, ht]

private theorem prefix_ge_of_isLevelSuccessor {x : List ℤ} (hx : ∀ y ∈ x, -1 ≤ y)
    {l m j : ℕ} (hm : m ≤ x.length) (h : IsLevelSuccessor x l m)
    (hlj : l ≤ j) (hjm : j < m) :
    (x.take l).sum ≤ (x.take j).sum := by
  induction j, hlj using Nat.le_induction with
  | base => exact le_rfl
  | succ j hlj ih =>
    have hjlt : j < m := by omega
    have hjlen : j < x.length := by
      by_contra! hjlen
      omega
    have hge := ih hjlt
    rw [List.sum_take_succ x j hjlen]
    have hletter := hx x[j] (List.getElem_mem hjlen)
    by_cases heq : (x.take j).sum + x[j] = (x.take l).sum - 1
    · apply (h.2.2 (j + 1) (by omega) (by omega) ?_).elim
      rw [List.sum_take_succ x j hjlen]
      exact heq
    · omega

private theorem isLevelSuccessor_order_cases {x : List ℤ} (hx : ∀ y ∈ x, -1 ≤ y)
    {a b c d : ℕ} (hb : b ≤ x.length)
    (hd : d ≤ x.length) (hp : IsLevelSuccessor x a b) (hq : IsLevelSuccessor x c d) :
    b ≤ c ∨ d ≤ a ∨ (a ≤ c ∧ d ≤ b) ∨ (c ≤ a ∧ b ≤ d) := by
  by_cases hbc : b ≤ c
  · exact Or.inl hbc
  by_cases hda : d ≤ a
  · exact Or.inr (Or.inl hda)
  by_cases hac : a ≤ c
  · by_cases hdb : d ≤ b
    · exact Or.inr (Or.inr (Or.inl ⟨hac, hdb⟩))
    · exfalso
      have hcblt : c < b := by omega
      have hbdlt : b < d := by omega
      have h₁ := prefix_ge_of_isLevelSuccessor hx hb hp hac hcblt
      have h₂ := prefix_ge_of_isLevelSuccessor hx hd hq hcblt.le hbdlt
      have hend := hp.2.1
      omega
  · by_cases hbd : b ≤ d
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, hbd⟩))
    · exfalso
      have hcalt : c < a := by omega
      have hadlt : a < d := by omega
      have hdblt : d < b := by omega
      have h₁ := prefix_ge_of_isLevelSuccessor hx hd hq hcalt.le hadlt
      have h₂ := prefix_ge_of_isLevelSuccessor hx hb hp hadlt.le hdblt
      have hend := hq.2.1
      omega

private theorem chord_swap' (s t : unitInterval) : chord t s = chord s t := by
  unfold chord
  rw [segment_symm]

private theorem openChord_swap' (s t : unitInterval) : openChord t s = openChord s t := by
  unfold openChord
  rw [openSegment_symm]

private theorem nonCrossingPair_swap_left' (p q : unitInterval × unitInterval) :
    NonCrossingPair p.swap q ↔ NonCrossingPair p q := by
  unfold NonCrossingPair
  change chord p.2 p.1 = chord q.1 q.2 ∨ Disjoint (openChord p.2 p.1) _ ↔ _
  rw [chord_swap' p.1 p.2, openChord_swap' p.1 p.2]

private theorem nonCrossingPair_swap_right' (p q : unitInterval × unitInterval) :
    NonCrossingPair p q.swap ↔ NonCrossingPair p q := by
  unfold NonCrossingPair
  change chord p.1 p.2 = chord q.2 q.1 ∨ Disjoint _ (openChord q.2 q.1) ↔ _
  rw [chord_swap' q.1 q.2, openChord_swap' q.1 q.2]

/-- On every tree excursion word, the symmetric successor relation is noncrossing. -/
theorem nonCrossingFamily_walkChordRelation {x : List ℤ} (hx : IsTreeExcursion x) :
    NonCrossingFamily (walkChordRelation x) := by
  have hordered : ∀ {a b c d : ℕ}, a < b → c < d → b ≤ x.length → d ≤ x.length →
      IsLevelSuccessor x a b → IsLevelSuccessor x c d →
      NonCrossingPair
        (excursionLeafTime x a, excursionLeafTime x b)
        (excursionLeafTime x c, excursionLeafTime x d) := by
    intro a b c d hab hcd hb hd hp hq
    apply nonCrossingPair_of_ordered
    · apply Subtype.mk_lt_mk.mpr
      apply (div_lt_div_iff_of_pos_right (by positivity)).mpr
      exact_mod_cast excursionLeafCount_lt_of_isLevelSuccessor hx.1 hp
    · apply Subtype.mk_lt_mk.mpr
      apply (div_lt_div_iff_of_pos_right (by positivity)).mpr
      exact_mod_cast excursionLeafCount_lt_of_isLevelSuccessor hx.1 hq
    · rcases isLevelSuccessor_order_cases hx.1 hb hd hp hq with h | h | h | h
      · exact Or.inl (excursionLeafTime_mono x h)
      · exact Or.inr (Or.inl (excursionLeafTime_mono x h))
      · exact Or.inr (Or.inr (Or.inl ⟨excursionLeafTime_mono x h.1,
          excursionLeafTime_mono x h.2⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨excursionLeafTime_mono x h.1,
          excursionLeafTime_mono x h.2⟩))
  rintro p ⟨a, b, hab, hb, hp, rfl | rfl⟩ q ⟨c, d, hcd, hd, hq, rfl | rfl⟩
  · exact hordered hab hcd hb hd hp hq
  · exact (nonCrossingPair_swap_right' _ _).mp (hordered hab hcd hb hd hp hq)
  · exact (nonCrossingPair_swap_left' _ _).mp (hordered hab hcd hb hd hp hq)
  · exact (nonCrossingPair_swap_right' _ _).mp
      ((nonCrossingPair_swap_left' _ _).mp (hordered hab hcd hb hd hp hq))


private theorem isLevelSuccessor_fringe {t s : PlaneTree} {u : List ℕ} {i : ℕ}
    (hi : t.vertices[i]? = some u) (hs : t.fringe? u = some s) :
    IsLevelSuccessor t.increments i (i + s.size) := by
  refine ⟨Nat.le_add_right _ _, PlaneTree.lukasiewicz_fringe_end hi hs, ?_⟩
  intro j hij hjm heq
  have hge := PlaneTree.lukasiewicz_ge_at_fringe hi hs hij hjm
  change (t.increments.take j).sum = (t.increments.take i).sum - 1 at heq
  change (t.increments.take i).sum ≤ (t.increments.take j).sum at hge
  omega

private theorem eq_fringe_end_of_isLevelSuccessor {t s : PlaneTree} {u : List ℕ}
    {i m : ℕ} (hi : t.vertices[i]? = some u) (hs : t.fringe? u = some s)
    (h : IsLevelSuccessor t.increments i m) : m = i + s.size := by
  apply le_antisymm
  · by_contra! hm
    exact h.2.2 (i + s.size) (by omega) hm (PlaneTree.lukasiewicz_fringe_end hi hs)
  · by_contra! hm
    have hge := PlaneTree.lukasiewicz_ge_at_fringe hi hs h.1 hm
    have hend := h.2.1
    change (t.increments.take i).sum ≤ (t.increments.take m).sum at hge
    omega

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

private theorem getElem?_vertices_idxOf {t : PlaneTree} {u : List ℕ} (hu : u ∈ t.vertices) :
    t.vertices[t.vertices.idxOf u]? = some u :=
  List.getElem?_idxOf hu

private theorem getElem?_vertices_faceIndex {t s : PlaneTree} {u : List ℕ} {j : ℕ}
    (hu : u ∈ t.vertices) (hs : t.fringe? u = some s) (hj : 1 ≤ j)
    (hjk : j ≤ s.rootDegree) :
    t.vertices[treeFaceIndex t u j]? = some (u ++ [j - 1]) := by
  let i := t.vertices.idxOf u
  let q := j - 1
  have hq : q < s.rootDegree := by omega
  have hi : t.vertices[i]? = some u := getElem?_vertices_idxOf hu
  have hjk' : j ≤ s.children.length := by simpa only [PlaneTree.rootDegree] using hjk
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
  have hface : treeFaceIndex t u j = i +
      (1 + ((s.children.take q).map PlaneTree.size).sum) := by
    simp only [treeFaceIndex, hs, Option.getD_some, ite_eq_right (by omega : j ≠ 0),
      ite_eq_left hjk']
    dsimp only [i, q]
    omega
  change t.vertices[treeFaceIndex t u j]? = some (u ++ [q])
  rw [hface]
  exact hglobal

private theorem treeFaceIndex_succ_eq {t s c : PlaneTree} {u : List ℕ} {j : ℕ}
    (hs : t.fringe? u = some s) (hc : s.children[j - 1]? = some c) (hj : 1 ≤ j)
    (hjk : j ≤ s.rootDegree) :
    treeFaceIndex t u (j + 1) = treeFaceIndex t u j + c.size := by
  obtain ⟨hq, hget⟩ := List.getElem?_eq_some_iff.mp hc
  have hjk' : j ≤ s.children.length := by simpa only [PlaneTree.rootDegree] using hjk
  simp only [treeFaceIndex, hs, Option.getD_some, ite_eq_right (by omega : j ≠ 0),
    ite_eq_right (by omega : j + 1 ≠ 0), ite_eq_left hjk']
  by_cases hlast : j = s.children.length
  · subst j
    simp only [↓reduceIte, Nat.add_sub_cancel]
    cases s with
    | node ts =>
      simp only [PlaneTree.size_node, PlaneTree.children_node] at *
      simp only [Nat.not_succ_le_self, ↓reduceIte]
      have htake : ts.take ts.length = ts.take (ts.length - 1) ++ [c] := by
        calc
          ts.take ts.length = ts.take ((ts.length - 1) + 1) := by congr 1; omega
          _ = ts.take (ts.length - 1) ++ [ts[ts.length - 1]] :=
            List.take_succ_eq_append_getElem (by omega : ts.length - 1 < ts.length)
          _ = ts.take (ts.length - 1) ++ [c] := by rw [hget]
      have hsum : (ts.map PlaneTree.size).sum =
          ((ts.take (ts.length - 1)).map PlaneTree.size).sum + c.size := by
        calc
          (ts.map PlaneTree.size).sum = ((ts.take ts.length).map PlaneTree.size).sum := by
            rw [List.take_length]
          _ = ((ts.take (ts.length - 1) ++ [c]).map PlaneTree.size).sum := by rw [htake]
          _ = _ := by simp
      rw [hsum]
      omega
  · have hle : j + 1 ≤ s.children.length := by omega
    simp only [ite_eq_left hle, Nat.add_sub_cancel]
    have hjtake : s.children.take j = s.children.take (j - 1) ++ [c] := by
      rw [show j = (j - 1) + 1 by omega, List.take_succ_eq_append_getElem hq,
        Nat.add_sub_cancel, hget]
    rw [hjtake]
    simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    omega

private theorem excursionLeafTime_succ_of_ne {x : List ℤ} {i : ℕ} (hi : i < x.length)
    (hxi : x[i] ≠ -1) : excursionLeafTime x (i + 1) = excursionLeafTime x i := by
  apply Subtype.ext
  simp only [coe_excursionLeafTime, excursionLeafCount,
    List.take_succ_eq_append_getElem hi, List.count_append, List.count_singleton,
    beq_iff_eq, ite_eq_right hxi, add_zero]

private theorem getElem?_increments_idxOf {t s : PlaneTree} {u : List ℕ}
    (hu : u ∈ t.vertices) (hs : t.fringe? u = some s) :
    t.increments[t.vertices.idxOf u]? = some ((s.rootDegree : ℤ) - 1) := by
  have hi := getElem?_vertices_idxOf hu
  have hidx : t.vertices.idxOf u < t.size := by
    rw [← PlaneTree.length_vertices]
    exact List.idxOf_lt_length_iff.mpr hu
  have hmap := congrArg (fun l => l[t.vertices.idxOf u]?)
    (PlaneTree.map_fringe?_vertices_rootDegree t)
  simp only [List.getElem?_map, hi, hs, Option.map_some] at hmap
  have hd : t.degrees[t.vertices.idxOf u]? = some s.rootDegree := by
    simpa using hmap.symm
  rw [PlaneTree.increments, List.getElem?_map, hd]
  rfl

private theorem closing_mem_walkChordRelation {t s : PlaneTree} {u : List ℕ}
    (hu : u ∈ t.vertices) (hs : t.fringe? u = some s) (hk : 0 < s.rootDegree) :
    (excursionLeafTime t.increments (t.vertices.idxOf u + s.size),
      excursionLeafTime t.increments (t.vertices.idxOf u + 1)) ∈
      walkChordRelation t.increments := by
  let i := t.vertices.idxOf u
  have hi : t.vertices[i]? = some u := getElem?_vertices_idxOf hu
  have hidx : i < t.increments.length := by
    rw [PlaneTree.length_increments, ← PlaneTree.length_vertices]
    exact List.idxOf_lt_length_iff.mpr hu
  have hend : i + s.size ≤ t.increments.length := by
    simpa only [PlaneTree.length_increments] using PlaneTree.fringe_end_le_size hi hs
  have hinc : t.increments[i] ≠ -1 := by
    have hget := getElem?_increments_idxOf hu hs
    have heq := Option.some.inj ((List.getElem?_eq_getElem hidx).symm.trans hget)
    rw [heq]
    omega
  refine ⟨i, i + s.size, ?_, hend, isLevelSuccessor_fringe hi hs, Or.inr ?_⟩
  · have hsize : 0 < s.size := PlaneTree.size_pos s
    omega
  · rw [excursionLeafTime_succ_of_ne hidx hinc]


private theorem child_mem_walkChordRelation {t s : PlaneTree} {u : List ℕ} {j : ℕ}
    (hu : u ∈ t.vertices) (hs : t.fringe? u = some s) (hj : 1 ≤ j)
    (hjk : j ≤ s.rootDegree) :
    (excursionLeafTime t.increments (treeFaceIndex t u j),
      excursionLeafTime t.increments (treeFaceIndex t u (j + 1))) ∈
      walkChordRelation t.increments := by
  have hq : j - 1 < s.children.length := by
    simpa only [PlaneTree.rootDegree] using (show j - 1 < s.rootDegree by omega)
  let c := s.children[j - 1]
  have hc : s.children[j - 1]? = some c := List.getElem?_eq_getElem hq
  have hi := getElem?_vertices_faceIndex hu hs hj hjk
  have hsc := getElem?_fringe_child hs hc
  have hstart : treeFaceIndex t u j + c.size ≤ t.increments.length := by
    simpa only [PlaneTree.length_increments] using PlaneTree.fringe_end_le_size hi hsc
  rw [treeFaceIndex_succ_eq hs hc hj hjk]
  exact ⟨treeFaceIndex t u j, treeFaceIndex t u j + c.size,
    by have := PlaneTree.size_pos c; omega, hstart, isLevelSuccessor_fringe hi hsc, Or.inl rfl⟩

private theorem treeFaceIndex_closing {t s : PlaneTree} {u : List ℕ}
    (hs : t.fringe? u = some s) :
    treeFaceIndex t u (s.rootDegree + 1) = t.vertices.idxOf u + s.size := by
  change treeFaceIndex t u (s.children.length + 1) = _
  simp only [treeFaceIndex, hs, Option.getD_some,
    ite_eq_right (by omega : s.children.length + 1 ≠ 0),
    ite_eq_right (by omega : ¬s.children.length + 1 ≤ s.children.length), ite_true]

private theorem treeFaceIndex_closing_next {t s : PlaneTree} {u : List ℕ}
    (hs : t.fringe? u = some s) :
    treeFaceIndex t u (s.rootDegree + 1 + 1) = t.vertices.idxOf u + 1 := by
  change treeFaceIndex t u (s.children.length + 1 + 1) = _
  simp only [treeFaceIndex, hs, Option.getD_some,
    ite_eq_right (by omega : s.children.length + 1 + 1 ≠ 0),
    ite_eq_right (by omega : ¬s.children.length + 1 + 1 ≤ s.children.length),
    ite_eq_right (by omega : s.children.length + 1 + 1 ≠ s.children.length + 1)]

private theorem closing_mem_treeChordRelation {t s : PlaneTree} {u : List ℕ}
    (hu : u ∈ t.vertices) (hs : t.fringe? u = some s) (hk : 0 < s.rootDegree) :
    (excursionLeafTime t.increments (t.vertices.idxOf u + s.size),
      excursionLeafTime t.increments (t.vertices.idxOf u + 1)) ∈ treeChordRelation t := by
  refine ⟨u, hu, s, hs, hk, s.rootDegree + 1, by omega, by omega, ?_⟩
  rw [treeFaceIndex_closing hs, treeFaceIndex_closing_next hs]

private theorem treeChordRelation_subset_walkChordRelation (t : PlaneTree) :
    treeChordRelation t ⊆ walkChordRelation t.increments := by
  rintro p ⟨u, hu, s, hs, hk, j, hj, hjk, rfl⟩
  by_cases hjle : j ≤ s.rootDegree
  · exact child_mem_walkChordRelation hu hs hj hjle
  · have hjeq : j = s.rootDegree + 1 := by omega
    subst j
    rw [treeFaceIndex_closing hs, treeFaceIndex_closing_next hs]
    exact closing_mem_walkChordRelation hu hs hk

private theorem excursionLeafTime_idxOf_succ_eq {t s : PlaneTree} {u : List ℕ}
    (hu : u ∈ t.vertices) (hs : t.fringe? u = some s) (hk : 0 < s.rootDegree) :
    excursionLeafTime t.increments (t.vertices.idxOf u + 1) =
      excursionLeafTime t.increments (t.vertices.idxOf u) := by
  have hidx : t.vertices.idxOf u < t.increments.length := by
    rw [PlaneTree.length_increments, ← PlaneTree.length_vertices]
    exact List.idxOf_lt_length_iff.mpr hu
  have hget := getElem?_increments_idxOf hu hs
  have heq := Option.some.inj ((List.getElem?_eq_getElem hidx).symm.trans hget)
  apply excursionLeafTime_succ_of_ne hidx
  rw [heq]
  omega

private theorem exists_treeChord_chord_eq_of_walk {t : PlaneTree} (ht : t ≠ PlaneTree.leaf)
    {p : unitInterval × unitInterval} (hp : p ∈ walkChordRelation t.increments) :
    ∃ q ∈ treeChordRelation t, chord p.1 p.2 = chord q.1 q.2 := by
  obtain ⟨l, m, hlm, hm, hsucc, hp⟩ := hp
  have hlt : l < t.vertices.length := by
    rw [PlaneTree.length_vertices, ← PlaneTree.length_increments]
    omega
  let u := t.vertices[l]
  have hi : t.vertices[l]? = some u := List.getElem?_eq_getElem hlt
  have hu : u ∈ t.vertices := List.getElem_mem hlt
  obtain ⟨s, hs⟩ := (PlaneTree.mem_vertices_iff t u).mp hu
  have hidx : t.vertices.idxOf u = l := (PlaneTree.nodup_vertices t).idxOf_getElem l hlt
  have hmEq := eq_fringe_end_of_isLevelSuccessor hi hs hsucc
  subst m
  by_cases hk : 0 < s.rootDegree
  · have hclose := closing_mem_treeChordRelation hu hs hk
    rw [hidx] at hclose
    have htime := excursionLeafTime_idxOf_succ_eq hu hs hk
    rw [hidx] at htime
    rcases hp with rfl | rfl
    · refine ⟨_, hclose, ?_⟩
      dsimp only
      rw [chord_swap', htime]
    · refine ⟨_, hclose, ?_⟩
      dsimp only
      rw [htime]
  · have hk0 : s.rootDegree = 0 := Nat.eq_zero_of_not_pos hk
    have huNE : u ≠ [] := by
      intro hu0
      have hs0 : t.fringe? [] = some s := hu0 ▸ hs
      have hst : s = t := by simpa using hs0.symm
      subst s
      cases t with
      | node ts =>
        have hts : ts = [] := by
          apply List.length_eq_zero_iff.mp
          simpa only [PlaneTree.rootDegree_node] using hk0
        subst ts
        exact ht rfl
    rcases List.eq_nil_or_concat u with hnil | ⟨v, q, huq⟩
    · exact (huNE hnil).elim
    · rw [List.concat_eq_append] at huq
      rw [huq] at hu hs hi
      have hvIs : t.IsVertex v := PlaneTree.IsVertex.prefix (v := [q])
        ((PlaneTree.mem_vertices_iff t (v ++ [q])).mp hu)
      obtain ⟨r, hr⟩ := hvIs
      have hv : v ∈ t.vertices := (PlaneTree.mem_vertices_iff t v).mpr ⟨r, hr⟩
      have hqr : q < r.rootDegree :=
        (PlaneTree.isVertex_append_singleton_iff hr q).mp
          ((PlaneTree.mem_vertices_iff t (v ++ [q])).mp hu)
      have hc : r.children[q]? = some s := by
        rw [PlaneTree.fringe?_append, hr, Option.bind_some] at hs
        cases r with
        | node ts =>
          simp only [PlaneTree.children_node]
          rw [PlaneTree.fringe?_node_cons] at hs
          simpa using hs
      have hchild := getElem?_vertices_faceIndex hv hr (j := q + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at hchild
      have hface : treeFaceIndex t v (q + 1) = l := by
        apply (PlaneTree.nodup_vertices t).eq_of_getElem?_eq
          (List.getElem?_eq_some_iff.mp hchild).1
        rw [hchild, hi]
      have hnext := treeFaceIndex_succ_eq hr hc (j := q + 1) (by omega) (by omega)
      rw [hface] at hnext
      have hmem : (excursionLeafTime t.increments l,
          excursionLeafTime t.increments (l + s.size)) ∈ treeChordRelation t := by
        refine ⟨v, hv, r, hr, by omega, q + 1, by omega, by omega, ?_⟩
        rw [hface, hnext]
      rcases hp with rfl | rfl
      · exact ⟨_, hmem, rfl⟩
      · refine ⟨_, hmem, ?_⟩
        exact chord_swap' _ _

private theorem codedSet_walkChordRelation_eq (t : PlaneTree) (ht : t ≠ PlaneTree.leaf) :
    codedSet (walkChordRelation t.increments) = codedSet (treeChordRelation t) := by
  apply Set.Subset.antisymm
  · rintro z (hz | hz)
    · exact Or.inl hz
    · simp only [Set.mem_iUnion] at hz ⊢
      obtain ⟨p, hp, hz⟩ := hz
      obtain ⟨q, hq, heq⟩ := exists_treeChord_chord_eq_of_walk ht hp
      apply Or.inr
      exact Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨hq, heq ▸ hz⟩⟩
  · rintro z (hz | hz)
    · exact Or.inl hz
    · simp only [Set.mem_iUnion] at hz ⊢
      obtain ⟨p, hp, hz⟩ := hz
      apply Or.inr
      exact Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr
        ⟨treeChordRelation_subset_walkChordRelation t hp, hz⟩⟩

/-- Tree form of successor-relation noncrossing, without a no-unary restriction. -/
theorem nonCrossingFamily_walkChordRelation_increments (t : PlaneTree) :
    NonCrossingFamily (walkChordRelation t.increments) := by
  exact nonCrossingFamily_walkChordRelation (PlaneTree.isTreeExcursion_increments t)


/-- The oriented direct face construction and symmetric successor construction agree on every
finite plane tree, including unary trees and the one-vertex fallback. -/
theorem walkCompacts_eq_treeDissection (t : PlaneTree) :
    walkCompacts t.increments = treeDissection t := by
  by_cases ht : t = PlaneTree.leaf
  · subst t
    rw [treeDissection_leaf]
    rfl
  · rw [treeDissection_of_ne ht]
    apply NonemptyCompacts.ext
    change closure (codedSet (walkChordRelation t.increments)) =
      closure (codedSet (treeChordRelation t))
    rw [codedSet_walkChordRelation_eq t ht]


/-- Direct tree dissection is measurable for the discrete σ-algebra on `PlaneTree` and the Borel
σ-algebra of the Hausdorff topology. The two local instances make this discrete export available
to the VM-clean home without importing the Brownian module. -/
theorem measurable_treeDissection :
    letI : MeasurableSpace PlaneTree := ⊤
    letI : MeasurableSpace (NonemptyCompacts ClosedDisk) := borel _
    Measurable treeDissection := by
  exact @Measurable.of_discrete PlaneTree (NonemptyCompacts ClosedDisk) ⊤ (borel _)
    inferInstance treeDissection


/-- The product over internal vertices of `μ k`, with outdegree `k` giving face degree `k + 1`.
Leaf factors are excluded; this is a face weight only on genuine no-unary polygon fibres. -/
def treeFaceWeight (μ : PMF ℕ) (t : PlaneTree) : ℝ≥0∞ :=
  ((t.degrees.filter (fun k => 0 < k)).map (fun k => μ k)).prod

private theorem list_prod_eq_zero_factor {μ : PMF ℕ} (l : List ℕ) :
    (l.map (fun k => μ k)).prod = μ 0 ^ l.count 0 *
      ((l.filter (fun k => 0 < k)).map (fun k => μ k)).prod := by
  induction l with
  | nil => simp
  | cons k l ih =>
    by_cases hk : k = 0
    · subst k
      simp [ih, pow_succ, mul_assoc, mul_comm]
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
      simp [hk, hkpos, ih, mul_left_comm]

/-- Separating the `n` leaf factors from a tree's degree-product weight leaves exactly its product
of face weights. No criticality or no-unary hypothesis is needed for this algebraic identity. -/
theorem weight_eq_leafFactor_mul_treeFaceWeight {μ : PMF ℕ} {t : PlaneTree} {n : ℕ}
    (hn : t.degreeCount 0 = n) :
    PlaneTree.weight (fun k => μ k) t = μ 0 ^ n * treeFaceWeight μ t := by
  rw [← hn]
  exact list_prod_eq_zero_factor t.degrees

/-- The clockwise time of polygon vertex `i` on the `(n + 1)`-gon. -/
def polygonVertexTime {n : ℕ} (i : Fin (n + 1)) : unitInterval :=
  ⟨(i.val : ℝ) / (n + 1), by positivity, by
    apply (div_le_one (by positivity)).mpr
    exact_mod_cast i.is_le.trans (Nat.le_succ n)⟩

/-- The geometric chord relation of a polygon dissection, including every polygon side through
`IsEdge` as well as its selected diagonals. This definition is independent of tree coding. -/
def polygonDissectionRelation {n : ℕ} (D : PolygonDissection n) :
    Set (unitInterval × unitInterval) :=
  {p | ∃ i j : Fin (n + 1), IsEdge D s(i, j) ∧
    p = (polygonVertexTime i, polygonVertexTime j)}

/-- The compact realization of an independently defined polygon dissection, geometrically for
`2 ≤ n`; smaller indices retain the formal one- and two-vertex clock conventions. -/
def polygonDissectionCompact {n : ℕ} (D : PolygonDissection n) :
    NonemptyCompacts ClosedDisk :=
  codedCompactsOfRelation (polygonDissectionRelation D)

/-- Source face-weight product for `2 ≤ n`; smaller indices use the same formal conventions. -/
def polygonBoltzmannWeight (μ : PMF ℕ) {n : ℕ} (D : PolygonDissection n) : ℝ≥0∞ :=
  ∏ F ∈ faces D, μ (faceDegree F - 1)

/-- Source normalizer for `2 ≤ n`, with the same formal smaller-index conventions. -/
def polygonBoltzmannNormalizer (μ : PMF ℕ) (n : ℕ) : ℝ≥0∞ :=
  ∑ D : PolygonDissection n, polygonBoltzmannWeight μ D

/-- The Boltzmann weight `π(K)` of a compact dissection in the `n`-leaf coding range. For
`n ≥ 2`, the fibre has exactly one no-unary tree preimage by
`treeDissection_injective_on_noUnary_leaf_fibre`; its weight may be zero, as for the three-leaf
star under fair binary offspring. Outside that range it is zero. -/
def dissectionBoltzmannWeight (μ : PMF ℕ) (n : ℕ)
    (K : NonemptyCompacts ClosedDisk) : ℝ≥0∞ :=
  ∑' t : {t : PlaneTree // 0 ∉ t.increments ∧
    t.degreeCount 0 = n ∧ treeDissection t = K}, treeFaceWeight μ t.1

/-- The dissection normalizer `Z_n`, summed over all compact codings; terms outside the `n`-leaf
no-unary coding range vanish by definition. -/
def dissectionBoltzmannNormalizer (μ : PMF ℕ) (n : ℕ) : ℝ≥0∞ :=
  ∑' K : NonemptyCompacts ClosedDisk, dissectionBoltzmannWeight μ n K

private theorem leafCount_eq_degreeCount (t : PlaneTree) :
    t.increments.count (-1) = t.degreeCount 0 := by
  have h := List.count_map_of_injective t.degrees (fun d : ℕ => (d : ℤ) - 1)
    (by intro x y hxy; dsimp at hxy; omega) 0
  simpa [PlaneTree.degreeCount, PlaneTree.increments] using h

private theorem leafTime_lt_one (w : List ℤ) (i : ℕ) :
    (excursionLeafTime w i : ℝ) < 1 := by
  rw [coe_excursionLeafTime, div_lt_one (by positivity)]
  have h : excursionLeafCount w i ≤ w.count (-1) :=
    (List.take_sublist i w).count_le (-1)
  have hreal : (excursionLeafCount w i : ℝ) ≤ w.count (-1) := by exact_mod_cast h
  linarith

private theorem leafTime_eq_iff {w v : List ℤ} {i j : ℕ}
    (h : w.count (-1) = v.count (-1)) :
    excursionLeafTime w i = excursionLeafTime v j ↔
      excursionLeafCount w i = excursionLeafCount v j := by
  rw [Subtype.ext_iff, coe_excursionLeafTime, coe_excursionLeafTime, h]
  constructor
  · intro he
    have hc := (div_left_inj' (by positivity : (v.count (-1) : ℝ) + 1 ≠ 0)).mp he
    exact_mod_cast hc
  · intro he
    rw [he]

private theorem leafInterval_of_walk {t : PlaneTree} {i j : ℕ}
    (h : IsLevelSuccessor t.increments i j) (hj : j ≤ t.increments.length) :
    (excursionLeafCount t.increments i, excursionLeafCount t.increments j) ∈
      ConditionedDissection.leafIntervals t.increments := by
  have hi : i < t.vertices.length := by
    have he := h.2.1
    rw [PlaneTree.length_vertices, ← PlaneTree.length_increments]
    have hil := h.1
    by_contra! hnot
    have hij : i = j := by omega
    rw [hij] at he
    omega
  let u := t.vertices[i]
  have hidx : t.vertices[i]? = some u := List.getElem?_eq_getElem hi
  obtain ⟨s, hs⟩ := (t.mem_vertices_iff u).mp (List.getElem_mem hi)
  obtain ⟨v, hv⟩ := PlaneTree.increments_fringe_prefix hidx hs
  have hword : t.increments = t.increments.take i ++ s.increments ++ v := by
    rw [List.append_assoc, hv, List.take_append_drop]
  refine ⟨t.increments.take i, s, v, hword, Prod.ext rfl ?_⟩
  have hisz : j - i = s.increments.length := by
    rw [eq_fringe_end_of_isLevelSuccessor hidx hs h, PlaneTree.length_increments]
    omega
  dsimp only [excursionLeafCount, Prod.snd]
  rw [show j = i + (j - i) by have := h.1; omega, List.take_add, ← hv,
    hisz, List.take_append_length, List.count_append]

private theorem leafInterval_to_walk {t : PlaneTree} {p : ℕ × ℕ}
    (hp : p ∈ ConditionedDissection.leafIntervals t.increments) :
    ∃ i j, i < j ∧ j ≤ t.increments.length ∧ IsLevelSuccessor t.increments i j ∧
      p = (excursionLeafCount t.increments i, excursionLeafCount t.increments j) := by
  obtain ⟨u, s, v, hw, rfl⟩ := hp
  rw [hw]
  let i := u.length
  let j := u.length + s.increments.length
  have htake (r : ℕ) (hr : r ≤ s.increments.length) :
      (u ++ s.increments ++ v).take (i + r) = u ++ s.increments.take r := by
    rw [List.append_assoc, List.take_append]
    have hi' : u.length ≤ i + r := by dsimp [i]; omega
    have hr' : i + r - u.length = r := by dsimp [i]; omega
    rw [List.take_of_length_le hi', hr', List.take_append_of_le_length hr]
  have hi : (u ++ s.increments ++ v).take i = u := by simpa using htake 0 (by omega)
  have hj : (u ++ s.increments ++ v).take j = u ++ s.increments := by
    simpa only [List.take_length] using htake s.increments.length le_rfl
  have hpos : 0 < s.increments.length := by simpa using s.size_pos
  have hij : i < j := by dsimp [j, i]; omega
  refine ⟨i, j, hij, by simp [j], ⟨hij.le, ?_, ?_⟩, ?_⟩
  · rw [hi, hj, List.sum_append, s.sum_increments]
    omega
  · intro k hik hkj he
    have hk : k - i < s.increments.length := by dsimp [j] at hkj; omega
    have hge := s.sum_take_increments_nonneg hk
    rw [hi, show k = i + (k - i) by omega, htake _ hk.le, List.sum_append] at he
    omega
  · simp only [excursionLeafCount, hi, hj, List.count_append]

open ConditionedDissection in
private theorem leafIntervals_subset_of_coding_eq {t s : PlaneTree}
    (hcount : t.increments.count (-1) = s.increments.count (-1)) (ht : t ≠ PlaneTree.leaf)
    (h : treeDissection t = treeDissection s) :
    ConditionedDissection.leafIntervals t.increments ⊆
      ConditionedDissection.leafIntervals s.increments := by
  intro p hp
  obtain ⟨i, j, hij, hj, hsuc, hp⟩ := leafInterval_to_walk hp
  let a := excursionLeafTime t.increments i
  let b := excursionLeafTime t.increments j
  have hlt := excursionLeafCount_lt_of_isLevelSuccessor
    (fun _ hx => t.neg_one_le_increment hx) hsuc
  have hab : a ≠ b := fun he => hlt.ne ((leafTime_eq_iff rfl).mp he)
  have hinj : boundaryPoint a ≠ boundaryPoint b := fun he =>
    hab (boundaryPoint_injOn_lt_one (leafTime_lt_one _ _) (leafTime_lt_one _ _) he)
  have hw : (a, b) ∈ walkChordRelation t.increments := ⟨i, j, hij, hj, hsuc, Or.inl rfl⟩
  obtain ⟨q, hq, he⟩ := exists_treeChord_chord_eq_of_walk ht hw
  have hsub : chord a b ⊆ codedCompactsOfRelation (walkChordRelation s.increments) := by
    change chord a b ⊆ (walkCompacts s.increments : Set ClosedDisk)
    rw [he, walkCompacts_eq_treeDissection s, ← h, treeDissection_of_ne ht]
    intro z hz
    apply subset_closure
    exact Or.inr (Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨hq, hz⟩⟩)
  obtain ⟨r, hr, heq⟩ := exists_chord_eq_of_subset_codedCompactsOfRelation
    (finite_walkChordRelation s.increments) hinj hsub
  obtain ⟨l, m, _, hm, hsucc, hr⟩ := hr
  have heq' : chord a b = chord (excursionLeafTime s.increments l)
      (excursionLeafTime s.increments m) := by
    rcases hr with hr | hr
    · simpa only [hr] using heq
    · simpa only [hr, chord_swap' (excursionLeafTime s.increments l)] using heq
  have heps := endpoints_of_chord_eq (leafTime_lt_one _ _) (leafTime_lt_one _ _)
    (leafTime_lt_one _ _) (leafTime_lt_one _ _) hab heq'
  have hgood : a = excursionLeafTime s.increments l ∧ b = excursionLeafTime s.increments m := by
    rcases heps with heps | ⟨ha, hb⟩
    · exact heps
    · have hsl := excursionLeafCount_lt_of_isLevelSuccessor
        (fun _ hx => s.neg_one_le_increment hx) hsucc
      have h₁ := (leafTime_eq_iff hcount).mp ha
      have h₂ := (leafTime_eq_iff hcount).mp hb
      omega
  rw [hp, (leafTime_eq_iff hcount).mp hgood.1, (leafTime_eq_iff hcount).mp hgood.2]
  exact leafInterval_of_walk hsucc hm

/-- On no-unary trees with at least two leaves, the compact geometric coding determines the plane
tree uniquely. With `polygonDissectionCompact_injective` and the independent range equality
`treeDissection_range_eq_polygonDissectionCompact`, this gives the direct clockwise
polygon-dissection bijection used by Theorem 3.1. -/
theorem treeDissection_injective_on_noUnary_leaf_fibre {n : ℕ} (hn : 2 ≤ n) :
    InjOn treeDissection {t : PlaneTree | 0 ∉ t.increments ∧ t.degreeCount 0 = n} := by
  rintro t ⟨ht, htn⟩ s ⟨hs, hsn⟩ he
  have notLeaf (u : PlaneTree) (hu : u.degreeCount 0 = n) : u ≠ PlaneTree.leaf := by
    rintro rfl
    have hleaf : PlaneTree.leaf.degreeCount 0 = 1 := by decide
    omega
  have hc : t.increments.count (-1) = s.increments.count (-1) := by
    simpa only [leafCount_eq_degreeCount] using htn.trans hsn.symm
  exact ConditionedDissection.tree_eq_of_leafIntervals ht hs (Set.Subset.antisymm
    (leafIntervals_subset_of_coding_eq hc (notLeaf t htn) he)
    (leafIntervals_subset_of_coding_eq hc.symm (notLeaf s hsn) he.symm))

/-- On the coding range, the fibre sum defining `π(K)` reduces to the face-weight product of its
unique no-unary tree preimage. -/
theorem dissectionBoltzmannWeight_treeDissection {μ : PMF ℕ} {n : ℕ} (hn : 2 ≤ n)
    {t : PlaneTree} (ht : 0 ∉ t.increments) (hleaf : t.degreeCount 0 = n) :
    dissectionBoltzmannWeight μ n (treeDissection t) = treeFaceWeight μ t := by
  classical
  unfold dissectionBoltzmannWeight
  let x : {s : PlaneTree // 0 ∉ s.increments ∧
      s.degreeCount 0 = n ∧ treeDissection s = treeDissection t} := ⟨t, ht, hleaf, rfl⟩
  rw [tsum_eq_single x]
  intro y hy
  exact (hy (Subtype.ext (treeDissection_injective_on_noUnary_leaf_fibre hn
    ⟨y.2.1, y.2.2.1⟩ ⟨ht, hleaf⟩ y.2.2.2))).elim

open ConditionedDissection

private theorem leafTime_eq_polygonVertexTime {n : ℕ} {w : List ℤ} {i : ℕ}
    (hcount : w.count (-1) = n) {k : Fin (n + 1)} (he : excursionLeafCount w i = k.val) :
    excursionLeafTime w i = polygonVertexTime k := by
  apply Subtype.ext
  rw [coe_excursionLeafTime, hcount, he]
  rfl

private theorem coding_eq_of_leafIntervals {n : ℕ} (hn : 2 ≤ n)
    {t : PlaneTree} (ht : t.increments.count (-1) = n) {D : PolygonDissection n}
    (he : leafIntervals t.increments = polygonIntervals D) :
    treeDissection t = polygonDissectionCompact D := by
  rw [← walkCompacts_eq_treeDissection]
  apply congrArg codedCompactsOfRelation
  ext p
  constructor
  · rintro ⟨i, j, _, hj, hsucc, hp⟩
    have hm := leafInterval_of_walk hsucc hj
    rw [he] at hm
    obtain ⟨a, b, _, hab, hab'⟩ := hm
    have ha := leafTime_eq_polygonVertexTime ht (congrArg Prod.fst hab')
    have hb := leafTime_eq_polygonVertexTime ht (congrArg Prod.snd hab')
    rcases hp with rfl | rfl
    · exact ⟨a, b, hab, Prod.ext ha hb⟩
    · exact ⟨b, a, by simpa only [Sym2.eq_swap] using hab, Prod.ext hb ha⟩
  · rintro ⟨a, b, hab, rfl⟩
    have lift {u v : Fin (n + 1)} (huv : u < v) (hedge : IsEdge D s(u, v)) :
        ∃ i j, i < j ∧ j ≤ t.increments.length ∧ IsLevelSuccessor t.increments i j ∧
          excursionLeafTime t.increments i = polygonVertexTime u ∧
          excursionLeafTime t.increments j = polygonVertexTime v := by
      have hmem : (u.val, v.val) ∈ leafIntervals t.increments :=
        he ▸ (show (u.val, v.val) ∈ polygonIntervals D from ⟨u, v, huv, hedge, rfl⟩)
      obtain ⟨i, j, hij, hj, hs, hp⟩ := leafInterval_to_walk hmem
      exact ⟨i, j, hij, hj, hs, leafTime_eq_polygonVertexTime ht (congrArg Prod.fst hp).symm,
        leafTime_eq_polygonVertexTime ht (congrArg Prod.snd hp).symm⟩
    rcases lt_or_gt_of_ne (edge_ne hn hab) with h | h
    · obtain ⟨i, j, hij, hj, hs, hi', hj'⟩ := lift h hab
      exact ⟨i, j, hij, hj, hs, Or.inl (Prod.ext hi'.symm hj'.symm)⟩
    · obtain ⟨i, j, hij, hj, hs, hi', hj'⟩ := lift h (by simpa only [Sym2.eq_swap] using hab)
      exact ⟨i, j, hij, hj, hs, Or.inr (Prod.ext hj'.symm hi'.symm)⟩

private theorem tree_intervals_nonCrossing (t : PlaneTree)
    (w x y z : ℕ) (hwx : w < x) (hxy : x < y) (hyz : y < z)
    (hp : (w, y) ∈ leafIntervals t.increments)
    (hq : (x, z) ∈ leafIntervals t.increments) : False := by
  obtain ⟨i, j, _, hj, hs, hp⟩ := leafInterval_to_walk hp
  obtain ⟨k, l, _, hl, hs', hq⟩ := leafInterval_to_walk hq
  have hw : w = excursionLeafCount t.increments i := congrArg Prod.fst hp
  have hy : y = excursionLeafCount t.increments j := congrArg Prod.snd hp
  have hx : x = excursionLeafCount t.increments k := congrArg Prod.fst hq
  have hz : z = excursionLeafCount t.increments l := congrArg Prod.snd hq
  have hmono := excursionLeafCount_mono t.increments
  rcases isLevelSuccessor_order_cases (fun _ hx => t.neg_one_le_increment hx) hj hl hs hs' with
    h | h | h | h
  · have hle := hmono h
    omega
  · have hle := hmono h
    omega
  · have hle := hmono h.2
    omega
  · have hle := hmono h.1
    omega

private theorem exists_polygon_of_tree_coding {n : ℕ} (hn : 2 ≤ n)
    {t : PlaneTree} (hleaf : t.degreeCount 0 = n) :
    ∃ D : PolygonDissection n, polygonDissectionCompact D = treeDissection t := by
  have hc := (leafCount_eq_degreeCount t).trans hleaf
  obtain ⟨D, he⟩ := exists_polygon_of_intervals (n := n) (leafIntervals t.increments)
    (fun p hp => ⟨(interval_bounds hp).1, (interval_bounds hp).2.trans_eq hc⟩)
    (fun _ hi => unit_interval (hi.trans_eq hc.symm)) (hc ▸ root_interval t)
    (tree_intervals_nonCrossing t)
  exact ⟨D, (coding_eq_of_leafIntervals hn hc he.symm).symm⟩

private theorem interval_tree_for_polygon {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n) :
    ∃ t : PlaneTree, 0 ∉ t.increments ∧ t.increments.count (-1) = n ∧
      leafIntervals t.increments = polygonIntervals D :=
  exists_tree_of_leafIntervals (polygonIntervals D) (by omega)
    (fun _ => polygonIntervals_bounds) (fun _ => polygonIntervals_unit D)
    (polygonIntervals_root D (by omega)) polygonIntervals_nonCrossing

/-- The no-unary `n`-leaf tree coding range is exactly the compact realization range of all
polygon dissections of index `n`. Both directions use the direct face-successor coding. -/
theorem treeDissection_range_eq_polygonDissectionCompact {n : ℕ} (hn : 2 ≤ n) :
    treeDissection '' {t : PlaneTree | 0 ∉ t.increments ∧ t.degreeCount 0 = n} =
      polygonDissectionCompact '' (Set.univ : Set (PolygonDissection n)) := by
  ext K
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨D, hD⟩ := exists_polygon_of_tree_coding hn ht.2
    exact ⟨D, Set.mem_univ _, hD⟩
  · rintro ⟨D, _, rfl⟩
    obtain ⟨t, ht, hc, he⟩ := interval_tree_for_polygon hn D
    exact ⟨t, ⟨ht, (leafCount_eq_degreeCount t).symm.trans hc⟩,
      coding_eq_of_leafIntervals hn hc he⟩

/-- Every geometric dissection is coded by a no-unary `n`-leaf tree, with geometric face degrees
equal to one plus the corresponding tree outdegrees. This supplies source surjectivity directly,
without defining the tree range first and without using [CurienHaasKortchemski2015]'s planted dual.
-/
theorem polygonDissection_exists_treeDissection {n : ℕ} (hn : 2 ≤ n)
    (D : PolygonDissection n) :
    ∃ t : PlaneTree, 0 ∉ t.increments ∧ t.degreeCount 0 = n ∧
      treeDissection t = polygonDissectionCompact D ∧
      (t.degrees : Multiset ℕ) =
        (faces D).1.map (fun F => faceDegree F - 1) + Multiset.replicate n 0 := by
  obtain ⟨t, ht, hc, he⟩ := interval_tree_for_polygon hn D
  have hl := (leafCount_eq_degreeCount t).symm.trans hc
  exact ⟨t, ht, hl, coding_eq_of_leafIntervals hn hc he, degrees_of_leafIntervals hn ht hl he⟩

/-- Every coded no-unary tree has a geometric dissection whose face outdegree multiset, augmented
by one zero for each exterior leaf, is exactly the tree degree multiset. -/
theorem treeDissection_exists_polygonDissection {n : ℕ} (hn : 2 ≤ n)
    {t : PlaneTree} (ht : 0 ∉ t.increments) (hleaf : t.degreeCount 0 = n) :
    ∃ D : PolygonDissection n, polygonDissectionCompact D = treeDissection t ∧
      (t.degrees : Multiset ℕ) =
        (faces D).1.map (fun F => faceDegree F - 1) + Multiset.replicate n 0 := by
  obtain ⟨D, he⟩ := exists_polygon_of_tree_coding hn hleaf
  obtain ⟨s, hs, hls, hcode, hdeg⟩ := polygonDissection_exists_treeDissection hn D
  have h := treeDissection_injective_on_noUnary_leaf_fibre hn
    ⟨hs, hls⟩ ⟨ht, hleaf⟩ (hcode.trans he)
  exact ⟨D, he, h ▸ hdeg⟩

/-- On the geometric domain `2 ≤ n`, compact realization determines the polygon dissection. -/
theorem polygonDissectionCompact_injective {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (polygonDissectionCompact (n := n)) := by
  intro D E h
  obtain ⟨t, ht, hlt, he⟩ := interval_tree_for_polygon hn D
  obtain ⟨s, hs, hls, hf⟩ := interval_tree_for_polygon hn E
  have hcode := (coding_eq_of_leafIntervals hn hlt he).trans
    (h.trans (coding_eq_of_leafIntervals hn hls hf).symm)
  have heq := treeDissection_injective_on_noUnary_leaf_fibre hn
    ⟨ht, (leafCount_eq_degreeCount t).symm.trans hlt⟩
    ⟨hs, (leafCount_eq_degreeCount s).symm.trans hls⟩ hcode
  rw [heq] at he
  exact polygonIntervals_injective n (he.symm.trans hf)

/-- The compact fibre weight at a geometric dissection is its source face-weight product. The
face-degree correspondence identifies the weight and range injectivity identifies the fibre. -/
theorem dissectionBoltzmannWeight_polygonDissectionCompact {μ : PMF ℕ} {n : ℕ}
    (hn : 2 ≤ n) (D : PolygonDissection n) :
    dissectionBoltzmannWeight μ n (polygonDissectionCompact D) =
      polygonBoltzmannWeight μ D := by
  obtain ⟨t, ht, hleaf, he, hm⟩ := polygonDissection_exists_treeDissection hn D
  rw [← he, dissectionBoltzmannWeight_treeDissection hn ht hleaf]
  exact faceProduct_of_degree_multiset (fun k => μ k) hn hm

/-- The compact-coding normalizer equals the independently defined finite source normalizer. -/
theorem dissectionBoltzmannNormalizer_eq_polygonBoltzmannNormalizer {μ : PMF ℕ} {n : ℕ}
    (hn : 2 ≤ n) :
    dissectionBoltzmannNormalizer μ n = polygonBoltzmannNormalizer μ n := by
  classical
  rw [dissectionBoltzmannNormalizer, polygonBoltzmannNormalizer,
    tsum_eq_sum (s := (Finset.univ : Finset (PolygonDissection n)).image polygonDissectionCompact)]
  · rw [Finset.sum_image (fun _ _ _ _ h => polygonDissectionCompact_injective hn h)]
    exact Finset.sum_congr rfl (fun D _ => dissectionBoltzmannWeight_polygonDissectionCompact hn D)
  · intro K hK
    apply ENNReal.tsum_eq_zero.mpr
    intro t
    exfalso
    have ht : K ∈
        treeDissection '' {t : PlaneTree | 0 ∉ t.increments ∧ t.degreeCount 0 = n} :=
      ⟨t.1, ⟨t.2.1, t.2.2.1⟩, t.2.2.2⟩
    rw [treeDissection_range_eq_polygonDissectionCompact hn] at ht
    obtain ⟨D, _, he⟩ := ht
    exact hK (Finset.mem_image.mpr ⟨D, Finset.mem_univ _, he⟩)

end

end BGW.Laminations
