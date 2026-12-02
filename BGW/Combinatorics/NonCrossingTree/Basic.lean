/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.Dissection.Basic
public import BGW.Tree.Vertices
public import BGW.Tree.DFS
import all BGW.Combinatorics.NonCrossingTree.BasicAux
import all BGW.Combinatorics.NonCrossingTree.ClockAux
import all BGW.Combinatorics.NonCrossingTree.RecoveryAux
import all BGW.Tree.GraphRecoveryAux
import BGW.Tree.Height
import Mathlib.Data.List.GetD
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Noncrossing trees and the left-corner bijection

Embedded noncrossing trees on clockwise boundary labels, their decorated plane-tree shapes,
and the left-corner inverse.
-/

@[expose] public section

namespace BGW.Combinatorics.NonCrossingTree

open BGW BGW.Combinatorics.Dissection

noncomputable section

/-- Chords on at least one boundary label cross according to the dissection geometry. -/
def ChordCross {n : ℕ} : Sym2 (Fin n) → Sym2 (Fin n) → Prop :=
  match n with
  | 0 => fun _ _ => False
  | _ + 1 => fun e f => Dissection.Cross e f

/-- At successor size, chord crossing is exactly dissection crossing. -/
theorem chordCross_iff_cross {n : ℕ} {e f : Sym2 (Fin (n + 1))} :
    ChordCross e f ↔ Dissection.Cross e f := by
  rfl

/-- Chord crossing also has the strict-alternation characterization. -/
private theorem chordCross_iff_strictlyAlternating {n : ℕ} {e f : Sym2 (Fin (n + 1))} :
    ChordCross e f ↔ ∃ a b c d : Fin (n + 1), StrictlyAlternating a b c d ∧
      ((e = s(a,c) ∧ f = s(b,d)) ∨ (e = s(b,d) ∧ f = s(a,c))) := by
  exact Dissection.cross_iff_strictlyAlternating

/-- The simple graph whose edges are the nonloop members of a finite chord set. -/
def chordGraph {n : ℕ} (edges : Finset (Sym2 (Fin n))) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (↑edges : Set (Sym2 (Fin n)))

/-- A tree drawn by noncrossing straight chords on `n` clockwise boundary labels. -/
structure NoncrossingTree (n : ℕ) where
  /-- The chords of the tree, as unordered pairs of boundary labels. -/
  edges : Finset (Sym2 (Fin n))
  noLoops : ∀ e ∈ edges, ¬e.IsDiag
  isTree : (chordGraph edges).IsTree
  noncrossing : ∀ e ∈ edges, ∀ f ∈ edges, ¬ChordCross e f

/-- Embedded noncrossing trees are determined by their edge sets. -/
@[ext] theorem NoncrossingTree.ext {n : ℕ} {θ θ' : NoncrossingTree n}
    (h : θ.edges = θ'.edges) : θ = θ' := by
  cases θ
  cases θ'
  cases h
  rfl

/-- The finite type of embedded noncrossing trees on `n` labels. -/
noncomputable instance noncrossingTreeFintype (n : ℕ) : Fintype (NoncrossingTree n) := by
  classical
  refine Fintype.ofInjective (fun θ : NoncrossingTree n => θ.edges) ?_
  intro s t h
  exact NoncrossingTree.ext h

/-- Left-corner labels on the length-`n` prefix of the DFS vertex list, bounded by the
corresponding child counts in the DFS degree list, with zero used beyond that list.
The root label is zero and therefore carries no information. -/
def LeftCornerLabels (t : PlaneTree) (n : ℕ) : Type :=
  {l : Fin n → ℕ // (∀ i, l i ≤ t.degrees.getD i.1 0) ∧
    ∀ h : 0 < n, l ⟨0, h⟩ = 0}

/-- A sized plane tree decorated by its nonroot left-corner labels. -/
def DecoratedPlaneTree (n : ℕ) : Type :=
  Σ t : {t : PlaneTree // t.size = n}, LeftCornerLabels t.1 n

/-- The depth-first address at a boundary index, with a totalized fallback. -/
def vertexAddress {n : ℕ} (D : DecoratedPlaneTree n) (i : Fin n) : List ℕ :=
  D.1.1.vertices.getD i.1 []

/-- The left-corner label at an address, using its depth-first index; a nonvertex has label zero. -/
def leftCornerAtAddress {n : ℕ} (D : DecoratedPlaneTree n) (u : List ℕ) : ℕ :=
  (List.ofFn D.2.1).getD (D.1.1.vertices.idxOf u) 0

/-- The number of qualifying prefixes on the root-to-`u` path that are folded before their
parent. On vertex addresses, this counts the left-corner folds along the root-to-vertex path. -/
def foldedBefore {n : ℕ} (D : DecoratedPlaneTree n) (u : List ℕ) : ℕ :=
  (u.inits.filter fun v => 2 ≤ v.length ∧
    v.getLast?.getD 0 + 1 ≤ leftCornerAtAddress D v.dropLast).length

/-- Sum of the sizes of the child subtrees to the left of vertex `i`. -/
def leftSubtreeSize {n : ℕ} (D : DecoratedPlaneTree n) (i : Fin n) : ℕ :=
  ((((D.1.1.fringe? (vertexAddress D i)).getD PlaneTree.leaf).children.take
    (D.2.1 i)).map PlaneTree.size).sum

private theorem getElem?_vertexAddress {n : ℕ} (D : DecoratedPlaneTree n) (i : Fin n) :
    D.1.1.vertices[i.1]? = some (vertexAddress D i) := by
  have hi : i.1 < D.1.1.vertices.length := by
    rw [PlaneTree.length_vertices, D.1.2]
    exact i.2
  rw [List.getElem?_eq_getElem, vertexAddress, List.getD_eq_getElem _ _ hi]

private theorem fringe_vertexAddress {n : ℕ} (D : DecoratedPlaneTree n) (i : Fin n) :
    ∃ s : PlaneTree, D.1.1.fringe? (vertexAddress D i) = some s := by
  apply (PlaneTree.mem_vertices_iff D.1.1 (vertexAddress D i)).mp
  exact List.mem_of_getElem? (getElem?_vertexAddress D i)

private theorem leftCornerAtAddress_vertexAddress {n : ℕ} (D : DecoratedPlaneTree n)
    (i : Fin n) : leftCornerAtAddress D (vertexAddress D i) = D.2.1 i := by
  have hi : i.1 < D.1.1.vertices.length := by
    rw [PlaneTree.length_vertices, D.1.2]
    exact i.2
  simp only [leftCornerAtAddress, vertexAddress, List.getD_eq_getElem _ _ hi,
    (PlaneTree.nodup_vertices D.1.1).idxOf_getElem i.1 hi]
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

private theorem foldedBefore_concat {n : ℕ} (D : DecoratedPlaneTree n) (u : List ℕ) (a : ℕ) :
    foldedBefore D (u ++ [a]) = foldedBefore D u +
      if 2 ≤ u.length + 1 ∧ a + 1 ≤ leftCornerAtAddress D u then 1 else 0 := by
  by_cases h1 : 1 ≤ u.length
  · by_cases h2 : a < leftCornerAtAddress D u
    · simp [foldedBefore, List.inits_append, h1, h2]
    · have h2' : ¬a + 1 ≤ leftCornerAtAddress D u := by omega
      simp [foldedBefore, List.inits_append, h1, h2, h2']
  · have h1' : ¬2 ≤ u.length + 1 := by omega
    simp [foldedBefore, List.inits_append, h1']

private theorem foldedBefore_le_length {n : ℕ} (D : DecoratedPlaneTree n) (u : List ℕ) :
    foldedBefore D u ≤ u.length := by
  induction u using List.reverseRecOn with
  | nil => simp [foldedBefore]
  | append_singleton u a ih =>
    rw [foldedBefore_concat]
    split <;> simp at * <;> omega

private theorem foldedBefore_le_index {n : ℕ} (D : DecoratedPlaneTree n) (i : Fin n) :
    foldedBefore D (vertexAddress D i) ≤ i.1 := by
  exact (foldedBefore_le_length D _).trans
    (address_length_le_index (getElem?_vertexAddress D i))

private theorem sum_take_children_add_one_le_size (t : PlaneTree) (k : ℕ) :
    ((t.children.take k).map PlaneTree.size).sum + 1 ≤ t.size := by
  have hsum : ((t.children.take k).map PlaneTree.size).sum ≤
      (t.children.map PlaneTree.size).sum := by
    conv_rhs => rw [← List.take_append_drop k t.children]
    simp only [List.map_append, List.sum_append]
    omega
  rw [← PlaneTree.node_children t, PlaneTree.size_node]
  simp only [PlaneTree.children_node]
  omega

/-- The nonroot clock rank is smaller than the tree size. The nonroot premise
marks the branch where `vertexClock` uses the rank. -/
@[nolint unusedArguments]
private theorem vertexClockRank_lt {n : ℕ} (D : DecoratedPlaneTree n)
    (i : Fin n) (_hi : i.1 ≠ 0) :
    i.1 - foldedBefore D (vertexAddress D i) + leftSubtreeSize D i < n := by
  obtain ⟨s, hs⟩ := fringe_vertexAddress D i
  have hfringe := PlaneTree.fringe_end_le_size (getElem?_vertexAddress D i) hs
  rw [D.1.2] at hfringe
  have hleft : leftSubtreeSize D i + 1 ≤ s.size := by
    rw [leftSubtreeSize, hs]
    exact sum_take_children_add_one_le_size s (D.2.1 i)
  calc
    i.1 - foldedBefore D (vertexAddress D i) + leftSubtreeSize D i ≤
        i.1 + leftSubtreeSize D i := Nat.add_le_add_right (Nat.sub_le _ _) _
    _ < n := by omega

/-- The clockwise boundary position assigned to a depth-first vertex by the left-corner inverse. The
root has the separate value zero. -/
@[no_expose] def vertexClock {n : ℕ} (hn : 0 < n) (D : DecoratedPlaneTree n)
    (i : Fin n) : Fin n :=
  if hi : i.1 = 0 then ⟨0, hn⟩ else
    ⟨i.1 - foldedBefore D (vertexAddress D i) + leftSubtreeSize D i,
      vertexClockRank_lt D i hi⟩

/-- The natural-number projection computes the root and nonroot clocks. -/
@[simp] theorem vertexClock_val {n : ℕ} (hn : 0 < n) (D : DecoratedPlaneTree n)
    (i : Fin n) :
    (vertexClock hn D i).1 = if i.1 = 0 then 0 else
      i.1 - foldedBefore D (vertexAddress D i) + leftSubtreeSize D i := by
  simp only [vertexClock]
  split_ifs <;> rfl

/-- The depth-first index of a nonroot vertex's parent is bounded by `n`. The subtype
restricts the parent operation to genuine nonroot vertices; at the root, the totalized parent
address is also a vertex. -/
@[nolint unusedArguments]
private theorem parentIndex_lt {n : ℕ} (D : DecoratedPlaneTree n)
    (i : {i : Fin n // i.1 ≠ 0}) :
    D.1.1.vertices.idxOf (vertexAddress D i.1).dropLast < n := by
  have hu : D.1.1.IsVertex (vertexAddress D i.1) :=
    (PlaneTree.mem_vertices_iff D.1.1 _).mp
      (List.mem_of_getElem? (getElem?_vertexAddress D i.1))
  have hp : D.1.1.IsVertex (vertexAddress D i.1).dropLast := by
    obtain ⟨r, hr⟩ := List.dropLast_prefix (vertexAddress D i.1)
    exact PlaneTree.IsVertex.prefix (hr ▸ hu)
  have hmem := (PlaneTree.mem_vertices_iff D.1.1 _).mpr hp
  have hlt := List.idxOf_lt_length_of_mem hmem
  rwa [PlaneTree.length_vertices, D.1.2] at hlt

/-- The depth-first index of the parent of a nonroot vertex. -/
@[no_expose] def parentIndex {n : ℕ} (D : DecoratedPlaneTree n)
    (i : {i : Fin n // i.1 ≠ 0}) : Fin n :=
  ⟨D.1.1.vertices.idxOf (vertexAddress D i.1).dropLast, parentIndex_lt D i⟩

/-- The natural-number projection computes the parent's depth-first index. -/
@[simp] theorem parentIndex_val {n : ℕ} (D : DecoratedPlaneTree n)
    (i : {i : Fin n // i.1 ≠ 0}) :
    (parentIndex D i).1 = D.1.1.vertices.idxOf (vertexAddress D i.1).dropLast := by
  rfl

/-- The parent-child chords produced by the left-corner inverse, with domain the
nonroot depth-first indices. -/
def leftCornerEdges {n : ℕ} (hn : 0 < n) (D : DecoratedPlaneTree n) :
    Finset (Sym2 (Fin n)) :=
  (Finset.univ : Finset {i : Fin n // i.1 ≠ 0}).image fun i =>
    s(vertexClock hn D i.1, vertexClock hn D (parentIndex D i))

private theorem vertexAddress_parentIndex {n : ℕ} (D : DecoratedPlaneTree n)
    (i : {i : Fin n // i.1 ≠ 0}) :
    vertexAddress D (parentIndex D i) = (vertexAddress D i.1).dropLast := by
  have hu : D.1.1.IsVertex (vertexAddress D i.1) :=
    (PlaneTree.mem_vertices_iff D.1.1 _).mp
      (List.mem_of_getElem? (getElem?_vertexAddress D i.1))
  have hp : D.1.1.IsVertex (vertexAddress D i.1).dropLast := by
    obtain ⟨r, hr⟩ := List.dropLast_prefix (vertexAddress D i.1)
    exact PlaneTree.IsVertex.prefix (hr ▸ hu)
  have hmem := (PlaneTree.mem_vertices_iff D.1.1 _).mpr hp
  have hget := getElem?_vertexAddress D (parentIndex D i)
  rw [parentIndex_val, List.getElem?_idxOf hmem] at hget
  exact (Option.some.inj hget).symm

private def correctedClockRank {n : ℕ} (D : DecoratedPlaneTree n) (u : List ℕ) : ℤ :=
  (D.1.1.vertices.idxOf u : ℤ) - (foldedBefore D u : ℤ) +
    (clockLeftSize (leftCornerAtAddress D) D.1.1 u : ℤ)

private theorem leftCornerAtAddress_nil {n : ℕ} (hn : 0 < n) (D : DecoratedPlaneTree n) :
    leftCornerAtAddress D [] = 0 := by
  have hget := getElem?_vertexAddress D ⟨0, hn⟩
  have hroot : D.1.1.vertices[0]? = some [] := by
    cases D.1.1 with
    | node ts => simp [PlaneTree.vertices_node]
  have hu : vertexAddress D ⟨0, hn⟩ = [] := Option.some.inj (hget.symm.trans hroot)
  rw [← hu, leftCornerAtAddress_vertexAddress]
  exact D.2.2.2 hn

private theorem correctedClockRank_nil {n : ℕ} (hn : 0 < n) (D : DecoratedPlaneTree n) :
    correctedClockRank D [] = 0 := by
  have hmem : [] ∈ D.1.1.vertices := by
    apply (PlaneTree.mem_vertices_iff D.1.1 []).mpr
    exact ⟨D.1.1, by simp⟩
  have hget := List.getElem?_idxOf hmem
  have hroot : D.1.1.vertices[0]? = some [] := by
    cases D.1.1 with
    | node ts => simp [PlaneTree.vertices_node]
  have hidx : D.1.1.vertices.idxOf [] = 0 :=
    (PlaneTree.nodup_vertices D.1.1).eq_of_getElem?_eq
      (List.getElem?_eq_some_iff.mp hget).1 (hget.trans hroot.symm)
  simp [correctedClockRank, hidx, foldedBefore, clockLeftSize, leftCornerAtAddress_nil hn]

private theorem correctedClockRank_vertexClock {n : ℕ} (hn : 0 < n)
    (D : DecoratedPlaneTree n) (i : Fin n) :
    correctedClockRank D (vertexAddress D i) = (vertexClock hn D i).1 := by
  have hidx : D.1.1.vertices.idxOf (vertexAddress D i) = i.1 := by
    have hlen : i.1 < D.1.1.vertices.length := by
      rw [PlaneTree.length_vertices, D.1.2]
      exact i.2
    rw [vertexAddress, List.getD_eq_getElem _ _ hlen]
    exact (PlaneTree.nodup_vertices D.1.1).idxOf_getElem i.1 hlen
  have hleft : clockLeftSize (leftCornerAtAddress D) D.1.1 (vertexAddress D i) =
      leftSubtreeSize D i := by
    simp only [clockLeftSize, leftSubtreeSize, leftCornerAtAddress_vertexAddress]
  by_cases hi : i.1 = 0
  · have hi0 : i = ⟨0, hn⟩ := Fin.ext hi
    subst i
    have hget := getElem?_vertexAddress D ⟨0, hn⟩
    have hroot : D.1.1.vertices[0]? = some [] := by
      cases D.1.1 with
      | node ts => simp [PlaneTree.vertices_node]
    have hu : vertexAddress D ⟨0, hn⟩ = [] := Option.some.inj (hget.symm.trans hroot)
    rw [hu, correctedClockRank_nil hn D, vertexClock_val]
    simp
  · rw [correctedClockRank, hidx, hleft, vertexClock_val, ite_eq_right hi]
    rw [Nat.cast_add, Nat.cast_sub (foldedBefore_le_index D i)]

private theorem correctedClockRank_steps {n : ℕ} (hn : 0 < n) (D : DecoratedPlaneTree n) :
    ClockSteps (leftCornerAtAddress D) D.1.1 (correctedClockRank D) := by
  intro u ts a hu ha
  have huMem : u ∈ D.1.1.vertices :=
    (PlaneTree.mem_vertices_iff D.1.1 u).mpr ⟨PlaneTree.node ts, hu⟩
  have hc : D.1.1.fringe? (u ++ [a]) = some ts[a] := by
    rw [PlaneTree.fringe?_append, hu]
    simp [List.getElem?_eq_getElem ha]
  have hcMem : u ++ [a] ∈ D.1.1.vertices :=
    (PlaneTree.mem_vertices_iff D.1.1 _).mpr ⟨ts[a], hc⟩
  have hidx := child_index_eq (List.getElem?_idxOf huMem) (List.getElem?_idxOf hcMem) hu
  have hF : foldedBefore D (u ++ [a]) = foldedBefore D u + clockFoldBit
      (leftCornerAtAddress D) u a := by
    rw [foldedBefore_concat]
    unfold clockFoldBit
    by_cases hu0 : u = []
    · subst u
      simp [leftCornerAtAddress_nil hn]
    · have hlen : 2 ≤ u.length + 1 := by
        have := List.length_pos_iff.mpr hu0
        omega
      simp [hlen]
  simp only [correctedClockRank, hidx, hF, clockBefore]
  push_cast
  omega

private theorem vertexClock_injective {n : ℕ} (hn : 0 < n) (D : DecoratedPlaneTree n) :
    Function.Injective (vertexClock hn D) := by
  intro i j hij
  have hr : correctedClockRank D (vertexAddress D i) =
      correctedClockRank D (vertexAddress D j) := by
    rw [correctedClockRank_vertexClock hn D, correctedClockRank_vertexClock hn D, hij]
  obtain ⟨si, hi⟩ := fringe_vertexAddress D i
  obtain ⟨sj, hj⟩ := fringe_vertexAddress D j
  have haddr := clock_injective_of_steps D.1.1 (leftCornerAtAddress D)
    (correctedClockRank D) (correctedClockRank_steps hn D) hi hj hr
  apply Fin.ext
  have hgi := getElem?_vertexAddress D i
  have hgj := getElem?_vertexAddress D j
  rw [haddr] at hgi
  exact (PlaneTree.nodup_vertices D.1.1).eq_of_getElem?_eq
    (by simpa only [PlaneTree.length_vertices, D.1.2] using i.2) (hgi.trans hgj.symm)

private theorem vertexClock_bijective {n : ℕ} (hn : 0 < n) (D : DecoratedPlaneTree n) :
    Function.Bijective (vertexClock hn D) :=
  ⟨vertexClock_injective hn D, Finite.injective_iff_surjective.mp (vertexClock_injective hn D)⟩

private theorem parent_address_append {n : ℕ} (D : DecoratedPlaneTree n)
    (i : {i : Fin n // i.1 ≠ 0}) :
    ∃ a, vertexAddress D i.1 = vertexAddress D (parentIndex D i) ++ [a] := by
  have h := address_ne_nil_of_index_ne_zero (getElem?_vertexAddress D i.1) i.2
  exact ⟨_, by rw [vertexAddress_parentIndex, List.dropLast_concat_getLast h]⟩

private theorem parentIndex_lt_vertex {n : ℕ} (D : DecoratedPlaneTree n)
    (i : {i : Fin n // i.1 ≠ 0}) : (parentIndex D i).1 < i.1.1 := by
  obtain ⟨a, ha⟩ := parent_address_append D i
  obtain ⟨t, ht⟩ := fringe_vertexAddress D (parentIndex D i)
  have hc := getElem?_vertexAddress D i.1
  rw [ha] at hc
  have he := child_index_eq (getElem?_vertexAddress D (parentIndex D i)) hc
    (show _ = some (PlaneTree.node t.children) by simpa only [PlaneTree.node_children] using ht)
  omega

private theorem vertexClock_ne_parent {n : ℕ} (hn : 0 < n) (D : DecoratedPlaneTree n)
    (i : {i : Fin n // i.1 ≠ 0}) :
    vertexClock hn D i.1 ≠ vertexClock hn D (parentIndex D i) := by
  intro he
  have h := parentIndex_lt_vertex D i
  rw [← vertexClock_injective hn D he] at h
  exact (Nat.lt_irrefl _ h)

/-- The inverse produces no loop chord. -/
theorem leftCornerEdges_noLoops {n : ℕ} (hn : 0 < n) (D : DecoratedPlaneTree n) :
    ∀ e ∈ leftCornerEdges hn D, ¬e.IsDiag := by
  classical
  intro e he
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
  rw [Sym2.mk_isDiag_iff]
  exact vertexClock_ne_parent hn D i

private theorem leftCornerEdges_adj {n : ℕ} (hn : 0 < n) (D : DecoratedPlaneTree n)
    (i : {i : Fin n // i.1 ≠ 0}) :
    (chordGraph (leftCornerEdges hn D)).Adj (vertexClock hn D i.1)
      (vertexClock hn D (parentIndex D i)) := by
  rw [chordGraph, SimpleGraph.fromEdgeSet_adj]
  exact ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, vertexClock_ne_parent hn D i⟩

private theorem leftCornerEdges_injective {n : ℕ} (hn : 0 < n) (D : DecoratedPlaneTree n) :
    Function.Injective (fun i : {i : Fin n // i.1 ≠ 0} =>
      s(vertexClock hn D i.1, vertexClock hn D (parentIndex D i))) := by
  intro i j hij
  rw [Sym2.eq_iff] at hij
  rcases hij with hij | hij
  · apply Subtype.ext
    exact vertexClock_injective hn D hij.1
  · have hi : i.1 = parentIndex D j := vertexClock_injective hn D hij.1
    have hj : parentIndex D i = j.1 := vertexClock_injective hn D hij.2
    have hlti := parentIndex_lt_vertex D i
    have hltj := parentIndex_lt_vertex D j
    rw [hj] at hlti
    rw [← hi] at hltj
    omega

private theorem card_leftCornerEdges {n : ℕ} (hn : 0 < n) (D : DecoratedPlaneTree n) :
    (leftCornerEdges hn D).card = n - 1 := by
  classical
  have hone : Fintype.card {i : Fin n // i.1 = 0} = 1 := by
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨⟨⟨0, hn⟩, rfl⟩, ?_⟩
    rintro ⟨i, hi⟩
    apply Subtype.ext
    exact Fin.ext hi
  have hnonroot : Fintype.card {i : Fin n // i.1 ≠ 0} = n - 1 := by
    have hh := Fintype.card_subtype_compl (fun i : Fin n => i.1 = 0)
    rw [hone, Fintype.card_fin] at hh
    exact hh
  rw [leftCornerEdges, Finset.card_image_of_injective _ (leftCornerEdges_injective hn D),
    ← hnonroot]
  rfl

/-- The parent-child chord graph produced by the inverse is a tree. -/
theorem chordGraph_leftCornerEdges_isTree {n : ℕ} (hn : 0 < n)
    (D : DecoratedPlaneTree n) : (chordGraph (leftCornerEdges hn D)).IsTree := by
  classical
  let G := chordGraph (leftCornerEdges hn D)
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨connected_of_indexed_parent hn (vertexClock_bijective hn D).2
    (parentIndex_lt_vertex D) (leftCornerEdges_adj hn D), ?_⟩
  have hset : G.edgeSet = (↑(leftCornerEdges hn D) : Set (Sym2 (Fin n))) :=
    edgeSet_fromLoopFree (leftCornerEdges_noLoops hn D)
  have hcard : Nat.card G.edgeSet = n - 1 := by
    rw [hset, Nat.card_eq_fintype_card]
    simpa using card_leftCornerEdges hn D
  rw [hcard, Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

/-- Chords produced by the left-corner inverse are pairwise noncrossing. -/
theorem leftCornerEdges_noncrossing {n : ℕ} (hn : 0 < n) (D : DecoratedPlaneTree n) :
    ∀ e ∈ leftCornerEdges hn D, ∀ f ∈ leftCornerEdges hn D, ¬ChordCross e f := by
  classical
  cases n with
  | zero => omega
  | succ n =>
    intro e he f hf hcross
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hf
    have parent_data (k : {k : Fin (n + 1) // k.1 ≠ 0}) :
        ∃ a ts, D.1.1.fringe? (vertexAddress D (parentIndex D k)) = some (PlaneTree.node ts) ∧
          a < ts.length ∧ vertexAddress D k.1 = vertexAddress D (parentIndex D k) ++ [a] := by
      obtain ⟨a, ha⟩ := parent_address_append D k
      obtain ⟨t, ht⟩ := fringe_vertexAddress D (parentIndex D k)
      let ts := t.children
      have hts : D.1.1.fringe? (vertexAddress D (parentIndex D k)) =
          some (PlaneTree.node ts) := by simpa only [ts, PlaneTree.node_children] using ht
      obtain ⟨s, hs⟩ := fringe_vertexAddress D k.1
      rw [ha, PlaneTree.fringe?_append, hts, Option.bind_some] at hs
      exact ⟨a, ts, hts, fringe_child_index hs, ha⟩
    obtain ⟨a, ts, hts, ha, hi⟩ := parent_data i
    obtain ⟨b, us, hus, hb, hj⟩ := parent_data j
    apply clock_noncrossing_of_steps D.1.1 (leftCornerAtAddress D)
      (correctedClockRank D) (correctedClockRank_steps hn D) hts hus ha hb
    rw [← hi, ← hj]
    simp only [correctedClockRank_vertexClock hn D]
    exact rankCross_of_cross (chordCross_iff_cross.mp hcross)

private theorem vertexAddress_injective {n : ℕ} (D : DecoratedPlaneTree n) :
    Function.Injective (vertexAddress D) := by
  intro i j h
  apply Fin.ext
  have hi := getElem?_vertexAddress D i
  rw [h] at hi
  exact (PlaneTree.nodup_vertices D.1.1).eq_of_getElem?_eq
    (List.getElem?_eq_some_iff.mp hi).1 (hi.trans (getElem?_vertexAddress D j).symm)

private theorem exists_node_fringe {n : ℕ} (D : DecoratedPlaneTree n) (i : Fin n) :
    ∃ ts, D.1.1.fringe? (vertexAddress D i) = some (PlaneTree.node ts) := by
  obtain ⟨t, ht⟩ := fringe_vertexAddress D i
  exact ⟨t.children, by simpa only [PlaneTree.node_children] using ht⟩

private theorem fringe_degree {n : ℕ} (D : DecoratedPlaneTree n) (i : Fin n)
    {ts : List PlaneTree}
    (h : D.1.1.fringe? (vertexAddress D i) = some (PlaneTree.node ts)) :
    D.1.1.degrees.getD i.1 0 = ts.length := by
  simpa only [PlaneTree.rootDegree_node] using degree_at_fringe (getElem?_vertexAddress D i) h

private theorem exists_childIndex {n : ℕ} (D : DecoratedPlaneTree n) (i : Fin n)
    {ts : List PlaneTree}
    (h : D.1.1.fringe? (vertexAddress D i) = some (PlaneTree.node ts)) {a : ℕ}
    (ha : a < ts.length) : ∃ j : Fin n, vertexAddress D j = vertexAddress D i ++ [a] := by
  have hmem := (PlaneTree.mem_vertices_iff D.1.1 _).mpr ⟨ts[a], fringe_child h ha⟩
  have hlt := List.idxOf_lt_length_of_mem hmem
  rw [PlaneTree.length_vertices, D.1.2] at hlt
  refine ⟨⟨_, hlt⟩, ?_⟩
  exact Option.some.inj ((getElem?_vertexAddress D _).symm.trans (List.getElem?_idxOf hmem))

private theorem childIndex_lt {n : ℕ} (D : DecoratedPlaneTree n) {i j : Fin n}
    {ts : List PlaneTree}
    (h : D.1.1.fringe? (vertexAddress D i) = some (PlaneTree.node ts)) {a : ℕ}
    (ha : vertexAddress D j = vertexAddress D i ++ [a]) : a < ts.length := by
  obtain ⟨q, hq⟩ := fringe_vertexAddress D j
  rw [ha, PlaneTree.fringe?_append, h] at hq
  by_contra hlt
  have hn : ts[a]? = none := List.getElem?_eq_none (by omega)
  simp [hn] at hq

private theorem childIndex_card {n : ℕ} (D : DecoratedPlaneTree n) (i : Fin n)
    {ts : List PlaneTree}
    (h : D.1.1.fringe? (vertexAddress D i) = some (PlaneTree.node ts)) {k : ℕ}
    (hk : k ≤ ts.length) :
    (Finset.univ.filter fun j : Fin n =>
      ∃ a < k, vertexAddress D j = vertexAddress D i ++ [a]).card = k := by
  classical
  let s := (Finset.univ : Finset (Fin n)).filter fun j =>
    ∃ a < k, vertexAddress D j = vertexAddress D i ++ [a]
  change s.card = k
  rw [← Finset.card_range k]
  have hw (j : Fin n) (hj : j ∈ s) :
      ∃ a < k, vertexAddress D j = vertexAddress D i ++ [a] :=
    (Finset.mem_filter.mp hj).2
  refine Finset.card_bij (fun j hj => (hw j hj).choose) ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_range.mpr (hw j hj).choose_spec.1
  · intro j hj q hq he
    apply vertexAddress_injective D
    rw [(hw j hj).choose_spec.2, (hw q hq).choose_spec.2, he]
  · intro a ha
    have ha' := Finset.mem_range.mp ha
    obtain ⟨j, hj⟩ := exists_childIndex D i h (ha'.trans_le hk)
    have hm : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ha', hj⟩
    refine ⟨j, hm, ?_⟩
    have he := (hw j hm).choose_spec.2.symm.trans hj
    simpa using he

private theorem adj_vertexClock_iff {n : ℕ} (hn : 0 < n)
    (D : DecoratedPlaneTree n) (i j : Fin n) :
    (chordGraph (leftCornerEdges hn D)).Adj (vertexClock hn D i) (vertexClock hn D j) ↔
      (∃ hi : i.1 ≠ 0, parentIndex D ⟨i, hi⟩ = j) ∨
      (∃ hj : j.1 ≠ 0, parentIndex D ⟨j, hj⟩ = i) := by
  constructor
  · intro h
    rw [chordGraph, SimpleGraph.fromEdgeSet_adj] at h
    obtain ⟨q, _, hq⟩ := Finset.mem_image.mp h.1
    rw [Sym2.eq_iff] at hq
    rcases hq with hq | hq
    · left
      have he := vertexClock_injective hn D hq.1
      subst i
      exact ⟨q.2, vertexClock_injective hn D hq.2⟩
    · right
      have he := vertexClock_injective hn D hq.1
      subst j
      exact ⟨q.2, vertexClock_injective hn D hq.2⟩
  · rintro (⟨hi, rfl⟩ | ⟨hj, rfl⟩)
    · exact leftCornerEdges_adj hn D ⟨i, hi⟩
    · exact (leftCornerEdges_adj hn D ⟨j, hj⟩).symm

private theorem exists_parentIndex_iff {n : ℕ} (D : DecoratedPlaneTree n) (i j : Fin n) :
    (∃ hj : j.1 ≠ 0, parentIndex D ⟨j, hj⟩ = i) ↔
      ∃ a : ℕ, vertexAddress D j = vertexAddress D i ++ [a] := by
  constructor
  · rintro ⟨hj, rfl⟩
    exact parent_address_append D ⟨j, hj⟩
  · rintro ⟨a, ha⟩
    have hj : j.1 ≠ 0 := by
      have h := address_length_le_index (getElem?_vertexAddress D j)
      simp only [ha, List.length_append, List.length_singleton] at h
      omega
    refine ⟨hj, vertexAddress_injective D ?_⟩
    rw [vertexAddress_parentIndex, ha, List.dropLast_concat]

private theorem vertexClock_root {n : ℕ} (hn : 0 < n) (D : DecoratedPlaneTree n) :
    vertexClock hn D ⟨0, hn⟩ = ⟨0, hn⟩ := Fin.ext (by simp)

/-- The explicit left-corner inverse, from a decorated plane tree to an embedded tree. -/
def leftCornerInverse {n : ℕ} (hn : 0 < n) (D : DecoratedPlaneTree n) :
    NoncrossingTree n where
  edges := leftCornerEdges hn D
  noLoops := leftCornerEdges_noLoops hn D
  isTree := chordGraph_leftCornerEdges_isTree hn D
  noncrossing := leftCornerEdges_noncrossing hn D

private theorem clock_children_order {n : ℕ} (hn : 0 < n) (D : DecoratedPlaneTree n)
    {p i j : Fin n} {a b : ℕ}
    (hi : vertexAddress D i = vertexAddress D p ++ [a])
    (hj : vertexAddress D j = vertexAddress D p ++ [b]) (hab : a < b) :
    vertexClock hn D i < vertexClock hn D j := by
  have hv (k : Fin n) : D.1.1.IsVertex (vertexAddress D k) := fringe_vertexAddress D k
  have h := (clockFringeOrder_of_steps (correctedClockRank_steps hn D)).2
    (vertexAddress D p) a b [] [] (hi ▸ hv i) (hj ▸ hv j) hab
  rw [← hi, ← hj, correctedClockRank_vertexClock, correctedClockRank_vertexClock] at h
  exact_mod_cast h

private theorem clock_child_lt_iff {n : ℕ} (hn : 0 < n) (D : DecoratedPlaneTree n)
    {p i : Fin n} {a : ℕ} (hi : vertexAddress D i = vertexAddress D p ++ [a]) :
    vertexClock hn D i < vertexClock hn D p ↔ a < D.2.1 p := by
  have h := ((clockFringeOrder_of_steps (correctedClockRank_steps hn D)).1
    (vertexAddress D p) a [] (hi ▸ fringe_vertexAddress D i)).1
  rw [← hi, correctedClockRank_vertexClock, correctedClockRank_vertexClock,
    leftCornerAtAddress_vertexAddress] at h
  exact_mod_cast h

private def depthFirstEquiv {n : ℕ} (D : DecoratedPlaneTree n) : Fin n ≃ D.1.1.Vertex :=
  (finCongr D.1.2.symm).trans D.1.1.dfsEquiv

private theorem depthFirstEquiv_val {n : ℕ} (D : DecoratedPlaneTree n) (i : Fin n) :
    (depthFirstEquiv D i).1 = vertexAddress D i :=
  Option.some.inj ((PlaneTree.getElem?_vertices_dfsEquiv _ (finCongr D.1.2.symm i)).symm.trans
    (getElem?_vertexAddress D i))

private theorem vertexAddress_root {n : ℕ} (hn : 0 < n) (D : DecoratedPlaneTree n) :
    vertexAddress D ⟨0, hn⟩ = [] :=
  (depthFirstEquiv_val D ⟨0, hn⟩).symm.trans (PlaneTree.dfsEquiv_zero_val _)

private def clockAt {n : ℕ} (hn : 0 < n) (D : DecoratedPlaneTree n) (u : List ℕ) : Fin n :=
  addressLabel (depthFirstEquiv D).symm (vertexClock hn D) ⟨0, hn⟩ u

private theorem clockAt_eq {n : ℕ} (hn : 0 < n) (D : DecoratedPlaneTree n) (i : Fin n) :
    clockAt hn D (vertexAddress D i) = vertexClock hn D i := by
  rw [← depthFirstEquiv_val, clockAt, addressLabel, dite_eq_left (depthFirstEquiv D i).2]
  exact congrArg (vertexClock hn D) ((depthFirstEquiv D).symm_apply_apply i)

private theorem image_children {n : ℕ} (hn : 0 < n) (D : DecoratedPlaneTree n)
    (θ : NoncrossingTree n) (hθ : leftCornerInverse hn D = θ)
    (i : Fin n) {ts : List PlaneTree}
    (hs : D.1.1.fringe? (vertexAddress D i) = some (PlaneTree.node ts)) :
    ∃ f : Fin ts.length → Fin n,
      (∀ a, vertexAddress D (f a) = vertexAddress D i ++ [a.1]) ∧
      orderedKids θ.isTree ⟨0, hn⟩ (vertexClock hn D i) =
        List.ofFn (fun a => vertexClock hn D (f a)) := by
  let f (a : Fin ts.length) := (exists_childIndex D i hs a.2).choose
  have hf (a : Fin ts.length) := (exists_childIndex D i hs a.2).choose_spec
  refine ⟨f, hf, orderedKids_eq_ofFn _ (fun a b hab => clock_children_order hn D
    (hf a) (hf b) hab) ?_⟩
  intro v
  obtain ⟨j, rfl⟩ := (vertexClock_bijective hn D).2 v
  subst θ
  have hdown (k : {j : Fin n // j.1 ≠ 0}) :
      Down (leftCornerInverse hn D).isTree ⟨0, hn⟩
        (vertexClock hn D (parentIndex D k)) (vertexClock hn D k.1) := by
    rw [← vertexClock_root hn D]
    exact indexed_down (vertexClock_injective hn D) (parentIndex_lt_vertex D)
      (leftCornerEdges_adj hn D) k
  have hg : Down (leftCornerInverse hn D).isTree ⟨0, hn⟩
        (vertexClock hn D i) (vertexClock hn D j) ↔
      ∃ hj : j.1 ≠ 0, parentIndex D ⟨j, hj⟩ = i := by
    constructor
    · intro h
      have hj : j.1 ≠ 0 := by
        intro he
        exact down_ne_root h ((congrArg (vertexClock hn D) (Fin.ext he)).trans
          (vertexClock_root hn D))
      exact ⟨hj, vertexClock_injective hn D (down_unique (hdown ⟨j, hj⟩) h)⟩
    · rintro ⟨hj, rfl⟩
      exact hdown ⟨j, hj⟩
  rw [hg, exists_parentIndex_iff]
  constructor
  · rintro ⟨a, ha⟩
    let b : Fin ts.length := ⟨a, childIndex_lt D hs ha⟩
    exact ⟨b, congrArg _ (vertexAddress_injective D ((hf b).trans ha.symm))⟩
  · rintro ⟨a, ha⟩
    exact ⟨a.1, (congrArg (vertexAddress D) (vertexClock_injective hn D ha)).symm.trans (hf a)⟩

private theorem image_recovers {n : ℕ} (hn : 0 < n) (D : DecoratedPlaneTree n)
    (θ : NoncrossingTree n) (hθ : leftCornerInverse hn D = θ) :
    D.1.1 = graphShape θ.isTree ⟨0, hn⟩ ∧
      ∀ i, D.2.1 i = graphCorner θ.isTree ⟨0, hn⟩
        (graphLabel θ.isTree ⟨0, hn⟩ (vertexAddress D i)) := by
  have hfollow (u : List ℕ) (hu : D.1.1.IsVertex u) :
      follow (orderedKids θ.isTree ⟨0, hn⟩) ⟨0, hn⟩ u = some (clockAt hn D u) := by
    apply follow_agrees (by rw [← vertexAddress_root hn D, clockAt_eq, vertexClock_root]) _ hu
    intro a ts j ha hj
    obtain ⟨i, hi⟩ := (depthFirstEquiv D).surjective ⟨a, _, ha⟩
    have he : vertexAddress D i = a :=
      (depthFirstEquiv_val D i).symm.trans (congrArg Subtype.val hi)
    obtain ⟨f, hf, hk⟩ := image_children hn D θ hθ i (he.symm ▸ ha)
    let b : Fin ts.length := ⟨j, hj⟩
    rw [← he, clockAt_eq, hk]
    have hfb : vertexAddress D (f b) = vertexAddress D i ++ [j] := hf b
    rw [← hfb, clockAt_eq]
    simp [hj, b]
  refine ⟨shape_eq_of_follow hfollow ?_, ?_⟩
  · intro v
    obtain ⟨i, rfl⟩ := (vertexClock_bijective hn D).2 v
    exact ⟨vertexAddress D i, depthFirstEquiv_val D i ▸ (depthFirstEquiv D i).2,
      clockAt_eq hn D i⟩
  · intro i
    obtain ⟨ts, hs⟩ := exists_node_fringe D i
    obtain ⟨f, hf, hk⟩ := image_children hn D θ hθ i hs
    have hv := hfollow _ ⟨_, hs⟩
    have hl : graphLabel θ.isTree ⟨0, hn⟩ (vertexAddress D i) = vertexClock hn D i := by
      simp [graphLabel, recoveryLabel, hv, clockAt_eq]
    rw [hl]
    apply eq_filter_length_of_tests (orderedKids_sorted θ.isTree ⟨0, hn⟩ _)
    · rw [hk, List.length_ofFn]
      exact (fringe_degree D i hs) ▸ D.2.2.1 i
    · intro j v hj
      have hlt : j < ts.length := by
        simpa [hk] using (List.getElem?_eq_some_iff.mp hj).1
      let b : Fin ts.length := ⟨j, hlt⟩
      have hcb : vertexClock hn D (f b) = v := by
        rw [hk, List.getElem?_eq_getElem (by simpa using hlt), List.getElem_ofFn] at hj
        exact Option.some.inj hj
      rw [← hcb]
      exact (clock_child_lt_iff hn D (hf b)).symm

private theorem leftCornerInverse_injective {n : ℕ} (hn : 0 < n) :
    Function.Injective (leftCornerInverse hn) := by
  intro D E h
  have hD := image_recovers hn D (leftCornerInverse hn E) h
  have hE := image_recovers hn E (leftCornerInverse hn E) rfl
  have ht := hD.1.trans hE.1.symm
  have hl (i : Fin n) : D.2.1 i = E.2.1 i := by
    rw [hD.2 i, hE.2 i, vertexAddress, ht]
    rfl
  obtain ⟨t, l⟩ := D
  obtain ⟨s, k⟩ := E
  have hts : t = s := Subtype.ext ht
  subst s
  exact congrArg (Sigma.mk t) (Subtype.ext (funext hl))

private theorem leftCornerInverse_surjective {n : ℕ} (hn : 0 < n) :
    Function.Surjective (leftCornerInverse hn) := by
  intro θ
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  let t := graphShape θ.isTree 0
  have ht : t.size = m + 1 := by simpa [t] using graphShape_size θ.isTree 0
  let e := (finCongr ht.symm).trans t.dfsEquiv
  let L := graphLabel θ.isTree 0
  let k := graphCorner θ.isTree 0
  let D : DecoratedPlaneTree (m + 1) := ⟨⟨t, ht⟩,
    ⟨fun i => k (L (e i).1),
      fun i => graphCorner_le_degree θ.isTree 0 (getElem?_vertices_dfsEquiv_cast ht i),
      fun h => by
        have he : (e ⟨0, h⟩).1 = [] := PlaneTree.dfsEquiv_zero_val t
        change k (L (e ⟨0, h⟩).1) = 0
        rw [he]
        exact graphCorner_root θ.isTree 0 (fun v => Fin.zero_le v)⟩⟩
  have hD (i : Fin (m + 1)) : vertexAddress D i = (e i).1 := (depthFirstEquiv_val D i).symm
  have hl (u) (hu : t.IsVertex u) : leftCornerAtAddress D u = k (L u) := by
    obtain ⟨i, hi⟩ := e.surjective ⟨u, hu⟩
    have he : vertexAddress D i = u := (hD i).trans (congrArg Subtype.val hi)
    rw [← he, leftCornerAtAddress_vertexAddress, hD i]
  have hnc : ∀ x y u v, (chordGraph θ.edges).Adj x y → (chordGraph θ.edges).Adj u v →
      ¬ Dissection.Cross s(x, y) s(u, v) := by
    intro x y u v h₁ h₂
    exact fun h => θ.noncrossing _ h₁.1 _ h₂.1 (chordCross_iff_cross.mpr h)
  have horder : ClockFringeOrder t (leftCornerAtAddress D) (fun u => (L u).1) := by
    constructor
    · intro u a v hv
      have hu := hl u (PlaneTree.IsVertex.prefix hv)
      have ⟨hs, hne⟩ := graphLabel_side hnc hv
      refine ⟨?_, fun he => hne (Fin.ext (Int.ofNat_inj.mp he))⟩
      rw [hu, Int.ofNat_lt]
      exact hs
    · intro u a b v w hv hw hab
      exact Int.ofNat_lt.mpr (graphLabel_siblings hnc hv hw hab)
  let E := e.trans (graphLabelEquiv θ.isTree 0)
  let C := Equiv.ofBijective (vertexClock hn D) (vertexClock_bijective hn D)
  have hmono : StrictMono (C.symm.trans E) := by
    intro a b hab
    have hord := clockFringeOrder_compare
      (clockFringeOrder_of_steps (correctedClockRank_steps hn D)) horder
      ((depthFirstEquiv D (C.symm a)).2) ((depthFirstEquiv D (C.symm b)).2)
    rw [depthFirstEquiv_val, depthFirstEquiv_val, correctedClockRank_vertexClock,
      correctedClockRank_vertexClock, hD, hD] at hord
    apply Fin.lt_def.mpr
    apply Int.ofNat_lt.mp
    apply hord.mp
    change ((C (C.symm a)).1 : ℤ) < ((C (C.symm b)).1 : ℤ)
    simpa using hab
  have hclock (i : Fin (m + 1)) : vertexClock hn D i = L (vertexAddress D i) := by
    rw [hD i]
    have he := (hmono.apply_eq (x := C i)).symm
    change C i = E (C.symm (C i)) at he
    rw [C.symm_apply_apply] at he
    exact he
  have hdown (i : {i : Fin (m + 1) // i.1 ≠ 0}) :
      Down θ.isTree 0 (vertexClock hn D (parentIndex D i)) (vertexClock hn D i.1) := by
    obtain ⟨a, ha⟩ := (exists_parentIndex_iff D _ _).mp ⟨i.2, rfl⟩
    rw [hclock, hclock]
    conv_rhs => rw [ha]
    exact graphLabel_child (ha ▸ (depthFirstEquiv_val D i.1 ▸ (depthFirstEquiv D i.1).2))
  refine ⟨D, NoncrossingTree.ext
    (loopFree_edges_ext (leftCornerEdges_noLoops hn D) θ.noLoops ?_)⟩
  intro x y
  obtain ⟨i, rfl⟩ := (vertexClock_bijective hn D).2 x
  obtain ⟨j, rfl⟩ := (vertexClock_bijective hn D).2 y
  change (chordGraph (leftCornerEdges hn D)).Adj (vertexClock hn D i) (vertexClock hn D j) ↔ _
  rw [adj_vertexClock_iff]
  exact down_adj_iff_indices (vertexClock_injective hn D) (vertexClock_root hn D) hdown

/-- The explicit left-corner inverse is bijective by
[KortchemskiMarzouk2015], Proposition `prop:bij`. -/
theorem leftCornerInverse_bijective {n : ℕ} (hn : 0 < n) :
    Function.Bijective (leftCornerInverse hn) := by
  exact ⟨leftCornerInverse_injective hn, leftCornerInverse_surjective hn⟩

/-- The decorated-tree/embedded-tree equivalence induced by the left-corner inverse. -/
noncomputable def decoratedPlaneTreeEquivNoncrossingTree {n : ℕ} (hn : 0 < n) :
    DecoratedPlaneTree n ≃ NoncrossingTree n :=
  Equiv.ofBijective (leftCornerInverse hn) (leftCornerInverse_bijective hn)

/-- The embedded-tree/decorated-tree equivalence, with shape and corners as its forward map. -/
noncomputable def noncrossingTreeEquiv_decoratedPlaneTree {n : ℕ} (hn : 0 < n) :
    NoncrossingTree n ≃ DecoratedPlaneTree n :=
  (decoratedPlaneTreeEquivNoncrossingTree hn).symm

/-- The rooted ordered shape of an embedded noncrossing tree. -/
noncomputable def shape {n : ℕ} (hn : 0 < n) (θ : NoncrossingTree n) : PlaneTree :=
  (noncrossingTreeEquiv_decoratedPlaneTree hn θ).1.1

/-- The nonroot left-corner labels of an embedded tree, with the fixed root label included. -/
noncomputable def leftCorners {n : ℕ} (hn : 0 < n) (θ : NoncrossingTree n) :
    LeftCornerLabels (shape hn θ) n :=
  (noncrossingTreeEquiv_decoratedPlaneTree hn θ).2

/-- The forward decorated-tree map recovers the input of the left-corner inverse. -/
@[simp] theorem noncrossingTreeEquiv_leftCornerInverse {n : ℕ} (hn : 0 < n)
    (D : DecoratedPlaneTree n) :
    noncrossingTreeEquiv_decoratedPlaneTree hn (leftCornerInverse hn D) = D := by
  exact (decoratedPlaneTreeEquivNoncrossingTree hn).symm_apply_apply D

/-- Re-embedding the forward shape and corners recovers the embedded tree. -/
@[simp] theorem leftCornerInverse_noncrossingTreeEquiv {n : ℕ} (hn : 0 < n)
    (θ : NoncrossingTree n) :
    leftCornerInverse hn (noncrossingTreeEquiv_decoratedPlaneTree hn θ) = θ := by
  exact (decoratedPlaneTreeEquivNoncrossingTree hn).apply_symm_apply θ

/-- The shape projection of the inverse is the original plane tree. -/
@[simp] theorem shape_leftCornerInverse {n : ℕ} (hn : 0 < n)
    (D : DecoratedPlaneTree n) : shape hn (leftCornerInverse hn D) = D.1.1 := by
  rw [shape, noncrossingTreeEquiv_leftCornerInverse]

/-- An embedded tree has the same number of vertices as its shape. -/
@[simp] theorem size_shape {n : ℕ} (hn : 0 < n) (θ : NoncrossingTree n) :
    (shape hn θ).size = n := by
  exact (noncrossingTreeEquiv_decoratedPlaneTree hn θ).1.2

/-- Shape child order is clock order: root children increase from label zero, and nonroot
children increase cyclically immediately after the parent chord. -/
theorem shape_geometric {n : ℕ} (hn : 0 < n) (θ : NoncrossingTree n) :
    let D := noncrossingTreeEquiv_decoratedPlaneTree hn θ
    vertexClock hn D ⟨0, hn⟩ = ⟨0, hn⟩ ∧
      (∀ i j : Fin n, ∀ a b : ℕ,
        vertexAddress D i = [a] → vertexAddress D j = [b] → a < b →
          vertexClock hn D i < vertexClock hn D j) ∧
      (∀ p : {p : Fin n // p.1 ≠ 0}, ∀ i j : Fin n, ∀ a b : ℕ,
        vertexAddress D i = vertexAddress D p.1 ++ [a] →
        vertexAddress D j = vertexAddress D p.1 ++ [b] → a < b →
          0 < (vertexClock hn D i - vertexClock hn D (parentIndex D p)).1 ∧
          (vertexClock hn D i - vertexClock hn D (parentIndex D p)).1 <
            (vertexClock hn D j - vertexClock hn D (parentIndex D p)).1) := by
  dsimp only
  let D := noncrossingTreeEquiv_decoratedPlaneTree hn θ
  refine ⟨vertexClock_root hn D, ?_, ?_⟩
  · intro i j a b hi hj hab
    have hroot := vertexAddress_root hn D
    exact clock_children_order hn D (p := ⟨0, hn⟩) (hi.trans (by rw [hroot, List.nil_append]))
      (hj.trans (by rw [hroot, List.nil_append])) hab
  · intro p i j a b hi hj hab
    let u := vertexAddress D p.1
    let q := parentIndex D p
    let r := correctedClockRank D
    let l := leftCornerAtAddress D
    obtain ⟨t, ht⟩ := fringe_vertexAddress D p.1
    obtain ⟨s, hs⟩ := fringe_vertexAddress D q
    obtain ⟨ti, hti⟩ := fringe_vertexAddress D i
    obtain ⟨tj, htj⟩ := fringe_vertexAddress D j
    have hprefix : vertexAddress D q <+: u := by
      rw [vertexAddress_parentIndex]
      exact List.dropLast_prefix _
    have hne : vertexAddress D q ≠ u := by
      intro he
      have he' := vertexAddress_injective D he
      have hl := parentIndex_lt_vertex D p
      rw [← he'] at hl
      exact (Nat.lt_irrefl _ hl)
    have hstep := correctedClockRank_steps hn D
    have hout := clock_strict_ancestor_outside D.1.1 l r hstep hs ht hprefix hne
    have hri := clock_fringe_interval D.1.1 l r hstep ht hti (show u <+: vertexAddress D i by
      rw [hi]; exact List.prefix_append _ _)
    have hrj := clock_fringe_interval D.1.1 l r hstep ht htj (show u <+: vertexAddress D j by
      rw [hj]; exact List.prefix_append _ _)
    have horder := clock_children_order hn D hi hj hab
    dsimp only [r, u] at hout hri hrj
    rw [correctedClockRank_vertexClock hn D q, correctedClockRank_vertexClock hn D p.1] at hout
    rw [correctedClockRank_vertexClock hn D p.1, correctedClockRank_vertexClock hn D i] at hri
    rw [correctedClockRank_vertexClock hn D p.1, correctedClockRank_vertexClock hn D j] at hrj
    apply cyclic_lt_of_same_side horder
    change (vertexClock hn D q).1 < (vertexClock hn D i).1 ∨
      (vertexClock hn D j).1 < (vertexClock hn D q).1
    omega

/-- The root corner is zero; each nonroot corner counts direct children whose boundary labels
are smaller than that of their parent. -/
theorem leftCorners_geometric {n : ℕ} (hn : 0 < n) (θ : NoncrossingTree n) :
    let D := noncrossingTreeEquiv_decoratedPlaneTree hn θ
    (leftCorners hn θ).1 ⟨0, hn⟩ = 0 ∧
      ∀ i : {i : Fin n // i.1 ≠ 0},
        (leftCorners hn θ).1 i.1 =
          (Finset.univ.filter fun j : Fin n =>
            (vertexAddress D j).dropLast = vertexAddress D i.1 ∧
            (vertexAddress D j).length = (vertexAddress D i.1).length + 1 ∧
            vertexClock hn D j < vertexClock hn D i.1).card := by
  classical
  dsimp only
  let D := noncrossingTreeEquiv_decoratedPlaneTree hn θ
  change D.2.1 ⟨0, hn⟩ = 0 ∧ _
  refine ⟨D.2.2.2 hn, ?_⟩
  intro i
  change D.2.1 i.1 = _
  obtain ⟨ts, hs⟩ := exists_node_fringe D i.1
  have hk := D.2.2.1 i.1
  rw [fringe_degree D i.1 hs] at hk
  rw [← childIndex_card D i.1 hs hk]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ha, he⟩
    refine ⟨by rw [he, List.dropLast_concat], ?_, ?_⟩
    · change (vertexAddress D j).length = (vertexAddress D i.1).length + 1
      simp [he]
    exact (clock_child_lt_iff hn D he).mpr ha
  · rintro ⟨hp, hl, hc⟩
    have hn' : vertexAddress D j ≠ [] := by
      intro he
      change (vertexAddress D j).length = (vertexAddress D i.1).length + 1 at hl
      simp [he] at hl
    refine ⟨(vertexAddress D j).getLast hn', ?_, ?_⟩
    · apply (clock_child_lt_iff hn D (p := i.1) (i := j) ?_).mp hc
      rw [← hp, List.dropLast_concat_getLast hn']
    · rw [← hp, List.dropLast_concat_getLast hn']

/-- At the inverse image of a depth-first vertex, graph degree is its child count at the root
and child count plus one elsewhere. -/
theorem degree_leftCornerInverse_vertexClock {n : ℕ} (hn : 0 < n)
    (D : DecoratedPlaneTree n) (i : Fin n) :
    (by classical exact
      (chordGraph (leftCornerInverse hn D).edges).degree (vertexClock hn D i)) =
      if i.1 = 0 then D.1.1.degrees.getD i.1 0
      else D.1.1.degrees.getD i.1 0 + 1 := by
  classical
  let G := chordGraph (leftCornerEdges hn D)
  let s := Finset.univ.filter fun j : Fin n =>
    ∃ a : ℕ, vertexAddress D j = vertexAddress D i ++ [a]
  obtain ⟨ts, hs⟩ := exists_node_fringe D i
  have hcard : s.card = D.1.1.degrees.getD i.1 0 := by
    rw [fringe_degree D i hs]
    convert childIndex_card D i hs (le_refl ts.length) using 1
    congr 1
    ext j
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨a, ha⟩ => ⟨a, childIndex_lt D hs ha, ha⟩,
      fun ⟨a, _, ha⟩ => ⟨a, ha⟩⟩
  let e := Equiv.ofBijective (vertexClock hn D) (vertexClock_bijective hn D)
  change G.degree (e i) = _
  rw [← G.card_neighborFinset_eq_degree]
  by_cases hi : i.1 = 0
  · rw [ite_eq_left hi, ← hcard]
    symm
    apply Finset.card_bijective e e.bijective
    intro j
    rw [SimpleGraph.mem_neighborFinset]
    change j ∈ s ↔ G.Adj (vertexClock hn D i) (vertexClock hn D j)
    simp [G, adj_vertexClock_iff, hi, s, exists_parentIndex_iff]
  · rw [ite_eq_right hi, ← hcard]
    let p := parentIndex D ⟨i, hi⟩
    have hnot : p ∉ s := by
      intro hp
      obtain ⟨hp0, he⟩ := (exists_parentIndex_iff D i p).mpr (Finset.mem_filter.mp hp).2
      have h₁ := parentIndex_lt_vertex D ⟨i, hi⟩
      have h₂ := parentIndex_lt_vertex D ⟨p, hp0⟩
      rw [he] at h₂
      exact (Nat.lt_asymm h₁ h₂)
    rw [← Finset.card_insert_of_notMem hnot]
    symm
    apply Finset.card_bijective e e.bijective
    intro j
    rw [SimpleGraph.mem_neighborFinset]
    change j ∈ insert p s ↔ G.Adj (vertexClock hn D i) (vertexClock hn D j)
    rw [Finset.mem_insert, adj_vertexClock_iff, exists_parentIndex_iff D i j]
    have hp : (∃ h : i.1 ≠ 0, parentIndex D ⟨i, h⟩ = j) ↔ j = p :=
      ⟨fun ⟨_, he⟩ => he.symm, fun he => ⟨hi, he.symm⟩⟩
    rw [hp]
    simp [s]


end

end BGW.Combinatorics.NonCrossingTree
