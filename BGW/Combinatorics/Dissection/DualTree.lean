/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.Dissection.Basic
import BGW.Combinatorics.Dissection.DualTreeAux17
import BGW.Combinatorics.Dissection.DualTreeAux8
import BGW.Combinatorics.Dissection.DualTreeAux9
import BGW.Combinatorics.Dissection.DualTreeAux13
public import BGW.LocallyFinite.LeafOnlyTree
public import BGW.Tree.Mirror
public import BGW.Tree.DFS
public import BGW.Tree.GraphMetric
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.OfMap
public import Mathlib.Data.List.Count
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Order.WellFounded
import Mathlib.Data.List.Iterate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Abel

/-!
# Ordered dual-tree interfaces and [CurienHaasKortchemski2015] adapters

This module records the rooted ordered-dual specification, exterior-side nodes, dual degree
multisets, orientation-reversing relabelling, and certified planting utilities. Negation transports
the clockwise [CurienHaasKortchemski2015] boundary and diagonal conventions to the counterclockwise
[CurienKortchemski2014NonCrossing] conventions.
The ordered-dual specification fixes root incidence, adjacency, and the cyclic order of children.
-/

@[expose] public section

namespace BGW.PlaneTree

/-- Plant a plane tree under a new root with one child. -/
def plant (t : PlaneTree) : PlaneTree := PlaneTree.node [t]

@[simp] private theorem plant_children (t : PlaneTree) : (plant t).children = [t] := by
  rw [plant, children_node]

end BGW.PlaneTree

namespace BGW.Combinatorics.Dissection

open BGW.Combinatorics.Dissection.Internal

/-- An exterior leaf indexed by a non-root polygon side. -/
abbrev ExternalSide (n : ℕ) := {i : Fin (n+1) // i ≠ 0}

/-- For `2 ≤ n`, a dual vertex is an interior face or a retained exterior side. -/
abbrev DualNode {n : ℕ} (D : PolygonDissection n) := (faces D) ⊕ ExternalSide n

/-- The [CurienKortchemski2014NonCrossing] root node; the size assumption fences the genuine polygon
domain. -/
@[nolint unusedArguments]
noncomputable def rootNode {n : ℕ} (_hn : 2 ≤ n) (D : PolygonDissection n) : DualNode D :=
  Sum.inl ⟨rootFace D, rootFace_mem_faces⟩

/-- Adjacency of the rooted dual graph after deleting the exterior root-side vertex. -/
def DualAdj {n : ℕ} (D : PolygonDissection n) : DualNode D → DualNode D → Prop
  | Sum.inl F, Sum.inl G =>
      ∃ d ∈ F.1, s(d.1,d.2) ∈ D.diagonals ∧ (d.2,d.1) ∈ G.1
  | Sum.inl F, Sum.inr i => ∃ d ∈ F.1, d = (i.1,i.1+1)
  | Sum.inr _, Sum.inr _ => False
  | Sum.inr i, Sum.inl F => ∃ d ∈ F.1, d = (i.1,i.1+1)

/-- On `2 ≤ n`, an oriented tree is the dual of [CurienKortchemski2014NonCrossing] when a labelling
`t.Vertex ≃ DualNode D` is a
bijection between tree vertices and the interior faces together with the `n` non-root exterior
sides, with the root sent to `rootNode`, adjacency equal to `DualAdj`, and children ordered by the
face order from `rootDart n` at the root and from the parent dart elsewhere. This child
order mirrors the child order in the printed figure of [CurienKortchemski2014NonCrossing]. -/
def IsFaceSuccessorDual {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n) (t : BGW.PlaneTree) : Prop := by
  classical
  let connects : Dart n → DualNode D → Prop := fun d x =>
    match x with
    | Sum.inl G => s(d.1,d.2) ∈ D.diagonals ∧ (d.2,d.1) ∈ G.1
    | Sum.inr i => d = (i.1,i.1+1)
  let incidentDarts : faces D → DualNode D → Finset (Dart n) := fun F x =>
    F.1.filter (fun d => connects d x)
  let faceBefore : faces D → Dart n → Dart n → Dart n → Prop := fun F a b c =>
    a ∈ F.1 ∧ ∃ j k : ℕ, 0 < j ∧ j < k ∧ k < F.1.card ∧
      (nextDart D)^[j] a = b ∧ (nextDart D)^[k] a = c
  let childrenOrderedFrom : faces D → Dart n → (t.Vertex ≃ DualNode D) → t.Vertex → Prop :=
    fun F a label u => ∀ (v w : t.Vertex) (i j : ℕ),
      v.1 = u.1 ++ [i] → w.1 = u.1 ++ [j] →
      (i < j ↔ ∃ b ∈ incidentDarts F (label v),
        ∃ c ∈ incidentDarts F (label w), faceBefore F a b c)
  exact ∃ label : t.Vertex ≃ DualNode D,
    label ⟨[], BGW.PlaneTree.isVertex_nil t⟩ = rootNode hn D ∧
    (∀ u v, t.vertexGraph.Adj u v ↔ DualAdj D (label u) (label v)) ∧
    (∀ u F, u.1 = [] → label u = Sum.inl F →
      childrenOrderedFrom F (rootDart n) label u) ∧
    (∀ p u k F, p.1 ++ [k] = u.1 → label u = Sum.inl F →
      ∀ a ∈ incidentDarts F (label p), childrenOrderedFrom F a label u)

private theorem dualAdj_comm {n : ℕ} {D : PolygonDissection n} {x y : DualNode D} :
    DualAdj D x y ↔ DualAdj D y x :=
  faceSideAdj_comm

private theorem dualAdj_external_unique {n : ℕ} {D : PolygonDissection n}
    {i : ExternalSide n} {x y : DualNode D}
    (hx : DualAdj D (Sum.inr i) x) (hy : DualAdj D (Sum.inr i) y) : x = y := by
  cases x with
  | inr j => exact False.elim hx
  | inl F =>
    cases y with
    | inr j => exact False.elim hy
    | inl G =>
      obtain ⟨d, hdF, hd⟩ := hx
      obtain ⟨e, heG, he⟩ := hy
      subst d
      subst e
      congr 1
      apply Subtype.ext
      exact eq_of_mem_faces_of_mem_inter F.property G.property hdF heG

/-- Pointwise outdegree at a retained exterior side, under the chosen witnessing label. -/
theorem outdegree_external_of_isFaceSuccessorDual {n : ℕ} (hn : 2 ≤ n) {D : PolygonDissection n}
    {t : BGW.PlaneTree} (ht : IsFaceSuccessorDual hn D t) :
    ∀ (u : t.Vertex) (i : ExternalSide n), Classical.choose ht u = Sum.inr i →
      (t.fringe? u.1).map BGW.PlaneTree.rootDegree = some 0 := by
  classical
  let label := Classical.choose ht
  obtain ⟨hr, ha, hro, hco⟩ := Classical.choose_spec ht
  let e := label.trans (spanNodeEquiv hn D).symm
  obtain ⟨he, hg, ho⟩ := ordered_span_label hn label hr ha hro hco
  intro u i hu
  obtain ⟨s, hs⟩ := u.2
  have hext : spanNodeEquiv hn D (e u) = Sum.inr i :=
    (Equiv.apply_symm_apply _ _).trans hu
  have hun : ¬1 < width (e u) := by
    intro h
    rw [spanNodeEquiv_face hn _ h] at hext
    cases hext
  have hpos := span_width_pos (e u)
  have hdeg := (spanLabel_child_indices hn e he hg ho u hs).1
  rw [hs, Option.map_some, hdeg, kids_eq_nil_of_width_eq_one (by omega)]
  rfl

section OrderedDual

open BGW.PlaneTree

variable {n : ℕ} {D : PolygonDissection n}

/-- At any face, its outdegree is one less than the number of darts in its orbit. -/
theorem outdegree_of_isFaceSuccessorDual {n : ℕ} (hn : 2 ≤ n) {D : PolygonDissection n}
    {t : BGW.PlaneTree} (ht : IsFaceSuccessorDual hn D t) :
    ∀ (u : t.Vertex) (F : faces D), Classical.choose ht u = Sum.inl F →
      (t.fringe? u.1).map BGW.PlaneTree.rootDegree = some (faceDegree F.1 - 1) := by
  classical
  let label := Classical.choose ht
  obtain ⟨hr, ha, hro, hco⟩ := Classical.choose_spec ht
  let e := label.trans (spanNodeEquiv hn D).symm
  obtain ⟨he, hg, ho⟩ := ordered_span_label hn label hr ha hro hco
  intro u F hu
  obtain ⟨s, hs⟩ := u.2
  have hF : spanNodeEquiv hn D (e u) = Sum.inl F :=
    (Equiv.apply_symm_apply _ _).trans hu
  obtain ⟨hP, rfl⟩ := face_label_of_eq hn hF
  have hdeg := (spanLabel_child_indices hn e he hg ho u hs).1
  rw [hs, Option.map_some, hdeg]
  change some (kids (e u)).length = some (faceDegree (faceOf D (back (e u))) - 1)
  rw [faceDegree_back hn D _ hP, Nat.add_sub_cancel]

/-- The interval tree satisfies the adjacency and child order clauses of the dual. -/
theorem exists_isFaceSuccessorDual {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n) :
    ∃ t : BGW.PlaneTree, IsFaceSuccessorDual hn D t := by
  exact ⟨_, spanTree_orderedFaceDual hn D⟩

/-- The plane tree supplied by the [CurienKortchemski2014NonCrossing] existence theorem. -/
noncomputable def dualTree {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n) : BGW.PlaneTree :=
  Classical.choose (exists_isFaceSuccessorDual hn D)

/-- The chosen tree is an ordered dual for the given dissection. -/
theorem isFaceSuccessorDual_dualTree {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n) :
    IsFaceSuccessorDual hn D (dualTree hn D) := by
  exact Classical.choose_spec (exists_isFaceSuccessorDual hn D)

private theorem eq_spanTree_of_isFaceSuccessorDual {t : BGW.PlaneTree} (hn : 2 ≤ n)
    (ht : IsFaceSuccessorDual hn D t) : t = spanTree (top hn D) := by
  obtain ⟨label, hr, ha, hro, hco⟩ := ht
  obtain ⟨he, hg, ho⟩ := ordered_span_label hn label hr ha hro hco
  exact eq_spanTree_of_ordered_label hn _ he hg ho

/-- The root, edges and face order uniquely determine the dual plane tree. -/
theorem eq_dualTree_of_isFaceSuccessorDual {n : ℕ} (hn : 2 ≤ n) {D : PolygonDissection n}
    {t : BGW.PlaneTree} (ht : IsFaceSuccessorDual hn D t) : t = dualTree hn D := by
  exact (eq_spanTree_of_isFaceSuccessorDual hn ht).trans
    (eq_spanTree_of_isFaceSuccessorDual hn (isFaceSuccessorDual_dualTree hn D)).symm

end OrderedDual

/-- Dual outdegrees are face degrees minus one, with `n` additional exterior leaves. -/
noncomputable def dualDegreeMultiset {n : ℕ} (D : PolygonDissection n) : Multiset ℕ :=
  (faces D).1.map (fun F => faceDegree F - 1) + Multiset.replicate n 0

/-- The dual degrees enumerate the face contributions and one zero for each retained side. -/
theorem degrees_dualTree {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n) :
    ((dualTree hn D).degrees : Multiset ℕ) = dualDegreeMultiset D := by
  classical
  let ht := isFaceSuccessorDual_dualTree hn D
  let label := Classical.choose ht
  rw [dualDegreeMultiset, ← multiset_of_face_side_degrees]
  apply BGW.PlaneTree.Internal.degrees_eq_map_labels _ label
  intro u
  cases he : label u with
  | inl F => exact outdegree_of_isFaceSuccessorDual hn ht u F he
  | inr i => exact outdegree_external_of_isFaceSuccessorDual hn ht u i he

/-- The total face defect of a genuine polygon is its number of sides minus two. -/
theorem sum_faceDegree_sub_two {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n) :
    ∑ F ∈ faces D, (faceDegree F - 2) = n - 1 := by
  exact sum_face_defect_of_degrees hn (dualTree hn D) (degrees_dualTree hn D)

/-- The root outdegree counts all darts of the root face except the root dart. -/
theorem rootDegree_dualTree {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n) :
    (dualTree hn D).rootDegree = faceDegree (rootFace D) - 1 := by
  have ht := isFaceSuccessorDual_dualTree hn D
  have hroot := (Classical.choose_spec ht).1
  exact Option.some.inj (outdegree_of_isFaceSuccessorDual hn ht
    ⟨[], BGW.PlaneTree.isVertex_nil _⟩ ⟨rootFace D, rootFace_mem_faces⟩ hroot)

/-- The dual tree has exactly the `n` retained exterior leaves. -/
theorem degreeCount_zero_dualTree {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n) :
    (dualTree hn D).degreeCount 0 = n := by
  rw [BGW.PlaneTree.degreeCount, ← Multiset.coe_count]
  rw [degrees_dualTree, dualDegreeMultiset, Multiset.count_add,
    count_small_face_outdegrees hn (by decide : 0 ≤ 1)]
  simp

/-- Every interior face has degree at least three, so no dual vertex is unary. -/
theorem degreeCount_one_dualTree {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n) :
    (dualTree hn D).degreeCount 1 = 0 := by
  rw [BGW.PlaneTree.degreeCount, ← Multiset.coe_count]
  rw [degrees_dualTree, dualDegreeMultiset, Multiset.count_add,
    count_small_face_outdegrees hn (by decide : 1 ≤ 1)]
  simp [Multiset.mem_replicate]

/-- The finite plane trees of [CurienKortchemski2014NonCrossing] with `n` leaves and no unary
vertices.
This finite target avoids
an almost-sure finiteness bridge from a law on all locally finite trees. -/
abbrev LeafTree (n : ℕ) := BGW.LocallyFinite.LeafOnlyTree n

/-- The dual tree packaged with its leaf and no-unary certificates. -/
noncomputable def dualLeafTree {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n) : LeafTree n :=
  ⟨dualTree hn D, degreeCount_zero_dualTree hn D, degreeCount_one_dualTree hn D⟩

/-- [CurienKortchemski2014NonCrossing] Proposition `prop:bijection`: the duality map is bijective.
-/
theorem bijective_dualLeafTree {n : ℕ} (hn : 2 ≤ n) :
    Function.Bijective (dualLeafTree hn : PolygonDissection n → LeafTree n) := by
  constructor
  · intro D E h
    apply spanTree_top_injective hn
    have hd := eq_spanTree_of_isFaceSuccessorDual hn (isFaceSuccessorDual_dualTree hn D)
    have he := eq_spanTree_of_isFaceSuccessorDual hn (isFaceSuccessorDual_dualTree hn E)
    exact hd.symm.trans ((congrArg Subtype.val h).trans he)
  · intro t
    let D := fromLeafIntervals t.1 t.2.1
    refine ⟨D, Subtype.ext ?_⟩
    exact (eq_spanTree_of_isFaceSuccessorDual hn (isFaceSuccessorDual_dualTree hn D)).trans
      (spanTree_fromLeafIntervals hn t.2.1 t.2.2).symm

/-- The equivalence between dissections and leaf-conditioned, no-unary plane trees. -/
noncomputable def equivLeafTree {n : ℕ} (hn : 2 ≤ n) : PolygonDissection n ≃ LeafTree n :=
  Equiv.ofBijective _ (bijective_dualLeafTree hn)

/-- The forward map of the dissection/tree equivalence is [CurienKortchemski2014NonCrossing]
duality. -/
@[simp] theorem equivLeafTree_apply {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n) :
    equivLeafTree hn D = dualLeafTree hn D := by
  rfl

/-- Reconstructing a dissection and taking its dual returns the original tree. -/
@[simp] theorem dualLeafTree_equivLeafTree_symm {n : ℕ} (hn : 2 ≤ n) (t : LeafTree n) :
    dualLeafTree hn ((equivLeafTree hn).symm t) = t := by
  exact (equivLeafTree hn).apply_symm_apply t

/-- Taking the dual and then reconstructing returns the original dissection. -/
@[simp] theorem equivLeafTree_symm_dualLeafTree {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n) :
    (equivLeafTree hn).symm (dualLeafTree hn D) = D := by
  exact (equivLeafTree hn).symm_apply_apply D

namespace Internal

/-- Compute the dual through the finite enumeration of the maximal subintervals. -/
private theorem dualTree_eq_evaluate_private {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n) :
    dualTree hn D = evaluateSpanTree D n (0, Fin.last n) := by
  rw [eq_spanTree_of_isFaceSuccessorDual hn (isFaceSuccessorDual_dualTree hn D)]
  exact spanTree_eq_evaluate (top hn D) n (by simp)

end Internal

/-- Empty-dissection formula, including the triangle and quadrilateral stars. -/
theorem dualTree_empty {n : ℕ} (hn : 2 ≤ n) :
    dualTree hn (PolygonDissection.empty n) = BGW.PlaneTree.leafStar n := by
  rw [eq_spanTree_of_isFaceSuccessorDual hn (isFaceSuccessorDual_dualTree hn _)]
  let D := PolygonDissection.empty n
  let P := top hn D
  have hP : 1 < width P := by change 1 < width (top hn D); rw [width_top]; omega
  have hc := faceDegree_back hn D P hP
  change faceDegree (faceOf D (back (top hn D))) = _ at hc
  rw [back_top_eq_rootDart, ← rootFace, faceDegree_rootFace_empty hn] at hc
  have hlen : (kids P).length = n := by omega
  apply BGW.PlaneTree.ext
  rw [children_spanTree, BGW.PlaneTree.leafStar_eq, BGW.PlaneTree.children_node]
  calc
    _ = (kids P).map (fun _ => BGW.PlaneTree.leaf) := by
      apply List.map_congr_left
      intro Q hQ
      apply BGW.PlaneTree.ext
      have huw : width Q = 1 := by
        have hpos := span_width_pos Q
        by_contra h
        have hdiag := (span_diagonal_iff hn D Q).mpr ⟨by omega,ne_top_of_kid hn hQ⟩
        exact Finset.notMem_empty _ hdiag
      simp [children_spanTree, kids_eq_nil_of_width_eq_one huw]
    _ = _ := by simp [hlen]

/-- A non-vacuity witness for the ordered-dual specification on every empty dissection. -/
private theorem isFaceSuccessorDual_leafStar_empty {n : ℕ} (hn : 2 ≤ n) :
    IsFaceSuccessorDual hn (PolygonDissection.empty n)
      (BGW.PlaneTree.node (List.replicate n BGW.PlaneTree.leaf)) := by
  rw [← BGW.PlaneTree.leafStar_eq n, ← dualTree_empty hn]
  exact isFaceSuccessorDual_dualTree hn _

/-- The `(0,2)` chord is a genuine quadrilateral diagonal. -/
private theorem isDiagonal_quad02 : IsDiagonal (n := 3) s(0,2) := by
  let _ : Decidable (IsDiagonal (n := 3) s(0,2)) := by
    unfold IsDiagonal IsBoundary boundarySide
    infer_instance
  decide

/-- The first canonical ordered quadrilateral test. -/
private theorem dualTree_quadDiagonal02 :
    dualTree (n := 3) (by decide) (PolygonDissection.singleton s(0,2) isDiagonal_quad02) =
      BGW.PlaneTree.node [BGW.PlaneTree.leaf,
        BGW.PlaneTree.node [BGW.PlaneTree.leaf, BGW.PlaneTree.leaf]] := by
  rw [dualTree_eq_evaluate_private]
  let D : PolygonDissection 3 := PolygonDissection.singleton s(0,2) isDiagonal_quad02
  have h03 : childPairs D (0,3) = [(0,1), (1,3)] := by decide
  have h13 : childPairs D (1,3) = [(1,2), (2,3)] := by decide
  have h01 : childPairs D (0,1) = [] := childPairs_unit D (0,1) (by decide)
  have h12 : childPairs D (1,2) = [] := childPairs_unit D (1,2) (by decide)
  have h23 : childPairs D (2,3) = [] := childPairs_unit D (2,3) (by decide)
  change evaluateSpanTree D 3 (0,3) = _
  simp only [evaluateSpanTree, h03, h13, h01, h12, h23, List.map_cons, List.map_nil]
  rfl

/-- The `(1,3)` chord is a genuine quadrilateral diagonal. -/
private theorem isDiagonal_quad13 : IsDiagonal (n := 3) s(1,3) := by
  let _ : Decidable (IsDiagonal (n := 3) s(1,3)) := by
    unfold IsDiagonal IsBoundary boundarySide
    infer_instance
  decide

/-- The second canonical ordered quadrilateral test. -/
private theorem dualTree_quadDiagonal13 :
    dualTree (n := 3) (by decide) (PolygonDissection.singleton s(1,3) isDiagonal_quad13) =
      BGW.PlaneTree.node [BGW.PlaneTree.node [BGW.PlaneTree.leaf, BGW.PlaneTree.leaf],
        BGW.PlaneTree.leaf] := by
  rw [dualTree_eq_evaluate_private]
  let D : PolygonDissection 3 := PolygonDissection.singleton s(1,3) isDiagonal_quad13
  have h03 : childPairs D (0,3) = [(0,2), (2,3)] := by decide
  have h02 : childPairs D (0,2) = [(0,1), (1,2)] := by decide
  have h01 : childPairs D (0,1) = [] := childPairs_unit D (0,1) (by decide)
  have h12 : childPairs D (1,2) = [] := childPairs_unit D (1,2) (by decide)
  have h23 : childPairs D (2,3) = [] := childPairs_unit D (2,3) (by decide)
  change evaluateSpanTree D 3 (0,3) = _
  simp only [evaluateSpanTree, h03, h02, h01, h12, h23, List.map_cons, List.map_nil]
  rfl

private theorem map_neg_map_neg {n : ℕ} (e : Sym2 (Fin (n+1))) :
    Sym2.map Neg.neg (Sym2.map Neg.neg e) = e := by
  refine Sym2.inductionOn e (fun a b => ?_)
  simp

private theorem isBoundary_map_neg {n : ℕ} {e : Sym2 (Fin (n+1))}
    (he : IsBoundary e) : IsBoundary (Sym2.map Neg.neg e) := by
  obtain ⟨i, rfl⟩ := he
  refine ⟨-i-1, ?_⟩
  simp [boundarySide, Sym2.map_mk, sub_eq_add_neg, add_comm]

/-- Negating a vertex label preserves genuine diagonals and reverses orientation. -/
theorem isDiagonal_map_neg {n : ℕ} {e : Sym2 (Fin (n+1))}
    (he : IsDiagonal e) : IsDiagonal (Sym2.map Neg.neg e) := by
  refine ⟨?_, fun hb => he.2 ?_⟩
  · intro hd
    apply he.1
    exact (Sym2.isDiag_map neg_injective).mp hd
  · have hh := isBoundary_map_neg hb
    simpa only [map_neg_map_neg, Sym2.map_mk, neg_neg] using hh

private theorem cross_map_neg {n : ℕ} {e f : Sym2 (Fin (n+1))}
    (h : Cross e f) : Cross (Sym2.map Neg.neg e) (Sym2.map Neg.neg f) := by
  obtain ⟨a, b, c, d, rfl, rfl, hb, hd⟩ := h
  refine ⟨-c, -b, -a, -d, Sym2.eq_swap, rfl, ?_, ?_⟩
  · simp only [CyclicBetween, neg_sub_neg] at hb ⊢
    fin_omega
  · simp only [CyclicBetween, neg_sub_neg] at hd ⊢
    fin_omega

/-- Crossing is invariant under the orientation-reversing relabelling. -/
theorem cross_map_neg_iff {n : ℕ} {e f : Sym2 (Fin (n+1))} :
    Cross (Sym2.map Neg.neg e) (Sym2.map Neg.neg f) ↔ Cross e f := by
  constructor
  · intro h
    have hh := cross_map_neg h
    simpa only [map_neg_map_neg, Sym2.map_mk, neg_neg] using hh
  · exact cross_map_neg

/-- The same finsets interpreted with the clockwise orientation of [CurienHaasKortchemski2015],
relabelled to [CurienKortchemski2014NonCrossing]. -/
def reflect {n : ℕ} (D : PolygonDissection n) : PolygonDissection n where
  diagonals := D.diagonals.image (Sym2.map Neg.neg)
  isDiagonal := by
    intro e he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
    exact isDiagonal_map_neg (D.isDiagonal f hf)
  noncrossing := by
    intro e he f hf
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    obtain ⟨f', hf', rfl⟩ := Finset.mem_image.mp hf
    rw [cross_map_neg_iff]
    exact D.noncrossing e' he' f' hf'

/-- Reflection is an involution on dissections. -/
@[simp] theorem reflect_reflect {n : ℕ} (D : PolygonDissection n) : reflect (reflect D) = D := by
  apply PolygonDissection.ext
  ext e
  simp only [reflect, Finset.mem_image]
  constructor
  · rintro ⟨f, ⟨g, hg, rfl⟩, rfl⟩
    simpa only [map_neg_map_neg] using hg
  · intro he
    exact ⟨Sym2.map Neg.neg e, ⟨e, he, rfl⟩, map_neg_map_neg e⟩

/-- The native clockwise carrier of [CurienHaasKortchemski2015]. Its geometric domain is `3 ≤ m`; at
`m =
0`, the
polygon index uses saturated natural subtraction `m - 1 = 0`. -/
structure ClockwiseDissection (m : ℕ) where
  /-- The underlying dissection of an `m`-gon, encoded with saturated size `m - 1`. -/
  dissection : PolygonDissection (m-1)

/-- The type-safe [CurienKortchemski2014NonCrossing]/[CurienHaasKortchemski2015] orientation and
polygon-size adapter. -/
def reflectToClockwise {n : ℕ} : PolygonDissection n ≃ ClockwiseDissection (n+1) where
  toFun D := ⟨reflect D⟩
  invFun D := reflect D.dissection
  left_inv D := reflect_reflect D
  right_inv D := by
    cases D
    simp only [reflect_reflect]

private theorem reflectToClockwise_symm_apply {n : ℕ} (D : ClockwiseDissection (n+1)) :
    (reflectToClockwise (n := n)).symm D = reflect D.dissection := rfl

/-- The root side `(0,last)` of [CurienHaasKortchemski2015] on the raw carrier of size `n+1`. -/
def clockwiseRootSide (n : ℕ) : Sym2 (Fin (n+1)) := s(0,Fin.last n)

/-- The native [CurienHaasKortchemski2015] root dart `(0,last)` in clockwise orientation. -/
def clockwiseRootDart (n : ℕ) : Dart n := (0,Fin.last n)

/-- Vertexwise negation on darts. -/
def negDart {n : ℕ} (d : Dart n) : Dart n := (-d.1,-d.2)

/-- Reflection identifies the [CurienHaasKortchemski2015] and [CurienKortchemski2014NonCrossing]
root sides. -/
theorem mapNeg_clockwiseRootSide {n : ℕ} :
    Sym2.map Neg.neg (clockwiseRootSide n) = rootSide n := by
  simp [clockwiseRootSide, rootSide, Sym2.map_mk]

/-- Dart negation sends the native root dart of [CurienHaasKortchemski2015] to
the root dart of [CurienKortchemski2014NonCrossing]. -/
theorem negDart_clockwiseRootDart {n : ℕ} : negDart (clockwiseRootDart n) = rootDart n := by
  simp [negDart, clockwiseRootDart, rootDart]

/-- Native [CurienHaasKortchemski2015] validity uses both diagonal orientations and boundary darts
`(i,i-1)`. -/
def IsClockwiseDart {n : ℕ} (D : ClockwiseDissection (n+1)) (d : Dart n) : Prop :=
  s(d.1,d.2) ∈ D.dissection.diagonals ∨ ∃ i, d = (i,i-1)

/-- The finite set of native [CurienHaasKortchemski2015] darts. -/
noncomputable def clockwiseDarts {n : ℕ} (D : ClockwiseDissection (n+1)) : Finset (Dart n) := by
  classical
  exact Finset.univ.filter (IsClockwiseDart D)

/-- Membership in native [CurienHaasKortchemski2015] darts unfolds to their defining predicate. -/
@[simp] theorem mem_clockwiseDarts {n : ℕ} {D : ClockwiseDissection (n+1)} {d : Dart n} :
    d ∈ clockwiseDarts D ↔ IsClockwiseDart D d := by
  classical
  simp [clockwiseDarts]

private theorem negDart_negDart {n : ℕ} (d : Dart n) : negDart (negDart d) = d := by
  apply Prod.ext <;> simp [negDart]

private theorem mem_diagonals_reflect_neg {n : ℕ} {D : PolygonDissection n}
    {a b : Fin (n+1)} :
    s(-a,-b) ∈ (reflect D).diagonals ↔ s(a,b) ∈ D.diagonals := by
  simp only [reflect, Finset.mem_image]
  constructor
  · rintro ⟨e, he, h⟩
    have hh := congrArg (Sym2.map Neg.neg) h
    have heq : e = s(a,b) := by simpa only [map_neg_map_neg, Sym2.map_mk, neg_neg] using hh
    rwa [heq] at he
  · intro he
    exact ⟨s(a,b), he, by simp [Sym2.map_mk]⟩

private theorem isEdge_reflect_neg {n : ℕ} {D : PolygonDissection n} {a b : Fin (n+1)} :
    IsEdge (reflect D) s(-a,-b) ↔ IsEdge D s(a,b) := by
  constructor
  · rintro (⟨i, hi⟩ | he)
    · have hb := isBoundary_map_neg (e := s(-a,-b)) ⟨i, hi⟩
      exact Or.inl (by simpa only [Sym2.map_mk, neg_neg] using hb)
    · exact Or.inr (mem_diagonals_reflect_neg.mp he)
  · rintro (⟨i, hi⟩ | he)
    · have hb := isBoundary_map_neg (e := s(a,b)) ⟨i, hi⟩
      exact Or.inl (by simpa only [Sym2.map_mk] using hb)
    · exact Or.inr (mem_diagonals_reflect_neg.mpr he)

/-- Dart negation exactly transports native [CurienHaasKortchemski2015] validity to
[CurienKortchemski2014NonCrossing] validity. -/
theorem mem_darts_negDart {n : ℕ} (D : ClockwiseDissection (n+1)) (d : Dart n) :
    d ∈ clockwiseDarts D ↔ negDart d ∈ darts ((reflectToClockwise (n := n)).symm D) := by
  rw [mem_clockwiseDarts, mem_darts, IsClockwiseDart, IsDart]
  change (s(d.1,d.2) ∈ D.dissection.diagonals ∨ ∃ i, d = (i,i-1)) ↔
    (s(-d.1,-d.2) ∈ (reflect D.dissection).diagonals ∨
      ∃ i, (-d.1,-d.2) = (i,i+1))
  rw [mem_diagonals_reflect_neg]
  constructor
  · rintro (h | ⟨i, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨-i, by simp [sub_eq_add_neg, add_comm]⟩
  · rintro (h | ⟨i, hi⟩)
    · exact Or.inl h
    · apply Or.inr
      refine ⟨-i, ?_⟩
      apply Prod.ext
      · have hf := congrArg Prod.fst hi
        simp only at hf
        apply neg_injective
        simp [hf]
      · have hs := congrArg Prod.snd hi
        simp only at hs
        apply neg_injective
        simp [hs, sub_eq_add_neg, add_comm]

/-- Native [CurienHaasKortchemski2015] successor uses eligible-neighbour offsets `(w-u).val` and
fallback `u`. -/
noncomputable def clockwiseNextVertex {n : ℕ} (D : ClockwiseDissection (n+1)) (v u : Fin (n+1)) :
    Fin (n+1) := by
  classical
  exact if h : {w | w ≠ u ∧ IsEdge D.dissection s(v,w)}.Nonempty then
    Function.argminOn (fun w : Fin (n+1) => (w-u).val) _ h
  else u

/-- Native [CurienHaasKortchemski2015] face successor. -/
noncomputable def clockwiseNextDart {n : ℕ} (D : ClockwiseDissection (n+1)) (d : Dart n) : Dart n :=
  (d.2, clockwiseNextVertex D d.2 d.1)

private theorem clockwiseNonempty_nextVertex {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n+1))
    {d : Dart n} (hd : d ∈ clockwiseDarts D) :
    {w | w ≠ d.1 ∧ IsEdge D.dissection s(d.2,w)}.Nonempty := by
  have hd31 := (mem_darts_negDart D d).mp hd
  obtain ⟨w, hw⟩ := nonempty_nextVertex hn ((reflectToClockwise (n := n)).symm D) hd31
  refine ⟨-w, ?_, ?_⟩
  · intro h
    apply hw.1
    apply neg_injective
    simpa only [neg_neg, negDart] using h
  · rw [reflectToClockwise_symm_apply] at hw
    have hwedge : IsEdge (reflect D.dissection) s(-d.2,-(-w)) := by
      simpa [negDart] using hw.2
    have he := (isEdge_reflect_neg (D := D.dissection)
      (a := d.2) (b := -w)).mp hwedge
    simpa only [neg_neg] using he

private theorem clockwiseNextVertex_ne {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n+1))
    {d : Dart n} (hd : d ∈ clockwiseDarts D) : clockwiseNextVertex D d.2 d.1 ≠ d.1 := by
  classical
  rw [clockwiseNextVertex, dite_eq_left (clockwiseNonempty_nextVertex hn D hd)]
  exact (Function.argminOn_mem
    (fun w : Fin (n+1) => (w-d.1).val)
    {w | w ≠ d.1 ∧ IsEdge D.dissection s(d.2,w)}
    (clockwiseNonempty_nextVertex hn D hd)).1

private theorem clockwiseIsEdge_nextVertex {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n+1))
    {d : Dart n} (hd : d ∈ clockwiseDarts D) :
    IsEdge D.dissection s(d.2,clockwiseNextVertex D d.2 d.1) := by
  classical
  unfold clockwiseNextVertex
  split_ifs with h
  · exact (Function.argminOn_mem
      (fun w : Fin (n+1) => (w-d.1).val)
      {w | w ≠ d.1 ∧ IsEdge D.dissection s(d.2,w)} h).2
  · exact (h (clockwiseNonempty_nextVertex hn D hd)).elim

private theorem clockwiseNextVertex_le {n : ℕ} (D : ClockwiseDissection (n+1)) {u v w : Fin (n+1)}
    (hwu : w ≠ u) (hw : IsEdge D.dissection s(v,w)) :
    (clockwiseNextVertex D v u-u).val ≤ (w-u).val := by
  classical
  rw [clockwiseNextVertex]
  split_ifs with h
  · exact Function.argminOn_le (fun w : Fin (n+1) => (w-u).val)
      {w | w ≠ u ∧ IsEdge D.dissection s(v,w)}
      (show w ≠ u ∧ IsEdge D.dissection s(v,w) from ⟨hwu, hw⟩)
  · simp

/-- Negation conjugates the native clockwise successor to the [CurienKortchemski2014NonCrossing]
successor on valid darts. -/
theorem nextDart_negDart {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n+1)) {d : Dart n}
    (hd : d ∈ clockwiseDarts D) :
    nextDart ((reflectToClockwise (n := n)).symm D) (negDart d) = negDart (clockwiseNextDart D d) := by
  let E := (reflectToClockwise (n := n)).symm D
  let x := nextVertex E (-d.2) (-d.1)
  let y := clockwiseNextVertex D d.2 d.1
  have hd31 := (mem_darts_negDart D d).mp hd
  have hxne : x ≠ -d.1 := nextVertex_ne hn E hd31
  have hxedge : IsEdge E s(-d.2,x) := isEdge_nextVertex hn E hd31
  have hyne : y ≠ d.1 := clockwiseNextVertex_ne hn D hd
  have hyedge : IsEdge D.dissection s(d.2,y) := clockwiseIsEdge_nextVertex hn D hd
  have hxne' : -x ≠ d.1 := by
    intro h
    apply hxne
    apply neg_injective
    simpa only [neg_neg] using h
  have hxedge' : IsEdge D.dissection s(d.2,-x) := by
    have hsymm : E = reflect D.dissection := rfl
    rw [hsymm] at hxedge
    have hxedge31 : IsEdge (reflect D.dissection) s(-d.2,-(-x)) := by
      simpa using hxedge
    have he := (isEdge_reflect_neg (D := D.dissection) (a := d.2) (b := -x)).mp hxedge31
    simpa only [neg_neg] using he
  have hy : -y = x := by
    apply eq_nextVertex_of_le E (u := -d.1) (v := -d.2)
    · exact neg_injective.ne hyne
    · exact isEdge_reflect_neg.mpr hyedge
    · have hmin := clockwiseNextVertex_le D hxne' hxedge'
      change ((-d.1)-(-y)).val ≤ ((-d.1)-x).val
      rw [neg_sub_neg]
      have hxval : ((-d.1)-x).val = ((-x)-d.1).val := by
        congr 1
        abel
      rw [hxval]
      exact hmin
  simp only [nextDart, negDart, clockwiseNextDart]
  apply Prod.ext
  · rfl
  · exact hy.symm

private theorem isClockwiseDart_nextDart {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n+1))
    {d : Dart n} (hd : d ∈ clockwiseDarts D) : clockwiseNextDart D d ∈ clockwiseDarts D := by
  apply (mem_darts_negDart D (clockwiseNextDart D d)).mpr
  rw [← nextDart_negDart hn D hd]
  exact isDart_nextDart ((mem_darts_negDart D d).mp hd)

private theorem isClockwiseDart_iterate_nextDart {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n+1))
    {d : Dart n} (hd : d ∈ clockwiseDarts D) (k : ℕ) : (clockwiseNextDart D)^[k] d ∈ clockwiseDarts D := by
  induction k with
  | zero => simpa only [Function.iterate_zero_apply] using hd
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact isClockwiseDart_nextDart hn D ih

/-- Ordered [CurienHaasKortchemski2015] and [CurienKortchemski2014NonCrossing] orbit iterates
correspond termwise under dart negation. -/
theorem iterate_nextDart_negDart {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n+1))
    {d : Dart n} (hd : d ∈ clockwiseDarts D) (k : ℕ) :
    (nextDart ((reflectToClockwise (n := n)).symm D))^[k] (negDart d) =
      negDart ((clockwiseNextDart D)^[k] d) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact nextDart_negDart hn D (isClockwiseDart_iterate_nextDart hn D hd k)

/-- The native [CurienHaasKortchemski2015] bounded face orbit. -/
noncomputable def clockwiseFaceOf {n : ℕ} (D : ClockwiseDissection (n+1)) (d : Dart n) : Finset (Dart n) :=
  (List.iterate (clockwiseNextDart D) d (Fintype.card (Dart n))).toFinset

/-- Valid native [CurienHaasKortchemski2015] and [CurienKortchemski2014NonCrossing] faces correspond
under dart negation. -/
theorem faceOf_negDart {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n+1)) {d : Dart n}
    (hd : d ∈ clockwiseDarts D) :
    (faceOf ((reflectToClockwise (n := n)).symm D) (negDart d)).image negDart = clockwiseFaceOf D d := by
  ext e
  simp only [Finset.mem_image, clockwiseFaceOf, List.mem_toFinset, List.mem_iterate]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_faceOf_iff] at hx
    obtain ⟨k, hk, hkx⟩ := hx
    refine ⟨k, hk, ?_⟩
    rw [iterate_nextDart_negDart hn D hd k] at hkx
    rw [← hkx, negDart_negDart]
  · rintro ⟨k, hk, hke⟩
    refine ⟨negDart e, ?_, negDart_negDart e⟩
    rw [mem_faceOf_iff]
    refine ⟨k, hk, ?_⟩
    rw [iterate_nextDart_negDart hn D hd k, hke]

private theorem clockwiseRootDart_mem {n : ℕ} (D : ClockwiseDissection (n+1)) :
    clockwiseRootDart n ∈ clockwiseDarts D := by
  apply mem_clockwiseDarts.mpr
  apply Or.inr
  refine ⟨0, ?_⟩
  simp only [clockwiseRootDart, zero_sub]
  congr 2
  apply Fin.ext
  simp

/-- The native [CurienHaasKortchemski2015] root face corresponds to
the root face of [CurienKortchemski2014NonCrossing] with reversed labels. -/
theorem rootFace_negDart {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n+1)) :
    (rootFace ((reflectToClockwise (n := n)).symm D)).image negDart = clockwiseFaceOf D (clockwiseRootDart n) := by
  rw [rootFace, ← negDart_clockwiseRootDart]
  exact faceOf_negDart hn D (clockwiseRootDart_mem D)

/-- The unplanted dual of [CurienHaasKortchemski2015], in face-successor order, is the mirror
of the drawn tree. -/
noncomputable def clockwiseSuccessorDualTree {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n+1)) :
    BGW.PlaneTree :=
  dualTree hn ((reflectToClockwise (n := n)).symm D)

/-- The unplanted dual tree of [CurienHaasKortchemski2015] has `n = (n+1)-1` leaves. -/
theorem degreeCount_zero_clockwiseSuccessorDualTree {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n+1)) :
    (clockwiseSuccessorDualTree hn D).degreeCount 0 = n := by
  exact degreeCount_zero_dualTree hn _

/-- Transporting [CurienKortchemski2014NonCrossing] to [CurienHaasKortchemski2015] and taking
the dual in [CurienHaasKortchemski2015] recovers the original [CurienKortchemski2014NonCrossing]
dual. -/
@[simp] theorem clockwiseSuccessorDualTree_reflectToClockwise {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n) :
    clockwiseSuccessorDualTree hn (reflectToClockwise D) = dualTree hn D := by
  rw [clockwiseSuccessorDualTree, Equiv.symm_apply_apply]

/-- The unplanted dual tree of [CurienHaasKortchemski2015] has no unary vertex. -/
theorem degreeCount_one_clockwiseSuccessorDualTree {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n+1)) :
    (clockwiseSuccessorDualTree hn D).degreeCount 1 = 0 := by
  exact degreeCount_one_dualTree hn _

/-- The first native quadrilateral of [CurienHaasKortchemski2015], in successor order. -/
private theorem clockwiseSuccessorDualTree_quadDiagonal02 :
    clockwiseSuccessorDualTree (n := 3) (by decide)
        ⟨PolygonDissection.singleton s(0,2) isDiagonal_quad02⟩ =
      BGW.PlaneTree.node [BGW.PlaneTree.leaf,
        BGW.PlaneTree.node [BGW.PlaneTree.leaf, BGW.PlaneTree.leaf]] := by
  unfold clockwiseSuccessorDualTree
  rw [reflectToClockwise_symm_apply]
  have h : reflect (PolygonDissection.singleton s(0,2) isDiagonal_quad02) =
      PolygonDissection.singleton s(0,2) isDiagonal_quad02 := PolygonDissection.ext rfl
  rw [h]
  exact dualTree_quadDiagonal02

/-- The second native quadrilateral of [CurienHaasKortchemski2015], in successor order. -/
private theorem clockwiseSuccessorDualTree_quadDiagonal13 :
    clockwiseSuccessorDualTree (n := 3) (by decide)
        ⟨PolygonDissection.singleton s(1,3) isDiagonal_quad13⟩ =
      BGW.PlaneTree.node [BGW.PlaneTree.node [BGW.PlaneTree.leaf, BGW.PlaneTree.leaf],
        BGW.PlaneTree.leaf] := by
  unfold clockwiseSuccessorDualTree
  rw [reflectToClockwise_symm_apply]
  have h : reflect (PolygonDissection.singleton s(1,3) isDiagonal_quad13) =
      PolygonDissection.singleton s(1,3) isDiagonal_quad13 := PolygonDissection.ext (by decide)
  rw [h]
  exact dualTree_quadDiagonal13

/-- The `(0,2)` chord is a genuine pentagon diagonal. -/
private theorem isDiagonal_pentagon02 : IsDiagonal (n := 4) s(0,2) := by
  let _ : Decidable (IsDiagonal (n := 4) s(0,2)) := by
    unfold IsDiagonal IsBoundary boundarySide
    infer_instance
  decide

/-- Negation moves the pentagon chord `(0,2)` to the genuinely different chord `(0,3)`. -/
private theorem reflectToClockwise_pentagonChord02 :
    (reflectToClockwise (PolygonDissection.singleton s(0,2) isDiagonal_pentagon02)).dissection.diagonals =
      {s(0,3)} := by
  rfl

/-- Plane trees with a certified unary root, the planted carrier of [CurienHaasKortchemski2015]. -/
abbrev PlantedTree := {t : BGW.PlaneTree // t.rootDegree = 1}

/-- Plant a plane tree by attaching it as the unique child of a new root. -/
def plantTree (t : BGW.PlaneTree) : PlantedTree :=
  ⟨BGW.PlaneTree.plant t, by simp [BGW.PlaneTree.plant, BGW.PlaneTree.rootDegree]⟩

/-- Remove a planted root, using its certificate rather than an arbitrary default tree. -/
def unplantTree (t : PlantedTree) : BGW.PlaneTree :=
  (t.1.children.head?).get (by
    have ht : t.1.children.length = 1 := t.2
    cases hc : t.1.children with
    | nil => simp [BGW.PlaneTree.rootDegree, hc] at ht
    | cons u us => simp)

/-- Unplanting cancels planting. -/
@[simp] theorem unplantTree_plantTree (t : BGW.PlaneTree) : unplantTree (plantTree t) = t := by
  simp [unplantTree, plantTree, BGW.PlaneTree.plant]

/-- Planting the unique child reconstructs a planted tree. -/
theorem plantTree_unplantTree (t : PlantedTree) : plantTree (unplantTree t) = t := by
  apply Subtype.ext
  have ht : t.1.children.length = 1 := t.2
  cases hc : t.1.children with
  | nil => simp [BGW.PlaneTree.rootDegree, hc] at ht
  | cons u us =>
    have hus : us = [] := by
      rw [hc] at ht
      simp only [List.length_cons] at ht
      exact List.length_eq_zero_iff.mp (by omega)
    subst us
    have hu : unplantTree t = u := by
      simp [unplantTree, hc]
    rw [hu]
    apply BGW.PlaneTree.ext
    simp [plantTree, BGW.PlaneTree.plant, hc]

/-- The certified equivalence between plane trees and planted trees. -/
def plantEquiv : BGW.PlaneTree ≃ PlantedTree where
  toFun := plantTree
  invFun := unplantTree
  left_inv := unplantTree_plantTree
  right_inv := plantTree_unplantTree

private theorem degreeCount_zero_plantTree (t : BGW.PlaneTree) :
    (plantTree t).1.degreeCount 0 = t.degreeCount 0 := by
  simp [plantTree, BGW.PlaneTree.degreeCount, BGW.PlaneTree.plant,
    BGW.PlaneTree.degrees_node]

private theorem degreeCount_one_plantTree (t : BGW.PlaneTree) :
    (plantTree t).1.degreeCount 1 = 1 + t.degreeCount 1 := by
  simp [plantTree, BGW.PlaneTree.degreeCount, BGW.PlaneTree.plant,
    BGW.PlaneTree.degrees_node, Nat.add_comm]

/-- The planted dual in successor order, with the exterior root-side vertex retained. -/
noncomputable def clockwiseSuccessorPlantedDualTree {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n+1)) :
    PlantedTree :=
  plantTree (clockwiseSuccessorDualTree hn D)

/-- The retained root-side leaf of [CurienHaasKortchemski2015] has exactly the unplanted dual below
it.
-/
@[simp] theorem children_clockwiseSuccessorPlantedDualTree {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n+1)) :
    (clockwiseSuccessorPlantedDualTree hn D).1.children = [clockwiseSuccessorDualTree hn D] := by
  rfl

/-- Planting preserves the `n` outdegree-zero vertices of the dual tree in
[CurienHaasKortchemski2015].
-/
theorem degreeCount_zero_clockwiseSuccessorPlantedDualTree {n : ℕ} (hn : 2 ≤ n)
    (D : ClockwiseDissection (n+1)) : (clockwiseSuccessorPlantedDualTree hn D).1.degreeCount 0 = n := by
  have h := degreeCount_zero_clockwiseSuccessorDualTree hn D
  simpa [clockwiseSuccessorPlantedDualTree, plantTree, BGW.PlaneTree.plant, BGW.PlaneTree.degreeCount]
    using h

/-- The retained root-side leaf, which has graph degree one in [CurienHaasKortchemski2015], is the
planted dual's only
outdegree-one vertex. -/
theorem degreeCount_one_clockwiseSuccessorPlantedDualTree {n : ℕ} (hn : 2 ≤ n)
    (D : ClockwiseDissection (n+1)) : (clockwiseSuccessorPlantedDualTree hn D).1.degreeCount 1 = 1 := by
  have h := degreeCount_one_clockwiseSuccessorDualTree hn D
  simpa [clockwiseSuccessorPlantedDualTree, plantTree, BGW.PlaneTree.plant, BGW.PlaneTree.degreeCount]
    using h

/-- The drawn planted dual of [CurienHaasKortchemski2015] has one vertex for every face and exterior
side. -/
def IsClockwiseMirroredPlantedDual {n : ℕ} (D : ClockwiseDissection (n+1)) (t : PlantedTree) : Prop := by
  classical
  let nativeFaces := (clockwiseDarts D).image (clockwiseFaceOf D)
  let connects : Dart n → (nativeFaces ⊕ Fin (n+1)) → Prop := fun d x =>
    match x with
    | Sum.inl G => s(d.1,d.2) ∈ D.dissection.diagonals ∧ (d.2,d.1) ∈ G.1
    | Sum.inr i => d = (i,i-1)
  let adjacent : (nativeFaces ⊕ Fin (n+1)) → (nativeFaces ⊕ Fin (n+1)) → Prop :=
    fun x y => match x, y with
    | Sum.inl F, _ => ∃ d ∈ F.1, connects d y
    | Sum.inr _, Sum.inl G => ∃ d ∈ G.1, connects d x
    | Sum.inr _, Sum.inr _ => False
  exact 2 ≤ n ∧ ∃ label : t.1.Vertex ≃ (nativeFaces ⊕ Fin (n+1)),
    label ⟨[], BGW.PlaneTree.isVertex_nil t.1⟩ = Sum.inr 0 ∧
    (∀ u v, t.1.vertexGraph.Adj u v ↔ adjacent (label u) (label v)) ∧
    ∀ (p u : t.1.Vertex) (k : ℕ) (F : nativeFaces),
      p.1 ++ [k] = u.1 → label u = Sum.inl F →
      ∀ a ∈ F.1, connects a (label p) →
        ∀ (v w : t.1.Vertex) (i j : ℕ),
          v.1 = u.1 ++ [i] → w.1 = u.1 ++ [j] →
          (i < j ↔ ∃ b ∈ F.1, ∃ c ∈ F.1, connects b (label v) ∧ connects c (label w) ∧
            ∃ r s : ℕ, 0 < r ∧ r < s ∧ s < F.1.card ∧
              (clockwiseNextDart D)^[r] a = c ∧ (clockwiseNextDart D)^[s] a = b)

/-- The drawn unplanted dual is obtained by deleting the planted root and its incident edge. -/
def IsClockwiseMirroredDual {n : ℕ} (D : ClockwiseDissection (n+1)) (t : BGW.PlaneTree) : Prop :=
  IsClockwiseMirroredPlantedDual D (plantTree t)

private noncomputable def clockwiseFaceModel {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n+1)) :
    ClockwiseFaceModel ((reflectToClockwise (n := n)).symm D) where
  diagonals := D.dissection.diagonals
  validDarts := clockwiseDarts D
  face := clockwiseFaceOf D
  next := clockwiseNextDart D
  mem_valid := mem_darts_negDart D
  map_face := fun _ h => faceOf_negDart hn D h
  map_diagonal := fun _ => mem_diagonals_reflect_neg.symm
  map_iterate := fun _ h => iterate_nextDart_negDart hn D h

/-- Mirroring the transported unplanted dual gives exactly the tree drawn by
the rule of [CurienHaasKortchemski2015]. -/
theorem isClockwiseMirroredDual_iff_eq_mirror {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n+1))
    (t : BGW.PlaneTree) : IsClockwiseMirroredDual D t ↔ t = (clockwiseSuccessorDualTree hn D).mirror := by
  have hnative : IsClockwiseMirroredDual D t ↔
      ClockwiseOrderedDual (clockwiseFaceModel hn D) (BGW.PlaneTree.node [t]) := by
    simp only [IsClockwiseMirroredDual, IsClockwiseMirroredPlantedDual, ClockwiseOrderedDual, ClockwiseTreeOrder,
      clockwiseFaces, clockwiseAdj, clockwiseChildPair, clockwiseBefore, clockwiseConnects,
      clockwiseFaceModel, plantTree, BGW.PlaneTree.plant]
    refine ⟨fun ⟨_,label,hr,ha,ho⟩ => ⟨label,hr,?_,?_⟩,
      fun ⟨label,hr,ha,ho⟩ => ⟨hn,label,hr,?_,?_⟩⟩
    all_goals
      first
      | intro u v
        have h := ha u v
        generalize label u = x at h ⊢
        generalize label v = y at h ⊢
        cases x <;> cases y <;> exact h
      | intro p u k F hpu hu a ha' hp v w i j hv hw
        have h := ho p u k F hpu hu a ha'
        generalize label p = x at h hp
        cases x <;> specialize h hp v w i j hv hw
        all_goals
          generalize label v = y at h ⊢
          generalize label w = z at h ⊢
          cases y <;> cases z <;> exact h
  have hmirror := BGW.PlaneTree.Internal.reverse_involutive
    BGW.PlaneTree.mirror BGW.PlaneTree.mirror_node
  have hclock := clockwiseOrderedDual_iff (clockwiseFaceModel hn D)
    BGW.PlaneTree.mirror BGW.PlaneTree.mirror_node t.mirror
  rw [hmirror t] at hclock
  refine hnative.trans (hclock.trans ⟨?_,?_⟩)
  · intro ht
    have he := eq_dualTree_of_isFaceSuccessorDual hn ht
    exact (hmirror t).symm.trans (congrArg BGW.PlaneTree.mirror he)
  · intro he
    rw [he, hmirror]
    exact isFaceSuccessorDual_dualTree hn _

/-- The native planted construction retains the exterior root-side vertex above the mirror. -/
theorem isClockwiseMirroredPlantedDual_iff_eq_plant_mirror {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n+1))
    (t : PlantedTree) :
    IsClockwiseMirroredPlantedDual D t ↔ t = plantTree (clockwiseSuccessorDualTree hn D).mirror := by
  let s := unplantTree t
  have he : plantTree s = t := plantTree_unplantTree t
  rw [← he]
  change IsClockwiseMirroredDual D s ↔ _
  rw [isClockwiseMirroredDual_iff_eq_mirror hn D]
  exact ⟨congrArg plantTree, fun h => by simpa using congrArg unplantTree h⟩

/-- The four diagonals in the octagon figure of [CurienHaasKortchemski2015] are genuine. -/
private theorem clockwiseFigure_diagonal :
    ∀ e ∈ ({s(1,7), s(1,6), s(2,4), s(4,6)} : Finset (Sym2 (Fin 8))),
      IsDiagonal (n := 7) e := by
  let _ : DecidablePred (IsDiagonal (n := 7)) := fun e => by
    unfold IsDiagonal IsBoundary boundarySide
    infer_instance
  decide

/-- The four diagonals in the octagon figure of [CurienHaasKortchemski2015] do not cross. -/
private theorem clockwiseFigure_noncrossing :
    ∀ e ∈ ({s(1,7), s(1,6), s(2,4), s(4,6)} : Finset (Sym2 (Fin 8))),
      ∀ f ∈ ({s(1,7), s(1,6), s(2,4), s(4,6)} : Finset (Sym2 (Fin 8))),
        ¬Cross (n := 7) e f := by
  let _ : DecidableRel (Cross (n := 7)) := fun e f => by
    unfold Cross CyclicBetween
    infer_instance
  decide

/-- The native clockwise labelling of the octagon in the figure of [CurienHaasKortchemski2015]. -/
private def clockwiseFigureDissection : ClockwiseDissection 8 :=
  ⟨⟨{s(1,7), s(1,6), s(2,4), s(4,6)}, clockwiseFigure_diagonal, clockwiseFigure_noncrossing⟩⟩

/-- The unplanted tree in the figure of [CurienHaasKortchemski2015], with children listed from left
to
right. -/
private def clockwiseFigureTree : BGW.PlaneTree :=
  let leaf := BGW.PlaneTree.leaf
  let cherry := BGW.PlaneTree.node [leaf, leaf]
  BGW.PlaneTree.node
    [leaf, BGW.PlaneTree.node [BGW.PlaneTree.node [leaf, cherry, cherry], leaf]]

/-- The native octagon test exercises moved diagonals and the order at three levels. -/
private theorem mirror_clockwiseSuccessorDualTree_figure :
    (clockwiseSuccessorDualTree (n := 7) (by decide) clockwiseFigureDissection).mirror = clockwiseFigureTree := by
  unfold clockwiseSuccessorDualTree
  rw [dualTree_eq_evaluate_private]
  let D : PolygonDissection 7 := (reflectToClockwise (n := 7)).symm clockwiseFigureDissection
  have h07 : childPairs D (0,7) = [(0,6), (6,7)] := by decide
  have h06 : childPairs D (0,6) = [(0,1), (1,6)] := by decide
  have h16 : childPairs D (1,6) = [(1,3), (3,5), (5,6)] := by decide
  have h13 : childPairs D (1,3) = [(1,2), (2,3)] := by decide
  have h35 : childPairs D (3,5) = [(3,4), (4,5)] := by decide
  have h01 : childPairs D (0,1) = [] := childPairs_unit D (0,1) (by decide)
  have h12 : childPairs D (1,2) = [] := childPairs_unit D (1,2) (by decide)
  have h23 : childPairs D (2,3) = [] := childPairs_unit D (2,3) (by decide)
  have h34 : childPairs D (3,4) = [] := childPairs_unit D (3,4) (by decide)
  have h45 : childPairs D (4,5) = [] := childPairs_unit D (4,5) (by decide)
  have h56 : childPairs D (5,6) = [] := childPairs_unit D (5,6) (by decide)
  have h67 : childPairs D (6,7) = [] := childPairs_unit D (6,7) (by decide)
  change (evaluateSpanTree D 7 (0,7)).mirror = _
  simp only [evaluateSpanTree, h07, h06, h16, h13, h35, h01, h12, h23, h34, h45, h56, h67,
    List.map_cons, List.map_nil]
  simp [clockwiseFigureTree, BGW.PlaneTree.leaf, BGW.PlaneTree.mirror_node]

/-- The pictured unary root corresponds to the exterior vertex on the native side `(0,7)`. -/
private theorem isClockwiseMirroredPlantedDual_figure :
    IsClockwiseMirroredPlantedDual (n := 7) clockwiseFigureDissection (plantTree clockwiseFigureTree) := by
  exact (isClockwiseMirroredPlantedDual_iff_eq_plant_mirror (by decide) clockwiseFigureDissection _).mpr
    (congrArg plantTree mirror_clockwiseSuccessorDualTree_figure.symm)

end BGW.Combinatorics.Dissection
