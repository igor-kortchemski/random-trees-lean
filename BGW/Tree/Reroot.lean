/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Tree.Geometry
public import BGW.Tree.Weight
public import Mathlib.Data.List.Rotate

import BGW.Tree.GraphMetric
import BGW.Tree.VertexFinite

/-!
# Cyclic rerooting of plane trees

Rerooting and address transport compose elementary changes of root along the
validated selected path. The one-edge change respects the cyclic order of
incident edges.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace BGW.PlaneTree

/-- Reroot across one parent-child edge, preserving the child's leading cyclic block and
putting the old parent after it. An absent child leaves the tree unchanged. Private helper. -/
private def rerootChild (t : PlaneTree) (i : ℕ) : PlaneTree :=
  match t.children[i]? with
  | none => t
  | some s => .node (s.children ++
      [.node (t.children.drop (i + 1) ++ t.children.take i)])

/-- Compose one-edge rerootings structurally along an address. Private body helper. -/
private def rerootAux : PlaneTree → List ℕ → PlaneTree
  | t, [] => t
  | t, i :: u => rerootAux (rerootChild t i) u

/-- Reroot at a valid address by guarded composition of cyclic one-edge rerootings. An invalid
selected address is inert. -/
@[no_expose] def reroot (t : PlaneTree) (u : List ℕ) : PlaneTree :=
  match t.fringe? u with
  | none => t
  | some _ => rerootAux t u

/-- Transport an address across one parent-child rerooting. The old root becomes the last child;
the selected child loses its first address entry, and siblings rotate cyclically. -/
private def stepAddress (t : PlaneTree) (i : ℕ) (v : List ℕ) : List ℕ :=
  match t.children[i]? with
  | none => v
  | some s =>
      match v with
      | [] => [s.rootDegree]
      | j :: w =>
          if j = i then w
          else if j < t.children.length then
            s.rootDegree ::
              (if i < j then j - i - 1 else t.children.length - i - 1 + j) :: w
          else v

/-- Compose one-edge address transports along the selected path. Private body helper. -/
private def rerootAddressAux : PlaneTree → List ℕ → List ℕ → List ℕ
  | _, [], v => v
  | t, i :: u, v => rerootAddressAux (rerootChild t i) u (stepAddress t i v)

/-- Transport an old address through `reroot`, after validating both original addresses. Invalid
selected or source addresses return the source address unchanged. -/
@[no_expose] def rerootAddress (t : PlaneTree) (u v : List ℕ) : List ℕ :=
  match t.fringe? u, t.fringe? v with
  | some _, some _ => rerootAddressAux t u v
  | _, _ => v

/-- Empty-address rerooting is the identity. -/
@[simp] theorem reroot_nil (t : PlaneTree) : reroot t [] = t := by
  simp [reroot, rerootAux]

/-- An invalid selected address leaves the tree unchanged. -/
theorem reroot_of_not_isVertex {t : PlaneTree} {u : List ℕ} (hu : ¬t.IsVertex u) :
    reroot t u = t := by
  have h : t.fringe? u = none := by
    cases he : t.fringe? u with
    | none => rfl
    | some s => exact (hu ⟨s, he⟩).elim
  simp [reroot, h]

/-- Empty-address transport is the identity. -/
@[simp] theorem rerootAddress_nil (t : PlaneTree) (v : List ℕ) :
    rerootAddress t [] v = v := by
  cases h : t.fringe? v <;> simp [rerootAddress, rerootAddressAux, h]

/-- Transport at an invalid selected address returns the source address. -/
theorem rerootAddress_of_not_isVertex_selected {t : PlaneTree} {u : List ℕ}
    (hu : ¬t.IsVertex u) (v : List ℕ) : rerootAddress t u v = v := by
  have h : t.fringe? u = none := by
    cases he : t.fringe? u with
    | none => rfl
    | some s => exact (hu ⟨s, he⟩).elim
  simp [rerootAddress, h]

/-- Transport of an invalid source address returns the source address. -/
theorem rerootAddress_of_not_isVertex_source {t : PlaneTree} {u v : List ℕ}
    (hv : ¬t.IsVertex v) : rerootAddress t u v = v := by
  have h : t.fringe? v = none := by
    cases he : t.fringe? v with
    | none => rfl
    | some s => exact (hv ⟨s, he⟩).elim
  cases he : t.fringe? u <;> simp [rerootAddress, he, h]

/-- At the first child, arbitrary rerooting gives the ordered one-step formula also used by the
two-type construction, which remains independent and untouched. -/
theorem reroot_node_cons_singleton_zero (first : PlaneTree) (rest : List PlaneTree) :
    reroot (.node (first :: rest)) [0] = .node (first.children ++ [.node rest]) := by
  simp [reroot, rerootAux, rerootChild]

private theorem child_index_lt {t s : PlaneTree} {i : ℕ}
    (h : t.children[i]? = some s) : i < t.children.length :=
  List.getElem?_eq_some_iff.mp h |>.choose

private theorem root_children_split {t s : PlaneTree} {i : ℕ}
    (h : t.children[i]? = some s) :
    t.children = t.children.take i ++ s :: t.children.drop (i + 1) := by
  have hi := child_index_lt h
  have hs : t.children[i] = s := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans h)
  conv_lhs => rw [← List.take_append_drop (i + 1) t.children]
  rw [List.take_succ_eq_append_getElem hi, hs, List.append_assoc]
  rfl

private def remainingChildren (t : PlaneTree) (i : ℕ) : List PlaneTree :=
  t.children.drop (i + 1) ++ t.children.take i

private def remainingIndex (t : PlaneTree) (i j : ℕ) : ℕ :=
  if i < j then j - i - 1 else t.children.length - i - 1 + j

private theorem rerootChild_eq {t s : PlaneTree} {i : ℕ} (h : t.children[i]? = some s) :
    rerootChild t i = .node (s.children ++ [.node (remainingChildren t i)]) := by
  simp [rerootChild, h, remainingChildren]

private theorem step_nil {t s : PlaneTree} {i : ℕ} (h : t.children[i]? = some s) :
    stepAddress t i [] = [s.rootDegree] := by simp [stepAddress, h]

private theorem step_selected {t s : PlaneTree} {i : ℕ}
    (h : t.children[i]? = some s) (v : List ℕ) :
    stepAddress t i (i :: v) = v := by simp [stepAddress, h]

private theorem step_sibling {t s : PlaneTree} {i j : ℕ} (h : t.children[i]? = some s)
    (hj : j < t.children.length) (hji : j ≠ i) (v : List ℕ) :
    stepAddress t i (j :: v) = s.rootDegree :: remainingIndex t i j :: v := by
  simp [stepAddress, remainingIndex, h, hj, hji]

private theorem get_remainingChildren {t : PlaneTree} {i j : ℕ} (hi : i < t.children.length)
    (hj : j < t.children.length) (hne : j ≠ i) :
    (remainingChildren t i)[remainingIndex t i j]? = t.children[j]? := by
  by_cases hij : i < j
  · have hd : j - i - 1 < (t.children.drop (i + 1)).length := by
      simp only [List.length_drop]
      omega
    rw [remainingIndex, ite_eq_left hij, remainingChildren, List.getElem?_append_left hd,
      List.getElem?_drop]
    congr 1
    omega
  · have hj' : j < i := by omega
    rw [remainingIndex, ite_eq_right hij, remainingChildren, List.getElem?_append_right (by
      simp only [List.length_drop]
      omega)]
    have he : t.children.length - i - 1 + j - (t.children.drop (i + 1)).length = j := by
      simp only [List.length_drop]
      omega
    rw [he, List.getElem?_take_of_lt hj']

private theorem child_index_injective {t : PlaneTree} {i j k : ℕ}
    (hj : j < t.children.length) (hk : k < t.children.length)
    (h : remainingIndex t i j = remainingIndex t i k) :
    j = k := by
  unfold remainingIndex at h
  split at h <;> split at h <;> omega

private theorem get_rerootChild_back {t s : PlaneTree} {i : ℕ}
    (h : t.children[i]? = some s) :
    (rerootChild t i).children[s.rootDegree]? = some (.node (remainingChildren t i)) := by
  simp only [rerootChild_eq h, children_node, rootDegree]
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

private theorem get_rerootChild_forward {t s : PlaneTree} {i j : ℕ}
    (h : t.children[i]? = some s) (hj : j < s.rootDegree) :
    (rerootChild t i).children[j]? = s.children[j]? := by
  simp only [rerootChild_eq h, children_node]
  exact List.getElem?_append_left hj

private theorem vertex_head_lt {t : PlaneTree} {j : ℕ} {v : List ℕ}
    (h : t.IsVertex (j :: v)) : j < t.children.length := by
  obtain ⟨r, hr⟩ := h
  rw [fringe?_cons] at hr
  cases hs : t.children[j]? with
  | none => simp [hs] at hr
  | some s => exact child_index_lt hs

private theorem fringe_rerootChild_forward {t s : PlaneTree} {i : ℕ} {v : List ℕ}
    (h : t.children[i]? = some s) (hv : s.IsVertex v) (hne : v ≠ []) :
    (rerootChild t i).fringe? v = s.fringe? v := by
  cases v with
  | nil => exact (hne rfl).elim
  | cons j v => simp only [fringe?_cons, get_rerootChild_forward h (vertex_head_lt hv)]

private theorem fringe_step_sibling {t s : PlaneTree} {i j : ℕ} {v : List ℕ}
    (h : t.children[i]? = some s) (hv : t.IsVertex (j :: v)) (hne : j ≠ i) :
    (rerootChild t i).fringe? (stepAddress t i (j :: v)) = t.fringe? (j :: v) := by
  have hj := vertex_head_lt hv
  rw [step_sibling h hj hne v]
  simp only [fringe?_cons, get_rerootChild_back h, Option.bind_some, children_node,
    get_remainingChildren (child_index_lt h) hj hne]

private theorem vertex_step {t s : PlaneTree} {i : ℕ} {v : List ℕ}
    (h : t.children[i]? = some s) (hv : t.IsVertex v) :
    (rerootChild t i).IsVertex (stepAddress t i v) := by
  cases v with
  | nil =>
    exact ⟨_, by rw [step_nil h, fringe?_cons, get_rerootChild_back h]; rfl⟩
  | cons j v =>
    by_cases hji : j = i
    · subst j
      have hv' : s.IsVertex v := by simpa only [IsVertex, fringe?_cons, h,
        Option.bind_some] using hv
      rw [step_selected h]
      by_cases hn : v = []
      · simp [hn]
      · exact ⟨_, (fringe_rerootChild_forward h hv' hn).trans hv'.choose_spec⟩
    · exact ⟨_, (fringe_step_sibling h hv hji).trans hv.choose_spec⟩

private theorem next_selected_valid {t s : PlaneTree} {i : ℕ} {u : List ℕ}
    (h : t.children[i]? = some s) (hu : t.IsVertex (i :: u)) :
    (rerootChild t i).IsVertex u :=
  step_selected h u ▸ vertex_step h hu

private theorem exists_selected_child {t : PlaneTree} {i : ℕ} {u : List ℕ}
    (h : t.IsVertex (i :: u)) : ∃ s, t.children[i]? = some s := by
  cases hs : t.children[i]? with
  | none => simp [IsVertex, hs] at h
  | some s => exact ⟨s, rfl⟩

private theorem reroot_eq_aux {t : PlaneTree} {u : List ℕ} (hu : t.IsVertex u) :
    reroot t u = rerootAux t u := by
  obtain ⟨s, hs⟩ := hu
  simp [reroot, hs]

private theorem rerootAddress_eq_aux {t : PlaneTree} {u v : List ℕ}
    (hu : t.IsVertex u) (hv : t.IsVertex v) :
    rerootAddress t u v = rerootAddressAux t u v := by
  obtain ⟨s, hs⟩ := hu
  obtain ⟨q, hq⟩ := hv
  simp [rerootAddress, hs, hq]

private theorem vertex_rerootAux {u : List ℕ} (t : PlaneTree) (hu : t.IsVertex u)
    {v : List ℕ} (hv : t.IsVertex v) :
    (rerootAux t u).IsVertex (rerootAddressAux t u v) := by
  induction u generalizing t v with
  | nil => exact hv
  | cons i u ih =>
    obtain ⟨s, hs⟩ := exists_selected_child hu
    exact ih _ (next_selected_valid hs hu) (vertex_step hs hv)

/-- Transport sends every old vertex to a vertex of the rerooted tree. -/
theorem isVertex_rerootAddress (t : PlaneTree) (u : List ℕ) (v : t.Vertex) :
    (reroot t u).IsVertex (rerootAddress t u v.1) := by
  by_cases hu : t.IsVertex u
  · rw [reroot_eq_aux hu, rerootAddress_eq_aux hu v.2]
    exact vertex_rerootAux t hu v.2
  · simpa only [reroot_of_not_isVertex hu, rerootAddress_of_not_isVertex_selected hu] using v.2

private theorem size_rerootChild {t s : PlaneTree} {i : ℕ} (h : t.children[i]? = some s) :
    (rerootChild t i).size = t.size := by
  have ht := size_node t.children
  rw [node_children] at ht
  have hs := size_node s.children
  rw [node_children] at hs
  rw [rerootChild_eq h, ht, root_children_split h]
  simp only [remainingChildren, size_node, List.map_append, List.map_cons, List.map_nil,
    List.sum_append, List.sum_cons, List.sum_nil]
  omega

private theorem size_reroot_eq (t : PlaneTree) (u : List ℕ) : (reroot t u).size = t.size := by
  have ha (t : PlaneTree) : (rerootAux t u).size = t.size := by
    induction u generalizing t with
    | nil => rfl
    | cons i u ih =>
      rw [rerootAux, ih]
      cases h : t.children[i]? with
      | none => simp [rerootChild, h]
      | some s => exact size_rerootChild h
  cases h : t.fringe? u with
  | none => simp [reroot, h]
  | some s => simpa only [reroot, h] using ha t

private theorem graphDist_cons_cons_same (i : ℕ) (v w : List ℕ) :
    graphDist (i :: v) (i :: w) = graphDist v w := by
  simp only [graphDist, lca, eq_self, ite_true, List.length_cons]
  omega

private theorem graphDist_cons_cons_different {i j : ℕ} (h : i ≠ j) (v w : List ℕ) :
    graphDist (i :: v) (j :: w) = v.length + w.length + 2 := by
  simp only [graphDist, lca, ite_eq_right h, List.length_cons, List.length_nil, Nat.mul_zero,
    Nat.sub_zero]
  omega

private theorem graphDist_from_selected_block {s : PlaneTree} {v : List ℕ}
    (hv : s.IsVertex v) (w : List ℕ) :
    graphDist v (s.rootDegree :: w) = v.length + w.length + 1 := by
  cases v with
  | nil => simp
  | cons j v =>
    have hj : j < s.rootDegree := vertex_head_lt hv
    rw [graphDist_cons_cons_different (ne_of_lt hj)]
    simp only [List.length_cons]
    omega

private theorem graphDist_step {t s : PlaneTree} {i : ℕ} (h : t.children[i]? = some s)
    {v w : List ℕ} (hv : t.IsVertex v) (hw : t.IsVertex w) :
    graphDist (stepAddress t i v) (stepAddress t i w) = graphDist v w := by
  have hroot (w : List ℕ) (hw : t.IsVertex w) :
      graphDist (stepAddress t i []) (stepAddress t i w) = graphDist [] w := by
    rw [step_nil h]
    cases w with
    | nil => simp [step_nil h]
    | cons j w =>
      by_cases hji : j = i
      · subst j
        have hs : s.IsVertex w := by simpa only [IsVertex, fringe?_cons, h,
          Option.bind_some] using hw
        rw [step_selected h, graphDist_comm [s.rootDegree], graphDist_from_selected_block hs]
        simp
      · rw [step_sibling h (vertex_head_lt hw) hji, graphDist_cons_cons_same]
        simp
  have hselected (v w : List ℕ) (j : ℕ) (hv : t.IsVertex (i :: v))
      (hw : t.IsVertex (j :: w)) (hji : j ≠ i) :
      graphDist (stepAddress t i (i :: v)) (stepAddress t i (j :: w)) =
        graphDist (i :: v) (j :: w) := by
    have hvs : s.IsVertex v := by simpa only [IsVertex, fringe?_cons, h,
      Option.bind_some] using hv
    rw [step_selected h, step_sibling h (vertex_head_lt hw) hji,
      graphDist_from_selected_block hvs, graphDist_cons_cons_different hji.symm]
    simp only [List.length_cons]
    omega
  cases v with
  | nil => exact hroot w hw
  | cons j v =>
    cases w with
    | nil =>
      rw [graphDist_comm (stepAddress t i (j :: v)), graphDist_comm (j :: v)]
      exact hroot (j :: v) hv
    | cons k w =>
      by_cases hj : j = i
      · subst j
        by_cases hk : k = i
        · subst k
          rw [step_selected h, step_selected h, graphDist_cons_cons_same]
        · exact hselected v w k hv hw hk
      · by_cases hk : k = i
        · subst k
          rw [graphDist_comm (stepAddress t i (j :: v)), graphDist_comm (j :: v)]
          exact hselected w v j hw hv hj
        · have hj' := vertex_head_lt hv
          have hk' := vertex_head_lt hw
          rw [step_sibling h hj' hj, step_sibling h hk' hk, graphDist_cons_cons_same]
          by_cases hjk : j = k
          · subst k
            rw [graphDist_cons_cons_same, graphDist_cons_cons_same]
          · have hne : remainingIndex t i j ≠ remainingIndex t i k :=
              fun he => hjk (child_index_injective hj' hk' he)
            rw [graphDist_cons_cons_different hne, graphDist_cons_cons_different hjk]

private theorem graphDist_rerootAux {u : List ℕ} (t : PlaneTree) (hu : t.IsVertex u)
    {v w : List ℕ} (hv : t.IsVertex v) (hw : t.IsVertex w) :
    graphDist (rerootAddressAux t u v) (rerootAddressAux t u w) = graphDist v w := by
  induction u generalizing t v w with
  | nil => rfl
  | cons i u ih =>
    obtain ⟨s, hs⟩ := exists_selected_child hu
    simp only [rerootAddressAux]
    rw [ih _ (next_selected_valid hs hu) (vertex_step hs hv) (vertex_step hs hw)]
    exact graphDist_step hs hv hw

private theorem graphDist_reroot (t : PlaneTree) (u : List ℕ) (v w : t.Vertex) :
    graphDist (rerootAddress t u v.1) (rerootAddress t u w.1) = graphDist v.1 w.1 := by
  by_cases hu : t.IsVertex u
  · rw [rerootAddress_eq_aux hu v.2, rerootAddress_eq_aux hu w.2]
    exact graphDist_rerootAux t hu v.2 w.2
  · rw [rerootAddress_of_not_isVertex_selected hu, rerootAddress_of_not_isVertex_selected hu]

/-- The transported-vertex map is bijective, including both invalid-address conventions.
Private body helper for `rerootVertexEquiv`. -/
private theorem rerootAddress_bijective (t : PlaneTree) (u : List ℕ) :
    Function.Bijective (fun v : t.Vertex =>
      (⟨rerootAddress t u v.1, isVertex_rerootAddress t u v⟩ : (reroot t u).Vertex)) := by
  apply (Fintype.bijective_iff_injective_and_card
    (α := t.Vertex) (β := (reroot t u).Vertex) _).2
  refine ⟨?_, ?_⟩
  · intro v w he
    apply Subtype.ext
    apply (graphDist_eq_zero_iff _ _).mp
    have haddr : rerootAddress t u v.1 = rerootAddress t u w.1 :=
      congrArg (fun a : (reroot t u).Vertex => a.1) he
    rw [← graphDist_reroot t u v w, haddr, graphDist_self]
  · simp only [BGW.ContinuumTrees.FiniteTree.card_vertex, size_reroot_eq t u]

/-- Rerooting induces an equivalence of the original and new vertex types. -/
@[no_expose] def rerootVertexEquiv (t : PlaneTree) (u : List ℕ) :
    t.Vertex ≃ (reroot t u).Vertex :=
  Equiv.ofBijective _ (rerootAddress_bijective t u)

/-- The vertex equivalence is definitionally the transported-address map. -/
@[simp] theorem rerootVertexEquiv_apply (t : PlaneTree) (u : List ℕ) (v : t.Vertex) :
    (rerootVertexEquiv t u v).1 = rerootAddress t u v.1 := by
  rfl

/-- Rerooting preserves the total number of vertices. -/
@[simp] theorem size_reroot (t : PlaneTree) (u : List ℕ) : (reroot t u).size = t.size := by
  exact size_reroot_eq t u

/-- Rerooting preserves graph distance in its vertex coordinates. -/
theorem graphDist_rerootAddress (t : PlaneTree) {u : List ℕ}
    (v w : t.Vertex) :
    graphDist (rerootAddress t u v.1) (rerootAddress t u w.1) = graphDist v.1 w.1 := by
  exact graphDist_reroot t u v w

private abbrev outDegree (t : PlaneTree) (v : List ℕ) : ℕ :=
  ((t.fringe? v).map rootDegree).getD 0

private def incidentDegree (t : PlaneTree) (v : List ℕ) : ℕ :=
  outDegree t v + if v = [] then 0 else 1

private theorem outDegree_nil (t : PlaneTree) : outDegree t [] = t.rootDegree := rfl

private theorem incidentDegree_nil (t : PlaneTree) : incidentDegree t [] = t.rootDegree := rfl

private theorem outDegree_leaf {t : PlaneTree} {v : List ℕ} (hv : t.IsLeaf v) :
    outDegree t v = 0 := by
  simp [outDegree, show t.fringe? v = some leaf from hv, rootDegree]

private theorem isLeaf_iff_outDegree_zero {t : PlaneTree} {v : List ℕ} (hv : t.IsVertex v) :
    t.IsLeaf v ↔ outDegree t v = 0 := by
  refine ⟨outDegree_leaf, ?_⟩
  obtain ⟨s, hs⟩ := hv
  cases s with
  | node cs =>
    simp only [outDegree, hs, Option.map_some, Option.getD_some, rootDegree_node,
      List.length_eq_zero_iff, IsLeaf, Option.some.injEq]
    rintro rfl
    rfl

private theorem incidentDegree_leaf {t : PlaneTree} {v : List ℕ} (h : t.IsLeaf v) :
    incidentDegree t v = if v = [] then 0 else 1 := by
  simp only [incidentDegree, outDegree_leaf h, zero_add]

private theorem remainingChildren_length {t : PlaneTree} {i : ℕ} (hi : i < t.children.length) :
    (remainingChildren t i).length = t.children.length - 1 := by
  simp only [remainingChildren, List.length_append, List.length_drop, List.length_take,
    min_eq_left hi.le]
  omega

private theorem incidentDegree_step {t s : PlaneTree} {i : ℕ} (h : t.children[i]? = some s)
    {v : List ℕ} (hv : t.IsVertex v) :
    incidentDegree (rerootChild t i) (stepAddress t i v) = incidentDegree t v := by
  cases v with
  | nil =>
    rw [step_nil h, incidentDegree_nil, incidentDegree]
    simp only [outDegree, fringe?_cons, get_rerootChild_back h, Option.bind_some, fringe?_nil,
      Option.map_some, Option.getD_some, rootDegree_node, List.cons_ne_nil, ite_false,
      remainingChildren_length (child_index_lt h)]
    have hi := child_index_lt h
    unfold rootDegree
    omega
  | cons j v =>
    by_cases hji : j = i
    · subst j
      rw [step_selected h]
      have hs : s.IsVertex v := by simpa only [IsVertex, fringe?_cons, h,
        Option.bind_some] using hv
      cases v with
      | nil =>
        rw [incidentDegree_nil, rerootChild_eq h]
        simp [incidentDegree, outDegree, h, rootDegree]
      | cons a v =>
        simp only [incidentDegree, List.cons_ne_nil, ite_false, outDegree,
          fringe_rerootChild_forward h hs (List.cons_ne_nil _ _), fringe?_cons, h,
          Option.bind_some]
    · have hf := fringe_step_sibling h hv hji
      have hn : stepAddress t i (j :: v) ≠ [] := by
        rw [step_sibling h (vertex_head_lt hv) hji]
        exact List.cons_ne_nil _ _
      simp only [incidentDegree, outDegree, hf, hn, List.cons_ne_nil, ite_false]

private theorem incidentDegree_rerootAux {u : List ℕ} (t : PlaneTree) (hu : t.IsVertex u)
    {v : List ℕ} (hv : t.IsVertex v) :
    incidentDegree (rerootAux t u) (rerootAddressAux t u v) = incidentDegree t v := by
  induction u generalizing t v with
  | nil => rfl
  | cons i u ih =>
    obtain ⟨s, hs⟩ := exists_selected_child hu
    simp only [rerootAux, rerootAddressAux]
    rw [ih _ (next_selected_valid hs hu) (vertex_step hs hv)]
    exact incidentDegree_step hs hv

private theorem incidentDegree_reroot (t : PlaneTree) {u : List ℕ} (hu : t.IsVertex u)
    (v : t.Vertex) : incidentDegree (reroot t u) (rerootAddress t u v.1) =
      incidentDegree t v.1 := by
  rw [reroot_eq_aux hu, rerootAddress_eq_aux hu v.2]
  exact incidentDegree_rerootAux t hu v.2

private theorem rerootAddress_selected_aux {u : List ℕ} (t : PlaneTree) (hu : t.IsVertex u) :
    rerootAddressAux t u u = [] := by
  induction u generalizing t with
  | nil => rfl
  | cons i u ih =>
    obtain ⟨s, hs⟩ := exists_selected_child hu
    simp only [rerootAddressAux, step_selected hs]
    exact ih _ (next_selected_valid hs hu)

/-- Transporting the selected valid address gives the root of the rerooted tree. -/
theorem rerootAddress_selected {t : PlaneTree} {u : List ℕ} (hu : t.IsVertex u) :
    rerootAddress t u u = [] := by
  rw [rerootAddress_eq_aux hu hu]
  exact rerootAddress_selected_aux t hu

private theorem rerootAddress_inj {t : PlaneTree} {u v w : List ℕ}
    (hv : t.IsVertex v) (hw : t.IsVertex w)
    (he : rerootAddress t u v = rerootAddress t u w) : v = w :=
  congrArg Subtype.val ((rerootAddress_bijective t u).1 (a₁ := ⟨v, hv⟩) (a₂ := ⟨w, hw⟩)
    (Subtype.ext he))

private theorem rerootAddress_ne_root {t : PlaneTree} {u v : List ℕ}
    (hu : t.IsVertex u) (hv : t.IsVertex v) (hne : v ≠ u) : rerootAddress t u v ≠ [] := by
  rw [← rerootAddress_selected hu]
  exact fun he => hne (rerootAddress_inj hv hu he)

private theorem outDegree_reroot_of_ne (t : PlaneTree) {u v : List ℕ} (hu : t.IsVertex u)
    (hv : t.IsVertex v) (hv0 : v ≠ []) (hvu : v ≠ u) :
    outDegree (reroot t u) (rerootAddress t u v) = outDegree t v := by
  have h := incidentDegree_reroot t hu ⟨v, hv⟩
  simpa only [incidentDegree, ite_eq_right hv0, ite_eq_right (rerootAddress_ne_root hu hv hvu),
    Nat.add_right_cancel_iff] using h

private theorem outDegree_reroot_oldRoot (t : PlaneTree) {u : List ℕ} (ht : t.rootDegree = 1)
    (hu : t.IsVertex u) (hu0 : u ≠ []) : outDegree (reroot t u) (rerootAddress t u []) = 0 := by
  have h := incidentDegree_reroot t hu ⟨[], isVertex_nil t⟩
  change incidentDegree (reroot t u) (rerootAddress t u []) = incidentDegree t [] at h
  rw [incidentDegree_nil, ht, incidentDegree,
    ite_eq_right (rerootAddress_ne_root hu (isVertex_nil t) (Ne.symm hu0))] at h
  omega

private theorem degrees_eq_map_outDegree (t : PlaneTree) :
    t.degrees = t.vertices.map (outDegree t) := by
  have h := congrArg (List.map fun d : Option ℕ => d.getD 0)
    (map_fringe?_vertices_rootDegree t).symm
  change t.degrees = t.vertices.map (fun v => ((t.fringe? v).map rootDegree).getD 0)
  simpa [List.map_map, Function.comp_def] using h

/-- On a planted tree, rerooting at the old root or an ordinary leaf retains unary root degree. -/
theorem rootDegree_reroot_eq_one (t : PlaneTree) {u : List ℕ} (ht : t.rootDegree = 1)
    (hu : u = [] ∨ t.IsLeaf u) : (reroot t u).rootDegree = 1 := by
  rcases hu with rfl | hu
  · simpa only [reroot_nil] using ht
  · have hu0 : u ≠ [] := by
      rintro rfl
      rw [isLeaf_nil_iff] at hu
      simp [hu, rootDegree] at ht
    have h := incidentDegree_reroot t hu.isVertex ⟨u, hu.isVertex⟩
    rwa [rerootAddress_selected hu.isVertex, incidentDegree_nil, incidentDegree_leaf hu,
      ite_eq_right hu0] at h

private theorem retains_root_or_leaf (t : PlaneTree) {u : List ℕ} (ht : t.rootDegree = 1)
    (hu : u = [] ∨ t.IsLeaf u) (v : t.Vertex) :
    (rerootAddress t u v.1 = [] ∨ (reroot t u).IsLeaf (rerootAddress t u v.1)) ↔
      (v.1 = [] ∨ t.IsLeaf v.1) := by
  rcases hu with rfl | hu
  · simp
  have huw := hu.isVertex
  have h := isVertex_rerootAddress t u v
  by_cases hvu : v.1 = u
  · simp [hvu, rerootAddress_selected huw, hu]
  by_cases hv0 : v.1 = []
  · have hu0 : u ≠ [] := by
      rintro rfl
      rw [isLeaf_nil_iff] at hu
      simp [hu, rootDegree] at ht
    exact ⟨fun _ => Or.inl hv0, fun _ => Or.inr ((isLeaf_iff_outDegree_zero h).2
      (by simpa only [hv0] using outDegree_reroot_oldRoot t ht huw hu0))⟩
  simp only [rerootAddress_ne_root huw v.2 hvu, hv0, false_or, isLeaf_iff_outDegree_zero h,
    isLeaf_iff_outDegree_zero v.2, outDegree_reroot_of_ne t huw v.2 hv0 hvu]

/-- The selected ordinary leaf and old planted root exchange degrees zero and one, and every other
vertex retains its degree; equivalently, the whole degree list is permuted. -/
theorem degrees_reroot_perm (t : PlaneTree) {u : List ℕ} (ht : t.rootDegree = 1)
    (hu : u = [] ∨ t.IsLeaf u) : (reroot t u).degrees.Perm t.degrees := by
  classical
  rcases hu with rfl | hu
  · simp
  have hu0 : u ≠ [] := by
    rintro rfl
    rw [isLeaf_nil_iff] at hu
    simp [hu, rootDegree] at ht
  have hroot : (reroot t u).rootDegree = 1 := rootDegree_reroot_eq_one t ht (.inr hu)
  have hswap : ∀ v, t.IsVertex (Equiv.swap [] u v) ↔ t.IsVertex v := by
    intro v
    by_cases hv0 : v = []
    · subst v
      simp [hu.isVertex]
    by_cases hvu : v = u
    · subst v
      simp [hu.isVertex]
    rw [Equiv.swap_apply_of_ne_of_ne hv0 hvu]
  let f (v : List ℕ) := rerootAddress t u (Equiv.swap [] u v)
  have hp : (t.vertices.map f).Perm (reroot t u).vertices := by
    have hnodup : (t.vertices.map f).Nodup := by
      apply (nodup_vertices t).map_on
      intro v hv w hw he
      apply (Equiv.swap [] u).injective
      apply rerootAddress_inj
        ((hswap v).2 ((mem_vertices_iff t _).1 hv))
        ((hswap w).2 ((mem_vertices_iff t _).1 hw))
      exact he
    apply (List.perm_ext_iff_of_nodup hnodup (nodup_vertices _)).2
    intro w
    rw [List.mem_map, mem_vertices_iff]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact isVertex_rerootAddress t u ⟨_, (hswap v).2 ((mem_vertices_iff t _).1 hv)⟩
    · intro hw
      obtain ⟨v, hv⟩ := (rerootAddress_bijective t u).2 ⟨w, hw⟩
      refine ⟨(Equiv.swap [] u).symm v.1, (mem_vertices_iff t _).2 ?_, ?_⟩
      · exact (hswap _).1 (by simpa only [Equiv.apply_symm_apply] using v.2)
      · change rerootAddress t u (Equiv.swap [] u ((Equiv.swap [] u).symm v.1)) = w
        rw [Equiv.apply_symm_apply]
        exact congrArg Subtype.val hv
  have hd : ∀ v ∈ t.vertices, outDegree (reroot t u) (f v) = outDegree t v := by
    intro v hv
    by_cases hv0 : v = []
    · subst v
      simpa only [f, Equiv.swap_apply_left, rerootAddress_selected hu.isVertex, outDegree_nil]
        using hroot.trans ht.symm
    by_cases hvu : v = u
    · subst v
      simpa only [f, Equiv.swap_apply_right, outDegree_leaf hu] using
        outDegree_reroot_oldRoot t ht hu.isVertex hu0
    rw [show f v = rerootAddress t u v by simp only [f, Equiv.swap_apply_of_ne_of_ne hv0 hvu]]
    exact outDegree_reroot_of_ne t hu.isVertex ((mem_vertices_iff t _).1 hv) hv0 hvu
  have hperm := hp.map (outDegree (reroot t u))
  rw [List.map_map] at hperm
  simp only [Function.comp_def] at hperm
  rw [List.map_congr_left hd] at hperm
  simpa only [← degrees_eq_map_outDegree] using hperm.symm

/-- Arbitrary product offspring weights are invariant under planted-leaf rerooting. -/
theorem weight_reroot (w : ℕ → ℝ≥0∞) (t : PlaneTree) {u : List ℕ}
    (ht : t.rootDegree = 1) (hu : u = [] ∨ t.IsLeaf u) :
    weight w (reroot t u) = weight w t := by
  exact ((degrees_reroot_perm t ht hu).map w).prod_eq

/-- Exact leaf characterization for a non-root vertex. In particular, the selected ordinary leaf
is excluded, so this does not assert the false unrestricted preservation of `IsLeaf`. -/
theorem isLeaf_rerootAddress_iff_of_ne_root_of_ne_selected (t : PlaneTree) {u v : List ℕ}
    (hv : t.IsVertex v) (hv0 : v ≠ []) (hvu : v ≠ u) :
    (reroot t u).IsLeaf (rerootAddress t u v) ↔ t.IsLeaf v := by
  by_cases hu : t.IsVertex u
  · have hw := isVertex_rerootAddress t u ⟨v, hv⟩
    simp only [isLeaf_iff_outDegree_zero hw, isLeaf_iff_outDegree_zero hv,
      outDegree_reroot_of_ne t hu hv hv0 hvu]
  · rw [reroot_of_not_isVertex hu, rerootAddress_of_not_isVertex_selected hu]

/-- The selected non-root ordinary leaf becomes the unary new root rather than a leaf. -/
theorem not_isLeaf_rerootAddress_selected (t : PlaneTree) {u : List ℕ}
    (ht : t.rootDegree = 1) (hu : t.IsLeaf u) :
    ¬(reroot t u).IsLeaf (rerootAddress t u u) := by
  rw [rerootAddress_selected hu.isVertex, isLeaf_nil_iff]
  intro h
  have hdegree := rootDegree_reroot_eq_one t ht (.inr hu)
  simp [h, rootDegree] at hdegree

/-- Rerooting transports the combined predicate “old root or ordinary leaf”. -/
theorem rootOrIsLeaf_rerootAddress_iff (t : PlaneTree) {u : List ℕ} (ht : t.rootDegree = 1)
    (hu : u = [] ∨ t.IsLeaf u) (v : t.Vertex) :
    (rerootAddress t u v.1 = [] ∨ (reroot t u).IsLeaf (rerootAddress t u v.1)) ↔
      (v.1 = [] ∨ t.IsLeaf v.1) := by
  exact retains_root_or_leaf t ht hu v

/-- Ordered incident addresses at `v`. For a valid vertex, these are its children `v ++ [j]`
in increasing index order `j`, followed by its parent `v.dropLast` when `v` is not the root.
An absent nonempty address still returns its prefix `v.dropLast`. -/
public def neighborAddresses (t : PlaneTree) (v : List ℕ) : List (List ℕ) :=
  (List.range (((t.fringe? v).map rootDegree).getD 0)).map (fun j => v ++ [j]) ++
    (if v = [] then [] else [v.dropLast])

/-- Public defining equation for `neighborAddresses`, exposing the ordered child list and the
optional parent prefix to ordinary importers. -/
public theorem neighborAddresses_def (t : PlaneTree) (v : List ℕ) :
    neighborAddresses t v =
      (List.range (((t.fringe? v).map rootDegree).getD 0)).map (fun j => v ++ [j]) ++
        (if v = [] then [] else [v.dropLast]) := rfl

private theorem neighborAddresses_eq (t : PlaneTree) (v : List ℕ) :
    neighborAddresses t v = (List.range (outDegree t v)).map (fun j => v ++ [j]) ++
      (if v = [] then [] else [v.dropLast]) := rfl

private theorem step_extend {t s : PlaneTree} {i : ℕ} (h : t.children[i]? = some s)
    {v : List ℕ} (hv : t.IsVertex v) (hn : v ≠ []) (w : List ℕ) :
    stepAddress t i (v ++ w) = stepAddress t i v ++ w := by
  cases v with
  | nil => exact (hn rfl).elim
  | cons j v =>
    by_cases hj : j = i
    · subst j
      simp only [List.cons_append, step_selected h]
    · simp only [List.cons_append, step_sibling h (vertex_head_lt hv) hj]

private theorem step_parent {t s : PlaneTree} {i : ℕ} (h : t.children[i]? = some s)
    {v : List ℕ} (hv : t.IsVertex v) (hv0 : v ≠ []) (hvi : v ≠ [i]) :
    stepAddress t i v.dropLast = (stepAddress t i v).dropLast := by
  cases v with
  | nil => exact (hv0 rfl).elim
  | cons j v =>
    by_cases hj : j = i
    · subst j
      cases v with
      | nil => exact (hvi rfl).elim
      | cons a v => simp [step_selected h]
    · have hj' := vertex_head_lt hv
      cases v with
      | nil => simp [step_sibling h hj' hj, step_nil h]
      | cons a v => simp [step_sibling h hj' hj]

private theorem cyclic_step_root {t s : PlaneTree} {i : ℕ} (h : t.children[i]? = some s) :
    List.IsRotated ((neighborAddresses t []).map (stepAddress t i))
      (neighborAddresses (rerootChild t i) (stepAddress t i [])) := by
  have hi : i < t.rootDegree := child_index_lt h
  let after := t.rootDegree - i - 1
  let left := List.range i
  let right := (List.range after).map ((i + 1) + ·)
  have hlen : t.rootDegree = i + 1 + after := by dsimp [after]; omega
  have hrange : List.range t.rootDegree = (left ++ [i]) ++ right := by
    rw [hlen, List.range_add, List.range_succ]
  let g (j : ℕ) := stepAddress t i [j]
  let new (j : ℕ) := [s.rootDegree, j]
  have hright : right.map g = (List.range after).map new := by
    simp only [right, List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro j hj
    have hj' : j < after := List.mem_range.mp hj
    unfold g new
    rw [step_sibling h (show i + 1 + j < t.children.length from by
      change i + 1 + j < t.rootDegree
      omega) (by omega)]
    simp only [remainingIndex, ite_eq_left (show i < i + 1 + j by omega)]
    have he : i + 1 + j - i - 1 = j := by omega
    rw [he]
  have hleft : left.map g = (left.map (after + ·)).map new := by
    simp only [List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro j hj
    have hj' : j < i := List.mem_range.mp hj
    unfold g new
    rw [step_sibling h (show j < t.children.length from lt_trans hj' hi) (by omega)]
    simp only [remainingIndex, ite_eq_right (show ¬ i < j by omega)]
    rfl
  have hg : g i = [] := step_selected h []
  have hdeg : outDegree (rerootChild t i) [s.rootDegree] = t.rootDegree - 1 := by
    simp only [outDegree, fringe?_cons, get_rerootChild_back h, Option.bind_some, fringe?_nil,
      Option.map_some, Option.getD_some, rootDegree_node, remainingChildren_length hi]
    rfl
  have hr : t.rootDegree - 1 = after + i := by dsimp [after]; omega
  simp only [neighborAddresses_eq, outDegree_nil, ite_true, List.append_nil, List.nil_append,
    step_nil h, List.cons_ne_nil, ite_false, List.dropLast_singleton, hdeg, List.map_map]
  change List.IsRotated ((List.range t.rootDegree).map g)
    (((List.range (t.rootDegree - 1)).map new) ++ [[]])
  rw [hrange, List.map_append, List.map_append, List.map_singleton, hg]
  apply (List.isRotated_append (l := left.map g ++ [[]]) (l' := right.map g)).trans
  rw [hright, hleft, hr, List.range_add, List.map_append, List.append_assoc]

private theorem cyclic_step_selected {t s : PlaneTree} {i : ℕ}
    (h : t.children[i]? = some s) :
    (neighborAddresses t [i]).map (stepAddress t i) =
      neighborAddresses (rerootChild t i) (stepAddress t i [i]) := by
  have hdeg : outDegree t [i] = s.rootDegree := by
    simp [outDegree, h]
  have hroot : (rerootChild t i).rootDegree = s.rootDegree + 1 := by
    simp [rerootChild_eq h, rootDegree]
  simp only [neighborAddresses_eq, step_selected h, outDegree_nil, hroot, hdeg, List.cons_ne_nil,
    ite_false, List.dropLast_singleton, List.map_append, List.map_singleton, step_nil h,
    ite_true, List.append_nil, List.nil_append, List.range_succ, List.map_map]
  simp only [Function.comp_def, step_selected h, List.cons_append, List.nil_append]

private theorem cyclic_step {t s : PlaneTree} {i : ℕ} (h : t.children[i]? = some s)
    {v : List ℕ} (hv : t.IsVertex v) :
    List.IsRotated ((neighborAddresses t v).map (stepAddress t i))
      (neighborAddresses (rerootChild t i) (stepAddress t i v)) := by
  by_cases hv0 : v = []
  · subst v
    exact cyclic_step_root h
  by_cases hvi : v = [i]
  · subst v
    rw [cyclic_step_selected h]
  have hne : stepAddress t i v ≠ [] := by
    cases v with
    | nil => exact (hv0 rfl).elim
    | cons j v =>
      by_cases hj : j = i
      · subst j
        simpa only [step_selected h, List.cons.injEq, true_and] using hvi
      · rw [step_sibling h (vertex_head_lt hv) hj]
        exact List.cons_ne_nil _ _
  have hdeg : outDegree (rerootChild t i) (stepAddress t i v) = outDegree t v := by
    have hd := incidentDegree_step h hv
    simpa only [incidentDegree, ite_eq_right hne, ite_eq_right hv0,
      Nat.add_right_cancel_iff] using hd
  simp only [neighborAddresses_eq, ite_eq_right hv0, ite_eq_right hne, List.map_append,
    List.map_map, List.map_singleton, Function.comp_def, step_parent h hv hv0 hvi, hdeg,
    step_extend h hv hv0]
  exact List.IsRotated.refl _

private theorem neighborAddress_vertex {t : PlaneTree} {v w : List ℕ}
    (hv : t.IsVertex v) (hw : w ∈ neighborAddresses t v) : t.IsVertex w := by
  rw [neighborAddresses_eq, List.mem_append] at hw
  rcases hw with hw | hw
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
    obtain ⟨s, hs⟩ := hv
    apply (isVertex_append_singleton_iff hs j).2
    simpa only [List.mem_range, outDegree, hs, Option.map_some, Option.getD_some] using hj
  · by_cases he : v = []
    · simp [he] at hw
    · obtain rfl : w = v.dropLast := by simpa [he] using hw
      exact isVertex_dropLast hv

private theorem cyclic_rerootAux {u : List ℕ} (t : PlaneTree) (hu : t.IsVertex u)
    {v : List ℕ} (hv : t.IsVertex v) :
    List.IsRotated ((neighborAddresses t v).map (rerootAddressAux t u))
      (neighborAddresses (rerootAux t u) (rerootAddressAux t u v)) := by
  induction u generalizing t v with
  | nil => simpa only [rerootAux, rerootAddressAux, List.map_id'] using
      List.IsRotated.refl (neighborAddresses t v)
  | cons i u ih =>
    obtain ⟨s, hs⟩ := exists_selected_child hu
    simp only [rerootAux, rerootAddressAux]
    have h := (cyclic_step hs hv).map (rerootAddressAux (rerootChild t i) u)
    rw [List.map_map] at h
    exact h.trans (ih _ (next_selected_valid hs hu) (vertex_step hs hv))

/-- Rerooting transports ordered incident addresses up to a cyclic rotation. -/
public theorem isRotated_map_rerootAddress_neighborAddresses (t : PlaneTree) {u : List ℕ}
    (hu : t.IsVertex u) (v : t.Vertex) :
    List.IsRotated ((neighborAddresses t v.1).map (rerootAddress t u))
      (neighborAddresses (reroot t u) (rerootAddress t u v.1)) := by
  rw [reroot_eq_aux hu, rerootAddress_eq_aux hu v.2, List.map_congr_left (g :=
    rerootAddressAux t u) (fun _ hw => rerootAddress_eq_aux hu (neighborAddress_vertex v.2 hw))]
  exact cyclic_rerootAux t hu v.2

private theorem outDegree_child_iff {t : PlaneTree} (v : t.Vertex) (j : ℕ) :
    t.IsVertex (v.1 ++ [j]) ↔ j < outDegree t v.1 := by
  obtain ⟨s, hs⟩ := v.2
  rw [isVertex_append_singleton_iff hs, outDegree, hs, Option.map_some, Option.getD_some]

private theorem neighborAddresses_iff_adj {t : PlaneTree} (v w : t.Vertex) :
    w.1 ∈ neighborAddresses t v.1 ↔ t.vertexGraph.Adj v w := by
  rw [neighborAddresses_eq, List.mem_append, vertexGraph_adj_iff]
  constructor
  · rintro (hw | hw)
    · obtain ⟨i, _, hi⟩ := List.mem_map.mp hw
      exact ⟨fun h => by simp [h] at hi, Or.inl ⟨i, hi.symm⟩⟩
    · have hv : v.1 ≠ [] := by
        intro he
        simp [he] at hw
      have h : w.1 = v.1.dropLast := by simpa only [ite_eq_right hv, List.mem_singleton] using hw
      have he : w.1 ++ [v.1.getLast hv] = v.1 := by
        rw [h, List.dropLast_append_getLast]
      exact ⟨fun h => by simp [h] at he, Or.inr ⟨_, he.symm⟩⟩
  · rintro ⟨_, ⟨i, hi⟩ | ⟨i, hi⟩⟩
    · have hv := w.2
      rw [hi] at hv
      exact Or.inl (List.mem_map.mpr ⟨i, List.mem_range.mpr ((outDegree_child_iff v i).1 hv),
        hi.symm⟩)
    · exact Or.inr (by simp [hi])
end BGW.PlaneTree
