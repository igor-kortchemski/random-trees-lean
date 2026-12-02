/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Spine.EdgeMarks
public import BGW.Tree.GraphMetric
public import BGW.LocallyFinite.Generation
import Mathlib.Topology.Sequences

/-!
# Parent-graph helpers for pointed shapes

Parent walks identify address depth, rooted graph isomorphisms preserve depth, and rooted
isomorphisms restrict to every finite truncation. Positive locally finite addresses are converted
to zero-based finite addresses by mapping every entry with `Nat.pred`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open BGW BGW.LocallyFinite
open scoped ENNReal Topology unitInterval BoundedContinuousFunction

namespace BGW.Spine

/-- Undirected adjacency on present positive-index locally finite addresses. -/
def TreeAdjacent (T : Tree) (u v : Address) : Prop :=
  Present T u ∧ Present T v ∧
    ((u ≠ [] ∧ u.dropLast = v) ∨ (v ≠ [] ∧ v.dropLast = u))

/-- Parent adjacency on present locally finite addresses, used by the generic restriction API. -/
def PointedParentAdjacent (T : Tree) (u v : Address) : Prop := TreeAdjacent T u v

private theorem mem_vertices_tail_of_ne_nil {t : PlaneTree} {u : List ℕ}
    (hu : t.IsVertex u) (hne : u ≠ []) : u ∈ t.vertices.tail := by
  have hmem := (PlaneTree.mem_vertices_iff t u).mpr hu
  cases t with
  | node ts =>
      rw [PlaneTree.vertices_node] at hmem ⊢
      exact (List.mem_cons.mp hmem).resolve_left hne

/-- A genuine non-root DFS edge determines a vertex of its finite tree. -/
theorem nonRootDfsAddress_isVertex (t : PlaneTree) (i : Fin (t.size - 1)) :
    t.IsVertex (nonRootDfsAddress t i) :=
  (PlaneTree.mem_vertices_iff _ _).mp (List.mem_of_mem_tail (nonRootDfsAddress_mem t i))

/-- Every genuine non-root DFS address is nonempty. -/
theorem nonRootDfsAddress_ne_nil (t : PlaneTree) (i : Fin (t.size - 1)) :
    nonRootDfsAddress t i ≠ [] := by
  cases t with
  | node ts =>
      have hnodup := (PlaneTree.node ts).nodup_vertices
      rw [PlaneTree.vertices_node, List.nodup_cons] at hnodup
      intro hnil
      apply hnodup.1
      have hmem := nonRootDfsAddress_mem (PlaneTree.node ts) i
      rw [PlaneTree.vertices_node] at hmem
      simp [hnil] at hmem

/-- The DFS index of an arbitrary non-root vertex. -/
def pointedPlaneIndexOfVertex {t : PlaneTree} (u : t.Vertex) (hu : u.1 ≠ []) :
    Fin (t.size - 1) :=
  ⟨t.vertices.tail.idxOf u.1, by
    simpa using List.idxOf_lt_length_iff.mpr (mem_vertices_tail_of_ne_nil u.2 hu)⟩

/-- Indexing a non-root vertex and reading its DFS address are inverse operations. -/
theorem nonRootDfsAddress_pointedPlaneIndexOfVertex {t : PlaneTree}
    (u : t.Vertex) (hu : u.1 ≠ []) :
    nonRootDfsAddress t (pointedPlaneIndexOfVertex u hu) = u.1 := by
  change t.vertices.tail.get (Fin.cast (by simp) (pointedPlaneIndexOfVertex u hu)) = u.1
  exact List.idxOf_get _

/-- Genuine non-root DFS addresses of a finite tree are injective. -/
theorem nonRootDfsAddress_injective (t : PlaneTree) :
    Function.Injective (nonRootDfsAddress t) := by
  intro i j hij
  have hget := t.nodup_vertices.tail.injective_get hij
  exact Fin.cast_injective (by simp) hget

/-- Symmetry of parent adjacency. -/
private theorem pointedParentAdjacent_comm {T : Tree} (u v : Address) :
    PointedParentAdjacent T u v ↔ PointedParentAdjacent T v u := by
  constructor <;> rintro ⟨hu, hv, h⟩ <;> exact ⟨hv, hu, h.symm⟩

/-- The simple graph of a locally finite tree on its present-address subtype. -/
def pointedParentGraph (T : Tree) : SimpleGraph {u : Address // Present T u} :=
  SimpleGraph.fromRel fun u v => PointedParentAdjacent T u.1 v.1

/-- The root of the present-address graph. -/
def pointedRootVertex (T : Tree) : {u : Address // Present T u} := ⟨[], present_nil T⟩

/-- Any graph edge increases address length by at most one in the forward direction. -/
private theorem pointedParentGraph_adj_length {T : Tree} {u v : {u : Address // Present T u}}
    (h : (pointedParentGraph T).Adj u v) : v.1.length ≤ u.1.length + 1 := by
  unfold pointedParentGraph at h
  rw [SimpleGraph.fromRel_adj, pointedParentAdjacent_comm v.1 u.1, or_self] at h
  rcases h.2.2.2 with hu | hv
  · have hlen : u.1.length = v.1.length + 1 := by
      have hpos : 0 < u.1.length := List.length_pos_iff.mpr hu.1
      have hdrop := congrArg List.length hu.2
      simp only [List.length_dropLast] at hdrop
      omega
    omega
  · have hlen : v.1.length = u.1.length + 1 := by
      have hpos : 0 < v.1.length := List.length_pos_iff.mpr hv.1
      have hdrop := congrArg List.length hv.2
      simp only [List.length_dropLast] at hdrop
      omega
    omega

/-- Address length at a walk's endpoint is bounded by its starting length and walk length. -/
private theorem pointed_length_le_walk_length {T : Tree} {u v : {u : Address // Present T u}}
    (p : (pointedParentGraph T).Walk u v) : v.1.length ≤ u.1.length + p.length := by
  induction p with
  | nil => simp
  | @cons u w v h p ih =>
      rw [SimpleGraph.Walk.length_cons]
      have hw := pointedParentGraph_adj_length h
      omega

/-- Removing a final address entry preserves presence. -/
private theorem pointed_present_of_present_append_singleton {T : Tree} {u : Address} {i : ℕ}
    (h : Present T (u ++ [i])) : Present T u := by
  induction u generalizing T with
  | nil => exact present_nil T
  | cons j u ih => exact ⟨h.1, h.2.1, ih h.2.2⟩

/-- The canonical parent walk from the root has exactly the address length. -/
private theorem pointed_exists_parentWalk (T : Tree) (u : Address) (hu : Present T u) :
    ∃ p : (pointedParentGraph T).Walk (pointedRootVertex T) ⟨u, hu⟩,
      p.length = u.length := by
  induction u using List.reverseRecOn with
  | nil => exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | append_singleton v i ih =>
      have hv := pointed_present_of_present_append_singleton hu
      have hadj : (pointedParentGraph T).Adj ⟨v, hv⟩ ⟨v ++ [i], hu⟩ := by
        unfold pointedParentGraph
        rw [SimpleGraph.fromRel_adj, pointedParentAdjacent_comm (v ++ [i]) v, or_self]
        refine ⟨?_, hv, hu, Or.inr ⟨by simp, by simp⟩⟩
        intro heq
        have hlen := congrArg (fun w : {u : Address // Present T u} => w.1.length) heq
        simp at hlen
      obtain ⟨p, hp⟩ := ih hv
      exact ⟨p.concat hadj, by simp [hp]⟩

/-- Package an equivalence preserving parent adjacency as a simple-graph isomorphism. -/
private def pointedParentGraphIso {T S : Tree}
    (f : {u : Address // Present T u} ≃ {u : Address // Present S u})
    (hf : ∀ u v, PointedParentAdjacent T u.1 v.1 ↔
      PointedParentAdjacent S (f u).1 (f v).1) :
    pointedParentGraph T ≃g pointedParentGraph S where
  toEquiv := f
  map_rel_iff' := by
    intro u v
    unfold pointedParentGraph
    simp only [SimpleGraph.fromRel_adj, pointedParentAdjacent_comm (f v).1 (f u).1,
      pointedParentAdjacent_comm v.1 u.1, or_self]
    constructor
    · rintro ⟨hne, hadj⟩
      exact ⟨fun heq => hne (congrArg f heq), (hf u v).mpr hadj⟩
    · rintro ⟨hne, hadj⟩
      exact ⟨fun heq => hne (f.injective heq), (hf u v).mp hadj⟩

/-- A root-preserving graph isomorphism preserves the depth of every present address. -/
private theorem pointed_rootedIso_length {T S : Tree}
    (f : {u : Address // Present T u} ≃ {u : Address // Present S u})
    (hroot : f (pointedRootVertex T) = pointedRootVertex S)
    (hf : ∀ u v, PointedParentAdjacent T u.1 v.1 ↔
      PointedParentAdjacent S (f u).1 (f v).1) (u : Address) (hu : Present T u) :
    (f ⟨u, hu⟩).1.length = u.length := by
  let φ := pointedParentGraphIso f hf
  change (φ.toHom ⟨u, hu⟩).1.length = u.length
  have hr : φ.toHom (pointedRootVertex T) = pointedRootVertex S := hroot
  apply le_antisymm
  · obtain ⟨p, hp⟩ := pointed_exists_parentWalk T u hu
    have hle := pointed_length_le_walk_length (p.map φ.toHom)
    have hstart : (φ.toHom (pointedRootVertex T)).1.length = 0 := by rw [hr]; rfl
    rw [hstart, SimpleGraph.Walk.length_map, hp] at hle
    simpa using hle
  · obtain ⟨p, hp⟩ := pointed_exists_parentWalk S (φ.toHom ⟨u, hu⟩).1
      (φ.toHom ⟨u, hu⟩).2
    have hr' : φ.symm.toHom (pointedRootVertex S) = pointedRootVertex T := by
      calc
        φ.symm.toHom (pointedRootVertex S) = φ.symm.toHom (φ.toHom (pointedRootVertex T)) :=
          congrArg φ.symm.toHom hr.symm
        _ = pointedRootVertex T := φ.symm_apply_apply _
    have hend : φ.symm.toHom (φ.toHom ⟨u, hu⟩) = ⟨u, hu⟩ := φ.symm_apply_apply _
    have hle := pointed_length_le_walk_length (p.map φ.symm.toHom)
    have hendlen : (φ.symm.toHom (φ.toHom ⟨u, hu⟩)).1.length = u.length := by rw [hend]
    have hstart : (φ.symm.toHom (pointedRootVertex S)).1.length = 0 := by rw [hr']; rfl
    rw [hendlen, hstart, SimpleGraph.Walk.length_map, hp] at hle
    simpa using hle

/-- Vertices of a depth-`k` truncation are present addresses of length at most `k`. -/
theorem pointed_isVertex_truncate_iff (T : Tree) (k : ℕ) (u : List ℕ) :
    (truncate k T).IsVertex u ↔ Present T (PlaneTree.positiveAddress u) ∧ u.length ≤ k := by
  induction k generalizing T u with
  | zero =>
      cases u <;> simp [truncate, PlaneTree.leaf, PlaneTree.IsVertex]
  | succ k ih =>
      cases u with
      | nil => simp
      | cons i u =>
          by_cases hi : i < degree T
          · have hget : (List.ofFn fun j : Fin (degree T) =>
                truncate k (child T (j.val + 1)))[i]? =
                some (truncate k (child T (i + 1))) := by simp [hi]
            simp only [truncate, PlaneTree.IsVertex, PlaneTree.fringe?_node_cons, hget,
              Option.bind_some]
            change (truncate k (child T (i + 1))).IsVertex u ↔ _
            rw [ih]
            simp [PlaneTree.positiveAddress, hi]
          · simp [truncate, PlaneTree.IsVertex, PlaneTree.positiveAddress, hi]

/-- Converting a present address to zero-based entries and back recovers that address. -/
theorem pointed_positiveAddress_map_pred_of_present {T : Tree} {u : Address}
    (hu : Present T u) : PlaneTree.positiveAddress (u.map Nat.pred) = u := by
  obtain ⟨v, rfl⟩ := PlaneTree.exists_positiveAddress_of_present hu
  simp [PlaneTree.positiveAddress, List.map_map, Function.comp_def]

/-- Restrict a root-preserving graph isomorphism to a finite truncation. -/
def pointedTruncateIso {T S : Tree} (k : ℕ)
    (f : {u : Address // Present T u} ≃ {u : Address // Present S u})
    (hroot : f (pointedRootVertex T) = pointedRootVertex S)
    (hf : ∀ u v, PointedParentAdjacent T u.1 v.1 ↔
      PointedParentAdjacent S (f u).1 (f v).1) :
    (truncate k T).Vertex ≃ (truncate k S).Vertex where
  toFun u := ⟨(f ⟨PlaneTree.positiveAddress u.1,
    (pointed_isVertex_truncate_iff T k u.1).mp u.2 |>.1⟩).1.map Nat.pred, by
      apply (pointed_isVertex_truncate_iff S k _).mpr
      refine ⟨?_, ?_⟩
      · have hp := (f ⟨PlaneTree.positiveAddress u.1,
          (pointed_isVertex_truncate_iff T k u.1).mp u.2 |>.1⟩).2
        rw [pointed_positiveAddress_map_pred_of_present (T := S) hp]
        exact hp
      · rw [List.length_map, pointed_rootedIso_length f hroot hf]
        simpa [PlaneTree.positiveAddress] using
          ((pointed_isVertex_truncate_iff T k u.1).mp u.2).2⟩
  invFun u := ⟨(f.symm ⟨PlaneTree.positiveAddress u.1,
    (pointed_isVertex_truncate_iff S k u.1).mp u.2 |>.1⟩).1.map Nat.pred, by
      apply (pointed_isVertex_truncate_iff T k _).mpr
      have hlen : ∀ v : {u : Address // Present S u},
          (f.symm v).1.length = v.1.length := by
        intro v
        have hroot' : f.symm (pointedRootVertex S) = pointedRootVertex T := by
          calc
            f.symm (pointedRootVertex S) = f.symm (f (pointedRootVertex T)) :=
              congrArg f.symm hroot.symm
            _ = pointedRootVertex T := f.symm_apply_apply _
        have hf' : ∀ a b, PointedParentAdjacent S a.1 b.1 ↔
            PointedParentAdjacent T (f.symm a).1 (f.symm b).1 := by
          intro a b
          have h := (hf (f.symm a) (f.symm b)).symm
          simpa only [f.apply_symm_apply] using h
        exact pointed_rootedIso_length f.symm hroot' hf' v.1 v.2
      refine ⟨?_, ?_⟩
      · have hp := (f.symm ⟨PlaneTree.positiveAddress u.1,
          (pointed_isVertex_truncate_iff S k u.1).mp u.2 |>.1⟩).2
        rw [pointed_positiveAddress_map_pred_of_present (T := T) hp]
        exact hp
      · rw [List.length_map, hlen]
        simpa [PlaneTree.positiveAddress] using
          ((pointed_isVertex_truncate_iff S k u.1).mp u.2).2⟩
  left_inv u := by
    apply Subtype.ext
    have hpos := pointed_positiveAddress_map_pred_of_present (T := S)
      (f ⟨PlaneTree.positiveAddress u.1,
        (pointed_isVertex_truncate_iff T k u.1).mp u.2 |>.1⟩).2
    simp only [hpos, f.symm_apply_apply]
    simp [PlaneTree.positiveAddress, List.map_map, Function.comp_def]
  right_inv u := by
    apply Subtype.ext
    have hpos := pointed_positiveAddress_map_pred_of_present (T := T)
      (f.symm ⟨PlaneTree.positiveAddress u.1,
        (pointed_isVertex_truncate_iff S k u.1).mp u.2 |>.1⟩).2
    simp only [hpos, f.apply_symm_apply]
    simp [PlaneTree.positiveAddress, List.map_map, Function.comp_def]

/-- The restricted isomorphism computes by applying the original map after address conversion. -/
theorem pointed_positiveAddress_truncateIso {T S : Tree} {k : ℕ}
    (f : {u : Address // Present T u} ≃ {u : Address // Present S u})
    (hroot : f (pointedRootVertex T) = pointedRootVertex S)
    (hf : ∀ u v, PointedParentAdjacent T u.1 v.1 ↔
      PointedParentAdjacent S (f u).1 (f v).1) (u : (truncate k T).Vertex) :
    PlaneTree.positiveAddress (pointedTruncateIso k f hroot hf u).1 =
      (f ⟨PlaneTree.positiveAddress u.1,
        (pointed_isVertex_truncate_iff T k u.1).mp u.2 |>.1⟩).1 := by
  exact pointed_positiveAddress_map_pred_of_present (T := S)
    (f ⟨PlaneTree.positiveAddress u.1,
      (pointed_isVertex_truncate_iff T k u.1).mp u.2 |>.1⟩).2

/-- A finite root-degree/children rectangle is open for the local tree topology. -/
private theorem pointed_isOpen_childrenEvent (k : ℕ) (E : Fin k → Set Tree)
    (hE : ∀ i, IsOpen (E i)) : IsOpen (childrenEvent k E) := by
  unfold childrenEvent
  rw [show {T : Tree | degree T = k ∧ ∀ i : Fin k, child T (i.val + 1) ∈ E i} =
    (fun T : Tree => degree T) ⁻¹' {k} ∩
    ⋂ i, (fun T : Tree => child T (i.val + 1)) ⁻¹' E i by ext T; simp]
  apply IsOpen.inter
  · exact continuous_degree.isOpen_preimage _ (isOpen_discrete _)
  · exact isOpen_iInter_of_finite fun i => (hE i).preimage (continuous_child (i.val + 1))

/-- Every fixed finite truncation cylinder is open. -/
theorem pointed_isOpen_truncate_eq (k : ℕ) (t : PlaneTree) :
    IsOpen {T : Tree | truncate k T = t} := by
  induction k generalizing t with
  | zero =>
      by_cases ht : PlaneTree.leaf = t <;> simp [truncate, ht]
  | succ k ih =>
      cases t using PlaneTree.casesOn with
      | node ts =>
          rw [truncate_succ_eq_childrenEvent]
          exact pointed_isOpen_childrenEvent _ _ fun _ => ih _

/-- The restricted graph isomorphism preserves the root. -/
theorem pointedTruncateIso_root {T S : Tree} {k : ℕ}
    (f : {u : Address // Present T u} ≃ {u : Address // Present S u})
    (hroot : f (pointedRootVertex T) = pointedRootVertex S)
    (hf : ∀ u v, PointedParentAdjacent T u.1 v.1 ↔
      PointedParentAdjacent S (f u).1 (f v).1) :
    pointedTruncateIso k f hroot hf ⟨[], PlaneTree.isVertex_nil (truncate k T)⟩ =
      ⟨[], PlaneTree.isVertex_nil (truncate k S)⟩ := by
  apply Subtype.ext
  exact congrArg (fun v => v.1.map Nat.pred) hroot

/-- A nonempty address is the one-child extension of its `dropLast` parent. -/
theorem pointed_ne_dropLast_eq_iff {u v : List ℕ} :
    (u ≠ [] ∧ u.dropLast = v) ↔ ∃ i, u = v ++ [i] := by
  constructor
  · intro h
    refine ⟨u.getLast h.1, ?_⟩
    have heq := List.dropLast_append_getLast h.1
    exact heq.symm.trans (congrArg (fun w => w ++ [u.getLast h.1]) h.2)
  · rintro ⟨i, rfl⟩
    simp

/-- Finite vertex-graph adjacency is the two orientations of the `dropLast` parent relation. -/
theorem pointed_vertexGraph_adj_iff {t : PlaneTree} (u v : t.Vertex) :
    t.vertexGraph.Adj u v ↔
      ((u.1 ≠ [] ∧ u.1.dropLast = v.1) ∨ (v.1 ≠ [] ∧ v.1.dropLast = u.1)) := by
  rw [PlaneTree.vertexGraph_adj_iff]
  constructor
  · rintro ⟨hne, h | h⟩
    · exact Or.inr (pointed_ne_dropLast_eq_iff.mpr h)
    · exact Or.inl (pointed_ne_dropLast_eq_iff.mpr h)
  · intro h
    have hne : u ≠ v := by
      intro heq
      subst v
      rcases h with hu | hv
      · have hlen := congrArg List.length hu.2
        have hpos := List.length_pos_iff.mpr hu.1
        simp only [List.length_dropLast] at hlen
        omega
      · have hlen := congrArg List.length hv.2
        have hpos := List.length_pos_iff.mpr hv.1
        simp only [List.length_dropLast] at hlen
        omega
    refine ⟨hne, ?_⟩
    rcases h with hu | hv
    · exact Or.inr (pointed_ne_dropLast_eq_iff.mp hu)
    · exact Or.inl (pointed_ne_dropLast_eq_iff.mp hv)

/-- `dropLast` commutes with mapping a list. -/
private theorem pointed_dropLast_map {α β : Type*} (f : α → β) (u : List α) :
    (u.map f).dropLast = u.dropLast.map f := by
  induction u using List.reverseRecOn <;> simp_all

/-- Parent adjacency transports to zero-based addresses by `Nat.succ`. -/
private theorem pointedParentAdjacent_positiveAddress {T : Tree} (u v : List ℕ) :
    PointedParentAdjacent T (PlaneTree.positiveAddress u) (PlaneTree.positiveAddress v) ↔
      Present T (PlaneTree.positiveAddress u) ∧ Present T (PlaneTree.positiveAddress v) ∧
        ((u ≠ [] ∧ u.dropLast = v) ∨ (v ≠ [] ∧ v.dropLast = u)) := by
  constructor
  · rintro ⟨hu, hv, h | h⟩
    · refine ⟨hu, hv, Or.inl ⟨?_, ?_⟩⟩
      · simpa [PlaneTree.positiveAddress] using h.1
      · apply (List.map_injective_iff.mpr Nat.succ_injective)
        simpa [PlaneTree.positiveAddress] using h.2
    · refine ⟨hu, hv, Or.inr ⟨?_, ?_⟩⟩
      · simpa [PlaneTree.positiveAddress] using h.1
      · apply (List.map_injective_iff.mpr Nat.succ_injective)
        simpa [PlaneTree.positiveAddress] using h.2
  · rintro ⟨hu, hv, h | h⟩
    · refine ⟨hu, hv, Or.inl ⟨?_, ?_⟩⟩
      · simpa [PlaneTree.positiveAddress] using h.1
      · change (u.map Nat.succ).dropLast = v.map Nat.succ
        rw [pointed_dropLast_map, h.2]
    · refine ⟨hu, hv, Or.inr ⟨?_, ?_⟩⟩
      · simpa [PlaneTree.positiveAddress] using h.1
      · change (v.map Nat.succ).dropLast = u.map Nat.succ
        rw [pointed_dropLast_map, h.2]

/-- The restricted graph isomorphism preserves and reflects finite vertex-graph adjacency. -/
theorem pointedTruncateIso_adj {T S : Tree} {k : ℕ}
    (f : {u : Address // Present T u} ≃ {u : Address // Present S u})
    (hroot : f (pointedRootVertex T) = pointedRootVertex S)
    (hf : ∀ u v, PointedParentAdjacent T u.1 v.1 ↔
      PointedParentAdjacent S (f u).1 (f v).1) (u v : (truncate k T).Vertex) :
    (truncate k T).vertexGraph.Adj u v ↔
      (truncate k S).vertexGraph.Adj (pointedTruncateIso k f hroot hf u)
        (pointedTruncateIso k f hroot hf v) := by
  rw [pointed_vertexGraph_adj_iff, pointed_vertexGraph_adj_iff]
  constructor
  · intro h
    have hp : PointedParentAdjacent T (PlaneTree.positiveAddress u.1)
        (PlaneTree.positiveAddress v.1) := by
      apply (pointedParentAdjacent_positiveAddress u.1 v.1).mpr
      exact ⟨((pointed_isVertex_truncate_iff T k u.1).mp u.2).1,
        ((pointed_isVertex_truncate_iff T k v.1).mp v.2).1, h⟩
    have hp' := (hf ⟨PlaneTree.positiveAddress u.1,
      (pointed_isVertex_truncate_iff T k u.1).mp u.2 |>.1⟩
      ⟨PlaneTree.positiveAddress v.1,
      (pointed_isVertex_truncate_iff T k v.1).mp v.2 |>.1⟩).mp hp
    have hu := pointed_positiveAddress_truncateIso f hroot hf u
    have hv := pointed_positiveAddress_truncateIso f hroot hf v
    rw [← hu, ← hv] at hp'
    exact ((pointedParentAdjacent_positiveAddress _ _).mp hp').2.2
  · intro h
    have hp : PointedParentAdjacent S
        (PlaneTree.positiveAddress (pointedTruncateIso k f hroot hf u).1)
        (PlaneTree.positiveAddress (pointedTruncateIso k f hroot hf v).1) := by
      apply (pointedParentAdjacent_positiveAddress _ _).mpr
      exact ⟨((pointed_isVertex_truncate_iff S k _).mp
        (pointedTruncateIso k f hroot hf u).2).1,
        ((pointed_isVertex_truncate_iff S k _).mp
        (pointedTruncateIso k f hroot hf v).2).1, h⟩
    have hu := pointed_positiveAddress_truncateIso f hroot hf u
    have hv := pointed_positiveAddress_truncateIso f hroot hf v
    rw [hu, hv] at hp
    have hp' := (hf ⟨PlaneTree.positiveAddress u.1,
      (pointed_isVertex_truncate_iff T k u.1).mp u.2 |>.1⟩
      ⟨PlaneTree.positiveAddress v.1,
      (pointed_isVertex_truncate_iff T k v.1).mp v.2 |>.1⟩).mpr hp
    exact ((pointedParentAdjacent_positiveAddress _ _).mp hp').2.2



private theorem pointed_present_dropLast {T : Tree} {u : Address} (hu : Present T u) :
    Present T u.dropLast := by
  induction u using List.reverseRecOn with
  | nil => exact present_nil T
  | append_singleton v i => simpa using pointed_present_of_present_append_singleton hu

private theorem pointed_parentRel_map_pred {T : Tree} {u v : Address}
    (hu : Present T u) (hv : Present T v) :
    (u.map Nat.pred ≠ [] ∧ (u.map Nat.pred).dropLast = v.map Nat.pred) ↔
      (u ≠ [] ∧ u.dropLast = v) := by
  rw [pointed_dropLast_map]
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨by simpa using hne, ?_⟩
    calc
      u.dropLast = PlaneTree.positiveAddress (u.dropLast.map Nat.pred) :=
        (pointed_positiveAddress_map_pred_of_present (pointed_present_dropLast hu)).symm
      _ = PlaneTree.positiveAddress (v.map Nat.pred) := congrArg PlaneTree.positiveAddress h
      _ = v := pointed_positiveAddress_map_pred_of_present hv
  · rintro ⟨hne, h⟩
    exact ⟨by simpa using hne, congrArg (List.map Nat.pred) h⟩

/-- A rooted finite graph isomorphism preserves the depth of every vertex. -/
theorem pointed_planeIso_length {t s : PlaneTree} (f : t.Vertex ≃ s.Vertex)
    (hroot : f ⟨[], PlaneTree.isVertex_nil t⟩ = ⟨[], PlaneTree.isVertex_nil s⟩)
    (hadj : ∀ u v, t.vertexGraph.Adj u v ↔ s.vertexGraph.Adj (f u) (f v))
    (u : t.Vertex) : (f u).1.length = u.1.length := by
  let rt : t.Vertex := ⟨[], PlaneTree.isVertex_nil t⟩
  let rs : s.Vertex := ⟨[], PlaneTree.isVertex_nil s⟩
  let φ : t.vertexGraph ≃g s.vertexGraph := {
    toEquiv := f
    map_rel_iff' := by
      intro a b
      exact (hadj a b).symm }
  have hφroot : φ.toHom rt = rs := by
    calc
      φ.toHom rt = φ rt := congrFun (RelEmbedding.coe_toRelHom (f := φ.toRelEmbedding)) rt
      _ = f rt := congrFun (RelIso.coe_toRelEmbedding φ) rt
      _ = rs := hroot
  have hdist (a b : t.Vertex) : s.vertexGraph.dist (φ a) (φ b) =
      t.vertexGraph.dist a b := by
    apply le_antisymm
    · obtain ⟨p, hp⟩ := t.vertexGraph_connected.exists_walk_length_eq_dist a b
      have hlen : (p.map φ.toHom).length = t.vertexGraph.dist a b := by
        rw [SimpleGraph.Walk.length_map, hp]
      exact (SimpleGraph.dist_le (p.map φ.toHom)).trans_eq hlen
    · obtain ⟨p, hp⟩ := s.vertexGraph_connected.exists_walk_length_eq_dist (φ a) (φ b)
      have hlen : (p.map φ.symm.toHom).length = s.vertexGraph.dist (φ a) (φ b) := by
        rw [SimpleGraph.Walk.length_map, hp]
      have hle := SimpleGraph.dist_le (p.map φ.symm.toHom)
      rw [hlen] at hle
      simpa only [φ, RelEmbedding.coe_toRelHom, RelIso.coe_toRelEmbedding,
        RelIso.symm_apply_apply] using hle
  have hφapply (a : t.Vertex) : φ.toHom a = f a := by
    calc
      φ.toHom a = φ a := congrFun (RelEmbedding.coe_toRelHom (f := φ.toRelEmbedding)) a
      _ = f a := congrFun (RelIso.coe_toRelEmbedding φ) a
  have hd := hdist rt u
  change s.vertexGraph.dist (φ.toHom rt) (φ.toHom u) = _ at hd
  rw [hφroot, hφapply] at hd
  rw [PlaneTree.vertexGraph_dist, PlaneTree.vertexGraph_dist] at hd
  simpa only [rt, rs, PlaneTree.graphDist_root] using hd

private abbrev PointedGeneration (T : Tree) (n : ℕ) := {u // u ∈ generation T n}

private local instance pointedGenerationTopology (T : Tree) (n : ℕ) :
    TopologicalSpace (PointedGeneration T n) := ⊥

private local instance pointedOptionTopology (X : Type*) : TopologicalSpace (Option X) := ⊥

private local instance pointedOptionDiscrete (X : Type*) : DiscreteTopology (Option X) := ⟨rfl⟩

/-- Encode a finite rooted graph isomorphism as optional maps between fixed generations. -/
private def pointedFiniteForward {T S : Tree} (k : ℕ) (f : (truncate k T).Vertex ≃
    (truncate k S).Vertex)
    (hroot : f ⟨[], PlaneTree.isVertex_nil (truncate k T)⟩ =
      ⟨[], PlaneTree.isVertex_nil (truncate k S)⟩)
    (hadj : ∀ u v, (truncate k T).vertexGraph.Adj u v ↔
      (truncate k S).vertexGraph.Adj (f u) (f v)) (u : Address) :
    Option (PointedGeneration S u.length) :=
  open scoped Classical in if hu : Present T u ∧ u.length ≤ k then
    let v : (truncate k T).Vertex := ⟨u.map Nat.pred,
      (pointed_isVertex_truncate_iff T k _).mpr ⟨by
        simpa only [pointed_positiveAddress_map_pred_of_present hu.1] using hu.1,
      by simpa using hu.2⟩⟩
    some ⟨PlaneTree.positiveAddress (f v).1, (mem_generation S u.length _).mpr ⟨
      ((pointed_isVertex_truncate_iff S k (f v).1).mp (f v).2).1, by
        have hl := pointed_planeIso_length f hroot hadj v
        simpa [PlaneTree.positiveAddress, v] using hl⟩⟩
  else none

private theorem pointedFiniteForward_eq_some {T S : Tree} {k : ℕ}
    (f : (truncate k T).Vertex ≃ (truncate k S).Vertex)
    (hroot : f ⟨[], PlaneTree.isVertex_nil (truncate k T)⟩ =
      ⟨[], PlaneTree.isVertex_nil (truncate k S)⟩)
    (hadj : ∀ u v, (truncate k T).vertexGraph.Adj u v ↔
      (truncate k S).vertexGraph.Adj (f u) (f v))
    {u : Address} (hu : Present T u) (hk : u.length ≤ k) :
    ∃ (v : (truncate k T).Vertex) (_ : v.1 = u.map Nat.pred),
      pointedFiniteForward k f hroot hadj u =
        some ⟨PlaneTree.positiveAddress (f v).1, (mem_generation S u.length _).mpr ⟨
          ((pointed_isVertex_truncate_iff S k (f v).1).mp (f v).2).1, by
            have hl := pointed_planeIso_length f hroot hadj v
            simpa [PlaneTree.positiveAddress, ‹v.1 = u.map Nat.pred›] using hl⟩⟩ := by
  let v : (truncate k T).Vertex := ⟨u.map Nat.pred,
    (pointed_isVertex_truncate_iff T k _).mpr ⟨by
      simpa only [pointed_positiveAddress_map_pred_of_present hu] using hu, by simpa using hk⟩⟩
  exact ⟨v, rfl, by simp [pointedFiniteForward, hu, hk, v]⟩

private theorem pointed_eventually_eq_of_tendsto_discrete {X : Type*}
    [TopologicalSpace X] [DiscreteTopology X] {a : X} {z : ℕ → X}
    (h : Tendsto z atTop (𝓝 a)) : ∀ᶠ n in atTop, z n = a := by
  exact h ((isOpen_discrete {a}).mem_nhds rfl)

/-- Compactness upgrades compatible finite-ball isomorphisms to one global marked isomorphism. -/
theorem pointed_exists_iso_of_forall_truncate {α : Type*}
    (x : EdgeMarkedTree α) (y : EdgeMarkedTree α)
    (h : ∀ k : ℕ, ∃ f : (truncate k x.1).Vertex ≃ (truncate k y.1).Vertex,
      (f ⟨[], PlaneTree.isVertex_nil (truncate k x.1)⟩ =
        ⟨[], PlaneTree.isVertex_nil (truncate k y.1)⟩ ∧
        ∀ u v, (truncate k x.1).vertexGraph.Adj u v ↔
          (truncate k y.1).vertexGraph.Adj (f u) (f v)) ∧
      ∀ (u : List ℕ) (hu : (truncate k x.1).IsVertex u), u ≠ [] →
        x.2 (PlaneTree.positiveAddress u) = y.2 (PlaneTree.positiveAddress (f ⟨u, hu⟩).1)) :
    ∃ f : {u : Address // Present x.1 u} ≃ {u : Address // Present y.1 u},
      (f ⟨[], present_nil x.1⟩ = ⟨[], present_nil y.1⟩ ∧
        ∀ u v, PointedParentAdjacent x.1 u.1 v.1 ↔
          PointedParentAdjacent y.1 (f u).1 (f v).1) ∧
      ∀ (u : Address) (hu : Present x.1 u), u ≠ [] → x.2 u = y.2 (f ⟨u, hu⟩).1 := by
  classical
  let F (k : ℕ) := Classical.choose (h k)
  have hF (k : ℕ) := Classical.choose_spec (h k)
  have hSymm (k : ℕ) : (F k).symm ⟨[], PlaneTree.isVertex_nil (truncate k y.1)⟩ =
      ⟨[], PlaneTree.isVertex_nil (truncate k x.1)⟩ := by
    exact (F k).symm_apply_eq.mpr (hF k).1.1.symm
  have hSymmAdj (k : ℕ) (u v : (truncate k y.1).Vertex) :
      (truncate k y.1).vertexGraph.Adj u v ↔
        (truncate k x.1).vertexGraph.Adj ((F k).symm u) ((F k).symm v) := by
    simpa only [F, Equiv.apply_symm_apply] using ((hF k).1.2 ((F k).symm u) ((F k).symm v)).symm
  let z (k : ℕ) (u : Address) := pointedFiniteForward k (F k) (hF k).1.1 (hF k).1.2 u
  let w (k : ℕ) (u : Address) := pointedFiniteForward k (F k).symm
    (hSymm k) (hSymmAdj k) u
  obtain ⟨ab, φ, hφ, hab⟩ := CompactSpace.tendsto_subseq (fun k => (z k, w k))
  have ha : Tendsto (fun n => z (φ n)) atTop (𝓝 ab.1) :=
    continuous_fst.continuousAt.tendsto.comp hab
  have hb : Tendsto (fun n => w (φ n)) atTop (𝓝 ab.2) :=
    continuous_snd.continuousAt.tendsto.comp hab
  have hza (u : Address) : Tendsto (fun n => z (φ n) u) atTop (𝓝 (ab.1 u)) :=
    (continuous_apply u).continuousAt.tendsto.comp ha
  have hwb (u : Address) : Tendsto (fun n => w (φ n) u) atTop (𝓝 (ab.2 u)) :=
    (continuous_apply u).continuousAt.tendsto.comp hb
  have hφtop : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hA (u : {u : Address // Present x.1 u}) : ab.1 u.1 ≠ none := by
    intro hnone
    obtain ⟨n, hn, hlen⟩ := ((pointed_eventually_eq_of_tendsto_discrete (hza u.1)).and
      (hφtop.eventually (eventually_ge_atTop u.1.length))).exists
    obtain ⟨v, hvaddr, hv⟩ := pointedFiniteForward_eq_some (F (φ n)) (hF (φ n)).1.1
      (hF (φ n)).1.2 u.2 hlen
    change z (φ n) u.1 = ab.1 u.1 at hn
    dsimp only [z] at hn
    rw [hv, hnone] at hn
    simp at hn
  have hB (u : {u : Address // Present y.1 u}) : ab.2 u.1 ≠ none := by
    intro hnone
    obtain ⟨n, hn, hlen⟩ := ((pointed_eventually_eq_of_tendsto_discrete (hwb u.1)).and
      (hφtop.eventually (eventually_ge_atTop u.1.length))).exists
    obtain ⟨v, hvaddr, hv⟩ := pointedFiniteForward_eq_some (F (φ n)).symm
      (hSymm (φ n)) (hSymmAdj (φ n)) u.2 hlen
    change w (φ n) u.1 = ab.2 u.1 at hn
    dsimp only [w] at hn
    rw [hv, hnone] at hn
    simp at hn
  let A (u : {u : Address // Present x.1 u}) : PointedGeneration y.1 u.1.length :=
    (ab.1 u.1).get (Option.ne_none_iff_isSome.mp (hA u))
  let B (u : {u : Address // Present y.1 u}) : PointedGeneration x.1 u.1.length :=
    (ab.2 u.1).get (Option.ne_none_iff_isSome.mp (hB u))
  let f : {u : Address // Present x.1 u} → {u : Address // Present y.1 u} :=
    fun u => ⟨(A u).1, (mem_generation y.1 u.1.length _).mp (A u).2 |>.1⟩
  let g : {u : Address // Present y.1 u} → {u : Address // Present x.1 u} :=
    fun u => ⟨(B u).1, (mem_generation x.1 u.1.length _).mp (B u).2 |>.1⟩
  have hforward (u : {u : Address // Present x.1 u}) :
      ∀ᶠ n in atTop, ∃ v : (truncate (φ n) x.1).Vertex,
        v.1 = u.1.map Nat.pred ∧ PlaneTree.positiveAddress (F (φ n) v).1 = (f u).1 := by
    filter_upwards [pointed_eventually_eq_of_tendsto_discrete (hza u.1),
      hφtop.eventually (eventually_ge_atTop u.1.length)] with n hn hlen
    obtain ⟨v, hvaddr, hv⟩ := pointedFiniteForward_eq_some (F (φ n)) (hF (φ n)).1.1
      (hF (φ n)).1.2 u.2 hlen
    refine ⟨v, hvaddr, ?_⟩
    change z (φ n) u.1 = ab.1 u.1 at hn
    dsimp only [z] at hn
    rw [hv] at hn
    have hget : (ab.1 u.1).get (Option.ne_none_iff_isSome.mp (hA u)) =
        (some ⟨PlaneTree.positiveAddress (F (φ n) v).1,
          (mem_generation y.1 u.1.length _).mpr ⟨
            ((pointed_isVertex_truncate_iff y.1 (φ n) _).mp
              (F (φ n) v).2).1, by
              have hl := pointed_planeIso_length (F (φ n)) (hF (φ n)).1.1
                (hF (φ n)).1.2 v
              simpa [PlaneTree.positiveAddress, hvaddr] using hl⟩⟩ :
        Option (PointedGeneration y.1 u.1.length)).get (by simp) := by
      simp only [← hn, Option.get_some]
    exact congrArg Subtype.val hget.symm
  have hbackward (u : {u : Address // Present y.1 u}) :
      ∀ᶠ n in atTop, ∃ v : (truncate (φ n) y.1).Vertex,
        v.1 = u.1.map Nat.pred ∧ PlaneTree.positiveAddress ((F (φ n)).symm v).1 =
          (g u).1 := by
    filter_upwards [pointed_eventually_eq_of_tendsto_discrete (hwb u.1),
      hφtop.eventually (eventually_ge_atTop u.1.length)] with n hn hlen
    obtain ⟨v, hvaddr, hv⟩ := pointedFiniteForward_eq_some (F (φ n)).symm
      (hSymm (φ n)) (hSymmAdj (φ n)) u.2 hlen
    refine ⟨v, hvaddr, ?_⟩
    change w (φ n) u.1 = ab.2 u.1 at hn
    dsimp only [w] at hn
    rw [hv] at hn
    have hget : (ab.2 u.1).get (Option.ne_none_iff_isSome.mp (hB u)) =
        (some ⟨PlaneTree.positiveAddress ((F (φ n)).symm v).1,
          (mem_generation x.1 u.1.length _).mpr ⟨
            ((pointed_isVertex_truncate_iff x.1 (φ n) _).mp
              ((F (φ n)).symm v).2).1, by
              have hl := pointed_planeIso_length (F (φ n)).symm (hSymm (φ n))
                (hSymmAdj (φ n)) v
              simpa [PlaneTree.positiveAddress, hvaddr] using hl⟩⟩ :
        Option (PointedGeneration x.1 u.1.length)).get (by simp) := by
      simp only [← hn, Option.get_some]
    exact congrArg Subtype.val hget.symm
  have hleft (u : {u : Address // Present x.1 u}) : g (f u) = u := by
    obtain ⟨n, hn⟩ := ((hforward u).and (hbackward (f u))).exists
    obtain ⟨v, hv, hfv⟩ := hn.1
    obtain ⟨w, hw, hgw⟩ := hn.2
    have hfv' : F (φ n) v = w := by
      apply Subtype.ext
      have hm := congrArg (List.map Nat.pred) hfv
      simpa [hv, hw, PlaneTree.positiveAddress, List.map_map, Function.comp_def] using hm
    have hu0 : (F (φ n)).symm w = v := by
      calc
        (F (φ n)).symm w = (F (φ n)).symm (F (φ n) v) := congrArg (F (φ n)).symm hfv'.symm
        _ = v := (F (φ n)).symm_apply_apply v
    have hu := congrArg Subtype.val hu0
    apply Subtype.ext
    calc
      (g (f u)).1 = PlaneTree.positiveAddress ((F (φ n)).symm w).1 := hgw.symm
      _ = PlaneTree.positiveAddress v.1 := congrArg PlaneTree.positiveAddress hu
      _ = u.1 := by
        rw [hv]
        exact pointed_positiveAddress_map_pred_of_present u.2
  have hright (u : {u : Address // Present y.1 u}) : f (g u) = u := by
    obtain ⟨n, hn⟩ := ((hbackward u).and (hforward (g u))).exists
    obtain ⟨v, hv, hfv⟩ := hn.1
    obtain ⟨w, hw, hgw⟩ := hn.2
    have hfv' : (F (φ n)).symm v = w := by
      apply Subtype.ext
      have hm := congrArg (List.map Nat.pred) hfv
      simpa [hv, hw, PlaneTree.positiveAddress, List.map_map, Function.comp_def] using hm
    have hu0 : F (φ n) w = v := by
      calc
        F (φ n) w = F (φ n) ((F (φ n)).symm v) := congrArg (F (φ n)) hfv'.symm
        _ = v := (F (φ n)).apply_symm_apply v
    have hu := congrArg Subtype.val hu0
    apply Subtype.ext
    calc
      (f (g u)).1 = PlaneTree.positiveAddress (F (φ n) w).1 := hgw.symm
      _ = PlaneTree.positiveAddress v.1 := congrArg PlaneTree.positiveAddress hu
      _ = u.1 := by
        rw [hv]
        exact pointed_positiveAddress_map_pred_of_present u.2
  let e : {u : Address // Present x.1 u} ≃ {u : Address // Present y.1 u} :=
    ⟨f, g, hleft, hright⟩
  refine ⟨e, ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨n, v, hv, hfv⟩ := (hforward ⟨[], present_nil x.1⟩).exists
    have hroot := (hF (φ n)).1.1
    have hvroot : v = ⟨[], PlaneTree.isVertex_nil (truncate (φ n) x.1)⟩ := by
      apply Subtype.ext
      simpa using hv
    apply Subtype.ext
    calc
      (e ⟨[], present_nil x.1⟩).1 = PlaneTree.positiveAddress (F (φ n) v).1 := hfv.symm
      _ = [] := by rw [hvroot, hroot]; rfl
  · intro u v
    obtain ⟨n, hn⟩ := ((hforward u).and (hforward v)).exists
    obtain ⟨a, ha, hfa⟩ := hn.1
    obtain ⟨b, hb, hfb⟩ := hn.2
    have hadj := (hF (φ n)).1.2 a b
    rw [pointed_vertexGraph_adj_iff, pointed_vertexGraph_adj_iff] at hadj
    have hfa0 : (F (φ n) a).1 = (f u).1.map Nat.pred := by
      have hm := congrArg (List.map Nat.pred) hfa
      simpa [PlaneTree.positiveAddress, List.map_map, Function.comp_def] using hm
    have hfb0 : (F (φ n) b).1 = (f v).1.map Nat.pred := by
      have hm := congrArg (List.map Nat.pred) hfb
      simpa [PlaneTree.positiveAddress, List.map_map, Function.comp_def] using hm
    rw [ha, hb] at hadj
    rw [hfa0, hfb0] at hadj
    change PointedParentAdjacent x.1 u.1 v.1 ↔
      PointedParentAdjacent y.1 (e u).1 (e v).1
    rw [← pointed_positiveAddress_map_pred_of_present u.2,
      ← pointed_positiveAddress_map_pred_of_present v.2,
      ← pointed_positiveAddress_map_pred_of_present (e u).2,
      ← pointed_positiveAddress_map_pred_of_present (e v).2,
      pointedParentAdjacent_positiveAddress, pointedParentAdjacent_positiveAddress]
    simp only [pointed_positiveAddress_map_pred_of_present u.2,
      pointed_positiveAddress_map_pred_of_present v.2,
      pointed_positiveAddress_map_pred_of_present (e u).2,
      pointed_positiveAddress_map_pred_of_present (e v).2,
      u.2, v.2, (e u).2, (e v).2, true_and]
    have heu : (e u).1 = (f u).1 := rfl
    have hev : (e v).1 = (f v).1 := rfl
    rw [← heu, ← hev] at hadj
    simpa only [pointed_parentRel_map_pred u.2 v.2,
      pointed_parentRel_map_pred v.2 u.2,
      pointed_parentRel_map_pred (e u).2 (e v).2,
      pointed_parentRel_map_pred (e v).2 (e u).2] using hadj
  · intro u hu hne
    obtain ⟨n, v, hv, hfv⟩ := (hforward ⟨u, hu⟩).exists
    have hvne : v.1 ≠ [] := by simpa [hv] using hne
    have hm := (hF (φ n)).2 v.1 v.2 hvne
    calc
      x.2 u = x.2 (PlaneTree.positiveAddress v.1) := by
        rw [hv, pointed_positiveAddress_map_pred_of_present hu]
      _ = y.2 (PlaneTree.positiveAddress (F (φ n) v).1) := hm
      _ = y.2 (e ⟨u, hu⟩).1 := congrArg y.2 hfv

end BGW.Spine

end
