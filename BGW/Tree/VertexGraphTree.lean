/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Tree.GraphMetric
public import BGW.Tree.VertexFinite
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# The graph of a plane tree

This module constructs parent edges for non-root vertices and proves that the parent-child graph
of a plane tree is a finite tree.
-/

@[expose] public section

namespace BGW.RandomGrowth.DecoratedEmbeddingAux

open BGW

/-- Vertices of a plane tree have decidable equality through their underlying values. -/
local instance vertexDecidableEq (t : PlaneTree) : DecidableEq t.Vertex :=
  fun u v => decidable_of_iff (u.val = v.val) Subtype.ext_iff.symm

/-- The subtype of non-root vertices of a plane tree. -/
abbrev Nonroot (t : PlaneTree) := {u : t.Vertex // u.val ≠ []}

/-- The parent of a non-root vertex. -/
def parent (t : PlaneTree) (u : Nonroot t) : t.Vertex :=
  ⟨u.1.val.dropLast, PlaneTree.isVertex_dropLast u.1.property⟩

/-- The unordered edge joining a non-root vertex to its parent. -/
def parentEdge (t : PlaneTree) (u : Nonroot t) : Sym2 t.Vertex :=
  s(parent t u, u.1)

/-- Every parent edge belongs to the parent-child graph. -/
theorem parentEdge_mem (t : PlaneTree) (u : Nonroot t) :
    parentEdge t u ∈ t.vertexGraph.edgeSet := by
  change s(parent t u, u.1) ∈ t.vertexGraph.edgeSet
  rw [SimpleGraph.mem_edgeSet]
  apply (PlaneTree.vertexGraph_adj_iff t _ _).mpr
  refine ⟨?_, Or.inl ⟨u.1.val.getLast u.2, ?_⟩⟩
  · intro h
    have hl := congrArg (fun v : t.Vertex => v.val.length) h
    simp only [parent, List.length_dropLast] at hl
    have := List.length_pos_of_ne_nil u.2
    omega
  · change u.1.val = u.1.val.dropLast ++ [u.1.val.getLast u.2]
    exact (List.dropLast_append_getLast u.2).symm

/-- Distinct non-root vertices determine distinct parent edges. -/
theorem parentEdge_injective (t : PlaneTree) : Function.Injective (parentEdge t) := by
  intro u v huv
  rw [parentEdge, parentEdge, Sym2.eq_iff] at huv
  rcases huv with huv | huv
  · exact Subtype.ext huv.2
  · have hu := congrArg (fun z : t.Vertex => z.val.length) huv.2
    have hv := congrArg (fun z : t.Vertex => z.val.length) huv.1
    simp only [parent, List.length_dropLast] at hu hv
    have hlu := List.length_pos_of_ne_nil u.2
    have hlv := List.length_pos_of_ne_nil v.2
    omega

/-- The edge set is precisely the finite image of the non-root parent edges. -/
theorem edgeSet_eq_parentEdges (t : PlaneTree) :
    t.vertexGraph.edgeSet =
      (↑(Finset.univ.image (parentEdge t) : Finset (Sym2 t.Vertex)) : Set (Sym2 t.Vertex)) := by
  classical
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    constructor
    · intro hxy
      rw [SimpleGraph.mem_edgeSet, PlaneTree.vertexGraph_adj_iff] at hxy
      rcases hxy.2 with ⟨i, hi⟩ | ⟨i, hi⟩
      · let z : Nonroot t := ⟨y, by rw [hi]; simp⟩
        have hz : parent t z = x := Subtype.ext (by simp [parent, z, hi])
        apply Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨z, Finset.mem_univ _, ?_⟩)
        change s(parent t z, z.1) = s(x, y)
        rw [hz]
      · let z : Nonroot t := ⟨x, by rw [hi]; simp⟩
        have hz : parent t z = y := Subtype.ext (by simp [parent, z, hi])
        apply Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨z, Finset.mem_univ _, ?_⟩)
        change s(parent t z, z.1) = s(x, y)
        rw [hz]
        exact Sym2.eq_swap
    · intro he
      obtain ⟨z, _, hz⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
      rw [← hz]
      exact parentEdge_mem t z

/-- The parent-child graph has one fewer edge than vertices. -/
theorem card_edges (t : PlaneTree) :
    Nat.card t.vertexGraph.edgeSet + 1 = t.size := by
  classical
  have hroot : Fintype.card {u : t.Vertex // u.val = []} = 1 := by
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨⟨⟨[], PlaneTree.isVertex_nil t⟩, rfl⟩, ?_⟩
    rintro ⟨u, hu⟩
    exact Subtype.ext (Subtype.ext hu)
  have hnonroot : Fintype.card (Nonroot t) = t.size - 1 := by
    have hc := Fintype.card_subtype_compl (fun u : t.Vertex => u.val = [])
    rw [hroot, BGW.ContinuumTrees.FiniteTree.card_vertex] at hc
    exact hc
  have hc : (Finset.univ.image (parentEdge t)).card = t.size - 1 := by
    rw [Finset.card_image_of_injective _ (parentEdge_injective t), Finset.card_univ, hnonroot]
  have he : t.vertexGraph.edgeFinset = Finset.univ.image (parentEdge t) := by
    apply Finset.coe_inj.mp
    rw [SimpleGraph.coe_edgeFinset]
    exact edgeSet_eq_parentEdges t
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, he, hc]
  have := PlaneTree.size_pos t
  omega


end BGW.RandomGrowth.DecoratedEmbeddingAux

namespace BGW.PlaneTree

/-- The parent-child graph underlying a plane tree is a finite tree. -/
theorem vertexGraph_isTree (t : PlaneTree) : t.vertexGraph.IsTree := by
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨t.vertexGraph_connected, ?_⟩
  rw [BGW.RandomGrowth.DecoratedEmbeddingAux.card_edges, Nat.card_eq_fintype_card,
    BGW.ContinuumTrees.FiniteTree.card_vertex]

end BGW.PlaneTree

