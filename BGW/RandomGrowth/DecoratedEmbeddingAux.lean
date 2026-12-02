/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Tree.VertexGraphTree
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Finite parent edges

Compatibility and degree lemmas for the parent-child graph of a plane tree.
-/

@[expose] public section

namespace BGW.RandomGrowth.DecoratedEmbeddingAux

open BGW


open scoped Classical in
/-- The total degree of the parent-child graph is twice its edge count. -/
theorem sum_vertexGraph_degrees (t : PlaneTree) :
    ∑ v, t.vertexGraph.degree v = 2 * t.size - 2 := by
  rw [t.vertexGraph.sum_degrees_eq_twice_card_edges]
  have hc := card_edges t
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at hc
  have ht := PlaneTree.size_pos t
  omega

/-- Graph isomorphisms preserve degrees. The finiteness binders on the vertex types are retained
for interface compatibility; the degrees only use the neighbor-set instances. -/
@[nolint unusedArguments]
theorem degree_iso {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (e : G ≃g H) (v : V)
    [Fintype (G.neighborSet v)] [Fintype (H.neighborSet (e v))] :
    H.degree (e v) = G.degree v := by
  classical
  rw [← SimpleGraph.ncard_neighborSet, ← SimpleGraph.ncard_neighborSet,
    ← e.image_neighborSet]
  exact Set.ncard_image_of_injective _ e.injective

/-- Forwarding theorem retained for callers of the pre-relocation declaration. -/
theorem vertexGraph_isTree (t : PlaneTree) : t.vertexGraph.IsTree :=
  BGW.PlaneTree.vertexGraph_isTree t

end BGW.RandomGrowth.DecoratedEmbeddingAux
