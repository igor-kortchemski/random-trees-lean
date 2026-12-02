/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-! Graph identities used for the Cayley cut compensator. -/

@[expose] public section

open Set SimpleGraph
open scoped NNReal

namespace BGW.Fragmentation.CayleyCutCompensatorAuxGraph

/-- In a subgraph of a tree, reachability is equivalent to retention of all edges of the path. -/
theorem reachable_iff_edges {V : Type*} {G H : SimpleGraph V} (hG : G.IsAcyclic)
    (hHG : H ≤ G) {u v : V} (p : G.Path u v) :
    H.Reachable u v ↔ ∀ e ∈ p.val.edges, e ∈ H.edgeSet := by
  constructor
  · intro h
    refine h.elim_path fun q => ?_
    have he := (hG.subsingleton_path u v).elim p (q.map (.ofLE hHG) Function.injective_id)
    have hwalk : p.val = q.val.mapLe hHG := congrArg Subtype.val he
    rw [hwalk, Walk.edges_mapLe_eq_edges]
    exact q.val.edges_subset_edgeSet
  · intro h
    exact (p.val.transfer H h).reachable

/-- The nonnegative infimum of a strict upper ray is its endpoint. -/
theorem sInf_Ioi_nnreal (a : ℝ≥0) : sInf (Ioi a) = a := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨b, hb, hb'⟩ := exists_between h
    exact (not_le_of_gt hb') (csInf_le (OrderBot.bddBelow _) hb)
  · exact le_csInf nonempty_Ioi (fun _ hb => le_of_lt hb)

/-- For a cut graph, the retained component edges are precisely the edges of its induced tree. -/
theorem card_reachable_edges {V : Type*} [Fintype V] {G H : SimpleGraph V}
    [Fintype G.edgeSet] (hG : G.IsAcyclic) (hHG : H ≤ G) (v : V)
    [DecidablePred (H.Reachable v)]
    [DecidablePred (fun e : G.edgeSet => (e : Sym2 V) ∈ H.edgeSet ∧
      ∃ w ∈ (e : Sym2 V), H.Reachable v w)] :
    (Finset.univ.filter fun e : G.edgeSet => (e : Sym2 V) ∈ H.edgeSet ∧
      ∃ w ∈ (e : Sym2 V), H.Reachable v w).card + 1 =
        (Finset.univ.filter (H.Reachable v)).card := by
  classical
  let C := H.connectedComponentMk v
  have hc : ∀ w, w ∈ C ↔ H.Reachable v w := by
    intro w
    change w ∈ C.supp ↔ _
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
    exact ⟨fun h => SimpleGraph.ConnectedComponent.exact h.symm,
      fun h => SimpleGraph.ConnectedComponent.sound h.symm⟩
  let J := C.toSimpleGraph
  have hJ : J.IsTree := ⟨C.connected_toSimpleGraph, (hG.anti hHG).induce C.supp⟩
  let U := (Finset.univ.filter fun e : G.edgeSet => (e : Sym2 V) ∈ H.edgeSet ∧
    ∃ w ∈ (e : Sym2 V), H.Reachable v w)
  let W := Finset.univ.filter (H.Reachable v)
  have he : Fintype.card J.edgeSet = U.card := by
    rw [← Fintype.card_coe U]
    apply Fintype.card_congr
    have hmap : ∀ e : J.edgeSet, Sym2.map Subtype.val e.val ∈ G.edgeSet ∧
        Sym2.map Subtype.val e.val ∈ H.edgeSet ∧
        ∃ w ∈ Sym2.map Subtype.val e.val, H.Reachable v w := by
      rintro ⟨⟨a, b⟩, hab⟩
      change J.Adj a b at hab
      have hh : H.Adj a.val b.val := hab
      exact ⟨hHG hh, hh, a.val, by simp, (hc a.val).mp a.property⟩
    refine Equiv.ofBijective
      (fun e => ⟨⟨Sym2.map Subtype.val e.val, (hmap e).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmap e).2⟩⟩) ⟨?_, ?_⟩
    · intro a b hab
      apply Subtype.ext
      apply Sym2.map.injective Subtype.val_injective
      exact congrArg (fun e : U => e.val.val) hab
    · rintro ⟨⟨⟨a, b⟩, _⟩, he⟩
      obtain ⟨h, w, hw, hvw⟩ := (Finset.mem_filter.mp he).2
      change H.Adj a b at h
      rw [Sym2.mem_iff] at hw
      have ha : H.Reachable v a := hw.elim (fun h => h ▸ hvw)
        (fun hb => (hb ▸ hvw : H.Reachable v b).trans h.symm.reachable)
      have hb := ha.trans h.reachable
      let a' : C := ⟨a, (hc a).mpr ha⟩
      let b' : C := ⟨b, (hc b).mpr hb⟩
      exact ⟨⟨s(a',b'), h⟩, rfl⟩
  have hv : Fintype.card C = W.card := by
    rw [← Fintype.card_coe W]
    exact Fintype.card_congr <| Equiv.subtypeEquivRight fun w => by simp [W, hc w]
  rw [← he, ← hv, SimpleGraph.card_edgeSet]
  exact hJ.card_edgeFinset

end BGW.Fragmentation.CayleyCutCompensatorAuxGraph
