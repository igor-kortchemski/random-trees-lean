/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Finite tree states for the Prüfer encoding

A tree state retains the original ambient vertex type, its surviving vertices, and proofs that
all surviving induced edges form a tree. This file is private implementation infrastructure for
`BGW.Combinatorics.LabelledTreeCount`.
-/


namespace BGW.Combinatorics.LabelledTreeCountAux

open scoped SimpleGraph Classical

variable {V : Type*}

/-- A finite tree on a specified subset of a fixed ambient vertex type. -/
structure TreeState (V : Type*) where
  /-- The vertices still present in the partially pruned tree. -/
  alive : Finset V
  /-- The remaining edges; both endpoints of every edge are alive. -/
  graph : SimpleGraph V
  support : ∀ u v, graph.Adj u v → u ∈ alive ∧ v ∈ alive
  connected : (graph.induce (alive : Set V)).Connected
  acyclic : graph.IsAcyclic

namespace TreeState

/-- The tree represented by a state, on its surviving subtype. -/
abbrev induced (s : TreeState V) : SimpleGraph s.alive :=
  s.graph.induce (s.alive : Set V)

/-- The surviving induced graph is a tree. -/
theorem isTree (s : TreeState V) : s.induced.IsTree :=
  ⟨s.connected, s.acyclic.induce _⟩

lemma adj_iff {s : TreeState V} {u v : s.alive} : s.induced.Adj u v ↔ s.graph.Adj u.1 v.1 :=
  Iff.rfl

lemma mem_alive_of_adj_left {s : TreeState V} {u v : V} (h : s.graph.Adj u v) : u ∈ s.alive :=
  (s.support u v h).1

lemma mem_alive_of_adj_right {s : TreeState V} {u v : V} (h : s.graph.Adj u v) : v ∈ s.alive :=
  (s.support u v h).2

lemma nonempty (s : TreeState V) : s.alive.Nonempty := by
  have : Nonempty s.alive := s.connected.nonempty
  exact Finset.nonempty_coe_sort.mp this

lemma one_le_card (s : TreeState V) : 1 ≤ s.alive.card :=
  Finset.card_pos.mpr s.nonempty

lemma mem_of_reachable_right {s : TreeState V} {u v : V}
    (h : s.graph.Reachable u v) (hv : v ∈ s.alive) : u ∈ s.alive := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact hv
  | cons h w ih => exact s.mem_alive_of_adj_left h

lemma not_reachable_of_not_mem {s : TreeState V} {u v : V}
    (hu : u ∉ s.alive) (hv : v ∈ s.alive) : ¬s.graph.Reachable u v :=
  fun h => hu (s.mem_of_reachable_right h hv)

variable [LinearOrder V]

/-- The finite set of degree-one vertices of a nontrivial tree state. -/
noncomputable def leaves (s : TreeState V) : Finset s.alive :=
  Finset.univ.filter fun v => s.induced.degree v = 1

omit [LinearOrder V] in
lemma leaves_nonempty (s : TreeState V) (hs : 2 < s.alive.card) : (s.leaves).Nonempty := by
  have hc : 1 < Fintype.card s.alive := by simp only [Fintype.card_coe]; omega
  have : Nontrivial s.alive := Fintype.one_lt_card_iff_nontrivial.mp hc
  obtain ⟨v, hv⟩ := s.isTree.exists_vert_degree_one_of_nontrivial
  exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩

/-- The least surviving leaf. -/
noncomputable def leastLeaf (s : TreeState V) (hs : 2 < s.alive.card) : s.alive :=
  (s.leaves).min' (s.leaves_nonempty hs)

lemma leastLeaf_mem (s : TreeState V) (hs : 2 < s.alive.card) :
    s.leastLeaf hs ∈ s.leaves :=
  Finset.min'_mem _ _

lemma leastLeaf_degree (s : TreeState V) (hs : 2 < s.alive.card) :
    s.induced.degree (s.leastLeaf hs) = 1 :=
  (Finset.mem_filter.mp (s.leastLeaf_mem hs)).2

lemma leastLeaf_le {s : TreeState V} {hs : 2 < s.alive.card} {v : s.alive}
    (hv : s.induced.degree v = 1) : s.leastLeaf hs ≤ v :=
  Finset.min'_le _ v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)

/-- The unique neighbour of the least surviving leaf. -/
noncomputable def leastNeighbour (s : TreeState V) (hs : 2 < s.alive.card) : s.alive :=
  (SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp (s.leastLeaf_degree hs)).choose

lemma leastNeighbour_adj (s : TreeState V) (hs : 2 < s.alive.card) :
    s.induced.Adj (s.leastLeaf hs) (s.leastNeighbour hs) :=
  (SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp (s.leastLeaf_degree hs)).choose_spec.1

lemma eq_leastNeighbour {s : TreeState V} {hs : 2 < s.alive.card} {v : s.alive}
    (h : s.induced.Adj (s.leastLeaf hs) v) : v = s.leastNeighbour hs :=
  (SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp
    (s.leastLeaf_degree hs)).choose_spec.2 v h

lemma leastLeaf_ne_neighbour (s : TreeState V) (hs : 2 < s.alive.card) :
    (s.leastLeaf hs : V) ≠ s.leastNeighbour hs :=
  fun h => (s.leastNeighbour_adj hs).ne (Subtype.ext h)

/-- Remove one vertex and every incident edge from an ambient graph. -/
def withoutVertex (G : SimpleGraph V) (v : V) : SimpleGraph V where
  Adj u w := G.Adj u w ∧ u ≠ v ∧ w ≠ v
  symm.symm _u _w h := ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless.irrefl _u h := h.1.ne rfl

omit [LinearOrder V] in
lemma withoutVertex_adj {G : SimpleGraph V} {u v w : V} :
    (withoutVertex G v).Adj u w ↔ G.Adj u w ∧ u ≠ v ∧ w ≠ v := Iff.rfl

/-- The equivalence identifying deletion in the ambient type and in the surviving subtype. -/
noncomputable def eraseEquiv (s : TreeState V) (v : s.alive) :
    {x // x ∈ s.alive.erase v.1} ≃ {x : s.alive // x ∈ ({v}ᶜ : Set s.alive)} where
  toFun x := ⟨⟨x.1, Finset.mem_of_mem_erase x.2⟩, by
    simpa only [Set.mem_compl_iff, Set.mem_singleton_iff, Subtype.ext_iff] using
      (Finset.ne_of_mem_erase x.2)⟩
  invFun x := ⟨x.1.1, Finset.mem_erase.mpr ⟨by
    simpa only [Set.mem_compl_iff, Set.mem_singleton_iff, Subtype.ext_iff] using x.2, x.1.2⟩⟩
  left_inv x := rfl
  right_inv x := rfl

/-- The graph isomorphism associated with ambient and induced deletion. -/
noncomputable def eraseIso (s : TreeState V) (v : s.alive) :
    (withoutVertex s.graph v.1).induce (s.alive.erase v.1 : Set V) ≃g
      s.induced.induce ({v}ᶜ : Set s.alive) where
  toEquiv := s.eraseEquiv v
  map_rel_iff' := by
    intro u w
    change s.graph.Adj u.1 w.1 ↔
      (s.graph.Adj u.1 w.1 ∧ u.1 ≠ v.1 ∧ w.1 ≠ v.1)
    exact ⟨fun h => ⟨h, Finset.ne_of_mem_erase u.2, Finset.ne_of_mem_erase w.2⟩,
      fun h => h.1⟩

/-- Delete a least leaf and its unique incident edge. -/
noncomputable def deleteLeastLeaf (s : TreeState V) (hs : 2 < s.alive.card) : TreeState V where
  alive := s.alive.erase (s.leastLeaf hs).1
  graph := withoutVertex s.graph (s.leastLeaf hs).1
  support _u _v h := ⟨Finset.mem_erase.mpr ⟨h.2.1, s.mem_alive_of_adj_left h.1⟩,
    Finset.mem_erase.mpr ⟨h.2.2, s.mem_alive_of_adj_right h.1⟩⟩
  connected := (s.eraseIso (s.leastLeaf hs)).connected_iff.mpr
    (s.connected.induce_compl_singleton_of_degree_eq_one (s.leastLeaf_degree hs))
  acyclic := s.acyclic.anti fun _ _ h => h.1

lemma card_deleteLeastLeaf (s : TreeState V) (hs : 2 < s.alive.card) :
    (s.deleteLeastLeaf hs).alive.card = s.alive.card - 1 := by
  simp [deleteLeastLeaf, Finset.card_erase_of_mem (s.leastLeaf hs).2]

lemma deleteLeastLeaf_graph (s : TreeState V) (hs : 2 < s.alive.card) :
    (s.deleteLeastLeaf hs).graph = withoutVertex s.graph (s.leastLeaf hs) := by
  simp only [deleteLeastLeaf]

lemma mem_delete_iff {s : TreeState V} {hs : 2 < s.alive.card} {v : V} :
    v ∈ (s.deleteLeastLeaf hs).alive ↔ v ∈ s.alive.erase (s.leastLeaf hs) := by
  simp only [deleteLeastLeaf]

lemma delete_adj_iff {s : TreeState V} {hs : 2 < s.alive.card}
    {v w : (s.deleteLeastLeaf hs).alive} :
    (s.deleteLeastLeaf hs).induced.Adj v w ↔ s.graph.Adj v.1 w.1 ∧
      v.1 ≠ s.leastLeaf hs ∧ w.1 ≠ s.leastLeaf hs := by
  rfl

lemma leastLeaf_not_mem_delete (s : TreeState V) (hs : 2 < s.alive.card) :
    (s.leastLeaf hs : V) ∉ (s.deleteLeastLeaf hs).alive := by
  simp [deleteLeastLeaf]

lemma neighbour_mem_delete (s : TreeState V) (hs : 2 < s.alive.card) :
    (s.leastNeighbour hs : V) ∈ (s.deleteLeastLeaf hs).alive := by
  simp only [deleteLeastLeaf, Finset.mem_erase]
  exact ⟨(s.leastLeaf_ne_neighbour hs).symm, (s.leastNeighbour hs).2⟩

end TreeState

variable [LinearOrder V]

/-- The Prüfer word of a finite tree state. -/
noncomputable def encode (s : TreeState V) : List V :=
  if hs : 2 < s.alive.card then
    (s.leastNeighbour hs : V) :: encode (s.deleteLeastLeaf hs)
  else []
termination_by s.alive.card
decreasing_by
  rw [TreeState.card_deleteLeastLeaf]
  omega

@[simp] theorem encode_of_not_two_lt {s : TreeState V} (hs : ¬2 < s.alive.card) :
    encode s = [] := by
  rw [encode]
  split
  · contradiction
  · rfl

theorem encode_of_two_lt {s : TreeState V} (hs : 2 < s.alive.card) :
    encode s = (s.leastNeighbour hs : V) :: encode (s.deleteLeastLeaf hs) := by
  rw [encode]
  split
  · rfl
  · contradiction

@[simp] theorem length_encode (s : TreeState V) : (encode s).length = s.alive.card - 2 := by
  induction s using encode.induct with
  | case1 s hs ih =>
      rw [encode_of_two_lt hs, List.length_cons, ih, TreeState.card_deleteLeastLeaf]
      omega
  | case2 s hs =>
      rw [encode_of_not_two_lt hs, List.length_nil]
      have := s.one_le_card
      omega

theorem mem_encode {s : TreeState V} {v : V} (hv : v ∈ encode s) : v ∈ s.alive := by
  induction s using encode.induct generalizing v with
  | case1 s hs ih =>
      rw [encode_of_two_lt hs, List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact (s.leastNeighbour hs).2
      · have hv' : v ∈ s.alive.erase (s.leastLeaf hs) :=
          TreeState.mem_delete_iff.mp (ih hv)
        exact Finset.mem_of_mem_erase hv'
  | case2 s hs => simp [encode_of_not_two_lt hs] at hv

lemma TreeState.nontrivial_deleted (s : TreeState V) (hs : 2 < s.alive.card) :
    Nontrivial (s.deleteLeastLeaf hs).alive := by
  apply Fintype.one_lt_card_iff_nontrivial.mp
  simp only [Fintype.card_coe, TreeState.card_deleteLeastLeaf]
  omega

lemma not_mem_encode_of_degree_one {s : TreeState V} {v : s.alive}
    (hv : s.induced.degree v = 1) : (v : V) ∉ encode s := by
  induction s using encode.induct with
  | case1 s hs ih =>
      rw [encode_of_two_lt hs, List.mem_cons]
      push Not
      by_cases hvl : v = s.leastLeaf hs
      · subst v
        refine ⟨s.leastLeaf_ne_neighbour hs, fun hmem => ?_⟩
        exact s.leastLeaf_not_mem_delete hs (mem_encode hmem)
      have : Nontrivial (s.deleteLeastLeaf hs).alive := s.nontrivial_deleted hs
      have hpos : 0 < (s.deleteLeastLeaf hs).induced.minDegree := by
        rw [(s.deleteLeastLeaf hs).isTree.minDegree_eq_one_of_nontrivial]
        exact Nat.zero_lt_one
      let v' : (s.deleteLeastLeaf hs).alive :=
        ⟨(v : V), TreeState.mem_delete_iff.mpr
          (Finset.mem_erase.mpr ⟨fun h => hvl (Subtype.ext h), v.2⟩)⟩
      have hvpos : 0 < (s.deleteLeastLeaf hs).induced.degree v' :=
        lt_of_lt_of_le hpos ((s.deleteLeastLeaf hs).induced.minDegree_le_degree v')
      by_cases hvn : (v : V) = s.leastNeighbour hs
      · have hzero : (s.deleteLeastLeaf hs).induced.degree v' = 0 := by
          obtain ⟨w, hw, hunique⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv
          rw [SimpleGraph.degree_eq_zero]
          intro z hz
          have hz' := TreeState.delete_adj_iff.mp hz
          have hz_orig : s.induced.Adj v
              ⟨(z : V), Finset.mem_of_mem_erase (TreeState.mem_delete_iff.mp z.2)⟩ := hz'.1
          have hzw := hunique _ hz_orig
          have hwl : w = s.leastLeaf hs := by
            apply Eq.symm
            apply hunique
            have hvn' : v = s.leastNeighbour hs := Subtype.ext hvn
            rw [hvn'] at hw ⊢
            exact (s.leastNeighbour_adj hs).symm
          have hzl : (z : V) = s.leastLeaf hs := by
            exact (congrArg Subtype.val hzw).trans (congrArg Subtype.val hwl)
          exact (Finset.ne_of_mem_erase (TreeState.mem_delete_iff.mp z.2)) hzl
        exact (Nat.not_lt_zero _ (hzero ▸ hvpos)).elim
      · refine ⟨hvn, fun hmem => ?_⟩
        have hv' : (v' : V) ∈ encode (s.deleteLeastLeaf hs) := hmem
        have hnot := ih (v := v') (by
          rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj] at hv ⊢
          obtain ⟨w, hw, hunique⟩ := hv
          have hwl : (w : V) ≠ s.leastLeaf hs := by
            intro heq
            apply hvn
            have hw' : s.induced.Adj w v := hw.symm
            change s.graph.Adj (w : V) (v : V) at hw'
            rw [heq] at hw'
            exact congrArg Subtype.val (s.eq_leastNeighbour hw')
          let w' : (s.deleteLeastLeaf hs).alive :=
            ⟨(w : V), TreeState.mem_delete_iff.mpr (Finset.mem_erase.mpr ⟨hwl, w.2⟩)⟩
          refine ⟨w', TreeState.delete_adj_iff.mpr
            ⟨hw, fun heq => hvl (Subtype.ext heq), hwl⟩, fun z hz => ?_⟩
          exact Subtype.ext (congrArg (fun x : s.alive => (x : V)) (hunique
            ⟨(z : V), Finset.mem_of_mem_erase (TreeState.mem_delete_iff.mp z.2)⟩
            (TreeState.delete_adj_iff.mp hz).1)))
        exact hnot hv'
  | case2 s hs => simp [encode_of_not_two_lt hs]

end BGW.Combinatorics.LabelledTreeCountAux
