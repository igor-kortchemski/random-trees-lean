/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Combinatorics.LabelledTreeCountAux

/-!
# Inverse Prüfer encoding on fixed finite vertex sets

Decoding a word inserts the least missing vertex as a leaf adjacent to its head, then recursively
decodes its tail. The final two vertices are joined by an edge.
-/


namespace BGW.Combinatorics.LabelledTreeCountAux

open scoped SimpleGraph Classical

variable {V : Type*} [LinearOrder V]

/-- Change the specified surviving set without changing any edge. -/
def TreeState.copyAlive (s : TreeState V) (alive : Finset V)
    (h : s.alive = alive) : TreeState V where
  alive := alive
  graph := s.graph
  support u v hadj := h ▸ s.support u v hadj
  connected := h ▸ s.connected
  acyclic := s.acyclic

/-- Add a new vertex as a leaf adjacent to a surviving vertex. -/
noncomputable def TreeState.addLeaf (s : TreeState V) (leaf : V) (hleaf : leaf ∉ s.alive)
    (neighbour : V) (hneighbour : neighbour ∈ s.alive) : TreeState V where
  alive := insert leaf s.alive
  graph := s.graph ⊔ SimpleGraph.edge leaf neighbour
  support u v h := by
    rcases h with h | h
    · exact ⟨Finset.mem_insert_of_mem (s.mem_alive_of_adj_left h),
        Finset.mem_insert_of_mem (s.mem_alive_of_adj_right h)⟩
    · rw [SimpleGraph.edge_adj] at h
      rcases h.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [hleaf, hneighbour]
  connected := by
    let vertices : Set V := ↑(insert leaf s.alive)
    let centre : vertices := ⟨neighbour, Finset.mem_insert_of_mem hneighbour⟩
    have hreach : ∀ w : vertices,
        ((s.graph ⊔ SimpleGraph.edge leaf neighbour).induce vertices).Reachable centre w := by
      intro v
      by_cases hv : (v : V) = leaf
      · have hv' : v = ⟨leaf, Finset.mem_insert_self _ _⟩ := Subtype.ext hv
        have hne : leaf ≠ neighbour := fun heq => hleaf (heq.symm ▸ hneighbour)
        rw [hv']
        exact (SimpleGraph.Adj.reachable (Or.inr (by simp [SimpleGraph.edge_adj, hne]) :
          (s.graph ⊔ SimpleGraph.edge leaf neighbour).Adj leaf neighbour)).symm
      · have hv' : (v : V) ∈ s.alive := by
          have hv'' := v.2
          change (v : V) ∈ insert leaf s.alive at hv''
          exact (Finset.mem_insert.mp hv'').resolve_left hv
        let f : s.induced →g (s.graph ⊔ SimpleGraph.edge leaf neighbour).induce vertices :=
          SimpleGraph.induceHom (SimpleGraph.Hom.ofLE le_sup_left)
            (fun x hx => Finset.mem_insert_of_mem hx)
        let v' : s.alive := ⟨v.1, hv'⟩
        let centre' : s.alive := ⟨neighbour, hneighbour⟩
        have hc : f centre' = centre := Subtype.ext rfl
        have hvmap : f v' = v := Subtype.ext rfl
        rw [← hc, ← hvmap]
        exact (s.connected.preconnected v' centre' |>.map f).symm
    exact { preconnected := fun u v => (hreach u).symm.trans (hreach v), nonempty := ⟨centre⟩ }
  acyclic := SimpleGraph.IsAcyclic.sup_edge_of_not_reachable
    (s.not_reachable_of_not_mem hleaf hneighbour) s.acyclic

lemma TreeState.addLeaf_graph (s : TreeState V) (leaf : V) (hleaf : leaf ∉ s.alive)
    (neighbour : V) (hneighbour : neighbour ∈ s.alive) :
    (s.addLeaf leaf hleaf neighbour hneighbour).graph =
      s.graph ⊔ SimpleGraph.edge leaf neighbour := by
  rfl

lemma TreeState.addLeaf_adj_new (s : TreeState V) (leaf : V) (hleaf : leaf ∉ s.alive)
    (neighbour : V) (hneighbour : neighbour ∈ s.alive) :
    (s.addLeaf leaf hleaf neighbour hneighbour).graph.Adj leaf neighbour := by
  rw [TreeState.addLeaf_graph]
  refine Or.inr ?_
  have hne : leaf ≠ neighbour := fun heq => hleaf (heq.symm ▸ hneighbour)
  simp [SimpleGraph.edge_adj, hne]

lemma TreeState.addLeaf_adj_iff (s : TreeState V) (leaf : V) (hleaf : leaf ∉ s.alive)
    (neighbour : V) (hneighbour : neighbour ∈ s.alive) (u v : V) :
    (s.addLeaf leaf hleaf neighbour hneighbour).graph.Adj u v ↔
      s.graph.Adj u v ∨ (SimpleGraph.edge leaf neighbour).Adj u v := Iff.rfl

lemma TreeState.addLeaf_degree_new (s : TreeState V) (leaf : V) (hleaf : leaf ∉ s.alive)
    (neighbour : V) (hneighbour : neighbour ∈ s.alive) :
    (s.addLeaf leaf hleaf neighbour hneighbour).induced.degree
      (show (s.addLeaf leaf hleaf neighbour hneighbour).alive from
        ⟨leaf, Finset.mem_insert_self _ _⟩) = 1 := by
  rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
  refine ⟨⟨neighbour, Finset.mem_insert_of_mem hneighbour⟩, ⟨?_, ?_⟩⟩
  · exact TreeState.addLeaf_adj_new s leaf hleaf neighbour hneighbour
  · intro z hz
    apply Subtype.ext
    have hz := (TreeState.addLeaf_adj_iff s leaf hleaf neighbour hneighbour _ _).mp hz
    rcases hz with hz | hz
    · exact (hleaf (s.mem_alive_of_adj_left hz)).elim
    · rw [SimpleGraph.edge_adj] at hz
      have hne : leaf ≠ neighbour := fun heq => hleaf (heq.symm ▸ hneighbour)
      rcases hz.1 with ⟨hleft, hright⟩ | ⟨hleft, hright⟩
      · exact hright
      · exact (hne hleft).elim

lemma TreeState.addLeaf_neighbour_not_degree_one (s : TreeState V) (hs : 2 ≤ s.alive.card)
    (leaf : V) (hleaf : leaf ∉ s.alive) (neighbour : V) (hneighbour : neighbour ∈ s.alive) :
    (s.addLeaf leaf hleaf neighbour hneighbour).induced.degree
      (show (s.addLeaf leaf hleaf neighbour hneighbour).alive from
        ⟨neighbour, Finset.mem_insert_of_mem hneighbour⟩) ≠ 1 := by
  classical
  have hc : 1 < Fintype.card s.alive := by simp only [Fintype.card_coe]; omega
  have : Nontrivial s.alive := Fintype.one_lt_card_iff_nontrivial.mp hc
  have hp : 0 < s.induced.degree ⟨neighbour, hneighbour⟩ := by
    have hm := s.isTree.minDegree_eq_one_of_nontrivial
    have hd := s.induced.minDegree_le_degree ⟨neighbour, hneighbour⟩
    omega
  obtain ⟨w, hw⟩ := (s.induced.degree_pos_iff_exists_adj _).mp hp
  intro hdeg
  rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj] at hdeg
  obtain ⟨u, _, hunique⟩ := hdeg
  have hnew : (s.addLeaf leaf hleaf neighbour hneighbour).induced.Adj
      (show (s.addLeaf leaf hleaf neighbour hneighbour).alive from
        ⟨neighbour, Finset.mem_insert_of_mem hneighbour⟩)
      (show (s.addLeaf leaf hleaf neighbour hneighbour).alive from
        ⟨leaf, Finset.mem_insert_self _ _⟩) :=
    (TreeState.addLeaf_adj_new s leaf hleaf neighbour hneighbour).symm
  have hold : (s.addLeaf leaf hleaf neighbour hneighbour).induced.Adj
      ⟨neighbour, Finset.mem_insert_of_mem hneighbour⟩
      (show (s.addLeaf leaf hleaf neighbour hneighbour).alive from
        ⟨(w : V), Finset.mem_insert_of_mem w.2⟩) := Or.inl hw
  have hlu := hunique _ hnew
  have hwu := hunique _ hold
  have hlw : (leaf : V) = w := by
    exact (congrArg Subtype.val hlu).trans (congrArg Subtype.val hwu).symm
  exact hleaf (hlw ▸ w.2)

/-- The vertices of a surviving set that do not occur in a word. -/
def missingVertices (alive : Finset V) (word : List V) : Finset V :=
  alive \ word.toFinset

lemma missingVertices_nonempty {alive : Finset V} {word : List V} (hs : 2 ≤ alive.card)
    (hlen : word.length = alive.card - 2) : (missingVertices alive word).Nonempty := by
  rw [missingVertices, Finset.sdiff_nonempty]
  intro hsub
  have hc := Finset.card_le_card hsub
  have hle := List.toFinset_card_le word
  omega

/-- The least vertex not occurring in a word. -/
noncomputable def firstMissing (alive : Finset V) (word : List V)
    (h : (missingVertices alive word).Nonempty) : V :=
  (missingVertices alive word).min' h

lemma firstMissing_not_mem {alive : Finset V} {word : List V}
    (h : (missingVertices alive word).Nonempty) : firstMissing alive word h ∉ word := by
  have hm := Finset.min'_mem (missingVertices alive word) h
  rw [firstMissing]
  simpa [missingVertices] using (Finset.mem_sdiff.mp hm).2

lemma firstMissing_mem {alive : Finset V} {word : List V}
    (h : (missingVertices alive word).Nonempty) : firstMissing alive word h ∈ alive := by
  have hm := Finset.min'_mem (missingVertices alive word) h
  exact (Finset.mem_sdiff.mp hm).1

lemma firstMissing_le {alive : Finset V} {word : List V}
    (h : (missingVertices alive word).Nonempty) {v : V} (hv : v ∈ alive) (hvw : v ∉ word) :
    firstMissing alive word h ≤ v :=
  Finset.min'_le _ v (Finset.mem_sdiff.mpr ⟨hv, by simpa using hvw⟩)

/-- An edge on exactly two specified vertices. -/
noncomputable def twoEdgeState (alive : Finset V) (h : alive.card = 2) : TreeState V :=
  let two := Finset.card_eq_two.mp h
  let u := two.choose
  let v := two.choose_spec.choose
  have huv : u ≠ v := two.choose_spec.choose_spec.1
  have halive : alive = {u, v} := two.choose_spec.choose_spec.2
  { alive := alive
    graph := SimpleGraph.edge u v
    support x y hxy := by
      rw [SimpleGraph.edge_adj] at hxy
      rcases hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [halive]
    connected := by
      let u' : (alive : Set V) := ⟨u, by simp [halive]⟩
      let v' : (alive : Set V) := ⟨v, by simp [halive]⟩
      have hx (x : (alive : Set V)) : x = u' ∨ x = v' := by
        have hmem : (x : V) ∈ ({u, v} : Finset V) := by
          rw [← halive]
          exact x.2
        have hval : (x : V) = u ∨ (x : V) = v := by simpa using hmem
        exact hval.imp (fun heq => Subtype.ext heq) (fun heq => Subtype.ext heq)
      refine { preconnected := fun x y => ?_, nonempty := ⟨u'⟩ }
      rcases hx x with rfl | rfl <;> rcases hx y with rfl | rfl
      · exact SimpleGraph.Reachable.rfl
      · exact SimpleGraph.Adj.reachable (by simpa [SimpleGraph.edge_adj, u', v'] using huv)
      · exact SimpleGraph.Adj.reachable (by simpa [SimpleGraph.edge_adj, u', v'] using huv.symm)
      · exact SimpleGraph.Reachable.rfl
    acyclic := by
      have hn : ¬(⊥ : SimpleGraph V).Reachable u v := by simpa using huv
      simpa using SimpleGraph.IsAcyclic.sup_edge_of_not_reachable hn
        (SimpleGraph.isAcyclic_bot (V := V)) }

lemma twoEdgeState_graph (alive : Finset V) (h : alive.card = 2) :
    (twoEdgeState alive h).graph = SimpleGraph.edge
      (Finset.card_eq_two.mp h).choose (Finset.card_eq_two.mp h).choose_spec.choose := rfl

/-- Reconstruct a Prüfer state, together with its surviving-set specification. -/
noncomputable def decodeAux (alive : Finset V) (hs : 2 ≤ alive.card) (word : List V)
    (hlen : word.length = alive.card - 2) (hsub : word.toFinset ⊆ alive) :
    {s : TreeState V // s.alive = alive} :=
  match word with
  | [] =>
    ⟨twoEdgeState alive (by simp only [List.length_nil] at hlen; omega), rfl⟩
  | neighbour :: wordTail =>
    let hmissing := missingVertices_nonempty hs hlen
    let leaf := firstMissing alive (neighbour :: wordTail) hmissing
    have hleaf : leaf ∈ alive := firstMissing_mem hmissing
    have hneighbour : neighbour ∈ alive := by
      apply hsub
      simp
    have hne : neighbour ≠ leaf := by
      intro heq
      apply firstMissing_not_mem hmissing
      change neighbour = firstMissing alive (neighbour :: wordTail) hmissing at heq
      rw [← heq]
      simp
    have htail_len : wordTail.length = (alive.erase leaf).card - 2 := by
      rw [Finset.card_erase_of_mem hleaf]
      simp only [List.length_cons] at hlen
      omega
    have htail_sub : wordTail.toFinset ⊆ alive.erase leaf := by
      intro v hv
      have hvo : v ∈ (neighbour :: wordTail).toFinset :=
        List.mem_toFinset.mpr (List.mem_cons_of_mem neighbour (List.mem_toFinset.mp hv))
      have hva : v ∈ alive := hsub hvo
      have hvl : v ≠ leaf := by
        intro heq
        change v = firstMissing alive (neighbour :: wordTail) hmissing at heq
        subst v
        exact (firstMissing_not_mem hmissing) (List.mem_cons_of_mem neighbour
          (List.mem_toFinset.mp hv))
      exact Finset.mem_erase.mpr ⟨hvl, hva⟩
    have hrest : 2 ≤ (alive.erase leaf).card := by
      rw [Finset.card_erase_of_mem hleaf]
      simp only [List.length_cons] at hlen
      omega
    let rest := decodeAux (alive.erase leaf) hrest wordTail htail_len htail_sub
    have hleaf_rest : leaf ∉ rest.1.alive := by
      rw [rest.2]
      exact Finset.notMem_erase _ _
    have hneighbour_rest : neighbour ∈ rest.1.alive := by
      rw [rest.2]
      exact Finset.mem_erase.mpr ⟨hne, hneighbour⟩
    have halive : insert leaf rest.1.alive = alive := by
      rw [rest.2]
      exact Finset.insert_erase hleaf
    ⟨(rest.1.addLeaf leaf hleaf_rest neighbour hneighbour_rest).copyAlive alive halive, rfl⟩

/-- The tree state reconstructed from a Prüfer word. -/
noncomputable def decode (alive : Finset V) (hs : 2 ≤ alive.card) (word : List V)
    (hlen : word.length = alive.card - 2) (hsub : word.toFinset ⊆ alive) : TreeState V :=
  (decodeAux alive hs word hlen hsub).1

@[simp] theorem decode_alive (alive : Finset V) (hs : 2 ≤ alive.card) (word : List V)
    (hlen : word.length = alive.card - 2) (hsub : word.toFinset ⊆ alive) :
    (decode alive hs word hlen hsub).alive = alive :=
  (decodeAux alive hs word hlen hsub).2

end BGW.Combinatorics.LabelledTreeCountAux
