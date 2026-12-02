/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Combinatorics.LabelledTreeCountAuxRoundTrip
import all Mathlib.Data.Fintype.BigOperators

/-!
# Identities for the Prüfer encoder and decoder

This final private layer compares recursively reconstructed tree states and derives Cayley's
bijection between finite trees and words of codimension two.
-/


namespace BGW.Combinatorics.LabelledTreeCountAux

open scoped SimpleGraph Classical

variable {V : Type*} [LinearOrder V]

/-- A tree on a specified pair is the single edge joining that pair. -/
lemma TreeState.graph_eq_edge_of_card_two (s : TreeState V) (hcard : s.alive.card = 2)
    (u v : V) (hu : u ∈ s.alive) (hv : v ∈ s.alive) (huv : u ≠ v)
    (halive : s.alive = {u, v}) : s.graph = SimpleGraph.edge u v := by
  let u' : s.alive := ⟨u, hu⟩
  obtain ⟨w, hw, hunique⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp
    (s.degree_one_of_card_eq_two hcard u')
  have hwv : (w : V) = v := by
    have hwmem : (w : V) ∈ ({u, v} : Finset V) := by
      simpa only [halive] using w.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwmem
    rcases hwmem with heq | heq
    · exact (hw.ne (Subtype.ext heq.symm)).elim
    · exact heq
  have hadj : s.graph.Adj u v := by
    have hwv' : w = ⟨v, hv⟩ := Subtype.ext hwv
    rwa [hwv'] at hw
  ext x y
  constructor
  · intro hxy
    have hx := s.mem_alive_of_adj_left hxy
    have hy := s.mem_alive_of_adj_right hxy
    rw [halive] at hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rw [SimpleGraph.edge_adj]
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy.ne rfl).elim
    · exact ⟨Or.inl ⟨rfl, rfl⟩, huv⟩
    · exact ⟨Or.inr ⟨rfl, rfl⟩, huv.symm⟩
    · exact (hxy.ne rfl).elim
  · intro hxy
    rw [SimpleGraph.edge_adj] at hxy
    rcases hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hadj
    · exact hadj.symm

/-- Two tree states on the same two-element vertex set have the same graph. -/
lemma TreeState.graph_eq_of_card_two {s t : TreeState V} (ha : s.alive = t.alive)
    (hs : s.alive.card = 2) : s.graph = t.graph := by
  obtain ⟨u, v, huv, halive⟩ := Finset.card_eq_two.mp hs
  have hu : u ∈ s.alive := by rw [halive]; simp
  have hv : v ∈ s.alive := by rw [halive]; simp
  have ht : t.alive.card = 2 := ha ▸ hs
  have hut : u ∈ t.alive := ha ▸ hu
  have hvt : v ∈ t.alive := ha ▸ hv
  have halive_t : t.alive = {u, v} := ha ▸ halive
  exact (s.graph_eq_edge_of_card_two hs u v hu hv huv halive).trans
    (t.graph_eq_edge_of_card_two ht u v hut hvt huv halive_t).symm

/-- Removing a newly inserted leaf from an extended state recovers its old ambient graph. -/
lemma TreeState.withoutVertex_addLeaf (s : TreeState V) (leaf : V) (hleaf : leaf ∉ s.alive)
    (neighbour : V) (hneighbour : neighbour ∈ s.alive) :
    TreeState.withoutVertex (s.addLeaf leaf hleaf neighbour hneighbour).graph leaf = s.graph := by
  ext u v
  constructor
  · rintro ⟨h | h, hu, hv⟩
    · exact h
    · exfalso
      rw [SimpleGraph.edge_adj] at h
      rcases h.1 with ⟨hul, hvn⟩ | ⟨hun, hvl⟩
      · exact hu hul
      · exact hv hvl
  · intro h
    refine ⟨Or.inl h, ?_, ?_⟩
    · exact fun heq => hleaf (heq ▸ s.mem_alive_of_adj_left h)
    · exact fun heq => hleaf (heq ▸ s.mem_alive_of_adj_right h)

/-- Encoding a decoded word returns that word. -/
theorem encode_decode (alive : Finset V) (hs : 2 ≤ alive.card) (word : List V)
    (hlen : word.length = alive.card - 2) (hsub : word.toFinset ⊆ alive) :
    encode (decode alive hs word hlen hsub) = word := by
  induction word generalizing alive with
  | nil =>
      have hcard : alive.card = 2 := by simp only [List.length_nil] at hlen; omega
      apply encode_of_not_two_lt
      simp only [decode_alive]
      omega
  | cons neighbour tail ih =>
      let hmissing := missingVertices_nonempty hs hlen
      let leaf := firstMissing alive (neighbour :: tail) hmissing
      have hleaf : leaf ∈ alive := firstMissing_mem hmissing
      have hneighbour : neighbour ∈ alive := by apply hsub; simp
      have hne : neighbour ≠ leaf := by
        intro heq
        apply firstMissing_not_mem hmissing
        change neighbour = firstMissing alive (neighbour :: tail) hmissing at heq
        rw [← heq]
        simp
      have htail_len : tail.length = (alive.erase leaf).card - 2 := by
        rw [Finset.card_erase_of_mem hleaf]
        simp only [List.length_cons] at hlen
        omega
      have htail_sub : tail.toFinset ⊆ alive.erase leaf := by
        intro x hx
        have hxa : x ∈ alive := hsub (List.mem_toFinset.mpr
          (List.mem_cons_of_mem neighbour (List.mem_toFinset.mp hx)))
        have hxl : x ≠ leaf := by
          intro heq
          change x = firstMissing alive (neighbour :: tail) hmissing at heq
          subst x
          exact firstMissing_not_mem hmissing
            (List.mem_cons_of_mem neighbour (List.mem_toFinset.mp hx))
        exact Finset.mem_erase.mpr ⟨hxl, hxa⟩
      have hrest : 2 ≤ (alive.erase leaf).card := by
        rw [Finset.card_erase_of_mem hleaf]
        simp only [List.length_cons] at hlen
        omega
      let d := decode alive hs (neighbour :: tail) hlen hsub
      have hbig : 2 < d.alive.card := by
        simp only [d, decode_alive]
        simp only [List.length_cons] at hlen
        omega
      have hleaf_eq : (d.leastLeaf hbig : V) = leaf := by
        apply le_antisymm
        · apply d.leastLeaf_le (v := ⟨leaf, by simpa only [d, decode_alive] using hleaf⟩)
          exact (decode_degree_one_iff_not_mem alive hs (neighbour :: tail)
            hlen hsub leaf hleaf).mpr (firstMissing_not_mem hmissing)
        · apply firstMissing_le hmissing
            (by simpa only [d, decode_alive] using (d.leastLeaf hbig).2)
          exact (decode_degree_one_iff_not_mem alive hs (neighbour :: tail) hlen hsub
            (d.leastLeaf hbig) (by simpa only [d, decode_alive] using (d.leastLeaf hbig).2)).mp
              (d.leastLeaf_degree hbig)
      have hleaf_rest : leaf ∉
          (decode (alive.erase leaf) hrest tail htail_len htail_sub).alive := by
        simp only [decode_alive]
        exact Finset.notMem_erase _ _
      have hneighbour_rest : neighbour ∈
          (decode (alive.erase leaf) hrest tail htail_len htail_sub).alive := by
        simp only [decode_alive]
        exact Finset.mem_erase.mpr ⟨hne, hneighbour⟩
      let added := (decode (alive.erase leaf) hrest tail htail_len htail_sub).addLeaf
        leaf hleaf_rest neighbour hneighbour_rest
      have hadded_alive : added.alive = alive := by
        change insert leaf (decode (alive.erase leaf) hrest tail htail_len htail_sub).alive = alive
        rw [decode_alive]
        exact Finset.insert_erase hleaf
      have hdecode : d = added.copyAlive alive hadded_alive := by
        apply TreeState.ext
        · change d.alive = alive
          exact decode_alive alive hs (neighbour :: tail) hlen hsub
        · rfl
      have hg : d.graph = added.graph := by
        rw [hdecode]
        rfl
      have hadj : d.induced.Adj (d.leastLeaf hbig)
          ⟨neighbour, by simpa only [d, decode_alive] using hneighbour⟩ := by
        have hla : d.leastLeaf hbig =
            ⟨leaf, by simpa only [d, decode_alive] using hleaf⟩ := Subtype.ext hleaf_eq
        rw [hla]
        change d.graph.Adj leaf neighbour
        rw [hg]
        exact TreeState.addLeaf_adj_new _ _ _ _ _
      have hhead : (d.leastNeighbour hbig : V) = neighbour :=
        congrArg Subtype.val (d.eq_leastNeighbour hadj).symm
      have hdelete : d.deleteLeastLeaf hbig =
          decode (alive.erase leaf) hrest tail htail_len htail_sub := by
        apply TreeState.ext
        · change d.alive.erase (d.leastLeaf hbig) = (decode (alive.erase leaf) hrest tail
            htail_len htail_sub).alive
          calc
            d.alive.erase (d.leastLeaf hbig) = alive.erase (d.leastLeaf hbig) :=
              congrArg (fun t : Finset V => t.erase (d.leastLeaf hbig : V))
                (decode_alive alive hs (neighbour :: tail) hlen hsub)
            _ = alive.erase leaf := congrArg (fun x : V => alive.erase x) hleaf_eq
            _ = (decode (alive.erase leaf) hrest tail htail_len htail_sub).alive :=
              (decode_alive (alive.erase leaf) hrest tail htail_len htail_sub).symm
        · rw [TreeState.deleteLeastLeaf_graph, hleaf_eq, hg]
          exact TreeState.withoutVertex_addLeaf _ _ _ _ _
      change encode d = neighbour :: tail
      rw [encode_of_two_lt hbig, hhead, hdelete]
      exact congrArg (List.cons neighbour)
        (ih (alive := alive.erase leaf) hrest htail_len htail_sub)

/-- The decoded tree state does not depend on the proofs attached to a fixed word. -/
lemma decode_word_eq (alive : Finset V) (hs : 2 ≤ alive.card) {w w' : List V} (he : w = w')
    (hw : w.length = alive.card - 2) (hw' : w'.length = alive.card - 2)
    (hsub : w.toFinset ⊆ alive) (hsub' : w'.toFinset ⊆ alive) :
    decode alive hs w hw hsub = decode alive hs w' hw' hsub' := by
  subst w'
  rfl

/-- Decoding respects equality of the specified surviving set. -/
lemma decode_alive_eq {alive alive' : Finset V} (ha : alive = alive')
    (hs : 2 ≤ alive.card) (hs' : 2 ≤ alive'.card) (word : List V)
    (hw : word.length = alive.card - 2) (hw' : word.length = alive'.card - 2)
    (hsub : word.toFinset ⊆ alive) (hsub' : word.toFinset ⊆ alive') :
    decode alive hs word hw hsub = decode alive' hs' word hw' hsub' := by
  subst alive'
  rfl
/-- Decoding the encoding of a state of at least two vertices returns that state. -/
theorem decode_encode (s : TreeState V) (hs : 2 ≤ s.alive.card) :
    decode s.alive hs (encode s) (length_encode s)
      (fun _ hv => mem_encode (List.mem_toFinset.mp hv)) = s := by
  induction s using encode.induct with
  | case1 s hbig ih =>
      have hrest : 2 ≤ (s.deleteLeastLeaf hbig).alive.card := by
        rw [TreeState.card_deleteLeastLeaf]
        omega
      let r := s.deleteLeastLeaf hbig
      have hr : decode r.alive hrest (encode r) (length_encode r)
          (fun _ hv => mem_encode (List.mem_toFinset.mp hv)) = r := ih hrest
      have hfirst : firstMissing s.alive (encode s)
          (missingVertices_nonempty hs (length_encode s)) =
          (s.leastLeaf hbig : V) := (s.leastLeaf_eq_firstMissing hbig _).symm
      let w := (s.leastNeighbour hbig : V) :: encode (s.deleteLeastLeaf hbig)
      have he : encode s = w := encode_of_two_lt hbig
      have hw : w.length = s.alive.card - 2 := he ▸ length_encode s
      have hwsub : w.toFinset ⊆ s.alive := he ▸
        (fun _ hv => mem_encode (List.mem_toFinset.mp hv))
      have hd : decode s.alive hs (encode s) (length_encode s)
          (fun _ hv => mem_encode (List.mem_toFinset.mp hv)) =
          decode s.alive hs w hw hwsub := decode_word_eq s.alive hs he _ _ _ _
      rw [hd]
      simp only [w, he] at hfirst
      simp only [w] at hw hwsub
      simp only [w, decode, decodeAux, hfirst]
      simp only [TreeState.copyAlive, TreeState.addLeaf]
      apply TreeState.ext
      · rfl
      · let leaf := firstMissing s.alive w (missingVertices_nonempty hs hw)
        have hleaf : leaf = (s.leastLeaf hbig : V) := by
          simpa only [leaf, w, he] using hfirst
        have harest : s.alive.erase leaf = r.alive := by
          exact congrArg (fun x : V => s.alive.erase x) hleaf
        have hrest' : 2 ≤ (s.alive.erase leaf).card := by rw [harest]; exact hrest
        have hlen' : (encode r).length = (s.alive.erase leaf).card - 2 := by
          rw [harest]
          exact length_encode r
        have hsub' : (encode r).toFinset ⊆ s.alive.erase leaf := by
          rw [harest]
          exact fun _ hv => mem_encode (List.mem_toFinset.mp hv)
        have hdeq : decode (s.alive.erase leaf) hrest' (encode r) hlen' hsub' =
            decode r.alive hrest (encode r) (length_encode r)
              (fun _ hv => mem_encode (List.mem_toFinset.mp hv)) :=
          decode_alive_eq harest _ _ _ _ _ _ _
        change (decodeAux (s.alive.erase leaf) hrest' (encode r) hlen' hsub').1.graph ⊔
          SimpleGraph.edge (s.leastLeaf hbig) (s.leastNeighbour hbig) = s.graph
        have hrgraph : (decodeAux (s.alive.erase leaf) hrest' (encode r) hlen'
            hsub').1.graph = r.graph := congrArg TreeState.graph (hdeq.trans hr)
        rw [hrgraph]
        exact (s.graph_eq_deleteLeastLeaf_sup_edge hbig).symm
  | case2 s hbig =>
      have hcard : s.alive.card = 2 := by have := s.one_le_card; omega
      simp only [encode_of_not_two_lt hbig, decode, decodeAux]
      apply TreeState.ext (by rfl)
      exact TreeState.graph_eq_of_card_two (by rfl) hcard

end BGW.Combinatorics.LabelledTreeCountAux
