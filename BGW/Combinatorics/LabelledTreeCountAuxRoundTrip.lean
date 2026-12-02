/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Combinatorics.LabelledTreeCountAuxDecode

/-!
# Prüfer encoding round trips

The central invariant says that, in a tree state on at least two vertices, the leaves are
precisely the vertices absent from its code. It identifies each decoding step with the
corresponding encoding step. The inverse proofs are in `LabelledTreeCountAuxIdentity`.
-/


namespace BGW.Combinatorics.LabelledTreeCountAux

open scoped SimpleGraph Classical

variable {V : Type*}

@[ext] theorem TreeState.ext {s t : TreeState V} (ha : s.alive = t.alive)
    (hg : s.graph = t.graph) : s = t := by
  cases s
  cases t
  cases ha
  cases hg
  rfl

lemma degree_one_map {α β : Type*} [Fintype α] [Fintype β]
    {G : SimpleGraph α} {H : SimpleGraph β} (f : α → β) (hf : Function.Injective f)
    (v : α) (hadj : ∀ x, G.Adj v x ↔ H.Adj (f v) (f x))
    (hsur : ∀ y, H.Adj (f v) y → ∃ x, f x = y) : G.degree v = 1 ↔ H.degree (f v) = 1 := by
  classical
  rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj,
    SimpleGraph.degree_eq_one_iff_existsUnique_adj]
  constructor
  · rintro ⟨w, hw, hunique⟩
    refine ⟨f w, (hadj w).mp hw, fun z hz => ?_⟩
    obtain ⟨x, rfl⟩ := hsur z hz
    exact congrArg f (hunique x ((hadj x).mpr hz))
  · rintro ⟨w, hw, hunique⟩
    obtain ⟨x, rfl⟩ := hsur w hw
    refine ⟨x, (hadj x).mpr hw, fun z hz => hf (hunique (f z) ((hadj z).mp hz))⟩

lemma TreeState.degree_one_of_card_eq_two {s : TreeState V} (hcard : s.alive.card = 2)
    (v : s.alive) : s.induced.degree v = 1 := by
  classical
  have hc : 1 < Fintype.card s.alive := by simp only [Fintype.card_coe]; omega
  have : Nontrivial s.alive := Fintype.one_lt_card_iff_nontrivial.mp hc
  obtain ⟨a, b, hab, ha, hb⟩ := s.isTree.exists_ne_and_degree_eq_one
  by_cases hva : v = a
  · subst v
    exact ha
  by_cases hvb : v = b
  · subst v
    exact hb
  have hu : (Finset.univ : Finset s.alive).card = 2 := by simpa using hcard
  have hle : 1 < ((Finset.univ : Finset s.alive).erase v).card :=
    Finset.one_lt_card.mpr ⟨a, by simpa using Ne.symm hva,
      b, by simpa using Ne.symm hvb, hab⟩
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), hu] at hle
  omega

variable [LinearOrder V]

/-- In a state on at least two vertices, leaves are the vertices absent from the Prüfer word. -/
theorem TreeState.degree_one_iff_not_mem_encode (s : TreeState V) (hs : 2 ≤ s.alive.card)
    (v : s.alive) :
    s.induced.degree v = 1 ↔ (v : V) ∉ encode s := by
  refine ⟨not_mem_encode_of_degree_one, fun hv => ?_⟩
  induction s using encode.induct with
  | case1 s hbig ih =>
      by_cases hvl : v = s.leastLeaf hbig
      · subst v
        exact s.leastLeaf_degree hbig
      by_cases hvn : (v : V) = s.leastNeighbour hbig
      · rw [encode_of_two_lt hbig, hvn] at hv
        simp at hv
      let v' : (s.deleteLeastLeaf hbig).alive :=
        ⟨(v : V), TreeState.mem_delete_iff.mpr
          (Finset.mem_erase.mpr ⟨fun h => hvl (Subtype.ext h), v.2⟩)⟩
      have hv' : (v' : V) ∉ encode (s.deleteLeastLeaf hbig) := by
        rw [encode_of_two_lt hbig, List.mem_cons] at hv
        push Not at hv
        exact hv.2
      have hrest : 2 ≤ (s.deleteLeastLeaf hbig).alive.card := by
        rw [TreeState.card_deleteLeastLeaf]
        omega
      have hdeg := ih hrest v' hv'
      let f : (s.deleteLeastLeaf hbig).alive → s.alive := fun x =>
        ⟨x.1, Finset.mem_of_mem_erase (TreeState.mem_delete_iff.mp x.2)⟩
      have hf : Function.Injective f := by
        intro a b h
        have hv : (a : V) = (b : V) := congrArg (fun x : s.alive => (x : V)) h
        exact Subtype.ext hv
      have hadj : ∀ x, (s.deleteLeastLeaf hbig).induced.Adj v' x ↔
          s.induced.Adj (f v') (f x) := by
        intro x
        constructor
        · exact fun h => (TreeState.delete_adj_iff.mp h).1
        · intro h
          exact TreeState.delete_adj_iff.mpr ⟨h, Finset.ne_of_mem_erase
            (TreeState.mem_delete_iff.mp v'.2), Finset.ne_of_mem_erase
            (TreeState.mem_delete_iff.mp x.2)⟩
      have hsur : ∀ y, s.induced.Adj (f v') y → ∃ x, f x = y := by
        intro y hy
        have hyl : (y : V) ≠ s.leastLeaf hbig := by
          intro heq
          have hy' := hy.symm
          change s.graph.Adj (y : V) (v : V) at hy'
          rw [heq] at hy'
          exact hvn (congrArg Subtype.val (s.eq_leastNeighbour hy'))
        let x : (s.deleteLeastLeaf hbig).alive := ⟨y.1, TreeState.mem_delete_iff.mpr
          (Finset.mem_erase.mpr ⟨hyl, y.2⟩)⟩
        exact ⟨x, rfl⟩
      exact (degree_one_map f hf v' hadj hsur).mp hdeg
  | case2 s hsmall =>
      exact s.degree_one_of_card_eq_two (by omega) v

lemma TreeState.addLeaf_adj_old_iff (s : TreeState V) (leaf : V)
    (hleaf : leaf ∉ s.alive) (neighbour : V) (hneighbour : neighbour ∈ s.alive)
    {v w : s.alive} :
    (s.addLeaf leaf hleaf neighbour hneighbour).graph.Adj v.1 w.1 ↔ s.graph.Adj v.1 w.1 := by
  constructor
  · rintro (h | h)
    · exact h
    · rw [SimpleGraph.edge_adj] at h
      rcases h.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hleaf v.2).elim
      · exact (hleaf w.2).elim
  · exact fun h => Or.inl h

lemma TreeState.degree_one_addLeaf_old (s : TreeState V) (leaf : V)
    (hleaf : leaf ∉ s.alive) (neighbour : V) (hneighbour : neighbour ∈ s.alive)
    (v : s.alive) (hv : (v : V) ≠ neighbour) :
    (s.addLeaf leaf hleaf neighbour hneighbour).induced.degree
      (show (s.addLeaf leaf hleaf neighbour hneighbour).alive from
        ⟨v.1, Finset.mem_insert_of_mem v.2⟩) = 1 ↔ s.induced.degree v = 1 := by
  let f : s.alive → (s.addLeaf leaf hleaf neighbour hneighbour).alive := fun x =>
    ⟨x.1, Finset.mem_insert_of_mem x.2⟩
  have hf : Function.Injective f := by
    intro a b h
    have hv : (a : V) = (b : V) := congrArg
      (fun x : (s.addLeaf leaf hleaf neighbour hneighbour).alive => (x : V)) h
    exact Subtype.ext hv
  have hadj : ∀ x, s.induced.Adj v x ↔
      (s.addLeaf leaf hleaf neighbour hneighbour).induced.Adj (f v) (f x) := by
    intro x
    exact (s.addLeaf_adj_old_iff leaf hleaf neighbour hneighbour).symm
  have hsur : ∀ y, (s.addLeaf leaf hleaf neighbour hneighbour).induced.Adj (f v) y →
      ∃ x, f x = y := by
    intro y hy
    have hyl : (y : V) ≠ leaf := by
      intro heq
      rcases hy with hy | hy
      · exact hleaf (heq ▸ s.mem_alive_of_adj_right hy)
      · rw [SimpleGraph.edge_adj] at hy
        rcases hy.1 with ⟨hvy, hyv⟩ | ⟨hvy, hyv⟩
        · exact hleaf (hvy ▸ v.2)
        · exact hv hvy
    have hymem : (y : V) ∈ insert leaf s.alive := y.2
    let x : s.alive := ⟨(y : V), (Finset.mem_insert.mp hymem).resolve_left hyl⟩
    exact ⟨x, rfl⟩
  exact (degree_one_map f hf v hadj hsur).symm

omit [LinearOrder V] in
lemma TreeState.degree_one_copyAlive (s : TreeState V) (alive : Finset V)
    (h : s.alive = alive) (v : (s.copyAlive alive h).alive) :
    (s.copyAlive alive h).induced.degree v = 1 ↔
      s.induced.degree ⟨(v : V), h.symm ▸ v.2⟩ = 1 := by
  let f : (s.copyAlive alive h).alive → s.alive := fun x => ⟨x.1, h.symm ▸ x.2⟩
  have hf : Function.Injective f := by
    intro a b hxy
    have hv : (a : V) = (b : V) := congrArg (fun x : s.alive => (x : V)) hxy
    exact Subtype.ext hv
  have hadj : ∀ x, (s.copyAlive alive h).induced.Adj v x ↔ s.induced.Adj (f v) (f x) :=
    fun _ => Iff.rfl
  have hsur : ∀ y, s.induced.Adj (f v) y → ∃ x, f x = y := by
    intro y _
    exact ⟨⟨y.1, h ▸ y.2⟩, rfl⟩
  exact degree_one_map f hf v hadj hsur

/-- Leaves of a decoded state are exactly the vertices absent from its input word. -/
theorem decode_degree_one_iff_not_mem (alive : Finset V) (hs : 2 ≤ alive.card)
    (word : List V) (hlen : word.length = alive.card - 2) (hsub : word.toFinset ⊆ alive)
    (v : V) (hv : v ∈ alive) :
    (decode alive hs word hlen hsub).induced.degree
      ⟨v, by simpa only [decode_alive] using hv⟩ = 1 ↔ v ∉ word := by
  induction word generalizing alive with
  | nil =>
      have hcard : alive.card = 2 := by simp only [List.length_nil] at hlen; omega
      apply iff_of_true
      · exact (decode alive hs [] hlen hsub).degree_one_of_card_eq_two
          (by simpa only [decode_alive] using hcard) _
      · simp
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
      have hleaf_rest : leaf ∉
          (decode (alive.erase leaf) hrest tail htail_len htail_sub).alive := by
        simp only [decode_alive]
        exact Finset.notMem_erase _ _
      have hneighbour_rest : neighbour ∈
          (decode (alive.erase leaf) hrest tail htail_len htail_sub).alive := by
        simp only [decode_alive]
        exact Finset.mem_erase.mpr ⟨hne, hneighbour⟩
      simp only [decode, decodeAux]
      let added := (decode (alive.erase leaf) hrest tail htail_len htail_sub).addLeaf
        leaf hleaf_rest neighbour hneighbour_rest
      have hadded_alive : added.alive = alive := by
        change insert leaf (decode (alive.erase leaf) hrest tail htail_len htail_sub).alive = alive
        rw [decode_alive]
        exact Finset.insert_erase hleaf
      change (added.copyAlive alive hadded_alive).induced.degree
        ⟨v, by simpa [TreeState.copyAlive] using hv⟩ = 1 ↔ v ∉ neighbour :: tail
      by_cases hvl : v = leaf
      · subst v
        have hnew : added.induced.degree (show added.alive from
            ⟨leaf, Finset.mem_insert_self _ _⟩) = 1 := by
          exact TreeState.addLeaf_degree_new _ _ _ _ _
        have hc := TreeState.degree_one_copyAlive added alive hadded_alive
          ⟨leaf, by simpa [TreeState.copyAlive] using hleaf⟩
        exact iff_of_true (hc.mpr hnew) (firstMissing_not_mem hmissing)
      have hvrest : v ∈ alive.erase leaf := Finset.mem_erase.mpr ⟨hvl, hv⟩
      by_cases hvn : v = neighbour
      · subst v
        simp only [List.mem_cons, true_or, not_true_eq_false, iff_false]
        have hn_new : added.induced.degree (show added.alive from
            ⟨neighbour, Finset.mem_insert_of_mem hneighbour_rest⟩) ≠ 1 := by
          apply TreeState.addLeaf_neighbour_not_degree_one
          simpa only [decode_alive] using hrest
        intro hdeg
        apply hn_new
        exact (TreeState.degree_one_copyAlive added alive hadded_alive
          ⟨neighbour, by simpa [TreeState.copyAlive] using hneighbour⟩).mp hdeg
      simp only [List.mem_cons, hvn, false_or]
      have hvrest' : v ∈ (decode (alive.erase leaf) hrest tail htail_len htail_sub).alive := by
        simpa only [decode_alive] using hvrest
      have hih := ih (alive := alive.erase leaf) hrest htail_len htail_sub hvrest
      have hc := TreeState.degree_one_copyAlive added alive hadded_alive
        ⟨v, by simpa [TreeState.copyAlive] using hv⟩
      rw [hc]
      have ha : added.induced.degree (show added.alive from
          ⟨v, Finset.mem_insert_of_mem hvrest'⟩) = 1 ↔
          (decode (alive.erase leaf) hrest tail htail_len htail_sub).induced.degree
            ⟨v, hvrest'⟩ = 1 := by
        exact TreeState.degree_one_addLeaf_old _ _ _ _ _ ⟨v, hvrest'⟩ hvn
      rw [ha]
      exact hih

lemma TreeState.leastLeaf_eq_firstMissing {s : TreeState V} (hs : 2 < s.alive.card)
    (h : (missingVertices s.alive (encode s)).Nonempty) :
    (s.leastLeaf hs : V) = firstMissing s.alive (encode s) h := by
  apply le_antisymm
  · let v : s.alive := ⟨firstMissing s.alive (encode s) h, by
      have hm := firstMissing_mem h
      exact hm⟩
    exact s.leastLeaf_le (v := v) ((s.degree_one_iff_not_mem_encode (by omega) v).mpr
      (firstMissing_not_mem h))
  · exact firstMissing_le h (s.leastLeaf hs).2
      ((s.degree_one_iff_not_mem_encode (by omega) _).mp (s.leastLeaf_degree hs))

lemma TreeState.graph_eq_deleteLeastLeaf_sup_edge (s : TreeState V) (hs : 2 < s.alive.card) :
    s.graph = (s.deleteLeastLeaf hs).graph ⊔
      SimpleGraph.edge (s.leastLeaf hs) (s.leastNeighbour hs) := by
  ext u v
  constructor
  · intro huv
    by_cases hu : u = s.leastLeaf hs
    · subst u
      have hv : (⟨v, s.mem_alive_of_adj_right huv⟩ : s.alive) = s.leastNeighbour hs :=
        s.eq_leastNeighbour huv
      have hv' := congrArg Subtype.val hv
      apply Or.inr
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, hv'⟩, fun hne => s.leastLeaf_ne_neighbour hs (hne.trans hv')⟩
    by_cases hv : v = s.leastLeaf hs
    · subst v
      have hu' : (⟨u, s.mem_alive_of_adj_left huv⟩ : s.alive) = s.leastNeighbour hs :=
        s.eq_leastNeighbour huv.symm
      have hu'' := congrArg Subtype.val hu'
      apply Or.inr
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inr ⟨hu'', rfl⟩, hu⟩
    exact Or.inl ⟨huv, hu, hv⟩
  · rintro (h | h)
    · exact h.1
    · rw [SimpleGraph.edge_adj] at h
      rcases h.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact s.leastNeighbour_adj hs
      · exact (s.leastNeighbour_adj hs).symm

end BGW.Combinatorics.LabelledTreeCountAux
