/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.RandomMaps.LabelledMobileAuxDartCycles
import all BGW.RandomMaps.LabelledMobileAuxInverseTree
import all BGW.RandomMaps.LabelledMobileAuxIncidence
import all BGW.RandomMaps.LabelledMobileAuxReconstruction

/-!
# Ordered traversal of the inverse incidence tree

The lists of darts at the white and black ends enumerate the adjacent incidences. In a tree,
forbidding the incoming edge makes the unfolded paths from an incidence vertex unique.
-/

noncomputable section
namespace BGW.RandomMaps

open BGW.PlaneTree

private abbrev InverseVertex {m : ℕ} (R : RawOrientedPointedMap m) :=
  NonpointVertex R ⊕ OrbitClass (facePerm R.rotation)

private abbrev inverseGraph {m : ℕ} (R : RawOrientedPointedMap m) : SimpleGraph (InverseVertex R) :=
  indexedIncidenceGraph (inverseIncidenceWhite R) (inverseIncidenceBlack R)

private def inverseEnd {m : ℕ} (R : RawOrientedPointedMap m) (white : Bool) (d : Fin (2 * m)) :
    InverseVertex R :=
  if white then Sum.inl (inverseIncidenceWhite R (descentOf R d))
  else Sum.inr (inverseIncidenceBlack R (descentOf R d))

private theorem rawMobileChildren_spec {m : ℕ} (R : RawOrientedPointedMap m)
    (root white : Bool) (d : Fin (2 * m)) (hd : isDescent R d = true) :
    (rawMobileChildren R root white d).Nodup ∧
    ∀ e, e ∈ rawMobileChildren R root white d ↔
      isDescent R e = true ∧ inverseEnd R white e = inverseEnd R white d ∧
        (root = true ∨ e ≠ d) := by
  let A := R.rotation.edge
  let q := facePerm R.rotation
  let l := if white then dartCycle R.rotation.vertex d else (dartCycle q.symm (A d)).map A
  have hn : l.Nodup := by
    cases white
    · exact (dartCycle_nodup_mem q.symm (A d)).1.map A.injective
    · exact (dartCycle_nodup_mem R.rotation.vertex d).1
  have hl : l.head? = some d := by
    cases white
    · change ((dartCycle q.symm (A d)).map A).head? = some d
      simp [dartCycle, A, R.rotation.edge_involutive]
    · rfl
  obtain ⟨t, ht⟩ := List.head?_eq_some_iff.mp hl
  let L := l.filter (isDescent R)
  have hL : L = d :: t.filter (isDescent R) := by
    rw [show L = l.filter (isDescent R) from rfl, ht, List.filter_cons_of_pos hd]
  have hnd := hn.filter (isDescent R)
  change L.Nodup at hnd
  have hmem (e : Fin (2 * m)) : e ∈ L ↔ isDescent R e = true ∧
      inverseEnd R white e = inverseEnd R white d := by
    refine ⟨?_, ?_⟩
    · intro he
      obtain ⟨hem, hes⟩ := List.mem_filter.mp he
      refine ⟨hes, ?_⟩
      cases white
      · change e ∈ (dartCycle q.symm (A d)).map A at hem
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hem
        have horb := (dartCycle_nodup_mem q.symm (A d)).2 a |>.mp ha
        unfold inverseEnd
        simp only [Bool.false_eq_true, ite_false, descentOf, dite_eq_left hd, dite_eq_left hes]
        apply congrArg Sum.inr
        change orbit q (A (A a)) = orbit q (A d)
        rw [R.rotation.edge_involutive]
        exact Quotient.sound horb.of_inv.symm
      · have horb := (dartCycle_nodup_mem R.rotation.vertex d).2 e |>.mp hem
        unfold inverseEnd
        simp only [ite_true, descentOf, dite_eq_left hd, dite_eq_left hes]
        exact congrArg Sum.inl (Subtype.ext (Quotient.sound horb.symm))
    · rintro ⟨he, heq⟩
      apply List.mem_filter.mpr
      refine ⟨?_, he⟩
      cases white
      · change e ∈ (dartCycle q.symm (A d)).map A
        refine List.mem_map.mpr ⟨A e, ?_, R.rotation.edge_involutive e⟩
        unfold inverseEnd at heq
        simp only [Bool.false_eq_true, ite_false, descentOf, dite_eq_left hd, dite_eq_left he,
          Sum.inr.injEq] at heq
        exact (dartCycle_nodup_mem q.symm (A d)).2 (A e) |>.mpr ((Quotient.eq.mp heq).symm.inv)
      · unfold inverseEnd at heq
        simp only [ite_true, descentOf, dite_eq_left hd, dite_eq_left he, Sum.inl.injEq] at heq
        exact (dartCycle_nodup_mem R.rotation.vertex d).2 e |>.mpr
          ((Quotient.eq.mp (congrArg Subtype.val heq)).symm)
  have hRaw : rawMobileChildren R root white d = if root then L else L.drop 1 := by
    cases root <;> cases white <;> rfl
  rw [hRaw]
  cases root
  · change (L.drop 1).Nodup ∧ _
    refine ⟨hnd.drop, fun e => ?_⟩
    change e ∈ L.drop 1 ↔ _
    rw [hL, List.drop_succ_cons, List.drop_zero]
    have hAvoid : d ∉ t.filter (isDescent R) := by
      rw [hL] at hnd
      exact hnd.notMem
    have hmain : e ∈ t.filter (isDescent R) ↔ e ∈ L ∧ e ≠ d := by
      rw [hL, List.mem_cons]
      constructor
      · intro he
        exact ⟨Or.inr he, fun eq => hAvoid (eq ▸ he)⟩
      · rintro ⟨rfl | he, hne⟩
        · exact (hne rfl).elim
        · exact he
    rw [hmain, hmem]
    simp only [Bool.false_eq_true, false_or, and_assoc]
  · change L.Nodup ∧ _
    refine ⟨hnd, fun e => ?_⟩
    change e ∈ L ↔ _
    rw [hmem]
    simp

private def inverseTraversalVertices {m : ℕ} (R : RawOrientedPointedMap m) :
    ℕ → Bool → Bool → Fin (2 * m) → List (InverseVertex R)
  | 0, _, white, d => [inverseEnd R white d]
  | fuel + 1, root, white, d => inverseEnd R white d ::
      (rawMobileChildren R root white d).flatMap (inverseTraversalVertices R fuel false (!white))

private theorem inverseTraversal_length {m : ℕ} (R : RawOrientedPointedMap m)
    (fuel : ℕ) (root white : Bool) (d : Fin (2 * m)) :
    (inverseTraversalVertices R fuel root white d).length =
      (rawMobileDataAux R fuel root white d).tree.size := by
  induction fuel generalizing root white d with
  | zero => simp [inverseTraversalVertices, rawMobileDataAux]
  | succ k ih =>
    simp only [inverseTraversalVertices, rawMobileDataAux, List.length_cons, List.length_flatMap,
      size_node, List.map_map, Function.comp_def]
    simp only [ih, Nat.add_comm]

private theorem inverseEnd_adj {m : ℕ} (R : RawOrientedPointedMap m)
    (white : Bool) (d : Fin (2 * m)) :
    (inverseGraph R).Adj (inverseEnd R white d) (inverseEnd R (!white) d) := by
  have h := indexedIncidenceGraph_adj (inverseIncidenceWhite R) (inverseIncidenceBlack R)
    (descentOf R d)
  cases white
  · exact h.symm
  · exact h

private theorem inverseEnd_adj_index {m : ℕ} (R : RawOrientedPointedMap m)
    (white : Bool) (d : Fin (2 * m)) (v : InverseVertex R)
    (h : (inverseGraph R).Adj (inverseEnd R white d) v) :
    ∃ e, isDescent R e = true ∧ inverseEnd R white e = inverseEnd R white d ∧
      inverseEnd R (!white) e = v := by
  obtain ⟨e, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ := h <;> cases white
  · cases ha
  · exact ⟨e.1, e.2, by simpa [inverseEnd, descentOf, e.2] using ha.symm,
      by simpa [inverseEnd, descentOf, e.2] using hb.symm⟩
  · exact ⟨e.1, e.2, by simpa [inverseEnd, descentOf, e.2] using hb.symm,
      by simpa [inverseEnd, descentOf, e.2] using ha.symm⟩
  · cases hb

private theorem inverseEnd_eq_both {m : ℕ} (R : RawOrientedPointedMap m)
    (white : Bool) {d e : Fin (2 * m)} (hd : isDescent R d = true) (he : isDescent R e = true)
    (h₁ : inverseEnd R white d = inverseEnd R white e)
    (h₂ : inverseEnd R (!white) d = inverseEnd R (!white) e) : d = e := by
  let f := indexedIncidenceEdge (inverseIncidenceWhite R) (inverseIncidenceBlack R)
  have hf : Function.Surjective f := indexedIncidenceEdge_surjective _ _
  have ht := inverseIncidenceGraph_isTree R
  have hcard : Nat.card (inverseGraph R).edgeSet = m := by
    have h : Nat.card (inverseGraph R).edgeSet + 1 = Nat.card (InverseVertex R) :=
      (SimpleGraph.isTree_iff_connected_and_card.mp ht).2
    have hv : Nat.card (InverseVertex R) = m + 1 := card_inverseVertex R
    omega
  let E : DescendingDart R ≃ (inverseGraph R).edgeSet :=
    (Finite.equivFinOfCardEq (card_descendingDart R)).trans (Finite.equivFinOfCardEq hcard).symm
  have hin : Function.Injective f := by
    have hs : Function.Surjective (E.symm ∘ f) := E.symm.surjective.comp hf
    exact fun _ _ h => (Finite.injective_iff_surjective.mpr hs) (congrArg E.symm h)
  have eq_w : inverseIncidenceWhite R ⟨d, hd⟩ = inverseIncidenceWhite R ⟨e, he⟩ := by
    cases white <;> simp_all only [inverseEnd, Bool.false_eq_true, Bool.not_false, Bool.not_true,
      ite_false, ite_true, descentOf, dite_eq_left, Sum.inl.injEq, Sum.inr.injEq]
  have eq_b : inverseIncidenceBlack R ⟨d, hd⟩ = inverseIncidenceBlack R ⟨e, he⟩ := by
    cases white <;> simp_all only [inverseEnd, Bool.false_eq_true, Bool.not_false, Bool.not_true,
      ite_false, ite_true, descentOf, dite_eq_left, Sum.inr.injEq]
  have hfe : f ⟨d, hd⟩ = f ⟨e, he⟩ := by
    apply Subtype.ext
    change s(Sum.inl _, Sum.inr _) = s(Sum.inl _, Sum.inr _)
    rw [eq_w, eq_b]
  exact congrArg Subtype.val (hin hfe)

private theorem inverseTraversal_spec {m : ℕ} (R : RawOrientedPointedMap m)
    (k : ℕ) (root white : Bool) (d : Fin (2 * m)) (hd : isDescent R d = true) :
    (inverseTraversalVertices R k root white d).Nodup ∧
      ∀ v, v ∈ inverseTraversalVertices R k root white d ↔
        ∃ p : (inverseGraph R).Walk (inverseEnd R white d) v,
          p.length ≤ k ∧ p.IsPath ∧ (root = true ∨ inverseEnd R (!white) d ∉ p.support) := by
  let G := inverseGraph R
  have ht := (inverseIncidenceGraph_isTree R).isAcyclic
  have hnil (root white : Bool) (d : Fin (2 * m)) :
      ∃ p : G.Walk (inverseEnd R white d) (inverseEnd R white d),
        p.length = 0 ∧ p.IsPath ∧ (root = true ∨ inverseEnd R (!white) d ∉ p.support) := by
    refine ⟨SimpleGraph.Walk.nil, rfl, SimpleGraph.Walk.IsPath.nil, Or.inr ?_⟩
    simpa using (inverseEnd_adj R white d).ne.symm
  induction k generalizing root white d with
  | zero =>
    refine ⟨List.nodup_singleton _, fun v => ?_⟩
    change v ∈ [inverseEnd R white d] ↔ _
    constructor
    · intro h
      rw [List.mem_singleton] at h
      subst v
      obtain ⟨p, h, hp, hv⟩ := hnil root white d
      exact ⟨p, h.le, hp, hv⟩
    · rintro ⟨p, hp, _, _⟩
      cases p with
      | nil => exact List.mem_singleton_self _
      | cons _ p => simp only [SimpleGraph.Walk.length_cons] at hp; omega
  | succ k ih =>
    let u := inverseEnd R white d
    let children := rawMobileChildren R root white d
    have hchildren := rawMobileChildren_spec R root white d hd
    have hchild (e : Fin (2 * m)) (he : e ∈ children) := (hchildren.2 e).mp he
    have hAdj (e : Fin (2 * m)) (he : e ∈ children) : G.Adj u (inverseEnd R (!white) e) := by
      change G.Adj (inverseEnd R white d) _
      rw [← (hchild e he).2.1]
      exact inverseEnd_adj R white e
    have hpath (e : Fin (2 * m)) (he : e ∈ children) (v : InverseVertex R)
        (hv : v ∈ inverseTraversalVertices R k false (!white) e) :
        ∃ p : G.Walk u v, p.length ≤ k + 1 ∧ p.IsPath ∧
          (root = true ∨ inverseEnd R (!white) d ∉ p.support) ∧
          p.snd = inverseEnd R (!white) e := by
      obtain ⟨p, hlen, hp, havoid⟩ := (ih false (!white) e (hchild e he).1).2 v |>.mp hv
      have hu : u ∉ p.support := by
        rcases havoid with h | h
        · contradiction
        · simpa only [Bool.not_not, (hchild e he).2.1] using h
      let q := p.cons (hAdj e he)
      have hq : q.IsPath := hp.cons hu
      refine ⟨q, by simpa only [q, SimpleGraph.Walk.length_cons, Nat.add_le_add_iff_right], hq,
        ?_, p.snd_cons (hAdj e he)⟩
      rcases (hchild e he).2.2 with hroot | hne
      · exact Or.inl hroot
      · right
        intro hv
        have heq := ht.eq_snd_of_adj_start hq (inverseEnd_adj R white d) hv
        have heq' := (heq.trans (p.snd_cons (hAdj e he))).symm
        exact hne (inverseEnd_eq_both R white (hchild e he).1 hd (hchild e he).2.1 heq')
    change (u :: children.flatMap (inverseTraversalVertices R k false (!white))).Nodup ∧ _
    constructor
    · apply List.nodup_cons.mpr
      constructor
      · intro hu
        obtain ⟨e, he, hs⟩ := List.mem_flatMap.mp hu
        obtain ⟨p, _, hp, _, hsnd⟩ := hpath e he u hs
        have hnil := SimpleGraph.Walk.isPath_iff_nil.mp hp
        have heq : p.snd = u := by rw [hnil.eq_nil]; rfl
        exact (hAdj e he).ne (heq.symm.trans hsnd)
      · refine List.nodup_flatMap.mpr ⟨fun e he => (ih false (!white) e (hchild e he).1).1, ?_⟩
        apply hchildren.1.imp_of_mem
        intro a b ha hb hab x hxa hxb
        obtain ⟨p, _, hp, _, hps⟩ := hpath a ha x hxa
        obtain ⟨q, _, hq, _, hqs⟩ := hpath b hb x hxb
        have he : p = q := congrArg Subtype.val
          ((ht.subsingleton_path u x).elim ⟨p, hp⟩ ⟨q, hq⟩)
        rw [he] at hps
        exact hab (inverseEnd_eq_both R white (hchild a ha).1 (hchild b hb).1
          ((hchild a ha).2.1.trans (hchild b hb).2.1.symm) (hps.symm.trans hqs))
    · intro v
      change v ∈ u :: children.flatMap (inverseTraversalVertices R k false (!white)) ↔ _
      rw [List.mem_cons, List.mem_flatMap]
      constructor
      · rintro (rfl | ⟨e, he, hv⟩)
        · obtain ⟨p, hp, hh, ha⟩ := hnil root white d
          exact ⟨p, by omega, hh, ha⟩
        · obtain ⟨p, hlen, hp, havoid, _⟩ := hpath e he v hv
          exact ⟨p, hlen, hp, havoid⟩
      · rintro ⟨p, hlen, hp, havoid⟩
        cases p with
        | nil => exact Or.inl rfl
        | @cons _ y _ h p =>
          obtain ⟨e, hes, heu, hey⟩ := inverseEnd_adj_index R white d y h
          have hem : e ∈ children := by
            apply (hchildren.2 e).mpr
            refine ⟨hes, heu, ?_⟩
            refine havoid.imp_right (fun ha he => ha ?_)
            subst e
            rw [hey]
            exact List.mem_cons_of_mem _ p.start_mem_support
          have hp' := (SimpleGraph.Walk.cons_isPath_iff _ _).mp hp
          apply Or.inr
          refine ⟨e, hem, (ih false (!white) e hes).2 _ |>.mpr ?_⟩
          simp only [SimpleGraph.Walk.length_cons] at hlen
          subst y
          exact ⟨p, by omega, hp'.1, Or.inr (by
            simpa only [Bool.not_not, heu] using hp'.2)⟩

private theorem rawExpandedMobile_size_of_incidence {m : ℕ} (R : RawOrientedPointedMap m) :
    (rawExpandedMobile R).size = m + 1 := by
  classical
  let G := inverseGraph R
  let L := inverseTraversalVertices R m true true (rawRootSource R)
  let : Fintype (InverseVertex R) := Fintype.ofFinite _
  have hcard : Fintype.card (InverseVertex R) = m + 1 := by
    rw [← Nat.card_eq_fintype_card, card_inverseVertex R]
  have h := inverseTraversal_spec R m true true (rawRootSource R) (rawRootSource_isDescent R)
  have hall (v : InverseVertex R) : v ∈ L := by
    apply (h.2 v).mpr
    obtain ⟨p, hp, _⟩ := (inverseIncidenceGraph_isTree R).existsUnique_path
      (inverseEnd R true (rawRootSource R)) v
    have hlen := hp.support_nodup.length_le_card
    rw [SimpleGraph.Walk.length_support, hcard] at hlen
    exact ⟨p, by omega, hp, Or.inl rfl⟩
  have hfin : L.toFinset = Finset.univ := Finset.eq_univ_of_forall (fun v => by simpa using hall v)
  change (rawMobileDataAux R m true true (rawRootSource R)).tree.size = m + 1
  rw [← inverseTraversal_length, ← show L.toFinset.card = L.length from
    List.toFinset_card_of_nodup h.1, hfin, Finset.card_univ, hcard]

end BGW.RandomMaps
