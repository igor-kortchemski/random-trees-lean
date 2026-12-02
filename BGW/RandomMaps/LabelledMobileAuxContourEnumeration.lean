/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.RandomMaps.LabelledMobileAuxTreeTraversal
import all BGW.RandomMaps.LabelledMobileAuxInverseTree
import all BGW.RandomMaps.LabelledMobileAuxInverseContour
import all BGW.RandomMaps.LabelledMobileAuxReconstruction

/-!
# Enumeration of descents by white contour positions

Every incidence lies on a path from the root. The contour traverses each visited
incidence in both directions, including once at an even position.
-/

noncomputable section
namespace BGW.RandomMaps

private theorem inverseEnd_eq_of_edge_eq {m : ℕ} (R : RawOrientedPointedMap m)
    {a d : Fin (2 * m)} (ha : isDescent R a = true) (hd : isDescent R d = true)
    (white : Bool) (h : s(inverseEnd R white a, inverseEnd R (!white) a) =
      s(inverseEnd R true d, inverseEnd R false d)) : a = d := by
  cases white
  · rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h₁, h₂⟩
    · cases h
    · exact inverseEnd_eq_both R false ha hd h₁ h₂
  · rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h, _⟩
    · exact inverseEnd_eq_both R true ha hd h₁ h₂
    · cases h

private theorem rawContourDarts_mem_of_path {m : ℕ} (R : RawOrientedPointedMap m)
    (k : ℕ) (root white : Bool) (d : Fin (2 * m)) (hd : isDescent R d = true)
    (a : DescendingDart R) {v : InverseVertex R}
    (p : (inverseGraph R).Walk (inverseEnd R white d) v)
    (hlen : p.length ≤ k) (hp : p.IsPath)
    (havoid : root = true ∨ inverseEnd R (!white) d ∉ p.support)
    (ha : s(inverseEnd R true a.1, inverseEnd R false a.1) ∈ p.edges) :
    a.1 ∈ (rawMobileDataAux R k root white d).contourDarts := by
  induction k generalizing d root white v with
  | zero =>
    cases p with
    | nil => simp at ha
    | cons h p => simp only [SimpleGraph.Walk.length_cons] at hlen; omega
  | succ k ih =>
    cases p with
    | nil => simp at ha
    | @cons _ y _ h p =>
      obtain ⟨e, hes, heu, hey⟩ := inverseEnd_adj_index R white d y h
      have hem : e ∈ rawMobileChildren R root white d := by
        apply (rawMobileChildren_spec R root white d hd).2 e |>.mpr
        refine ⟨hes, heu, ?_⟩
        refine havoid.imp_right (fun ha he => ha ?_)
        subst e
        rw [hey]
        exact List.mem_cons_of_mem _ p.start_mem_support
      simp only [rawMobileDataAux, List.flatMap_map]
      apply List.mem_flatMap.mpr
      refine ⟨e, hem, ?_⟩
      rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at ha
      rcases ha with ha | ha
      · have he : e = a.1 := inverseEnd_eq_of_edge_eq R hes a.2 white
          (by rw [heu, hey]; exact ha.symm)
        simp [he]
      · have hpp := (SimpleGraph.Walk.cons_isPath_iff _ _).mp hp
        simp only [SimpleGraph.Walk.length_cons] at hlen
        subst y
        have hx := ih false (!white) e hes p (by omega) hpp.1
          (Or.inr (by simpa only [Bool.not_not, heu] using hpp.2)) ha
        simp [hx]

private theorem rawContourDarts_has_descent {m : ℕ} (R : RawOrientedPointedMap m)
    (a : DescendingDart R) : a.1 ∈ (rawMobileData R).contourDarts := by
  let G := inverseGraph R
  let r := inverseEnd R true (rawRootSource R)
  let v := inverseEnd R true a.1
  let w := inverseEnd R false a.1
  have h : G.Adj v w := inverseEnd_adj R true a.1
  have ht := inverseIncidenceGraph_isTree R
  obtain ⟨p, hp, _⟩ := ht.existsUnique_path r v
  obtain ⟨q, hq, _⟩ := ht.existsUnique_path r w
  have htake {x : InverseVertex R} (p : G.Walk r x) (hp : p.IsPath)
      (hx : s(v, w) ∈ p.edges) : a.1 ∈ (rawMobileData R).contourDarts := by
    classical
    let : Fintype (InverseVertex R) := Fintype.ofFinite _
    have hlen := hp.support_nodup.length_le_card
    rw [SimpleGraph.Walk.length_support, ← Nat.card_eq_fintype_card, card_inverseVertex R] at hlen
    exact rawContourDarts_mem_of_path R m true true (rawRootSource R) (rawRootSource_isDescent R)
      a p (by omega) hp (Or.inl rfl) hx
  by_cases hv : v ∈ q.support
  · apply htake q hq
    rw [ht.isAcyclic.path_concat hp hq h hv, SimpleGraph.Walk.edges_concat]
    simp
  · have hw : w ∈ p.support :=
      ht.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hp hq h hv
    apply htake p hp
    rw [ht.isAcyclic.path_concat hq hp h.symm hw, SimpleGraph.Walk.edges_concat,
      List.concat_eq_append]
    exact List.mem_append_right _ (List.mem_singleton.mpr Sym2.eq_swap)

private theorem rawContourDarts_isDescent {m : ℕ} (R : RawOrientedPointedMap m)
    (k : ℕ) (root white : Bool) (d : Fin (2 * m)) (hd : isDescent R d = true)
    (a : Fin (2 * m)) (ha : a ∈ (rawMobileDataAux R k root white d).contourDarts) :
    isDescent R a = true := by
  induction k generalizing root white d with
  | zero => simp [rawMobileDataAux] at ha
  | succ k ih =>
    simp only [rawMobileDataAux, List.flatMap_map] at ha
    obtain ⟨e, he, ha⟩ := List.mem_flatMap.mp ha
    have hes := ((rawMobileChildren_spec R root white d hd).2 e |>.mp he).1
    simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with (rfl | ha) | rfl
    · exact hes
    · exact ih false (!white) e hes ha
    · exact hes

private def OccursAtParity {D : Type*} (l : List D) (a : D) (b : Fin 2) : Prop :=
  ∃ (i : ℕ) (hi : i < l.length), i % 2 = b.1 ∧ l[i] = a

private theorem occursAtParity_append_left {D : Type*} {l r : List D} {a : D} {b : Fin 2}
    (h : OccursAtParity l a b) : OccursAtParity (l ++ r) a b := by
  obtain ⟨i, hi, hb, he⟩ := h
  exact ⟨i, by simp only [List.length_append]; omega, hb,
    (List.getElem_append_left hi).trans he⟩

private theorem occursAtParity_append_right {D : Type*} {l r : List D} {a : D} {b : Fin 2}
    (hl : l.length % 2 = 0) (h : OccursAtParity r a b) : OccursAtParity (l ++ r) a b := by
  obtain ⟨i, hi, hb, he⟩ := h
  refine ⟨l.length + i, by simpa, ?_, ?_⟩
  · omega
  · simp only [List.getElem_append_right (Nat.le_add_right l.length i), Nat.add_sub_cancel_left]
    exact he

private theorem rawContourDarts_even_length {m : ℕ} (R : RawOrientedPointedMap m)
    (k : ℕ) (root white : Bool) (d : Fin (2 * m)) :
    (rawMobileDataAux R k root white d).contourDarts.length % 2 = 0 := by
  have h := rawMobileDataAux_length_add_two R k root white d
  omega

private theorem rawContourDarts_occursAtParity {m : ℕ} (R : RawOrientedPointedMap m)
    (k : ℕ) (root white : Bool) (d a : Fin (2 * m))
    (ha : a ∈ (rawMobileDataAux R k root white d).contourDarts)
    (b : Fin 2) : OccursAtParity (rawMobileDataAux R k root white d).contourDarts a b := by
  induction k generalizing root white d b with
  | zero => simp [rawMobileDataAux] at ha
  | succ k ih =>
    let cs := rawMobileChildren R root white d
    let L (e : Fin (2 * m)) := (rawMobileDataAux R k false (!white) e).contourDarts
    let block (e : Fin (2 * m)) := e :: (L e ++ [e])
    have hlist : (rawMobileDataAux R (k + 1) root white d).contourDarts = cs.flatMap block := by
      simp only [rawMobileDataAux, List.flatMap_map, cs, block, L,
        List.cons_append, List.nil_append]
    rw [hlist] at ha ⊢
    obtain ⟨e, hem, ham⟩ := List.mem_flatMap.mp ha
    obtain ⟨pre, post, hcs, _⟩ := List.eq_append_cons_of_mem hem
    have hEven (es : List (Fin (2 * m))) : (es.flatMap block).length % 2 = 0 := by
      induction es with
      | nil => rfl
      | cons c es ih =>
        have h := rawContourDarts_even_length R k false (!white) c
        change (L c).length % 2 = 0 at h
        have hlen : (block c).length = (L c).length + 2 := by simp [block, Nat.add_assoc]
        rw [List.flatMap_cons, List.length_append, hlen]
        omega
    rw [hcs, List.flatMap_append, List.flatMap_cons]
    apply occursAtParity_append_right (hEven pre)
    apply occursAtParity_append_left
    have hLe : (L e).length % 2 = 0 := rawContourDarts_even_length R k false (!white) e
    change a ∈ e :: (L e ++ [e]) at ham
    by_cases he : a = e
    · subst a
      by_cases hb : b.1 = 0
      · exact ⟨0, by simp [block], hb.symm, rfl⟩
      · have hb' : b.1 = 1 := by have := b.2; omega
        refine ⟨(L e).length + 1, by simp [block], by omega, ?_⟩
        simp [block, List.getElem_append_right (Nat.le_refl (L e).length)]
    · have hmem : a ∈ L e := by simpa [he] using ham
      let c : Fin 2 := ⟨1 - b.1, by omega⟩
      obtain ⟨i, hi, hc, heq⟩ := ih false (!white) e hmem c
      change i % 2 = 1 - b.1 at hc
      change i < (L e).length at hi
      have hlen : (block e).length = (L e).length + 2 := by simp [block, Nat.add_assoc]
      refine ⟨i + 1, by rw [hlen]; omega, ?_, ?_⟩
      · have := b.2
        omega
      · simpa only [block, List.getElem_cons_succ, List.getElem_append_left hi] using heq

private def rawContourDescent {m : ℕ} (R : RawOrientedPointedMap m) (i : Fin m) :
    DescendingDart R :=
  let h : 2 * i.1 < (rawMobileData R).contourDarts.length := by
    rw [rawContourDarts_length]
    have := i.2
    omega
  ⟨(rawMobileData R).contourDarts[2 * i.1]'h,
    rawContourDarts_isDescent R m true true (rawRootSource R) (rawRootSource_isDescent R) _
      (List.getElem_mem h)⟩

private def rawContourDescentEquiv {m : ℕ} (R : RawOrientedPointedMap m) :
    Fin m ≃ DescendingDart R :=
  Equiv.ofBijective (rawContourDescent R) (by
    have hs : Function.Surjective (rawContourDescent R) := by
      intro a
      obtain ⟨k, hk, hp, hdata⟩ := rawContourDarts_occursAtParity R m true true (rawRootSource R)
        a.1 (rawContourDarts_has_descent R a) ⟨0, by decide⟩
      change k % 2 = 0 at hp
      change k < (rawMobileData R).contourDarts.length at hk
      rw [rawContourDarts_length] at hk
      let i : Fin m := ⟨k / 2, by omega⟩
      refine ⟨i, Subtype.ext ?_⟩
      change (rawMobileData R).contourDarts[2 * i.1]'(_) = a.1
      have he : 2 * i.1 = k := by dsimp [i]; omega
      rw [getElem_congr_idx he]
      exact hdata
    let e := Finite.equivFinOfCardEq (card_descendingDart R)
    have h := e.surjective.comp hs
    exact ⟨fun _ _ he => (Finite.injective_iff_surjective.mpr h) (congrArg e he), hs⟩)

end BGW.RandomMaps
