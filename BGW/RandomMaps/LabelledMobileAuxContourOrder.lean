/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.RandomMaps.LabelledMobileAuxTurnOrder
import all BGW.RandomMaps.LabelledMobileAuxReconstruction
import all BGW.RandomMaps.LabelledMobileAuxInverseContour
import all BGW.RandomMaps.LabelledMobileAuxContourLabels
import all BGW.RandomMaps.LabelledMobileAuxContourEnumeration
import all BGW.RandomMaps.LabelledMobileAuxTreeTraversal
import all BGW.RandomMaps.LabelledMobileAuxInverseTree

/-!
# First-return order of the inverse contour

The incidence tree bounds the fuel required to traverse every child. Changes of
dart in this complete traversal are precisely the local first returns.
-/

noncomputable section
namespace BGW.RandomMaps

private def EnoughFuel {m : ℕ} (R : RawOrientedPointedMap m) (k : ℕ)
    (root white : Bool) (d : Fin (2 * m)) : Prop :=
  ∀ {v : InverseVertex R} (p : (inverseGraph R).Walk (inverseEnd R white d) v),
    p.IsPath → (root = true ∨ inverseEnd R (!white) d ∉ p.support) → p.length ≤ k

private theorem enoughFuel_root {m : ℕ} (R : RawOrientedPointedMap m) :
    EnoughFuel R m true true (rawRootSource R) := by
  classical
  let : Fintype (InverseVertex R) := Fintype.ofFinite _
  intro v p hp _
  have h := hp.support_nodup.length_le_card
  rw [SimpleGraph.Walk.length_support, ← Nat.card_eq_fintype_card, card_inverseVertex R] at h
  omega

private theorem childWalk_enoughFuel {m : ℕ} (R : RawOrientedPointedMap m)
    {k : ℕ} {root white : Bool} {d e : Fin (2 * m)} (hd : isDescent R d = true)
    (he : e ∈ rawMobileChildren R root white d) (hf : EnoughFuel R k root white d)
    {v : InverseVertex R} (p : (inverseGraph R).Walk (inverseEnd R (!white) e) v)
    (hp : p.IsPath) (ha : inverseEnd R white e ∉ p.support) : p.length + 1 ≤ k := by
  have hs := ((rawMobileChildren_spec R root white d hd).2 e).mp he
  have ha' : inverseEnd R white d ∉ p.support := by rwa [← hs.2.1]
  have heAdj : (inverseGraph R).Adj (inverseEnd R white d) (inverseEnd R (!white) e) :=
    hs.2.1 ▸ inverseEnd_adj R white e
  let q := p.cons heAdj
  have hq : q.IsPath := hp.cons ha'
  exact hf q hq (hs.2.2.imp_right (fun hn hmem => by
    have hx := (inverseIncidenceGraph_isTree R).isAcyclic.eq_snd_of_adj_start hq
      (inverseEnd_adj R white d) hmem
    rw [show q.snd = inverseEnd R (!white) e from p.snd_cons heAdj] at hx
    exact hn (inverseEnd_eq_both R white hs.1 hd hs.2.1 hx.symm)))

private theorem enoughFuel_child {m : ℕ} (R : RawOrientedPointedMap m)
    {k : ℕ} {root white : Bool} {d e : Fin (2 * m)} (hd : isDescent R d = true)
    (he : e ∈ rawMobileChildren R root white d) (hf : EnoughFuel R (k + 1) root white d) :
    EnoughFuel R k false (!white) e := by
  intro v p hp ha
  have h : inverseEnd R white e ∉ p.support := by simpa using ha
  have hl := childWalk_enoughFuel R hd he hf p hp h
  omega

private theorem enoughFuel_zero {m : ℕ} (R : RawOrientedPointedMap m)
    {root white : Bool} {d : Fin (2 * m)} (hd : isDescent R d = true)
    (hf : EnoughFuel R 0 root white d) : rawMobileChildren R root white d = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e he
  let p : (inverseGraph R).Walk (inverseEnd R (!white) e) (inverseEnd R (!white) e) := .nil
  have ha : inverseEnd R white e ∉ p.support := by
    simpa only [p, SimpleGraph.Walk.support_nil, List.mem_singleton] using
      (inverseEnd_adj R white e).ne
  have := childWalk_enoughFuel R hd he hf p SimpleGraph.Walk.IsPath.nil ha
  omega

private def ColouredIncidenceTurn {m : ℕ} (R : RawOrientedPointedMap m)
    (a b : Bool × Fin (2 * m)) : Prop :=
  b.1 = !a.1 ∧ IncidenceTurn R b.1 a.2 b.2

private theorem colouredBlocks_order {m : ℕ} (R : RawOrientedPointedMap m)
    (white : Bool) (f : Fin (2 * m) → List (Bool × Fin (2 * m)))
    (cs : List (Fin (2 * m))) (d : Fin (2 * m))
    (h : (cs ++ [d]).IsChain (IncidenceTurn R white))
    (hf : ∀ e ∈ cs, ((white, e) :: (f e ++ [(!white, e)])).IsChain (ColouredIncidenceTurn R)) :
    ((cs.flatMap fun e => (white, e) :: (f e ++ [(!white, e)])) ++ [(white, d)]).IsChain
      (ColouredIncidenceTurn R) := by
  induction cs with
  | nil => simp
  | cons e es ih =>
    rw [List.flatMap_cons, List.append_assoc]
    apply (hf e List.mem_cons_self).append
      (ih h.tail (fun a ha => hf a (List.mem_cons_of_mem _ ha)))
    intro a ha b hb
    have hh : ((white, e) :: (f e ++ [(!white, e)])).getLast? = some (!white, e) := by
      rw [← List.cons_append, List.getLast?_append]
      rfl
    rw [hh] at ha
    have he : a = (!white, e) := (Option.some.inj ha).symm
    obtain ⟨c, hc, hbc⟩ := Option.mem_map.mp
      (show b ∈ (((es ++ [d]).head?).map (white, ·)) from
        colouredBlocks_head white f es d ▸ hb)
    subst a
    subst b
    exact ⟨(Bool.not_not white).symm, h.rel_head? hc⟩

private theorem colouredDarts_order_of_fuel {m : ℕ} (R : RawOrientedPointedMap m) (k : ℕ)
    (root white : Bool) (d : Fin (2 * m)) (hd : isDescent R d = true)
    (hFuel : EnoughFuel R k root white d) :
    ((if root then [] else [(!white, d)]) ++
      (colouredDarts R k root white d ++ [(white, d)])).IsChain (ColouredIncidenceTurn R) := by
  have hturn := rawMobileChildren_order R root white d hd
  induction k generalizing root white d with
  | zero =>
    have hz := enoughFuel_zero R hd hFuel
    cases root
    · change [(!white, d), (white, d)].IsChain (ColouredIncidenceTurn R)
      apply List.isChain_pair.mpr
      refine ⟨(Bool.not_not white).symm, ?_⟩
      rw [hz] at hturn
      exact List.isChain_pair.mp hturn
    · simp [colouredDarts]
  | succ k ih =>
    let cs := rawMobileChildren R root white d
    let f := colouredDarts R k false (!white)
    have hcs : (cs ++ [d]).IsChain (IncidenceTurn R white) := by
      rw [List.append_assoc] at hturn
      exact hturn.right_of_append
    have hf (e : Fin (2 * m)) (he : e ∈ cs) :
        ((white, e) :: (f e ++ [(!white, e)])).IsChain (ColouredIncidenceTurn R) := by
      have he' := ((rawMobileChildren_spec R root white d hd).2 e |>.mp he).1
      simpa only [Bool.false_eq_true, ↓reduceIte, List.singleton_append, Bool.not_not, f]
        using ih false (!white) e he' (enoughFuel_child R hd he hFuel)
          (rawMobileChildren_order R false (!white) e he')
    have hc := colouredBlocks_order R white f cs d hcs hf
    cases root
    · simp only [Bool.false_eq_true, ↓reduceIte, List.singleton_append] at hturn
      change ((!white, d) :: ((cs.flatMap fun e => (white, e) :: (f e ++ [(!white, e)]))
          ++ [(white, d)])).IsChain (ColouredIncidenceTurn R)
      apply hc.cons
      intro b hb
      rw [colouredBlocks_head] at hb
      obtain ⟨c, hc, rfl⟩ := Option.mem_map.mp hb
      exact ⟨(Bool.not_not white).symm, hturn.rel_head? hc⟩
    · exact hc

private theorem rawContourDarts_order {m : ℕ} (R : RawOrientedPointedMap m)
    (j : ℕ) (hj : j + 1 < ((rawMobileData R).contourDarts ++ [rawRootSource R]).length) :
    IncidenceTurn R (j % 2 == 1)
      ((rawMobileData R).contourDarts ++ [rawRootSource R])[j]
      ((rawMobileData R).contourDarts ++ [rawRootSource R])[j + 1] := by
  let d := rawRootSource R
  let L := colouredDarts R m true true d ++ [(true, d)]
  let D := (rawMobileData R).contourDarts ++ [d]
  have hmap : L.map Prod.snd = D := by
    simp only [L, List.map_append, colouredDarts_map, List.map_singleton, D, rawMobileData, d]
  have hj' : j + 1 < D.length := hj
  have hlen : L.length = D.length := by rw [← hmap, List.length_map]
  have hchain : L.IsChain (ColouredIncidenceTurn R) :=
    colouredDarts_order_of_fuel R m true true d (rawRootSource_isDescent R) (enoughFuel_root R)
  have hhead : (L.head?).map Prod.fst = some true := by
    have hh (k : ℕ) :
        ((colouredDarts R k true true d ++ [(true, d)]).head?).map Prod.fst =
          some true := by
      cases k with
      | zero => rfl
      | succ k =>
        rw [colouredDarts, colouredBlocks_head]
        cases rawMobileChildren R true true d <;> rfl
    exact hh m
  have hcol (i : ℕ) (hi : i < L.length) : L[i].1 = (i % 2 == 0) := by
    induction i with
    | zero =>
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi] at hhead
      simpa using hhead
    | succ i ih =>
      have ht := (List.isChain_iff_getElem.mp hchain i hi).1
      change L[i + 1].1 = !L[i].1 at ht
      rw [ht, ih (by omega)]
      rcases (show i % 2 = 0 ∨ i % 2 = 1 by omega) with he | he
      · rw [he, show (i + 1) % 2 = 1 by omega]
        rfl
      · rw [he, show (i + 1) % 2 = 0 by omega]
        rfl
  have hdarts (i : ℕ) (hi : i < D.length) : D[i]'hi = (L[i]'(by omega)).2 := by
    have he := congrArg (fun l : List (Fin (2 * m)) => l[i]?) hmap
    rw [List.getElem?_map, List.getElem?_eq_getElem (by omega : i < L.length),
      List.getElem?_eq_getElem hi] at he
    exact (Option.some.inj he).symm
  change IncidenceTurn R _ (D[j]'(by omega)) (D[j + 1]'hj')
  rw [hdarts j (by omega), hdarts (j + 1) hj']
  have ht := (List.isChain_iff_getElem.mp hchain j (by omega)).2
  change IncidenceTurn R (L[j + 1]'(by omega)).1 _ _ at ht
  rw [hcol] at ht
  have hc : ((j + 1) % 2 == 0) = (j % 2 == 1) := by
    rcases (show j % 2 = 0 ∨ j % 2 = 1 by omega) with he | he
    · rw [he, show (j + 1) % 2 = 1 by omega]
      rfl
    · rw [he, show (j + 1) % 2 = 0 by omega]
      rfl
  rwa [hc] at ht

end BGW.RandomMaps
