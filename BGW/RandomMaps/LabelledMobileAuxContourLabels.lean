/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.RandomMaps.LabelledMobileAuxTurns
import all BGW.RandomMaps.LabelledMobileAuxInverseContour

/-!
# Distance labels along the inverse contour

The coloured contour records the departing endpoint of every incidence. The distance
bound between white visits follows by composing a black turn and a white turn.
-/

noncomputable section
namespace BGW.RandomMaps

private def colouredDarts {m : ℕ} (R : RawOrientedPointedMap m) :
    ℕ → Bool → Bool → Fin (2 * m) → List (Bool × Fin (2 * m))
  | 0, _, _, _ => []
  | k + 1, root, white, d => (rawMobileChildren R root white d).flatMap fun e =>
    (white, e) :: (colouredDarts R k false (!white) e ++ [(!white, e)])

private theorem colouredDarts_map {m : ℕ} (R : RawOrientedPointedMap m) (k : ℕ)
    (root white : Bool) (d : Fin (2 * m)) :
    (colouredDarts R k root white d).map Prod.snd =
      (rawMobileDataAux R k root white d).contourDarts := by
  induction k generalizing root white d with
  | zero => rfl
  | succ k ih =>
    simp only [colouredDarts, rawMobileDataAux, List.map_flatMap, List.flatMap_map,
      List.map_cons, List.map_append, List.map_nil, List.nil_append, List.cons_append, ih]

private def ColouredTurn {m : ℕ} (R : RawOrientedPointedMap m)
    (a b : Bool × Fin (2 * m)) : Prop :=
  b.1 = !a.1 ∧ TurnDistance R b.1 a.2 b.2

private theorem colouredBlocks_head {D : Type*} (white : Bool)
    (f : D → List (Bool × D)) (cs : List D) (d : D) :
    ((cs.flatMap fun e => (white, e) :: (f e ++ [(!white, e)])) ++ [(white, d)]).head? =
      ((cs ++ [d]).head?).map (white, ·) := by
  cases cs <;> simp

private theorem colouredBlocks_chain {m : ℕ} (R : RawOrientedPointedMap m)
    (white : Bool) (f : Fin (2 * m) → List (Bool × Fin (2 * m)))
    (cs : List (Fin (2 * m))) (d : Fin (2 * m))
    (h : (cs ++ [d]).IsChain (TurnDistance R white))
    (hf : ∀ e ∈ cs, ((white, e) :: (f e ++ [(!white, e)])).IsChain (ColouredTurn R)) :
    ((cs.flatMap fun e => (white, e) :: (f e ++ [(!white, e)])) ++ [(white, d)]).IsChain
      (ColouredTurn R) := by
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

private theorem colouredDarts_chain {m : ℕ} (R : RawOrientedPointedMap m) (k : ℕ)
    (root white : Bool) (d : Fin (2 * m)) (hd : isDescent R d = true) :
    ((if root then [] else [(!white, d)]) ++
      (colouredDarts R k root white d ++ [(white, d)])).IsChain (ColouredTurn R) := by
  induction k generalizing root white d with
  | zero =>
    cases root
    · change [(!white, d), (white, d)].IsChain (ColouredTurn R)
      apply List.isChain_pair.mpr
      refine ⟨(Bool.not_not white).symm, ?_⟩
      cases white <;> simp [TurnDistance]
    · simp [colouredDarts]
  | succ k ih =>
    let cs := rawMobileChildren R root white d
    let f := colouredDarts R k false (!white)
    have hturn := rawMobileChildren_turns R root white d hd
    have hcs : (cs ++ [d]).IsChain (TurnDistance R white) := by
      rw [List.append_assoc] at hturn
      exact hturn.right_of_append
    have hf (e : Fin (2 * m)) (he : e ∈ cs) :
        ((white, e) :: (f e ++ [(!white, e)])).IsChain (ColouredTurn R) := by
      have he' := ((rawMobileChildren_spec R root white d hd).2 e |>.mp he).1
      simpa only [Bool.false_eq_true, ↓reduceIte, List.singleton_append, Bool.not_not, f]
        using ih false (!white) e he'
    have hc := colouredBlocks_chain R white f cs d hcs hf
    cases root
    · simp only [Bool.false_eq_true, ↓reduceIte, List.singleton_append] at hturn
      change ((!white, d) :: ((cs.flatMap fun e => (white, e) :: (f e ++ [(!white, e)]))
          ++ [(white, d)])).IsChain (ColouredTurn R)
      apply hc.cons
      intro b hb
      rw [colouredBlocks_head] at hb
      obtain ⟨c, hc, rfl⟩ := Option.mem_map.mp hb
      exact ⟨(Bool.not_not white).symm, hturn.rel_head? hc⟩
    · exact hc

private theorem rawCornerDistance_zero {m : ℕ} (R : RawOrientedPointedMap m) (hm : 0 < m) :
    rawCornerDistance R 0 = rawDistance R (rawRootSource R) := by
  have h := rawRootContour_head R hm
  rw [List.head?_eq_getElem?] at h
  unfold rawCornerDistance
  rw [Nat.mul_zero, h]
  rfl

private theorem rawCornerDistance_succ {m : ℕ} (R : RawOrientedPointedMap m)
    (j : ℕ) (hj : j < m) :
    rawCornerDistance R (j + 1) ≥ rawCornerDistance R j - 1 := by
  let d := rawRootSource R
  let L := colouredDarts R m true true d ++ [(true, d)]
  let D := (rawMobileData R).contourDarts
  have hmap : L.map Prod.snd = D ++ [d] := by
    simp only [L, List.map_append, colouredDarts_map, List.map_singleton, D, rawMobileData, d]
  have hlen : L.length = 2 * m + 1 := by
    rw [← List.length_map Prod.snd, hmap, List.length_append, rawContourDarts_length]
    rfl
  have hchain : L.IsChain (ColouredTurn R) :=
    colouredDarts_chain R m true true d (rawRootSource_isDescent R)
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
      have hpar : i % 2 = 0 ∨ i % 2 = 1 := by omega
      rcases hpar with he | he
      · rw [he, show (i + 1) % 2 = 1 by omega]
        rfl
      · rw [he, show (i + 1) % 2 = 0 by omega]
        rfl
  have hdist (i : ℕ) (hi : i ≤ m) : rawCornerDistance R i =
      rawDistance R (L[2 * i]'(by omega)).2 := by
    have he := congrArg (fun l : List (Fin (2 * m)) => l[2 * i]?) hmap
    rw [List.getElem?_map, List.getElem?_eq_getElem (by omega : 2 * i < L.length)] at he
    change rawDistance R (D[2 * i]?.getD d) = _
    apply congrArg (rawDistance R)
    by_cases hlt : 2 * i < D.length
    · rw [List.getElem?_append_left hlt] at he
      rw [← he]
      rfl
    · have hD : D.length = 2 * m := rawContourDarts_length R
      rw [List.getElem?_append_right (by omega), show 2 * i - D.length = 0 by omega] at he
      rw [List.getElem?_eq_none (by omega), Option.getD_none]
      exact (Option.some.inj he).symm
  rw [hdist j (by omega), hdist (j + 1) (by omega)]
  have h₁ := (List.isChain_iff_getElem.mp hchain (2 * j) (by omega)).2
  have h₂ := (List.isChain_iff_getElem.mp hchain (2 * j + 1) (by omega)).2
  change TurnDistance R L[2 * j + 1].1 L[2 * j].2 L[2 * j + 1].2 at h₁
  change TurnDistance R L[2 * j + 1 + 1].1 L[2 * j + 1].2 L[2 * j + 1 + 1].2 at h₂
  rw [hcol, show (2 * j + 1) % 2 = 1 by omega] at h₁
  rw [hcol, show (2 * j + 1 + 1) % 2 = 0 by omega] at h₂
  change rawDistance R L[2 * j + 1].2 ≥ rawDistance R L[2 * j].2 - 1 at h₁
  change rawDistance R L[2 * j + 1 + 1].2 = rawDistance R L[2 * j + 1].2 at h₂
  have hidx : 2 * (j + 1) = 2 * j + 1 + 1 := by omega
  rw [getElem_congr_idx hidx, h₂]
  exact h₁

end BGW.RandomMaps
