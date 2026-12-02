/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import Mathlib.Logic.Equiv.Fin.Rotate
import all BGW.RandomMaps.LabelledMobileAuxContour
import all BGW.RandomMaps.LabelledMobileAuxInsertion

/-!
# Face walks through the inserted corner darts

The order within a corner block is retained when a white vertex joins its corners.
The first positive return to the target darts determines the face orbits.
-/

noncomputable section
namespace BGW.RandomMaps

private theorem cyclicListSuccessor_split {D : ℕ} (as bs : List (Fin D)) (d e : Fin D)
    (hn : d ∉ as) : cyclicListSuccessor (as ++ d :: e :: bs) d = e := by
  unfold cyclicListSuccessor
  have h (a) (ha : a ∈ as) : a != d := bne_iff_ne.mpr (fun he => hn (he ▸ ha))
  rw [List.dropWhile_append_of_pos h]
  simp

private theorem insertedVertexDarts_has_block {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (j : Fin (n - 1)) :
    ∃ as bs, insertedVertexDarts hn T (some (whiteContourLeaf T.1 (cellSource T j))) =
      as ++ cornerDarts T j ++ bs := by
  classical
  obtain ⟨as, bs, h, _⟩ := List.eq_append_cons_of_mem (List.mem_finRange j)
  let keep (d) := decide (cellDartVertex T d =
    some (whiteContourLeaf T.1 (cellSource T j)))
  refine ⟨(as.flatMap (cornerDarts T)).filter keep, (bs.flatMap (cornerDarts T)).filter keep, ?_⟩
  change (((List.finRange (n - 1)).flatMap (cornerDarts T)).filter keep) = _
  have hkeep : ((cornerDarts T j).filter keep) = cornerDarts T j := by
    apply List.filter_eq_self.mpr
    intro d hd
    have hc := (mem_cornerDarts_iff T j d).mp hd
    simp [keep, cellDartVertex, hc]
  rw [h]
  simp only [List.flatMap_append, List.flatMap_cons, List.filter_append, hkeep, List.append_assoc]

private theorem insertedCornerPermutation_withinCorner {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K)
    (i j : Fin (n - 1)) (h : cellSuccessor T i = some j) :
    insertedCornerPermutation hn T (targetDart i) =
      cyclicListSuccessor (cornerDarts T j) (targetDart i) := by
  let d := targetDart i
  have hc : cellCorner T d = some j := (cellCorner_target T i).trans h
  have hd : cellDartVertex T d = some (whiteContourLeaf T.1 (cellSource T j)) := by
    simp [cellDartVertex, hc]
  have hm : d ∈ cornerDarts T j := (mem_cornerDarts_iff T j d).mpr hc
  obtain ⟨xs, ys, ht, h1⟩ := List.eq_append_cons_of_mem hm
  have hy : ys ≠ [] := by
    intro hy
    have hl : (cornerDarts T j).getLast? = some (sourceDart j) := by
      unfold cornerDarts
      simp
    rw [ht, hy] at hl
    have he : targetDart i = sourceDart j := Option.some.inj (by simpa using hl)
    exact targetDart_ne_sourceDart i j he
  obtain ⟨x, xs', rfl⟩ := List.exists_cons_of_ne_nil hy
  obtain ⟨as, bs, he⟩ := insertedVertexDarts_has_block hn T j
  have hwhole : insertedVertexDarts hn T (some (whiteContourLeaf T.1 (cellSource T j))) =
      (as ++ xs) ++ (d :: x :: (xs' ++ bs)) := by
    rw [he, ht]
    simp only [List.append_assoc, List.cons_append]
  have h2 : d ∉ as ++ xs := by
    have hn := insertedVertexDarts_nodup hn T
      (some (whiteContourLeaf T.1 (cellSource T j)))
    rw [hwhole] at hn
    exact fun hd => hn.disjoint hd List.mem_cons_self
  change cyclicListSuccessor (insertedVertexDarts hn T (cellDartVertex T d)) d = _
  rw [hd, hwhole, ht, cyclicListSuccessor_split _ _ _ _ h1,
    cyclicListSuccessor_split _ _ _ _ h2]

private def whiteVisitCorners {n K : ℕ} (T : LabelledMobileCell n K)
    (u : LeafVertex T.1.tree) : List (Fin (n - 1)) := by
  classical
  exact (List.finRange (n - 1)).filter fun j =>
    decide (whiteContourLeaf T.1 (cellSource T j) = u)

private def nextWhiteVisit {n K : ℕ} (T : LabelledMobileCell n K)
    (i : Fin (n - 1)) : Fin (n - 1) :=
  (whiteVisitCorners T (whiteContourLeaf T.1 (cellSource T i))).formPerm i

private def previousBlackVisit {n K : ℕ} (T : LabelledMobileCell n K)
    (i : Fin (n - 1)) : Fin (n - 1) :=
  (finRotate (n - 1)).symm (nextWhiteVisit T i)

private theorem insertedVertexDarts_flatMap {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (u : LeafVertex T.1.tree) :
    insertedVertexDarts hn T (some u) = (whiteVisitCorners T u).flatMap (cornerDarts T) := by
  classical
  let keep (d : Fin (2 * (n - 1))) := decide (cellDartVertex T d = some u)
  let keepCorner (j : Fin (n - 1)) := decide (whiteContourLeaf T.1 (cellSource T j) = u)
  have hkeep (j) (d) (hd : d ∈ cornerDarts T j) : keep d = keepCorner j := by
    have hc := (mem_cornerDarts_iff T j d).mp hd
    simp [keep, keepCorner, cellDartVertex, hc]
  change ((List.finRange (n - 1)).flatMap (cornerDarts T)).filter keep =
    ((List.finRange (n - 1)).filter keepCorner).flatMap (cornerDarts T)
  generalize List.finRange (n - 1) = cs
  induction cs with
  | nil => rfl
  | cons j cs ih =>
    simp only [List.flatMap_cons, List.filter_append, ih, List.filter_cons]
    cases he : keepCorner j with
    | false =>
      have hnil : (cornerDarts T j).filter keep = [] := List.filter_eq_nil_iff.mpr
        (fun d hd => by rw [hkeep j d hd, he]; decide)
      rw [hnil]
      rfl
    | true =>
      have hall : (cornerDarts T j).filter keep = cornerDarts T j := List.filter_eq_self.mpr
        (fun d hd => (hkeep j d hd).trans he)
      rw [hall]
      rfl

private def cornerHead {n K : ℕ} (T : LabelledMobileCell n K) (j : Fin (n - 1)) :
    Fin (2 * (n - 1)) :=
  (cornerDarts T j).head?.getD (sourceDart j)

private theorem precedingCorner_zero {N : ℕ} (j : Fin N) :
    precedingCorner j ⟨0, j.pos⟩ = (finRotate N).symm j := by
  let _ := j.neZero
  by_cases h : N = 1
  · apply Fin.ext
    have h₁ := (precedingCorner j ⟨0, j.pos⟩).2
    have h₂ := ((finRotate N).symm j).2
    omega
  · have hN : 1 < N := by have := j.pos; omega
    rw [finRotate_symm_apply]
    apply Fin.ext
    change (j.1 + N - 1 - 0) % N = (j - 1).1
    rw [Fin.val_sub, Fin.val_one', Nat.mod_eq_of_lt hN, Nat.sub_zero]
    congr 1
    omega

private theorem cornerHead_of_predecessor {n K : ℕ} (T : LabelledMobileCell n K)
    (j : Fin (n - 1)) (hj : cellSuccessor T ((finRotate (n - 1)).symm j) = some j) :
    cornerHead T j = targetDart ((finRotate (n - 1)).symm j) := by
  have hhead : (List.finRange (n - 1)).head? = some ⟨0, j.pos⟩ := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem
      (show 0 < (List.finRange (n - 1)).length by simpa only [List.length_finRange] using j.pos),
      List.getElem_finRange]
    rfl
  obtain ⟨cs, hc⟩ := List.head?_eq_some_iff.mp hhead
  unfold cornerHead
  rw [cornerDarts_eq, hc, List.map_cons, precedingCorner_zero, List.filter_cons_of_pos]
  · rfl
  · exact beq_iff_eq.mpr hj

private theorem head_flatMap_cornerDarts {n K : ℕ} (T : LabelledMobileCell n K)
    (js : List (Fin (n - 1))) :
    (js.flatMap (cornerDarts T)).head? = js.head?.map (cornerHead T) := by
  cases js with
  | nil => rfl
  | cons j js =>
    have hne : cornerDarts T j ≠ [] := by simp [cornerDarts]
    obtain ⟨d, ds, he⟩ := List.exists_cons_of_ne_nil hne
    simp [List.flatMap_cons, cornerHead, he]

private theorem cyclicListSuccessor_endBlock {D : ℕ} (as bs : List (Fin D)) (d : Fin D)
    (hd : d ∉ as) :
    cyclicListSuccessor (as ++ d :: bs) d =
      bs.head?.getD ((as ++ d :: bs).head?.getD d) := by
  unfold cyclicListSuccessor
  have h (a) (ha : a ∈ as) : a != d := bne_iff_ne.mpr (fun he => hd (he ▸ ha))
  rw [List.dropWhile_append_of_pos h]
  cases bs <;> simp

private theorem insertedCornerPermutation_source {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (i : Fin (n - 1)) :
    insertedCornerPermutation hn T (sourceDart i) = cornerHead T (nextWhiteVisit T i) := by
  classical
  let u := whiteContourLeaf T.1 (cellSource T i)
  let l := whiteVisitCorners T u
  have hi : i ∈ l := by simp [l, u, whiteVisitCorners]
  have hl : l.Nodup := (List.nodup_finRange _).filter _
  obtain ⟨as, bs, h, ha⟩ := List.eq_append_cons_of_mem hi
  let before := ((List.finRange (n - 1)).map (precedingCorner i)).filter
    (fun j => cellSuccessor T j == some i) |>.map targetDart
  have hc : cornerDarts T i = before ++ [sourceDart i] := cornerDarts_eq T i
  let pre := as.flatMap (cornerDarts T) ++ before
  let post := bs.flatMap (cornerDarts T)
  have hwhole : l.flatMap (cornerDarts T) = pre ++ sourceDart i :: post := by
    rw [h, List.flatMap_append, List.flatMap_cons, hc]
    simp [pre, post, List.append_assoc]
  have hn' : sourceDart i ∉ pre := by
    have hnd := insertedVertexDarts_nodup hn T (some u)
    rw [insertedVertexDarts_flatMap] at hnd
    change (l.flatMap (cornerDarts T)).Nodup at hnd
    rw [hwhole] at hnd
    exact fun hp => hnd.disjoint hp List.mem_cons_self
  have hv : cellDartVertex T (sourceDart i) = some u := by
    rw [cellDartVertex, cellCorner_source]
    rfl
  have hnext : nextWhiteVisit T i = bs.head?.getD (l.head?.getD i) := by
    change l.formPerm i = _
    rw [← cyclicListSuccessor_eq_formPerm l hl i hi, h, cyclicListSuccessor_endBlock _ _ _ ha]
  change cyclicListSuccessor (insertedVertexDarts hn T (cellDartVertex T (sourceDart i)))
    (sourceDart i) = _
  rw [hv, insertedVertexDarts_flatMap]
  change cyclicListSuccessor (l.flatMap (cornerDarts T)) (sourceDart i) = _
  rw [hwhole, cyclicListSuccessor_endBlock _ _ _ hn', ← hwhole, head_flatMap_cornerDarts, hnext]
  simp only [head_flatMap_cornerDarts]
  have hhead : l.head? ≠ none := fun he =>
    List.ne_nil_of_mem hi (List.head?_eq_none_iff.mp he)
  cases hb : bs.head? with
  | some b => rfl
  | none =>
    cases hlh : l.head? with
    | some a => rfl
    | none => exact (hhead hlh).elim

private theorem firstReturn_of_contourGap {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K)
    {q : Equiv.Perm (Fin (2 * (n - 1)))}
    (hq : q = (pairedDartPerm (n - 1)).trans (insertedCornerPermutation hn T))
    (hgap : ∀ j, cellSuccessor T ((finRotate (n - 1)).symm j) ≠ some j →
      ∃ k : ℕ, (q ^ k) (cornerHead T j) = targetDart ((finRotate (n - 1)).symm j) ∧
        ∀ l : ℕ, l < k → ∀ i, (q ^ l) (cornerHead T j) ≠ targetDart i)
    (i : Fin (n - 1)) :
    ∃ k : ℕ, 0 < k ∧ (q ^ k) (targetDart i) = targetDart (previousBlackVisit T i) ∧
      ∀ l : ℕ, 0 < l → l < k → ∀ j, (q ^ l) (targetDart i) ≠ targetDart j := by
  have hs : q (targetDart i) = cornerHead T (nextWhiteVisit T i) := by
    rw [hq, Equiv.trans_apply, paired_target, insertedCornerPermutation_source]
  let j := nextWhiteVisit T i
  by_cases hj : cellSuccessor T ((finRotate (n - 1)).symm j) = some j
  · refine ⟨1, Nat.one_pos, ?_, fun l hpos hlt => (by omega : False).elim⟩
    rw [pow_one, hs]
    exact cornerHead_of_predecessor T j hj
  obtain ⟨k, hk, hl⟩ := hgap j hj
  refine ⟨k + 1, Nat.succ_pos _, ?_, ?_⟩
  · rw [pow_succ, Equiv.Perm.mul_apply, hs]
    exact hk
  · intro l hpos hlt j he
    have hev : l = l - 1 + 1 := by omega
    rw [hev, pow_succ, Equiv.Perm.mul_apply, hs] at he
    exact hl (l - 1) (by omega) j he

private theorem face_orbit_iff_iterate_of_firstReturn {N : ℕ}
    (q : Equiv.Perm (Fin (2 * N))) (next : Fin N → Fin N)
    (hnext : ∀ i, ∃ k : ℕ, 0 < k ∧ (q ^ k) (targetDart i) = targetDart (next i) ∧
      ∀ l : ℕ, 0 < l → l < k → ∀ j, (q ^ l) (targetDart i) ≠ targetDart j)
    (i j : Fin N) :
    orbit q (targetDart i) = orbit q (targetDart j) ↔ ∃ k : ℕ, next^[k] i = j := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := (Quotient.eq.mp h).exists_nat_pow_eq
    clear h
    revert i j
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i j hk
      by_cases hz : k = 0
      · subst k
        simp only [pow_zero, Equiv.Perm.one_apply] at hk
        exact ⟨0, targetDart_injective _ hk⟩
      · obtain ⟨r, hr, he, hx⟩ := hnext i
        have hle : r ≤ k := by
          by_contra! hle
          exact hx k (Nat.pos_of_ne_zero hz) hle j hk
        have hrest : (q ^ (k - r)) (targetDart (next i)) = targetDart j := by
          rw [← he, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hle]
          exact hk
        obtain ⟨l, hl⟩ := ih (k - r) (by omega) (next i) j hrest
        exact ⟨l + 1, by rwa [Function.iterate_succ_apply]⟩
  · rintro ⟨k, rfl⟩
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      obtain ⟨r, _, hr, _⟩ := hnext i
      have h : q.SameCycle (targetDart i) (targetDart (next i)) := by
        exact ⟨r, by rw [zpow_natCast]; exact hr⟩
      rw [Function.iterate_succ_apply]
      exact (Quotient.sound h).trans (ih (next i))

end BGW.RandomMaps
