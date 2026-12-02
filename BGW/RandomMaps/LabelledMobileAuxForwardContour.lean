/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.RandomMaps.LabelledMobileAuxForwardFaces
import all BGW.RandomMaps.LabelledMobileAuxForward
import all BGW.RandomMaps.LabelledMobileAuxBase
import all BGW.RandomMaps.LabelledMobileAuxContour
import all BGW.RandomMaps.LabelledMobileAuxInsertion
import all BGW.RandomMaps.LabelledMobileAuxFaces
import all BGW.RandomMaps.LabelledMobileAuxBlackVisits
import all BGW.RandomMaps.LabelledMobileAuxGapWalk
import all BGW.RandomMaps.LabelledMobileAuxContourOrder
import all BGW.RandomMaps.LabelledMobileAuxContourReturns
import all BGW.RandomMaps.LabelledMobileAuxGap
import all BGW.RandomMaps.LabelledMobileAuxContourEnumeration
import all BGW.RandomMaps.LabelledMobileAuxTurnOrder
import all BGW.RandomMaps.LabelledMobileAuxTurns
import all BGW.RandomMaps.LabelledMobileAuxInverseContour
import all BGW.RandomMaps.LabelledMobileAuxReconstruction
import all BGW.RandomMaps.LabelledMobileAuxInverseIncidence

/-!
# The contour of the inserted map

The white turn advances to the next visit at that white vertex. The black turn
inverts the previous-black-visit permutation. Their composition advances one
corner of the expanded contour.
-/

noncomputable section
namespace BGW.RandomMaps

private def whiteVisitPerm {n K : ℕ} (T : LabelledMobileCell n K) :
    Equiv.Perm (Fin (n - 1)) :=
  Equiv.ofBijective (nextWhiteVisit T) (nextWhiteVisit_bijective T)

private def blackVisitPerm {n K : ℕ} (T : LabelledMobileCell n K) :
    Equiv.Perm (Fin (n - 1)) :=
  (whiteVisitPerm T).trans (finRotate (n - 1)).symm

private theorem whiteVisitPerm_black_symm {n K : ℕ} (T : LabelledMobileCell n K)
    (i : Fin (n - 1)) : whiteVisitPerm T ((blackVisitPerm T).symm i) = finRotate (n - 1) i := by
  change whiteVisitPerm T ((whiteVisitPerm T).symm (finRotate (n - 1) i)) = _
  exact (whiteVisitPerm T).apply_symm_apply _

private theorem selectedTurn_reverse {D : Type*} {p : Equiv.Perm D} {keep : D → Bool} {a b : D}
    (h : SelectedTurn p keep a b) : SelectedTurn p.symm keep b a := by
  obtain ⟨l, hc, hl⟩ := h
  refine ⟨l.reverse, ?_, fun x hx => hl x (List.mem_reverse.mp hx)⟩
  have he : (a :: l ++ [b]).reverse = b :: l.reverse ++ [a] := by
    simp [List.reverse_cons, List.reverse_append]
  rw [← he, List.isChain_reverse]
  exact hc.imp (fun a b h => by rw [← h, Equiv.symm_apply_apply])

private theorem forwardWhiteTurn {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K)
    (ε : Bool) (i : Fin (n - 1)) :
    IncidenceTurn (bdgjsRawMap hn T ε) true (sourceDart i) (sourceDart (whiteVisitPerm T i)) := by
  let R := bdgjsRawMap hn T ε
  let j := nextWhiteVisit T i
  let l := cornerDarts T j
  let as := (((List.finRange (n - 1)).map (precedingCorner j)).filter
    (fun a => cellSuccessor T a == some j)).map targetDart
  have hl : l = as ++ [sourceDart j] := cornerDarts_eq T j
  have h₀ : l.IsChain (fun a b => R.rotation.vertex a = b) := by
    apply List.isChain_iff_getElem.mpr
    intro k hk
    have hlt : k < as.length := by
      rw [hl, List.length_append, List.length_singleton] at hk
      omega
    have he := congrArg (fun xs : List (Fin (2 * (n - 1))) => xs[k]?) hl
    rw [List.getElem?_eq_getElem (by omega : k < l.length), List.getElem?_append_left hlt,
      List.getElem?_eq_getElem hlt] at he
    have hmem : l[k]'(by omega) ∈ as := by rw [Option.some.inj he]; exact List.getElem_mem hlt
    obtain ⟨a, _, ha⟩ := List.mem_map.mp hmem
    have hs : cellSuccessor T a = some j := by
      have hm : targetDart a ∈ l := ha.symm ▸ List.getElem_mem (by omega : k < l.length)
      have hc := (mem_cornerDarts_iff T j (targetDart a)).mp hm
      rw [cellCorner_target] at hc
      exact hc
    have hmem' : l[k]'(by omega) ∈ cornerDarts T j := List.getElem_mem (by omega : k < l.length)
    change insertedCornerPermutation hn T (l[k]'(by omega)) = l[k + 1]
    rw [← ha, insertedCornerPermutation_withinCorner hn T a j hs, ha,
      cyclicListSuccessor_eq_formPerm _ (cornerDarts_nodup T j) _ hmem']
    exact List.formPerm_apply_lt_getElem l (cornerDarts_nodup T j) k hk
  change SelectedTurn R.rotation.vertex (isDescent R) (sourceDart i) (sourceDart j)
  refine ⟨as, ?_, ?_⟩
  · change (sourceDart i :: as ++ [sourceDart j]).IsChain (fun a b => R.rotation.vertex a = b)
    rw [show sourceDart i :: as ++ [sourceDart j] = sourceDart i :: l from
      congrArg (sourceDart i :: ·) hl.symm]
    apply h₀.cons
    intro b hb
    change l.head? = some b at hb
    have he : R.rotation.vertex (sourceDart i) = cornerHead T j :=
      insertedCornerPermutation_source hn T i
    rw [he, cornerHead]
    change (l.head?).getD (sourceDart j) = b
    rw [hb]
    rfl
  · intro a ha
    obtain ⟨i', _, rfl⟩ := List.mem_map.mp ha
    exact rawForward_isDescent_target hn T ε i'

private theorem forwardBlackTurn {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K)
    (ε : Bool) (i : Fin (n - 1)) :
    IncidenceTurn (bdgjsRawMap hn T ε) false (sourceDart i)
      (sourceDart ((blackVisitPerm T).symm i)) := by
  let R := bdgjsRawMap hn T ε
  let q := facePerm R.rotation
  let keep := fun e => !isDescent R e
  let j := (blackVisitPerm T).symm i
  have hj : previousBlackVisit T j = i := (blackVisitPerm T).apply_symm_apply i
  obtain ⟨k, hk, he, hprior⟩ := firstReturn_of_contourGap hn T (q := q) rfl
    (firstReturn_contourGap hn T) j
  rw [hj] at he
  have h : SelectedTurn q keep (targetDart j) (targetDart i) := by
    apply (selectedTurn_iff_powers q keep _ _).mpr
    refine ⟨k, hk, he, ?_⟩
    intro r hr hrk
    obtain ⟨a, ha | ha⟩ := source_or_target ((q ^ r) (targetDart j))
    · rw [ha]
      change (!isDescent (bdgjsRawMap hn T ε) (sourceDart a)) = false
      rw [rawForward_isDescent_source]
      rfl
    · exact (hprior r hr hrk a ha).elim
  change SelectedTurn q.symm keep (R.rotation.edge (sourceDart i))
    (R.rotation.edge (sourceDart j))
  rw [show R.rotation.edge (sourceDart i) = _ from paired_source i,
    show R.rotation.edge (sourceDart j) = _ from paired_source j]
  exact selectedTurn_reverse h

private def closedInverseDarts {m : ℕ} (R : RawOrientedPointedMap m) : List (Fin (2 * m)) :=
  (rawMobileData R).contourDarts ++ [rawRootSource R]

private theorem length_closedInverseDarts {m : ℕ} (R : RawOrientedPointedMap m) :
    (closedInverseDarts R).length = 2 * m + 1 := by
  simp only [closedInverseDarts, List.length_append, rawContourDarts_length, List.length_singleton]

private theorem closedInverseDarts_terminal {m : ℕ} (R : RawOrientedPointedMap m)
    (j : ℕ) (hj : j = 2 * m) :
    (closedInverseDarts R)[j]'(by rw [length_closedInverseDarts]; omega) = rawRootSource R := by
  have h : (closedInverseDarts R)[j]? = some (rawRootSource R) := by
    unfold closedInverseDarts
    rw [List.getElem?_append_right (by rw [rawContourDarts_length]; omega),
      show j - (rawMobileData R).contourDarts.length = 0 by rw [rawContourDarts_length]; omega]
    rfl
  rw [List.getElem?_eq_getElem (by rw [length_closedInverseDarts]; omega)] at h
  exact Option.some.inj h

private theorem closedInverseDarts_isDescent {m : ℕ} (R : RawOrientedPointedMap m)
    (i : ℕ) (hi : i < (closedInverseDarts R).length) :
    isDescent R (closedInverseDarts R)[i] = true := by
  have hmem : (closedInverseDarts R)[i] ∈ closedInverseDarts R := List.getElem_mem hi
  rcases List.mem_append.mp hmem with h | h
  · exact rawContourDarts_isDescent R m true true (rawRootSource R) (rawRootSource_isDescent R) _ h
  · rw [List.mem_singleton.mp h]
    exact rawRootSource_isDescent R

private theorem forwardContour_odd_of_even {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K)
    (ε : Bool) (i : Fin (n - 1)) :
    let R := bdgjsRawMap hn T ε
    (closedInverseDarts R)[2 * i.1]'(by rw [length_closedInverseDarts]; omega) = sourceDart i →
    (closedInverseDarts R)[2 * i.1 + 1]'(by rw [length_closedInverseDarts]; omega) =
      sourceDart ((blackVisitPerm T).symm i) := by
  intro R he
  let L := closedInverseDarts R
  let a := L[2 * i.1 + 1]'(by rw [length_closedInverseDarts]; omega)
  let b := sourceDart ((blackVisitPerm T).symm i)
  have ht := rawContourDarts_order R (2 * i.1) (by
    change 2 * i.1 + 1 < L.length
    rw [length_closedInverseDarts]
    omega)
  change IncidenceTurn R (2 * i.1 % 2 == 1)
    (L[2 * i.1]'(by rw [length_closedInverseDarts]; omega)) a at ht
  rw [he, Nat.mul_mod_right] at ht
  have hs := forwardBlackTurn hn T ε i
  let A := R.rotation.edge
  let keep := fun e => !isDescent R e
  have ha' : isDescent R a = true := closedInverseDarts_isDescent R _ _
  have hb' : isDescent R b = true := rawForward_isDescent_source hn T ε _
  have ha : keep (A a) = true := by
    change (!isDescent R (R.rotation.edge a)) = true
    rw [isDescent_edge, ha']
    rfl
  have hb : keep (A b) = true := by
    change (!isDescent R (R.rotation.edge b)) = true
    rw [isDescent_edge, hb']
    rfl
  exact A.injective (selectedTurn_unique ha hb ht hs)

private theorem forwardContour_even_next {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K)
    (ε : Bool) (i : Fin (n - 1)) :
    let R := bdgjsRawMap hn T ε
    (closedInverseDarts R)[2 * i.1]'(by rw [length_closedInverseDarts]; omega) = sourceDart i →
    (closedInverseDarts R)[2 * i.1 + 1 + 1]'(by rw [length_closedInverseDarts]; omega) =
      sourceDart (finRotate (n - 1) i) := by
  intro R he
  let L := closedInverseDarts R
  let a := L[2 * i.1 + 1 + 1]'(by rw [length_closedInverseDarts]; omega)
  let j := (blackVisitPerm T).symm i
  let b := sourceDart (whiteVisitPerm T j)
  have ht := rawContourDarts_order R (2 * i.1 + 1) (by
    change 2 * i.1 + 1 + 1 < L.length
    rw [length_closedInverseDarts]
    omega)
  change IncidenceTurn R ((2 * i.1 + 1) % 2 == 1) (L[2 * i.1 + 1]'(by
    rw [length_closedInverseDarts]; omega)) a at ht
  rw [forwardContour_odd_of_even hn T ε i he, show (2 * i.1 + 1) % 2 = 1 by omega] at ht
  have ha : isDescent R a = true := closedInverseDarts_isDescent R _ _
  have hb : isDescent R b = true := rawForward_isDescent_source hn T ε _
  have h : a = b := selectedTurn_unique ha hb ht (forwardWhiteTurn hn T ε j)
  change a = _
  rw [h, show b = sourceDart (finRotate (n - 1) i) from
    congrArg sourceDart (whiteVisitPerm_black_symm T i)]

private theorem rawRootSource_forward {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K)
    (ε : Bool) :
    rawRootSource (bdgjsRawMap hn T ε) = sourceDart (⟨0, by omega⟩ : Fin (n - 1)) := by
  unfold rawRootSource
  rw [rawRootSign_forward]
  cases ε
  · exact paired_target _
  · rfl

private theorem forwardContour_even {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K)
    (ε : Bool) (i : ℕ) (hi : i < n - 1) :
    (closedInverseDarts (bdgjsRawMap hn T ε))[2 * i]'(by rw [length_closedInverseDarts]; omega) =
      sourceDart ⟨i, hi⟩ := by
  let R := bdgjsRawMap hn T ε
  let L := closedInverseDarts R
  have hlen : L.length = 2 * (n - 1) + 1 := length_closedInverseDarts R
  induction i with
  | zero =>
    have hh := rawRootContour_head R hi
    have he : L[0]? = some (rawRootSource R) := by
      change (closedInverseDarts R)[0]? = _
      rw [closedInverseDarts, List.getElem?_append_left (by rw [rawContourDarts_length]; omega),
        ← List.head?_eq_getElem?, hh]
    have he' := (List.getElem?_eq_getElem (by omega : 0 < L.length)).symm.trans he
    exact (Option.some.inj he').trans (rawRootSource_forward hn T ε)
  | succ i ih =>
    let j : Fin (n - 1) := ⟨i, by omega⟩
    have hh := forwardContour_even_next hn T ε j (ih j.2)
    have hj : (finRotate (n - 1)) j = ⟨i + 1, hi⟩ := by
      have he := contourAdvance_succ j 0
      rw [contourAdvance_zero, Nat.zero_add] at he
      rw [he]
      apply Fin.ext
      change (i + 1) % (n - 1) = _
      exact Nat.mod_eq_of_lt hi
    rw [hj] at hh
    have he : 2 * (i + 1) = 2 * j.1 + 1 + 1 := by dsimp [j]; omega
    change L[2 * (i + 1)]'(by omega) = _
    rw [getElem_congr_idx he]
    exact hh

end BGW.RandomMaps
