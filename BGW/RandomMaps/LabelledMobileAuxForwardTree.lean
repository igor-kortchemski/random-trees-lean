/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.RandomMaps.LabelledMobileAuxContourRecognition
import all BGW.RandomMaps.LabelledMobileAuxContourEndpoints
import all BGW.RandomMaps.LabelledMobileAuxForwardContour
import all BGW.RandomMaps.LabelledMobileAuxForwardFaces
import all BGW.RandomMaps.LabelledMobileAuxTreeTraversal
import all BGW.RandomMaps.LabelledMobileAuxBlackVisits
import all BGW.RandomMaps.LabelledMobileAuxForward
import all BGW.RandomMaps.LabelledMobileAuxReconstruction
import all BGW.RandomMaps.LabelledMobileAuxGapWalk
import all BGW.RandomMaps.LabelledMobileAuxInverseIncidence
import all BGW.RandomMaps.LabelledMobileAuxInsertion
import all BGW.RandomMaps.LabelledMobileAuxFaces
import all BGW.RandomMaps.LabelledMobileAuxContour
import all BGW.RandomMaps.LabelledMobileAuxBase

/-!
# Comparing the forward and inverse contour trees

On the inserted map, the endpoints of a contour incidence identify the corresponding
white and black vertices of the original expanded tree.
-/

open BGW.PlaneTree
open BGW.Multitype.TwoType (jsExpandEven size_jsExpandEven)

noncomputable section
namespace BGW.RandomMaps

private theorem forwardWhiteEnd_eq_iff {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (ε : Bool) (i j : Fin (n - 1)) :
    inverseEnd (bdgjsRawMap hn T ε) true (sourceDart i) =
      inverseEnd (bdgjsRawMap hn T ε) true (sourceDart j) ↔
      cellWhiteAddress T i = cellWhiteAddress T j := by
  let R := bdgjsRawMap hn T ε
  let G : OrbitClass R.rotation.vertex ≃ Option (LeafVertex T.1.tree) := insertedOrbitEquiv hn T
  have hG (i : Fin (n - 1)) : G (orbit R.rotation.vertex (sourceDart i)) =
      some (whiteContourLeaf T.1 (cellSource T i)) := by
    change cellDartVertex T (sourceDart i) = _
    rw [cellDartVertex, cellCorner_source]
    rfl
  simp only [inverseEnd, ite_true, descentOf, dite_eq_left (rawForward_isDescent_source hn T ε _),
    Sum.inl.injEq, Subtype.ext_iff]
  change orbit R.rotation.vertex (sourceDart i) = orbit R.rotation.vertex (sourceDart j) ↔ _
  rw [← G.injective.eq_iff, hG, hG, Option.some.injEq, ← cellWhiteCorner_eq_iff]
  constructor
  · exact congrArg (fun w : ExpandedWhiteVertex (jsExpandEven T.1.tree) => w.1.1)
  · intro h
    exact Subtype.ext (Subtype.ext h)

private theorem forwardBlackEnd_eq_iff {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (ε : Bool) (i j : Fin (n - 1)) :
    inverseEnd (bdgjsRawMap hn T ε) false (sourceDart i) =
      inverseEnd (bdgjsRawMap hn T ε) false (sourceDart j) ↔
      cellBlackAddress T i = cellBlackAddress T j := by
  let R := bdgjsRawMap hn T ε
  let q := facePerm R.rotation
  simp only [inverseEnd, Bool.false_eq_true, ite_false, descentOf,
    dite_eq_left (rawForward_isDescent_source hn T ε _), Sum.inr.injEq]
  change orbit q (R.rotation.edge (sourceDart i)) =
    orbit q (R.rotation.edge (sourceDart j)) ↔ _
  rw [show R.rotation.edge (sourceDart i) = _ from paired_source i,
    show R.rotation.edge (sourceDart j) = _ from paired_source j,
    face_orbit_iff_iterate_of_firstReturn q (previousBlackVisit T)
      (firstReturn_of_contourGap hn T rfl (firstReturn_contourGap hn T)) i j,
    previousBlackVisit_orbits hn T]
  constructor
  · exact congrArg (fun b : ExpandedBlackVertex (jsExpandEven T.1.tree) => b.1.1)
  · intro h
    exact Subtype.ext (Subtype.ext h)

private def forwardAddressEnd {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K) (ε : Bool)
    (a : List ℕ) : Option (InverseVertex (bdgjsRawMap hn T ε)) := by
  classical
  exact if h : ∃ i, cellWhiteAddress T i = a then
    some (inverseEnd (bdgjsRawMap hn T ε) true (sourceDart (Classical.choose h)))
  else if h : ∃ i, cellBlackAddress T i = a then
    some (inverseEnd (bdgjsRawMap hn T ε) false (sourceDart (Classical.choose h)))
  else none

private theorem forwardAddressEnd_white {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (ε : Bool) (i : Fin (n - 1)) :
    forwardAddressEnd hn T ε (cellWhiteAddress T i) =
      some (inverseEnd (bdgjsRawMap hn T ε) true (sourceDart i)) := by
  have h : ∃ j, cellWhiteAddress T j = cellWhiteAddress T i := ⟨i, rfl⟩
  rw [forwardAddressEnd, dite_eq_left h]
  exact congrArg some ((forwardWhiteEnd_eq_iff hn T ε _ _).mpr (Classical.choose_spec h))

private theorem forwardAddressEnd_black {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (ε : Bool) (i : Fin (n - 1)) :
    forwardAddressEnd hn T ε (cellBlackAddress T i) =
      some (inverseEnd (bdgjsRawMap hn T ε) false (sourceDart i)) := by
  have hW : ¬ ∃ j, cellWhiteAddress T j = cellBlackAddress T i := by
    rintro ⟨j, hj⟩
    exact cellBlackAddress_ne_white T i j hj.symm
  have hB : ∃ j, cellBlackAddress T j = cellBlackAddress T i := ⟨i, rfl⟩
  rw [forwardAddressEnd, dite_eq_right hW, dite_eq_left hB]
  exact congrArg some ((forwardBlackEnd_eq_iff hn T ε _ _).mpr (Classical.choose_spec hB))

private theorem forwardAddressEnd_inj {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K)
    (ε : Bool) :
    Set.InjOn (forwardAddressEnd hn T ε) {a | (jsExpandEven T.1.tree).IsVertex a} := by
  classical
  let C := jsExpandEven T.1.tree
  have hcover (a : List ℕ) (ha : C.IsVertex a) :
      (∃ i, cellWhiteAddress T i = a) ∨ ∃ i, cellBlackAddress T i = a := by
    by_cases h : Even a.length
    · let w : ExpandedWhiteVertex C := ⟨⟨a, ha⟩, h⟩
      obtain ⟨j, hj⟩ := whiteContourLeaf_surjective T.1 (by have := T.2.1; omega)
        (expandedLeafEquiv T.1.tree w)
      let i := Fin.cast (congrArg (fun n : ℕ => n - 1) T.2.1) j
      have hi : expandedLeafEquiv T.1.tree (cellWhiteCorner T i) =
          expandedLeafEquiv T.1.tree w := hj
      exact Or.inl ⟨i, congrArg (fun v : ExpandedWhiteVertex C => v.1.1)
        ((expandedLeafEquiv T.1.tree).injective hi)⟩
    · let b : ExpandedBlackVertex C := ⟨⟨a, ha⟩, h⟩
      obtain ⟨i, hi⟩ := expandedBlackCorner_surjective T b
      exact Or.inr ⟨i, congrArg (fun v : ExpandedBlackVertex C => v.1.1) hi⟩
  intro a ha b hb h
  rcases hcover a ha with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases hcover b hb with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [forwardAddressEnd_white, forwardAddressEnd_white, Option.some.injEq,
      forwardWhiteEnd_eq_iff] at h
    exact h
  · rw [forwardAddressEnd_white, forwardAddressEnd_black, Option.some.injEq] at h
    cases h
  · rw [forwardAddressEnd_black, forwardAddressEnd_white, Option.some.injEq] at h
    cases h
  · rw [forwardAddressEnd_black, forwardAddressEnd_black, Option.some.injEq,
      forwardBlackEnd_eq_iff] at h
    exact h

private theorem expandedTree_forward {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K)
    (ε : Bool) : rawExpandedMobile (bdgjsRawMap hn T ε) = jsExpandEven T.1.tree := by
  let R := bdgjsRawMap hn T ε
  let F := inverseAddressEnd R (n - 1) true true (rawRootSource R)
  let G := forwardAddressEnd hn T ε
  let C := (jsExpandEven T.1.tree).vertexContour
  let D := (rawExpandedMobile R).vertexContour
  let L := closedInverseDarts R
  have hC : C.length = 2 * (n - 1) + 1 := by
    rw [length_vertexContour, size_jsExpandEven, T.2.1]
  have hD : D.length = 2 * (n - 1) + 1 := by
    rw [length_vertexContour, rawExpandedMobile_size_of_incidence]
    omega
  have hL : L.length = 2 * (n - 1) + 1 := length_closedInverseDarts R
  apply tree_eq_of_injective_contour_labels _ _ F G (inverseAddressEnd_inj R)
    (forwardAddressEnd_inj hn T ε)
  change D.map F = C.map G
  apply List.ext_getElem (by simp only [List.length_map, hC, hD])
  intro k hk hk'
  have hi : k < L.length := by simpa only [List.length_map, hD, hL] using hk
  obtain ⟨hdk, ht⟩ := closedInverseDarts_at_end R k hi
  simp only [List.getElem_map]
  change F (D[k]'hdk) = G (C[k]'(by simpa only [List.length_map] using hk'))
  change F (D[k]'hdk) = some (inverseEnd R (k % 2 == 0) L[k]) at ht
  rw [ht]
  have hCases : k = 2 * (n - 1) ∨ (k < 2 * (n - 1) ∧ (k % 2 = 0 ∨ k % 2 = 1)) := by omega
  rcases hCases with h | ⟨h, hmod | hmod⟩
  · let i : Fin (n - 1) := ⟨0, by omega⟩
    have hroot : C[k]? = some [] := by
      have he : C.getLast? = some [] := getLast?_vertexContour _
      rw [List.getLast?_eq_getElem?, hC, show 2 * (n - 1) + 1 - 1 = k by omega] at he
      exact he
    have hzero : some (cellWhiteAddress T i) = some [] := by
      have he : C.head? = some [] := head?_vertexContour _
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega : 0 < C.length)] at he
      exact he
    have hck : C[k]'(by omega) = cellWhiteAddress T i := by
      rw [List.getElem?_eq_getElem (by omega : k < C.length)] at hroot
      exact Option.some.inj (hroot.trans hzero.symm)
    have hLk : L[k]'hi = sourceDart i :=
      (closedInverseDarts_terminal R k h).trans (rawRootSource_forward hn T ε)
    rw [hck, hLk, show k % 2 = 0 by omega]
    exact (forwardAddressEnd_white hn T ε i).symm
  · let i : Fin (n - 1) := ⟨k / 2, by omega⟩
    have he : k = 2 * i.1 := by dsimp [i]; omega
    have hck : C[k]'(by omega) = cellWhiteAddress T i := getElem_congr_idx he
    have hlk : L[k]'hi = sourceDart i := by
      rw [getElem_congr_idx he]
      exact forwardContour_even hn T ε i.1 i.2
    rw [hck, hlk, hmod]
    exact (forwardAddressEnd_white hn T ε i).symm
  · let i : Fin (n - 1) := ⟨k / 2, by omega⟩
    let j := (blackVisitPerm T).symm i
    have he : k = 2 * i.1 + 1 := by dsimp [i]; omega
    have hbj : previousBlackVisit T j = i := (blackVisitPerm T).apply_symm_apply i
    have hB : cellBlackAddress T i = cellBlackAddress T j := by
      rw [← hbj]
      exact congrArg (fun v : ExpandedBlackVertex (jsExpandEven T.1.tree) => v.1.1)
        (previousBlackVisit_preserves T j)
    have hck : C[k]'(by omega) = cellBlackAddress T i := getElem_congr_idx he
    have hlk : L[k]'hi = sourceDart j := by
      rw [getElem_congr_idx he]
      exact forwardContour_odd_of_even hn T ε i (forwardContour_even hn T ε i.1 i.2)
    rw [hck, hB, hlk, hmod]
    exact (forwardAddressEnd_black hn T ε j).symm

end BGW.RandomMaps
