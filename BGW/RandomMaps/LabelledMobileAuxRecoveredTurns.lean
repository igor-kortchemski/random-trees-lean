/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.RandomMaps.LabelledMobileAuxContourEndpoints
import all BGW.RandomMaps.LabelledMobileAuxForwardContour
import all BGW.RandomMaps.LabelledMobileAuxContourOrder
import all BGW.RandomMaps.LabelledMobileAuxContourEnumeration
import all BGW.RandomMaps.LabelledMobileAuxTreeTraversal
import all BGW.RandomMaps.LabelledMobileAuxBlackVisits
import all BGW.RandomMaps.LabelledMobileAuxBase
import all BGW.RandomMaps.LabelledMobileAuxContour
import all BGW.RandomMaps.LabelledMobileAuxFaces
import all BGW.RandomMaps.LabelledMobileAuxReconstruction
import all BGW.RandomMaps.LabelledMobileAuxInverseContour
import all BGW.RandomMaps.LabelledMobileAuxTurnOrder
import all BGW.RandomMaps.LabelledMobileAuxContourReturns
import all BGW.RandomMaps.LabelledMobileAuxGap

/-!
# First returns from the recovered tree

The odd contour dart has the black endpoint of the preceding white visit and the
white endpoint of the following visit. These endpoints determine its incidence.
-/

open BGW.PlaneTree
open BGW.Multitype.TwoType (jsExpandEven size_jsExpandEven)

noncomputable section
namespace BGW.RandomMaps

private theorem closedInverseDarts_even {m : ℕ} (R : RawOrientedPointedMap m) (i : Fin m) :
    (closedInverseDarts R)[2 * i.1]'(by rw [length_closedInverseDarts]; omega) =
      (rawContourDescentEquiv R i).1 := by
  unfold closedInverseDarts
  rw [List.getElem_append_left (by rw [rawContourDarts_length]; omega)]
  rfl

private theorem finRotate_val_contour {m : ℕ} (i : Fin m) :
    (finRotate m i).1 = (i.1 + 1) % m := by
  have h := contourAdvance_succ i 0
  rw [contourAdvance_zero, Nat.zero_add] at h
  exact congrArg Fin.val h

private theorem closedInverseDarts_next_even {m : ℕ} (R : RawOrientedPointedMap m) (i : Fin m) :
    (closedInverseDarts R)[2 * i.1 + 1 + 1]'(by rw [length_closedInverseDarts]; omega) =
      (rawContourDescentEquiv R (finRotate m i)).1 := by
  by_cases hi : i.1 + 1 < m
  · have he : 2 * i.1 + 1 + 1 = 2 * (finRotate m i).1 := by
      rw [finRotate_val_contour, Nat.mod_eq_of_lt hi]
      omega
    rw [getElem_congr_idx he]
    exact closedInverseDarts_even R _
  · have hval : i.1 + 1 = m := by omega
    have hnext : finRotate m i = ⟨0, i.pos⟩ := Fin.ext (by
      rw [finRotate_val_contour, hval, Nat.mod_self])
    rw [hnext, ← closedInverseDarts_even]
    let L := closedInverseDarts R
    have hleft := closedInverseDarts_terminal R (2 * i.1 + 1 + 1) (by omega)
    have hhead := rawRootContour_head R i.pos
    rw [List.head?_eq_getElem?] at hhead
    rw [hleft]
    change rawRootSource R = L[0]'(by rw [length_closedInverseDarts]; omega)
    have hzero : L[0]? = some (rawRootSource R) := by
      change (closedInverseDarts R)[0]? = _
      rw [closedInverseDarts, List.getElem?_append_left (by rw [rawContourDarts_length]; omega)]
      exact hhead
    rw [List.getElem?_eq_getElem (by rw [length_closedInverseDarts]; omega : 0 < L.length)] at hzero
    exact (Option.some.inj hzero).symm

private theorem expandedContour_nextWhite_address {n K : ℕ} (T : LabelledMobileCell n K)
    (i : Fin (n - 1)) :
    (jsExpandEven T.1.tree).vertexContour[2 * i.1 + 1 + 1]'(by
      rw [length_vertexContour, size_jsExpandEven, T.2.1]; omega) =
      cellWhiteAddress T (finRotate (n - 1) i) := by
  let C := (jsExpandEven T.1.tree).vertexContour
  have hC : C.length = 2 * (n - 1) + 1 := by
    rw [length_vertexContour, size_jsExpandEven, T.2.1]
  by_cases hi : i.1 + 1 < n - 1
  · have he : 2 * i.1 + 1 + 1 = 2 * (finRotate (n - 1) i).1 := by
      rw [finRotate_val_contour, Nat.mod_eq_of_lt hi]
      omega
    exact getElem_congr_idx he
  · have hv : i.1 + 1 = n - 1 := by omega
    have hl := getLast?_vertexContour (jsExpandEven T.1.tree)
    have hh := head?_vertexContour (jsExpandEven T.1.tree)
    change C.getLast? = some [] at hl
    change C.head? = some [] at hh
    have hnext : (finRotate (n - 1) i).1 = 0 := by
      rw [finRotate_val_contour, hv, Nat.mod_self]
    rw [List.getLast?_eq_getElem?, hC,
      show 2 * (n - 1) + 1 - 1 = 2 * i.1 + 1 + 1 by omega,
      List.getElem?_eq_getElem (by omega)] at hl
    rw [List.head?_eq_getElem?, ← show 2 * (finRotate (n - 1) i).1 = 0 by rw [hnext],
      List.getElem?_eq_getElem (by omega)] at hh
    exact Option.some.inj (hl.trans hh.symm)

private theorem recoveredContour_odd {n K : ℕ} (T : LabelledMobileCell n K)
    (R : RawOrientedPointedMap (n - 1)) (hTree : rawExpandedMobile R = jsExpandEven T.1.tree)
    (i : Fin (n - 1)) :
    (closedInverseDarts R)[2 * i.1 + 1]'(by rw [length_closedInverseDarts]; omega) =
      (rawContourDescentEquiv R ((blackVisitPerm T).symm i)).1 := by
  let j := (blackVisitPerm T).symm i
  let L := closedInverseDarts R
  let a := L[2 * i.1 + 1]'(by rw [length_closedInverseDarts]; omega)
  let b := (rawContourDescentEquiv R j).1
  let F := inverseAddressEnd R (n - 1) true true (rawRootSource R)
  let C := (jsExpandEven T.1.tree).vertexContour
  let D := (rawExpandedMobile R).vertexContour
  have hL : L.length = 2 * (n - 1) + 1 := length_closedInverseDarts R
  have hC : C.length = 2 * (n - 1) + 1 := by
    rw [length_vertexContour, size_jsExpandEven, T.2.1]
  have hCD : D = C := congrArg PlaneTree.vertexContour hTree
  have hCk (k : ℕ) (hk : k < D.length) (hk' : k < C.length) : D[k] = C[k] :=
    List.getElem_of_eq hCD hk
  have hβ : previousBlackVisit T j = i := (blackVisitPerm T).apply_symm_apply i
  have hblack : cellBlackAddress T i = cellBlackAddress T j := by
    rw [← hβ]
    exact congrArg (fun v : ExpandedBlackVertex (jsExpandEven T.1.tree) => v.1.1)
      (previousBlackVisit_preserves T j)
  have hwhite : cellWhiteAddress T (finRotate (n - 1) i) = cellWhiteAddress T j := by
    rw [← whiteVisitPerm_black_symm T i]
    exact congrArg (fun v : ExpandedWhiteVertex (jsExpandEven T.1.tree) => v.1.1)
      ((cellWhiteCorner_eq_iff T _ _).mpr (nextWhiteVisit_preserves T j))
  obtain ⟨h₁, ha₁⟩ := closedInverseDarts_at_end R (2 * i.1 + 1) (by
    change 2 * i.1 + 1 < L.length
    omega)
  obtain ⟨h₂, ha₂⟩ := closedInverseDarts_at_next_end R (2 * i.1 + 1) (by
    change 2 * i.1 + 1 + 1 < L.length
    omega)
  obtain ⟨h₃, hb₁⟩ := closedInverseDarts_at_next_end R (2 * j.1) (by
    change 2 * j.1 + 1 < L.length
    omega)
  obtain ⟨h₄, hb₂⟩ := closedInverseDarts_at_end R (2 * j.1) (by
    change 2 * j.1 < L.length
    omega)
  change F D[2 * i.1 + 1] = some (inverseEnd R ((2 * i.1 + 1) % 2 == 0) a) at ha₁
  change F D[2 * i.1 + 1 + 1] = some (inverseEnd R ((2 * i.1 + 1) % 2 == 1) a) at ha₂
  change F D[2 * j.1 + 1] = some (inverseEnd R (2 * j.1 % 2 == 1) L[2 * j.1]) at hb₁
  change F D[2 * j.1] = some (inverseEnd R (2 * j.1 % 2 == 0) L[2 * j.1]) at hb₂
  rw [hCk _ h₁ (by omega), show (2 * i.1 + 1) % 2 = 1 by omega] at ha₁
  rw [hCk _ h₂ (by omega), expandedContour_nextWhite_address T i,
    show (2 * i.1 + 1) % 2 = 1 by omega] at ha₂
  rw [hCk _ h₃ (by omega), closedInverseDarts_even R, Nat.mul_mod_right] at hb₁
  rw [hCk _ h₄ (by omega), closedInverseDarts_even R, Nat.mul_mod_right] at hb₂
  change F (cellBlackAddress T i) = some (inverseEnd R false a) at ha₁
  change F (cellWhiteAddress T (finRotate (n - 1) i)) = some (inverseEnd R true a) at ha₂
  change F (cellBlackAddress T j) = some (inverseEnd R false b) at hb₁
  change F (cellWhiteAddress T j) = some (inverseEnd R true b) at hb₂
  rw [hblack] at ha₁
  rw [hwhite] at ha₂
  have hda : isDescent R a = true := closedInverseDarts_isDescent R _ _
  have hdb : isDescent R b = true := (rawContourDescentEquiv R j).2
  exact inverseEnd_eq_both R true hda hdb (Option.some.inj (ha₂.symm.trans hb₂))
    (Option.some.inj (ha₁.symm.trans hb₁))

private theorem recoveredBlackTurn {n K : ℕ} (T : LabelledMobileCell n K)
    (R : RawOrientedPointedMap (n - 1)) (hTree : rawExpandedMobile R = jsExpandEven T.1.tree)
    (i : Fin (n - 1)) :
    IncidenceTurn R false (rawContourDescentEquiv R i).1
      (rawContourDescentEquiv R ((blackVisitPerm T).symm i)).1 := by
  have h := rawContourDarts_order R (2 * i.1) (by
    change 2 * i.1 + 1 < (closedInverseDarts R).length
    rw [length_closedInverseDarts]
    omega)
  have hlen := length_closedInverseDarts R
  change IncidenceTurn R (2 * i.1 % 2 == 1) ((closedInverseDarts R)[2 * i.1]'(by omega))
    ((closedInverseDarts R)[2 * i.1 + 1]'(by omega)) at h
  rw [closedInverseDarts_even R, recoveredContour_odd T R hTree i, Nat.mul_mod_right] at h
  exact h

private theorem recoveredWhiteTurn {n K : ℕ} (T : LabelledMobileCell n K)
    (R : RawOrientedPointedMap (n - 1)) (hTree : rawExpandedMobile R = jsExpandEven T.1.tree)
    (i : Fin (n - 1)) :
    IncidenceTurn R true (rawContourDescentEquiv R i).1
      (rawContourDescentEquiv R (whiteVisitPerm T i)).1 := by
  let j := blackVisitPerm T i
  have h := rawContourDarts_order R (2 * j.1 + 1) (by
    change 2 * j.1 + 1 + 1 < (closedInverseDarts R).length
    rw [length_closedInverseDarts]
    omega)
  have hlen := length_closedInverseDarts R
  change IncidenceTurn R ((2 * j.1 + 1) % 2 == 1) ((closedInverseDarts R)[2 * j.1 + 1]'(by omega))
    ((closedInverseDarts R)[2 * j.1 + 1 + 1]'(by omega)) at h
  rw [recoveredContour_odd T R hTree j, closedInverseDarts_next_even,
    show (2 * j.1 + 1) % 2 = 1 by omega, ← whiteVisitPerm_black_symm T j,
    show (blackVisitPerm T).symm j = i from (blackVisitPerm T).symm_apply_apply i] at h
  exact h

end BGW.RandomMaps
