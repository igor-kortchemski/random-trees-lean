/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.RandomMaps.LabelledMobileAuxInverseContour
import all BGW.RandomMaps.LabelledMobileAuxInverseCounts
import all BGW.RandomMaps.LabelledMobileAuxTreeTraversal
import all BGW.RandomMaps.LabelledMobileAuxReconstruction
import all BGW.RandomMaps.LabelledMobileAuxContourEnumeration
import all BGW.RandomMaps.LabelledMobileAuxForwardContour
import all BGW.RandomMaps.LabelledMobileAuxContourOrder
import all BGW.RandomMaps.LabelledMobileAuxTurnOrder
import all BGW.RandomMaps.LabelledMobileAuxInverseIncidence

/-!
# Incidence endpoints along the contour

A valid address identifies one vertex of the incidence graph. The dart of a
contour step identifies both endpoints at the consecutive contour positions.
-/

open BGW.PlaneTree

noncomputable section
namespace BGW.RandomMaps

private def inverseAddressEnd {m : ℕ} (R : RawOrientedPointedMap m) :
    ℕ → Bool → Bool → Fin (2 * m) → List ℕ → Option (InverseVertex R)
  | _, _, white, d, [] => some (inverseEnd R white d)
  | 0, _, _, _, _ :: _ => none
  | k + 1, root, white, d, i :: a =>
    ((rawMobileChildren R root white d)[i]?).bind (fun e =>
      inverseAddressEnd R k false (!white) e a)

private theorem inverseAddressEnd_vertices {m : ℕ} (R : RawOrientedPointedMap m)
    (k : ℕ) (root white : Bool) (d : Fin (2 * m)) :
    (rawMobileDataAux R k root white d).tree.vertices.map (inverseAddressEnd R k root white d) =
      (inverseTraversalVertices R k root white d).map some := by
  induction k generalizing root white d with
  | zero => simp [rawMobileDataAux, inverseTraversalVertices, inverseAddressEnd]
  | succ k ih =>
    let cs := rawMobileChildren R root white d
    let t (e : Fin (2 * m)) := (rawMobileDataAux R k false (!white) e).tree
    have hnode : (rawMobileDataAux R (k + 1) root white d).tree = node (cs.map t) := by
      simp only [rawMobileDataAux, List.map_map, Function.comp_def, cs, t]
    rw [hnode, vertices_node, inverseTraversalVertices, List.map_cons, List.map_cons,
      List.map_flatten, map_mapIdx_apply, List.map_flatMap]
    congr 1
    apply congrArg List.flatten
    apply List.ext_getElem (by simp [cs])
    intro i hi hj
    have hc : i < cs.length := by simpa only [List.length_mapIdx, List.length_map] using hi
    simp only [List.getElem_mapIdx, List.getElem_map, List.map_map, Function.comp_def]
    rw [← ih false (!white) (cs[i]'hc)]
    apply List.map_congr_left
    intro a _
    rw [inverseAddressEnd, List.getElem?_eq_getElem hc]
    rfl

private theorem inverseAddressEnd_inj {m : ℕ} (R : RawOrientedPointedMap m) :
    Set.InjOn (inverseAddressEnd R m true true (rawRootSource R))
      {a | (rawExpandedMobile R).IsVertex a} := by
  let t := rawExpandedMobile R
  let f := inverseAddressEnd R m true true (rawRootSource R)
  have hnodup : (t.vertices.map f).Nodup := by
    change ((rawMobileDataAux R m true true (rawRootSource R)).tree.vertices.map f).Nodup
    rw [inverseAddressEnd_vertices]
    exact (inverseTraversal_spec R m true true (rawRootSource R) (rawRootSource_isDescent R)).1.map
      (fun _ _ h => Option.some.inj h)
  intro a ha b hb hab
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((mem_vertices_iff t a).mpr ha)
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((mem_vertices_iff t b).mpr hb)
  let i' : Fin (t.vertices.map f).length := ⟨i, by simpa only [List.length_map] using hi⟩
  let j' : Fin (t.vertices.map f).length := ⟨j, by simpa only [List.length_map] using hj⟩
  have hij : (t.vertices.map f)[i'.1] = (t.vertices.map f)[j'.1] := by
    simp only [List.getElem_map, i', j']
    exact hab
  have h : i' = j' := (List.nodup_iff_injective_getElem.mp hnodup) hij
  have he : i = j := congrArg Fin.val h
  exact getElem_congr_idx he

private theorem inverseAddressEnd_trace {m : ℕ} (R : RawOrientedPointedMap m) (k : ℕ)
    (root white : Bool) (d : Fin (2 * m)) (hd : isDescent R d = true)
    (a : List ℕ) (e : Fin (2 * m)) (he : (a, e) ∈ inverseContourTrace R k root white d) :
    inverseAddressEnd R k root white d a = some (inverseEnd R (addressParity white a) e) := by
  induction k generalizing root white d a e with
  | zero =>
    simp only [inverseContourTrace, List.mem_singleton, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    cases white <;> rfl
  | succ k ih =>
    simp only [inverseContourTrace, List.mem_append, List.mem_flatten, List.mem_singleton,
      Prod.mk.injEq] at he
    rcases he with ⟨l, hl, he⟩ | ⟨rfl, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hl
      have hmem := List.getElem_mem hi
      have hs := ((rawMobileChildren_spec R root white d hd).2 _).mp hmem
      rcases List.mem_cons.mp he with he | he
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        have hw : addressParity white [] = white := by cases white <;> rfl
        rw [hw, hs.2.1]
        rfl
      · obtain ⟨⟨b, c⟩, hb, he⟩ := List.mem_map.mp he
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        rw [inverseAddressEnd, List.getElem?_eq_getElem hi, Option.bind_some, addressParity_cons]
        exact ih false (!white) _ hs.1 b c hb
    · cases white <;> rfl

private theorem closedInverseDarts_at_end {m : ℕ} (R : RawOrientedPointedMap m)
    (i : ℕ) (h : i < (closedInverseDarts R).length) :
    ∃ ha : i < (rawExpandedMobile R).vertexContour.length,
      inverseAddressEnd R m true true (rawRootSource R)
        ((rawExpandedMobile R).vertexContour[i]'ha) =
          some (inverseEnd R (i % 2 == 0) (closedInverseDarts R)[i]) := by
  let L := inverseContourTrace R m true true (rawRootSource R)
  let C := (rawExpandedMobile R).vertexContour
  let D := closedInverseDarts R
  have hC : L.map Prod.fst = C :=
    inverseContourTrace_addresses R m true true (rawRootSource R)
  have hD : L.map Prod.snd = D :=
    inverseContourTrace_darts R m true true (rawRootSource R)
  have hlen : L.length = D.length := by rw [← hD, List.length_map]
  have hi : i < L.length := by rw [hlen]; exact h
  have ha : i < C.length := by rw [← hC, List.length_map]; exact hi
  have hc : (L[i]'hi).1 = C[i]'ha := by
    have h := congrArg (fun l : List (List ℕ) => l[i]?) hC
    rw [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem ha] at h
    exact Option.some.inj h
  have hd : (L[i]'hi).2 = D[i]'h := by
    have h' := congrArg (fun l : List (Fin (2 * m)) => l[i]?) hD
    rw [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem h] at h'
    exact Option.some.inj h'
  refine ⟨ha, ?_⟩
  have hs := inverseAddressEnd_trace R m true true (rawRootSource R) (rawRootSource_isDescent R)
    (L[i]'hi).1 (L[i]'hi).2 (by
      have hmem : L[i] ∈ L := List.getElem_mem hi
      exact hmem)
  rw [hc, hd] at hs
  have hp : addressParity true (C[i]'ha) = (i % 2 == 0) := by
    unfold addressParity
    rw [vertexContour_parity (rawExpandedMobile R) i ha, ite_eq_left rfl]
  rw [hp] at hs
  exact hs

private theorem incidenceTurn_same_end {m : ℕ} (R : RawOrientedPointedMap m)
    (white : Bool) {a b : Fin (2 * m)} (ha : isDescent R a = true) (hb : isDescent R b = true)
    (h : IncidenceTurn R white a b) : inverseEnd R white a = inverseEnd R white b := by
  cases white
  · let q := facePerm R.rotation
    obtain ⟨k, _, hk, _⟩ := (selectedTurn_iff_powers q.symm _ _ _).mp h
    have hc := ((Equiv.Perm.SameCycle.refl q.symm (R.rotation.edge a)).pow_right (n := k))
    rw [hk] at hc
    change Sum.inr (inverseIncidenceBlack R (descentOf R a)) =
      Sum.inr (inverseIncidenceBlack R (descentOf R b))
    simp only [descentOf, dite_eq_left ha, dite_eq_left hb]
    exact congrArg Sum.inr (Quotient.sound hc.of_inv)
  · let q := R.rotation.vertex
    obtain ⟨k, _, hk, _⟩ := (selectedTurn_iff_powers q _ _ _).mp h
    have hc := ((Equiv.Perm.SameCycle.refl q a).pow_right (n := k))
    rw [hk] at hc
    change Sum.inl (inverseIncidenceWhite R (descentOf R a)) =
      Sum.inl (inverseIncidenceWhite R (descentOf R b))
    simp only [descentOf, dite_eq_left ha, dite_eq_left hb]
    exact congrArg Sum.inl (Subtype.ext (Quotient.sound hc))

private theorem closedInverseDarts_at_next_end {m : ℕ} (R : RawOrientedPointedMap m)
    (i : ℕ) (h : i + 1 < (closedInverseDarts R).length) :
    ∃ ha : i + 1 < (rawExpandedMobile R).vertexContour.length,
      inverseAddressEnd R m true true (rawRootSource R)
        ((rawExpandedMobile R).vertexContour[i + 1]'ha) =
          some (inverseEnd R (i % 2 == 1) ((closedInverseDarts R)[i]'(by omega))) := by
  obtain ⟨ha, hnext⟩ := closedInverseDarts_at_end R (i + 1) h
  refine ⟨ha, ?_⟩
  rw [hnext]
  have hp : ((i + 1) % 2 == 0) = (i % 2 == 1) := by
    rcases (show i % 2 = 0 ∨ i % 2 = 1 by omega) with he | he
    · rw [he, show (i + 1) % 2 = 1 by omega]
      rfl
    · rw [he, show (i + 1) % 2 = 0 by omega]
      rfl
  rw [hp]
  exact congrArg some (incidenceTurn_same_end R _ (closedInverseDarts_isDescent R i (by omega))
    (closedInverseDarts_isDescent R (i + 1) h) (rawContourDarts_order R i h)).symm

end BGW.RandomMaps
