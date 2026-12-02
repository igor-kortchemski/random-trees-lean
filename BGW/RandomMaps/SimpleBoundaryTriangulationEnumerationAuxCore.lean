/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.RandomMaps.ScoopAuxGlueCounting
import all BGW.RandomMaps.ScoopAuxSplitFill

/-!
# Raw-map support for simple-boundary triangulation enumeration

Private Euler and finiteness calculations on rooted rotation-system representatives.
-/

noncomputable section

namespace BGW.RandomMaps

private theorem raw_natCard_vertex_eq_inner_add_exterior {m : ℕ} (R : RawBoundaryMap m) :
    Nat.card (OrbitClass R.rotation.vertex) =
      R.innerVertexCount + Nat.card R.ExteriorVertex :=
  R.natCard_vertex_eq_inner_add_exterior

private theorem raw_edgeCount_simpleTriangulation {m : ℕ} (R : RawBoundaryMap m)
    (hSimple : R.IsSimpleBoundary) (htri : R.IsTriangulation) :
    3 * R.innerVertexCount + 2 * R.perimeter = m + 3 := by
  classical
  let _ := Fintype.ofFinite (OrbitClass R.rotation.facePerm)
  let _ := Classical.decEq (OrbitClass R.rotation.facePerm)
  have hV := R.natCard_vertex_eq_inner_add_exterior
  rw [hSimple] at hV
  have hg := R.rotation.genus_zero
  change Nat.card (OrbitClass R.rotation.vertex) +
    Nat.card (OrbitClass R.rotation.facePerm) = m + 2 at hg
  rw [hV] at hg
  have hsum := R.finsum_faceDegree
  rw [finsum_eq_sum_of_fintype] at hsum
  let s := (Finset.univ : Finset (OrbitClass R.rotation.facePerm)).erase R.externalFace
  have hs : ∑ f ∈ s, R.rotation.faceDegree f = 3 * s.card := by
    calc
      _ = ∑ _f ∈ s, 3 := by
        apply Finset.sum_congr rfl
        intro f hf
        exact htri f (Finset.mem_erase.mp hf).1
      _ = _ := by simp [Nat.mul_comm]
  have hsplit : (∑ f ∈ s, R.rotation.faceDegree f) +
      R.rotation.faceDegree R.externalFace = 2 * m := by
    simpa only [s] using (Finset.sum_erase_add _ _
      (Finset.mem_univ R.externalFace)).trans hsum
  have hext : R.rotation.faceDegree R.externalFace = R.perimeter :=
    R.perimeter_eq_faceDegree.symm
  have hcard : s.card = Nat.card (OrbitClass R.rotation.facePerm) - 1 := by
    simp only [s, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Nat.card_eq_fintype_card]
  rw [hs, hext, hcard] at hsplit
  let _ : Nonempty (OrbitClass R.rotation.facePerm) := ⟨R.externalFace⟩
  have hF : 0 < Nat.card (OrbitClass R.rotation.facePerm) := Nat.card_pos
  have hp : 0 < R.perimeter := R.perimeter_pos
  omega


private theorem boundaryMap_edgeCount_simpleTriangulation {m : ℕ} (M : BoundaryMap m)
    (hSimple : M.IsSimpleBoundary) (htri : M.IsTriangulation) :
    3 * M.innerVertexCount + 2 * M.perimeter = m + 3 := by
  obtain ⟨R, rfl⟩ := BoundaryMap.ofRaw_surjective M
  rw [BoundaryMap.isSimpleBoundary_ofRaw, BoundaryMap.isTriangulation_ofRaw] at *
  simpa only [BoundaryMap.innerVertexCount_ofRaw, BoundaryMap.perimeter_ofRaw] using
    raw_edgeCount_simpleTriangulation R hSimple htri

private theorem finite_planarRotationSystem (m : ℕ) : Finite (PlanarRotationSystem m) := by
  exact Finite.of_injective (fun R => (R.edge, R.vertex)) (by
    intro R S h
    have he := congrArg Prod.fst h
    have hv := congrArg Prod.snd h
    cases R
    cases S
    cases he
    cases hv
    rfl)

private theorem finite_rawBoundaryMap (m : ℕ) : Finite (RawBoundaryMap m) := by
  let _ := finite_planarRotationSystem m
  exact Finite.of_injective (fun R => (R.rotation, R.rootDart)) (by
    intro R S h
    have hr := congrArg Prod.fst h
    have hd := congrArg Prod.snd h
    cases R
    cases S
    cases hr
    cases hd
    rfl)

private theorem finite_boundaryMap (m : ℕ) : Finite (BoundaryMap m) := by
  let _ := finite_rawBoundaryMap m
  exact Quotient.finite _

end BGW.RandomMaps
