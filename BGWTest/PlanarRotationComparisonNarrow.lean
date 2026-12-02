/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.RandomMaps.PlanarRotationComparison
import BGW.RandomMaps.Scoop

/-!
# Narrow checks for planar rotation comparison

The finite examples use explicit representatives for vertex and face orbits. They exercise the
equivalence of encodings, reflection and quotient injectivity, the right-root convention, an
asymmetric three-edge map, and a non-bipartite loop–isthmus map.
-/

noncomputable section

namespace BGW.RandomMaps.PlanarRotationComparisonNarrow

open Equiv Equiv.Perm

private theorem eq_of_sameCycle_of_invariant {D ι : Type*} [Finite D]
    (f : Perm D) (c : D → ι) (hc : ∀ d, c (f d) = c d) {a b : D}
    (hab : f.SameCycle a b) : c a = c b := by
  obtain ⟨n, hn⟩ := hab.exists_nat_pow_eq
  have hp (n : ℕ) : c ((f ^ n) a) = c a := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', mul_apply, hc]
      exact ih
  rw [← hn, hp]

private theorem orbitCard_of_representatives {D : Type*} [Finite D] (f : Perm D) {k : ℕ}
    (label : D → Fin k) (representative : Fin k → D)
    (hlabel : ∀ d, label (f d) = label d)
    (hrep : ∀ d, f.SameCycle d (representative (label d)))
    (hround : ∀ i, label (representative i) = i) : Nat.card (OrbitClass f) = k := by
  let e : OrbitClass f ≃ Fin k :=
    { toFun := Quotient.lift label (fun _ _ hab =>
        eq_of_sameCycle_of_invariant f label hlabel hab)
      invFun := fun i => orbit f (representative i)
      left_inv := by
        intro q
        induction q using Quotient.inductionOn with
        | _ d =>
          simp only [orbit_eq_mk]
          exact Quotient.sound (hrep d).symm
      right_inv := by
        intro i
        simp only [orbit_eq_mk]
        exact hround i }
  calc
    Nat.card (OrbitClass f) = Nat.card (Fin k) := Nat.card_congr e
    _ = k := by simp

private def singleEdge : Perm (Fin 2) := Equiv.swap 0 1

private def singleColour : Fin 2 → Bool := fun d => d == 1

private theorem single_connected : RotationConnected singleEdge 1 := by
  apply (rotationConnected_iff _ _).mpr
  intro d e
  fin_cases d <;> fin_cases e <;>
    first
    | exact ⟨[], by simp, by decide⟩
    | exact ⟨[singleEdge], by simp, by decide⟩

private theorem single_vertex_card : Nat.card (OrbitClass (1 : Perm (Fin 2))) = 2 := by
  apply orbitCard_of_representatives _ id id
  · intro d
    simp
  · intro d
    rfl
  · intro i
    rfl

private theorem single_face_card : Nat.card (OrbitClass (singleEdge.trans 1)) = 1 := by
  apply orbitCard_of_representatives _ (fun _ : Fin 2 => (0 : Fin 1)) (fun _ => 0)
  · intro d
    rfl
  · intro d
    fin_cases d <;>
      first
      | exact SameCycle.refl _ _
      | exact ⟨1, by decide⟩
  · intro i
    fin_cases i
    rfl

private def singlePlanar : PlanarRotationSystem 1 where
  edge := singleEdge
  vertex := 1
  edge_involutive := by decide
  edge_fixedPointFree := by decide
  connected := single_connected
  genus_zero := by rw [single_vertex_card, single_face_card]

private theorem singlePlanar_isBipartite : singlePlanar.IsBipartite :=
  ⟨singleColour, by decide, by decide⟩

private def singlePlanarSubtype : {R : PlanarRotationSystem 1 // R.IsBipartite} :=
  ⟨singlePlanar, singlePlanar_isBipartite⟩

private def singleRotation : BDGJSRotationSystem 1 :=
  bipartitePlanarRotationEquiv 1 singlePlanarSubtype

private def singleRaw (root : Fin 2) : RawOrientedRootedMap 1 := ⟨singleRotation, root⟩

private theorem singleRotation_edge : singleRotation.edge = singleEdge := by
  change (bipartitePlanarRotationEquiv 1 singlePlanarSubtype).edge = singleEdge
  rw [bipartitePlanarRotationEquiv_apply_edge]
  rfl

private theorem singleRotation_vertex : singleRotation.vertex = 1 := by
  change (bipartitePlanarRotationEquiv 1 singlePlanarSubtype).vertex = 1
  rw [bipartitePlanarRotationEquiv_apply_vertex]
  rfl

private theorem single_facePerm_def : facePerm singleRotation = singlePlanar.facePerm := by
  change facePerm (bipartitePlanarRotationEquiv 1 singlePlanarSubtype) = _
  exact bipartitePlanarRotationEquiv_facePerm singlePlanarSubtype

example : facePerm singleRotation 0 = 1 := by
  rw [single_facePerm_def]
  decide

example : singleRotation.toPlanar.facePerm 0 = 1 := by
  rw [BDGJSRotationSystem.toPlanar_facePerm, single_facePerm_def]
  decide

example : facePerm (bipartitePlanarRotationEquiv 1 singlePlanarSubtype) 0 = 1 := by
  rw [bipartitePlanarRotationEquiv_facePerm]
  change singlePlanar.facePerm 0 = 1
  decide

example : (singleRaw 0).toBoundary.IsExternal 1 := by
  rw [RawOrientedRootedMap.toBoundary_isExternal_iff]
  simp only [singleRaw, singleRotation_edge]
  have hroot : singleEdge 0 = 1 := by decide
  rw [hroot]


example : singleRotation.toPlanar.facePerm = facePerm singleRotation :=
  BDGJSRotationSystem.toPlanar_facePerm singleRotation

example : (bipartitePlanarRotationEquiv 1 singlePlanarSubtype).edge = singleEdge := by
  rw [bipartitePlanarRotationEquiv_apply_edge]
  rfl

example : (bipartitePlanarRotationEquiv 1 singlePlanarSubtype).vertex = 1 := by
  rw [bipartitePlanarRotationEquiv_apply_vertex]
  rfl

example : ((bipartitePlanarRotationEquiv 1).symm singleRotation).1 =
    singleRotation.toPlanar := by
  rw [bipartitePlanarRotationEquiv_symm_apply_val]

example : singleRotation.toPlanar.IsBipartite :=
  BDGJSRotationSystem.isBipartite_toPlanar singleRotation

example : singleColour 0 = false ∧ singleColour 1 = true := by decide

example : Nat.card (OrbitClass singleRotation.vertex) +
    Nat.card (OrbitClass (singleRotation.edge.trans singleRotation.vertex)) = 1 + 2 :=
  singleRotation.genus_zero

private theorem single_rootedIso_self :
    RawOrientedRootedMapIso (singleRaw 0) (singleRaw 0) := by
  apply OrientedRootedBipartiteMap.rawOrientedRootedMapIso_iff.mpr
  exact ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, rfl⟩

private theorem single_rootedIso_swap :
    RawOrientedRootedMapIso (singleRaw 0) (singleRaw 1) := by
  apply OrientedRootedBipartiteMap.rawOrientedRootedMapIso_iff.mpr
  refine ⟨Equiv.swap 0 1, ?_, ?_, by decide⟩
  · simp only [singleRaw, singleRotation_edge]
    decide
  · simp only [singleRaw, singleRotation_vertex]
    decide

example : RawBoundaryMapIso (singleRaw 0).toBoundary (singleRaw 0).toBoundary :=
  rawBoundaryMapIso_toBoundary_iff.mpr single_rootedIso_self

example : RawBoundaryMapIso (singleRaw 0).toBoundary (singleRaw 1).toBoundary :=
  rawBoundaryMapIso_toBoundary_iff.mpr single_rootedIso_swap

example : OrientedRootedBipartiteMap.ofRaw (singleRaw 0) =
    OrientedRootedBipartiteMap.ofRaw (singleRaw 1) := by
  apply OrientedRootedBipartiteMap.toBoundaryMap_injective
  simp only [OrientedRootedBipartiteMap.toBoundaryMap_ofRaw]
  exact BoundaryMap.ofRaw_eq_iff.mpr
    (rawBoundaryMapIso_toBoundary_iff.mpr single_rootedIso_swap)

private def threeEdge : Perm (Fin 6) :=
  Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 4 5

private def threeVertexFun : Fin 6 → Fin 6 := fun d =>
  if d = 0 then 2 else if d = 1 then 3 else if d = 2 then 4 else if d = 3 then 1 else
    if d = 4 then 0 else 5

private def threeVertex : Perm (Fin 6) := Equiv.ofBijective threeVertexFun (by decide)

private def threeColour : Fin 6 → Bool := fun d => d.val % 2 == 1

private def threePath : Fin 6 → Fin 6 → List (Perm (Fin 6))
  | 0, 0 => []
  | 0, 1 => [threeEdge]
  | 0, 2 => [threeVertex]
  | 0, 3 => [threeEdge, threeVertex]
  | 0, 4 => [threeVertex, threeVertex]
  | 0, 5 => [threeVertex, threeVertex, threeEdge]
  | 1, 0 => [threeEdge]
  | 1, 1 => []
  | 1, 2 => [threeEdge, threeVertex]
  | 1, 3 => [threeVertex]
  | 1, 4 => [threeEdge, threeVertex, threeVertex]
  | 1, 5 => [threeEdge, threeVertex, threeVertex, threeEdge]
  | 2, 0 => [threeVertex, threeVertex]
  | 2, 1 => [threeEdge, threeVertex]
  | 2, 2 => []
  | 2, 3 => [threeEdge]
  | 2, 4 => [threeVertex]
  | 2, 5 => [threeVertex, threeEdge]
  | 3, 0 => [threeVertex, threeEdge]
  | 3, 1 => [threeVertex]
  | 3, 2 => [threeEdge]
  | 3, 3 => []
  | 3, 4 => [threeEdge, threeVertex]
  | 3, 5 => [threeEdge, threeVertex, threeEdge]
  | 4, 0 => [threeVertex]
  | 4, 1 => [threeVertex, threeEdge]
  | 4, 2 => [threeVertex, threeVertex]
  | 4, 3 => [threeVertex, threeEdge, threeVertex]
  | 4, 4 => []
  | 4, 5 => [threeEdge]
  | 5, 0 => [threeEdge, threeVertex]
  | 5, 1 => [threeEdge, threeVertex, threeEdge]
  | 5, 2 => [threeEdge, threeVertex, threeVertex]
  | 5, 3 => [threeEdge, threeVertex, threeEdge, threeVertex]
  | 5, 4 => [threeEdge]
  | 5, 5 => []
  | _, _ => []

private theorem three_connected : RotationConnected threeEdge threeVertex := by
  apply (rotationConnected_iff _ _).mpr
  intro d e
  refine ⟨threePath d e, ?_, ?_⟩
  · fin_cases d <;> fin_cases e <;> simp [threePath]
  · fin_cases d <;> fin_cases e <;> simp [threePath, threeVertex, threeVertexFun] <;> decide

private theorem three_vertex_card : Nat.card (OrbitClass threeVertex) = 3 := by
  apply orbitCard_of_representatives _
    (fun d : Fin 6 => if d = 5 then 2 else if d = 1 ∨ d = 3 then 1 else 0)
    (fun i : Fin 3 => if i = 1 then 1 else if i = 2 then 5 else 0)
  · intro d
    fin_cases d <;> decide
  · intro d
    fin_cases d <;>
      first
      | exact SameCycle.refl _ _
      | exact ⟨1, by decide⟩
      | exact ⟨2, by decide⟩
  · intro i
    fin_cases i <;> decide

private theorem three_face_card : Nat.card (OrbitClass (threeEdge.trans threeVertex)) = 2 := by
  apply orbitCard_of_representatives _
    (fun d : Fin 6 => if d = 1 ∨ d = 2 then 1 else 0)
    (fun i : Fin 2 => if i = 0 then 0 else 1)
  · intro d
    fin_cases d <;> decide
  · intro d
    fin_cases d <;>
      first
      | exact SameCycle.refl _ _
      | exact ⟨1, by decide⟩
      | exact ⟨2, by decide⟩
      | exact ⟨3, by decide⟩
  · intro i
    fin_cases i <;> decide

private def threePlanar : PlanarRotationSystem 3 where
  edge := threeEdge
  vertex := threeVertex
  edge_involutive := by decide
  edge_fixedPointFree := by decide
  connected := three_connected
  genus_zero := by rw [three_vertex_card, three_face_card]

private theorem threePlanar_isBipartite : threePlanar.IsBipartite :=
  ⟨threeColour, by decide, by decide⟩

private def threePlanarSubtype : {R : PlanarRotationSystem 3 // R.IsBipartite} :=
  ⟨threePlanar, threePlanar_isBipartite⟩

private def threeRotation : BDGJSRotationSystem 3 :=
  bipartitePlanarRotationEquiv 3 threePlanarSubtype

private theorem threeRotation_edge : threeRotation.edge = threeEdge := by
  change (bipartitePlanarRotationEquiv 3 threePlanarSubtype).edge = threeEdge
  rw [bipartitePlanarRotationEquiv_apply_edge]
  rfl

private theorem threeRotation_vertex : threeRotation.vertex = threeVertex := by
  change (bipartitePlanarRotationEquiv 3 threePlanarSubtype).vertex = threeVertex
  rw [bipartitePlanarRotationEquiv_apply_vertex]
  rfl

private def threeRaw (root : Fin 6) : RawOrientedRootedMap 3 := ⟨threeRotation, root⟩

private theorem three_facePerm_def : facePerm threeRotation = threePlanar.facePerm := by
  change facePerm (bipartitePlanarRotationEquiv 3 threePlanarSubtype) = _
  exact bipartitePlanarRotationEquiv_facePerm threePlanarSubtype

example : facePerm (bipartitePlanarRotationEquiv 3 threePlanarSubtype) 3 = 4 := by
  rw [bipartitePlanarRotationEquiv_facePerm]
  change threePlanar.facePerm 3 = 4
  decide

example : (threeRaw 0).toBoundary.IsExternal 2 := by
  rw [RawOrientedRootedMap.toBoundary_isExternal_iff]
  simp only [threeRaw, threeRotation_edge]
  have hroot : threeEdge 0 = 1 := by decide
  rw [hroot, three_facePerm_def]
  exact ⟨1, by decide⟩

example : ¬(threeRaw 0).toBoundary.IsExternal 0 := by
  rw [RawOrientedRootedMap.toBoundary_isExternal_iff]
  simp only [threeRaw, threeRotation_edge]
  have hroot : threeEdge 0 = 1 := by decide
  rw [hroot, three_facePerm_def]
  intro h
  have hc : (1 : Fin 2) = 0 := eq_of_sameCycle_of_invariant threePlanar.facePerm
    (fun d : Fin 6 => if d = 1 ∨ d = 2 then 1 else 0)
    (by intro d; fin_cases d <;> decide) h
  exact (by decide : (1 : Fin 2) ≠ 0) hc

private theorem three_roots_not_iso :
    ¬RawOrientedRootedMapIso (threeRaw 0) (threeRaw 1) := by
  intro h
  obtain ⟨e, _hα, hσ, hr⟩ :=
    OrientedRootedBipartiteMap.rawOrientedRootedMapIso_iff.mp h
  change e 0 = 1 at hr
  simp only [threeRaw, threeRotation_vertex] at hσ
  have h02 : e 2 = 3 := by
    simpa [threeVertex, threeVertexFun, hr] using hσ 0
  have h24 : e 4 = 1 := by
    simpa [threeVertex, threeVertexFun, h02] using hσ 2
  have h40 : e 0 = 3 := by
    simpa [threeVertex, threeVertexFun, h24] using hσ 4
  rw [hr] at h40
  norm_num at h40

private theorem three_boundary_not_iso :
    ¬RawBoundaryMapIso (threeRaw 0).toBoundary (threeRaw 1).toBoundary := by
  intro h
  exact three_roots_not_iso (rawBoundaryMapIso_toBoundary_iff.mp h)

example : BoundaryMap.ofRaw (threeRaw 0).toBoundary ≠
    BoundaryMap.ofRaw (threeRaw 1).toBoundary := by
  intro h
  exact three_boundary_not_iso (BoundaryMap.ofRaw_eq_iff.mp h)

private def loopIsthmusEdge : Perm (Fin 6) :=
  Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 4 5

private def loopIsthmusVertexPerm : Perm (Fin 6) :=
  Equiv.swap 0 4 * Equiv.swap 0 1 * Equiv.swap 0 2

private theorem loopIsthmus_connected :
    RotationConnected loopIsthmusEdge loopIsthmusVertexPerm := by
  apply (rotationConnected_iff _ _).mpr
  intro d e
  fin_cases d <;> fin_cases e <;>
    first
    | exact ⟨[], by simp, by decide⟩
    | exact ⟨[loopIsthmusEdge], by simp, by decide⟩
    | exact ⟨[loopIsthmusVertexPerm], by simp, by decide⟩
    | exact ⟨[loopIsthmusVertexPerm, loopIsthmusVertexPerm], by simp, by decide⟩
    | exact ⟨[loopIsthmusVertexPerm, loopIsthmusVertexPerm, loopIsthmusVertexPerm],
        by simp, by decide⟩
    | exact ⟨[loopIsthmusEdge, loopIsthmusVertexPerm], by simp, by decide⟩
    | exact ⟨[loopIsthmusEdge, loopIsthmusVertexPerm, loopIsthmusVertexPerm],
        by simp, by decide⟩
    | exact ⟨[loopIsthmusEdge, loopIsthmusVertexPerm, loopIsthmusVertexPerm,
        loopIsthmusVertexPerm], by simp, by decide⟩
    | exact ⟨[loopIsthmusVertexPerm, loopIsthmusEdge], by simp, by decide⟩
    | exact ⟨[loopIsthmusVertexPerm, loopIsthmusVertexPerm, loopIsthmusEdge],
        by simp, by decide⟩
    | exact ⟨[loopIsthmusVertexPerm, loopIsthmusVertexPerm, loopIsthmusVertexPerm,
        loopIsthmusEdge], by simp, by decide⟩
    | exact ⟨[loopIsthmusEdge, loopIsthmusVertexPerm, loopIsthmusVertexPerm,
        loopIsthmusEdge], by simp, by decide⟩

private theorem loopIsthmus_vertex_card :
    Nat.card (OrbitClass loopIsthmusVertexPerm) = 3 := by
  apply orbitCard_of_representatives _
    (fun d : Fin 6 => if d = 3 then 1 else if d = 5 then 2 else 0)
    (fun i : Fin 3 => if i = 1 then 3 else if i = 2 then 5 else 0)
  · intro d
    fin_cases d <;> decide
  · intro d
    fin_cases d <;>
      first
      | exact SameCycle.refl _ _
      | exact ⟨1, by decide⟩
      | exact ⟨2, by decide⟩
      | exact ⟨3, by decide⟩
  · intro i
    fin_cases i <;> decide

private theorem loopIsthmus_face_card :
    Nat.card (OrbitClass (loopIsthmusEdge.trans loopIsthmusVertexPerm)) = 2 := by
  apply orbitCard_of_representatives _
    (fun d : Fin 6 => if d = 0 ∨ d = 4 ∨ d = 5 then 0 else 1)
    (fun i : Fin 2 => if i = 0 then 0 else 1)
  · intro d
    fin_cases d <;> decide
  · intro d
    fin_cases d <;>
      first
      | exact SameCycle.refl _ _
      | exact ⟨1, by decide⟩
      | exact ⟨2, by decide⟩
  · intro i
    fin_cases i <;> decide

private def loopIsthmusMap : RawBoundaryMap 3 :=
  ⟨⟨loopIsthmusEdge, loopIsthmusVertexPerm, by decide, by decide, loopIsthmus_connected,
    by rw [loopIsthmus_vertex_card, loopIsthmus_face_card]⟩, 4⟩

example : ¬loopIsthmusMap.rotation.IsBipartite := by
  rintro ⟨c, hα, hσ⟩
  have h02 := hσ 0
  change c (loopIsthmusVertexPerm 0) = c 0 at h02
  have hv0 : loopIsthmusVertexPerm 0 = 2 := by decide
  rw [hv0] at h02
  have h21 := hσ 2
  change c (loopIsthmusVertexPerm 2) = c 2 at h21
  have hv2 : loopIsthmusVertexPerm 2 = 1 := by decide
  rw [hv2] at h21
  have h01 : c 0 = c 1 := h02.symm.trans h21.symm
  have hcomp := hα 0
  change c (loopIsthmusEdge 0) = !c 0 at hcomp
  have he0 : loopIsthmusEdge 0 = 1 := by decide
  rw [he0] at hcomp
  have hself : c 0 = !c 0 := h01.trans hcomp
  cases h : c 0 <;> simp [h] at hself

end BGW.RandomMaps.PlanarRotationComparisonNarrow
