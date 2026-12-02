/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxCore

/-!
# The rooted simple-boundary monogon

An explicit four-dart rotation system and its elementary combinatorial properties.
-/

noncomputable section

namespace BGW.RandomMaps

open Equiv Equiv.Perm

private def monogonEdge : Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3

private def monogonVertex : Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 0 2

private theorem monogon_connected : RotationConnected monogonEdge monogonVertex := by
  change ∀ d e : Fin 4, ∃ gs : List (Perm (Fin 4)),
    (∀ g ∈ gs, g = monogonEdge ∨ g = monogonEdge.symm ∨
      g = monogonVertex ∨ g = monogonVertex.symm) ∧
    gs.foldl (fun x g => g x) d = e
  intro d e
  fin_cases d <;> fin_cases e <;>
    first
    | exact ⟨[], by simp, rfl⟩
    | exact ⟨[monogonEdge], by simp, by decide⟩
    | exact ⟨[monogonVertex], by simp, by decide⟩
    | exact ⟨[monogonVertex, monogonVertex], by simp, by decide⟩
    | exact ⟨[monogonVertex, monogonEdge], by simp, by decide⟩
    | exact ⟨[monogonEdge, monogonVertex], by simp, by decide⟩
    | exact ⟨[monogonVertex, monogonVertex, monogonEdge], by simp, by decide⟩
    | exact ⟨[monogonEdge, monogonVertex, monogonVertex], by simp, by decide⟩

private theorem sameCycle_invariant {D ι : Type*} [Finite D]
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
        sameCycle_invariant f label hlabel hab)
      invFun := fun i => orbit f (representative i)
      left_inv := by
        intro q
        induction q using Quotient.inductionOn with
        | _ d => exact Quotient.sound (hrep d).symm
      right_inv := hround }
  simpa using Nat.card_congr e

private theorem monogon_vertex_card : Nat.card (OrbitClass monogonVertex) = 2 := by
  apply orbitCard_of_representatives _ (fun d : Fin 4 => if d = 3 then 1 else 0)
    (fun i : Fin 2 => if i = 1 then 3 else 0)
  · intro d
    fin_cases d <;> decide +revert
  · intro d
    fin_cases d <;>
      first
      | exact SameCycle.refl _ _
      | exact ⟨1, by decide⟩
      | exact ⟨2, by decide⟩
  · intro i
    fin_cases i <;> decide

private theorem monogon_face_card :
    Nat.card (OrbitClass (monogonEdge.trans monogonVertex)) = 2 := by
  apply orbitCard_of_representatives _ (fun d : Fin 4 => if d = 0 then 0 else 1)
    (fun i : Fin 2 => if i = 0 then 0 else 1)
  · intro d
    fin_cases d <;> decide +revert
  · intro d
    fin_cases d <;>
      first
      | exact SameCycle.refl _ _
      | exact ⟨1, by decide⟩
      | exact ⟨2, by decide⟩
  · intro i
    fin_cases i <;> decide

private def monogonMap : RawBoundaryMap 2 :=
  { rotation :=
      { edge := monogonEdge
        vertex := monogonVertex
        edge_involutive := by decide
        edge_fixedPointFree := by decide
        connected := monogon_connected
        genus_zero := by rw [monogon_vertex_card, monogon_face_card] }
    rootDart := 1 }

private theorem monogon_isExternal (d : Fin 4) : monogonMap.IsExternal d ↔ d = 0 := by
  change SameCycle (monogonEdge.trans monogonVertex) (monogonEdge 1) d ↔ _
  let label : Fin 4 → Bool := fun d => decide (d = 0)
  have hinv : ∀ d, label ((monogonEdge.trans monogonVertex) d) = label d := by decide
  constructor
  · intro hd
    have he := sameCycle_invariant _ label hinv hd
    have hr : label (monogonEdge 1) = true := by decide
    exact of_decide_eq_true (he.symm.trans hr)
  · rintro rfl
    exact SameCycle.refl _ _

private theorem monogon_perimeter : monogonMap.perimeter = 1 := by
  rw [RawBoundaryMap.perimeter, Nat.card_congr (Equiv.subtypeEquivRight monogon_isExternal)]
  exact Nat.card_unique

private theorem monogon_exterior_card : Nat.card monogonMap.ExteriorVertex = 1 := by
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨orbit monogonMap.rotation.vertex 0,
    ⟨0, (monogon_isExternal 0).mpr rfl, rfl⟩⟩, ?_⟩
  rintro ⟨v, d, hd, rfl⟩
  apply Subtype.ext
  have hzero : d = 0 := (monogon_isExternal d).mp hd
  subst d
  rfl

private theorem monogon_simple : monogonMap.IsSimpleBoundary := by
  rw [RawBoundaryMap.IsSimpleBoundary, monogon_exterior_card, monogon_perimeter]

private theorem monogon_innerVertexCount :
    (BoundaryMap.ofRaw monogonMap).innerVertexCount = 1 := by
  rw [BoundaryMap.innerVertexCount_ofRaw]
  have h := raw_natCard_vertex_eq_inner_add_exterior monogonMap
  rw [monogon_exterior_card] at h
  have hv : Nat.card (OrbitClass monogonMap.rotation.vertex) = 2 := monogon_vertex_card
  rw [hv] at h
  omega

private theorem monogon_internal_faceDegree (d : Fin 4) (hd : d ≠ 0) :
    monogonMap.rotation.faceDegree (orbit monogonMap.rotation.facePerm d) = 3 := by
  let E : {e : Fin 4 // orbit monogonMap.rotation.facePerm e =
      orbit monogonMap.rotation.facePerm d} ≃ {e : Fin 4 // e ≠ 0} :=
    Equiv.subtypeEquivRight (fun e => by
      constructor
      · intro h he
        subst e
        have hex : monogonMap.IsExternal d :=
          (monogonMap.orbit_eq_externalFace_iff d).mp h.symm
        exact hd ((monogon_isExternal d).mp hex)
      · intro he
        apply Quotient.sound
        change SameCycle (monogonEdge.trans monogonVertex) e d
        fin_cases e <;> fin_cases d <;> simp_all <;>
          first
          | exact SameCycle.refl _ _
          | exact ⟨1, by decide⟩
          | exact ⟨2, by decide⟩)
  let F : {e : Fin 4 // e ≠ 0} ≃ Fin 3 :=
    { toFun := fun e => if e.1 = 1 then 0 else if e.1 = 2 then 1 else 2
      invFun := fun i => if i = 0 then ⟨1, by decide⟩ else if i = 1 then ⟨2, by decide⟩
        else ⟨3, by decide⟩
      left_inv := by
        intro e
        fin_cases e <;> simp_all
      right_inv := by
        intro i
        fin_cases i <;> decide }
  exact (Nat.card_congr (E.trans F)).trans (by simp)

private theorem monogon_triangulation :
    (BoundaryMap.ofRaw monogonMap).IsTriangulation := by
  rw [BoundaryMap.isTriangulation_ofRaw]
  intro f hf
  induction f using Quotient.inductionOn with
  | _ d =>
    have hd : d ≠ 0 := by
      intro hd
      subst d
      apply hf
      rfl
    exact monogon_internal_faceDegree d hd

/-- The explicit simple-boundary filling of perimeter one. -/
private def monogonFilling : SimpleFilling 1 :=
  ⟨⟨2, BoundaryMap.ofRaw monogonMap⟩,
    BoundaryMap.isSimpleBoundary_ofRaw _ |>.mpr monogon_simple,
    BoundaryMap.perimeter_ofRaw _ |>.trans monogon_perimeter⟩

private theorem monogonFilling_triangulation : monogonFilling.1.2.IsTriangulation :=
  monogon_triangulation

private theorem monogonFilling_innerVertexCount :
    monogonFilling.1.2.innerVertexCount = 1 :=
  monogon_innerVertexCount

end BGW.RandomMaps
