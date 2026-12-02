/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.RandomMaps.LabelledMobile
import BGW.RandomMaps.Scoop
import BGW.RandomMaps.ScoopAuxSplitBase
import all BGW.RandomMaps.LabelledMobileAuxBase

/-! # Pinched path through the labelled-mobile rotation-system adapter -/

noncomputable section

namespace BGW.RandomMaps.ScoopLabelledMobileNarrow

open Equiv Equiv.Perm

private def pinchedEdge : Perm (Fin 4) :=
  Equiv.swap 0 1 * Equiv.swap 2 3

private def pinchedVertexPerm : Perm (Fin 4) := Equiv.swap 1 2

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

private theorem pinched_connected : RotationConnected pinchedEdge pinchedVertexPerm := by
  apply (rotationConnected_iff _ _).mpr
  intro d e
  fin_cases d <;> fin_cases e <;>
    first
    | exact ⟨[], by simp, by decide⟩
    | exact ⟨[pinchedEdge], by simp, by decide⟩
    | exact ⟨[pinchedVertexPerm], by simp, by decide⟩
    | exact ⟨[pinchedEdge, pinchedVertexPerm], by simp, by decide⟩
    | exact ⟨[pinchedVertexPerm, pinchedEdge], by simp, by decide⟩
    | exact ⟨[pinchedEdge, pinchedVertexPerm, pinchedEdge], by simp, by decide⟩

private theorem pinched_vertex_card : Nat.card (OrbitClass pinchedVertexPerm) = 3 := by
  apply orbitCard_of_representatives _
    (fun d : Fin 4 => if d = 0 then 0 else if d = 3 then 2 else 1)
    (fun i : Fin 3 => if i = 0 then 0 else if i = 2 then 3 else 1)
  · intro d
    fin_cases d <;> decide
  · intro d
    fin_cases d <;>
      first
      | exact SameCycle.refl _ _
      | exact ⟨1, by decide⟩
  · intro i
    fin_cases i <;> decide

private theorem pinched_face_card :
    Nat.card (OrbitClass (pinchedEdge.trans pinchedVertexPerm)) = 1 := by
  apply orbitCard_of_representatives _ (fun _ : Fin 4 => (0 : Fin 1)) (fun _ => 0)
  · intro d
    rfl
  · intro d
    fin_cases d <;>
      first
      | exact SameCycle.refl _ _
      | exact ⟨1, by decide⟩
      | exact ⟨2, by decide⟩
      | exact ⟨3, by decide⟩
  · intro i
    fin_cases i
    rfl

private def pinchedRotation : BDGJSRotationSystem 2 where
  edge := pinchedEdge
  vertex := pinchedVertexPerm
  edge_involutive := by decide
  edge_fixedPointFree := by decide
  bipartite := ⟨fun d => decide (d = 1 ∨ d = 2), by decide⟩
  connected := pinched_connected
  genus_zero := by rw [pinched_vertex_card, pinched_face_card]

private def pinchedPath : RawBoundaryMap 2 :=
  ⟨pinchedRotation.toPlanar, 0⟩

private theorem sameCycle_pinchedFace (d e : Fin 4) :
    (facePerm pinchedRotation).SameCycle d e := by
  change SameCycle (pinchedEdge.trans pinchedVertexPerm) d e
  fin_cases d <;> fin_cases e <;> first
    | exact SameCycle.refl _ _
    | exact ⟨1, by decide⟩
    | exact ⟨2, by decide⟩
    | exact ⟨3, by decide⟩

private theorem pinched_face_orbit_card :
    Nat.card {d // orbit (facePerm pinchedRotation) d =
      orbit (facePerm pinchedRotation) (pinchedRotation.edge 0)} = 4 := by
  let e : {d // orbit (facePerm pinchedRotation) d =
      orbit (facePerm pinchedRotation) (pinchedRotation.edge 0)} ≃ Fin 4 :=
    { toFun := Subtype.val
      invFun := fun d => ⟨d, Quotient.sound (sameCycle_pinchedFace _ _)⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e]
  simp

private theorem pinched_perimeter_eq_faceDegree : pinchedPath.perimeter =
    BGW.RandomMaps.faceDegree
      (orbit (facePerm pinchedRotation) (pinchedRotation.edge 0)) := by
  rw [pinchedPath.perimeter_eq_faceDegree, PlanarRotationSystem.faceDegree,
    BGW.RandomMaps.faceDegree_eq_natCard_orbit]
  have hface : pinchedPath.externalFace =
      orbit pinchedPath.rotation.facePerm (pinchedRotation.edge 0) := by
    apply Quotient.sound
    rw [show pinchedPath.rotation.facePerm = facePerm pinchedRotation from
      pinchedRotation.toPlanar_facePerm]
    exact sameCycle_pinchedFace _ _
  rw [hface, show pinchedPath.rotation.facePerm = facePerm pinchedRotation from
    pinchedRotation.toPlanar_facePerm]

example : pinchedPath.perimeter = 4 := by
  rw [pinched_perimeter_eq_faceDegree, BGW.RandomMaps.faceDegree_eq_natCard_orbit]
  exact pinched_face_orbit_card

end BGW.RandomMaps.ScoopLabelledMobileNarrow

end
