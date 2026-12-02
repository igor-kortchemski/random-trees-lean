/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.RandomMaps.Scoop
import BGW.RandomMaps.ScoopAuxSplit
import all BGW.RandomMaps.ScoopAuxSplitTree
import all BGW.RandomMaps.ScoopAuxSplitFill
import BGW.Tree.Decode

/-!
# Private implementation diagnostics for the scoop decomposition

These checks use private contour and filling definitions. Public fixtures are checked in
`BGWTest.ScoopNarrow` and `BGWTest.ScoopGlueNarrow`.
-/

noncomputable section

namespace BGW.RandomMaps.ScoopNarrowInternals

open Equiv Equiv.Perm

private def pinchedEdge : Perm (Fin 4) :=
  Equiv.swap 0 1 * Equiv.swap 2 3

private def pinchedVertexPerm : Perm (Fin 4) := Equiv.swap 1 2

private def loopIsthmusEdge : Perm (Fin 6) :=
  Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 4 5

private def loopIsthmusVertexPerm : Perm (Fin 6) :=
  Equiv.swap 0 4 * Equiv.swap 0 1 * Equiv.swap 0 2

private def torusEdge : Perm (Fin 4) := pinchedEdge

private def torusVertexPerm : Perm (Fin 4) :=
  Equiv.swap 0 3 * Equiv.swap 0 1 * Equiv.swap 0 2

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

private theorem torus_connected : RotationConnected torusEdge torusVertexPerm := by
  apply (rotationConnected_iff _ _).mpr
  intro d e
  fin_cases d <;> fin_cases e <;>
    first
    | exact ⟨[], by simp, by decide⟩
    | exact ⟨[torusVertexPerm], by simp, by decide⟩
    | exact ⟨[torusVertexPerm, torusVertexPerm], by simp, by decide⟩
    | exact ⟨[torusVertexPerm, torusVertexPerm, torusVertexPerm], by simp, by decide⟩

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

private theorem single_vertex_card : Nat.card (OrbitClass (1 : Perm (Fin 2))) = 2 := by
  apply orbitCard_of_representatives _ id id
  · intro d
    rfl
  · intro d
    simp
  · intro i
    rfl

private theorem single_face_card :
    Nat.card (OrbitClass ((Equiv.swap 0 1).trans (1 : Perm (Fin 2)))) = 1 := by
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

private def fixture {m : ℕ} (α σ : Perm (Fin (2 * m))) (root : Fin (2 * m))
    (hinv : ∀ d, α (α d) = d) (hfix : ∀ d, α d ≠ d)
    (hconn : RotationConnected α σ)
    (heuler : Nat.card (OrbitClass σ) + Nat.card (OrbitClass (α.trans σ)) = m + 2) :
    RawBoundaryMap m :=
  ⟨⟨α, σ, hinv, hfix, hconn, heuler⟩, root⟩

private def pinchedPath : RawBoundaryMap 2 :=
  fixture pinchedEdge pinchedVertexPerm 0 (by decide) (by decide) pinched_connected
    (by rw [pinched_vertex_card, pinched_face_card])
private def singleEdgeMap : RawBoundaryMap 1 :=
  fixture (Equiv.swap 0 1) 1 0 (by decide) (by decide) (by
    apply (rotationConnected_iff _ _).mpr
    intro d e
    fin_cases d <;> fin_cases e <;>
      first
      | exact ⟨[], by simp, by decide⟩
      | exact ⟨[Equiv.swap 0 1], by simp, by decide⟩)
    (by rw [single_vertex_card, single_face_card])
private def loopIsthmusMap : RawBoundaryMap 3 :=
  fixture loopIsthmusEdge loopIsthmusVertexPerm 4 (by decide) (by decide) loopIsthmus_connected
    (by rw [loopIsthmus_vertex_card, loopIsthmus_face_card])


private theorem perimeter_of_all_external {m : ℕ} (R : RawBoundaryMap m)
    (h : ∀ d, R.IsExternal d) : R.perimeter = 2 * m := by
  let e : R.ExternalDart ≃ Fin (2 * m) :=
    { toFun := Subtype.val
      invFun := fun d => ⟨d, h d⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => rfl }
  rw [RawBoundaryMap.perimeter, Nat.card_congr e]
  simp

private theorem exterior_card_of_all_external {m : ℕ} (R : RawBoundaryMap m)
    (h : ∀ d, R.IsExternal d) :
    Nat.card R.ExteriorVertex = Nat.card (OrbitClass R.rotation.vertex) := by
  have hsurj : Function.Surjective (Subtype.val : R.ExteriorVertex → _) := by
    intro q
    induction q using Quotient.inductionOn with
    | _ d => exact ⟨⟨_, d, h d, (orbit_eq_mk _ _).trans rfl⟩, rfl⟩
  exact Nat.card_congr (Equiv.ofBijective Subtype.val ⟨Subtype.val_injective, hsurj⟩)

private theorem pinched_all_external (d : Fin 4) : pinchedPath.IsExternal d := by
  change SameCycle (pinchedEdge.trans pinchedVertexPerm) (pinchedEdge 0) d
  fin_cases d <;> first
    | exact SameCycle.refl _ _
    | exact ⟨1, by decide⟩
    | exact ⟨2, by decide⟩
    | exact ⟨3, by decide⟩

private theorem pinched_perimeter : pinchedPath.perimeter = 4 :=
  perimeter_of_all_external _ pinched_all_external
private theorem pinched_exterior_card : Nat.card pinchedPath.ExteriorVertex = 3 :=
  (exterior_card_of_all_external _ pinched_all_external).trans pinched_vertex_card

private theorem pinched_scoopPerm (d : pinchedPath.ExternalDart) :
    (pinchedPath.scoopPerm d).1 = pinchedPath.rotation.edge d.1 := by
  rw [pinchedPath.scoopPerm_apply]
  exact pinchedPath.scoopFacePerm_of_isExternal_edge d.2 (pinched_all_external _)

private theorem pinched_components : Nat.card pinchedPath.Component = 2 := by
  have h := pinchedPath.natCard_component_add_natCard_exteriorVertex
  rw [pinched_exterior_card, pinched_perimeter] at h
  omega

private theorem single_all_external (d : Fin 2) : singleEdgeMap.IsExternal d := by
  change SameCycle ((Equiv.swap 0 1 : Perm (Fin 2)).trans (1 : Perm (Fin 2))) 1 d
  fin_cases d
  · exact ⟨1, by decide⟩
  · exact SameCycle.refl _ _

private theorem single_perimeter : singleEdgeMap.perimeter = 2 :=
  perimeter_of_all_external _ single_all_external
private theorem single_exterior_card : Nat.card singleEdgeMap.ExteriorVertex = 2 :=
  (exterior_card_of_all_external _ single_all_external).trans single_vertex_card

private theorem single_components : Nat.card singleEdgeMap.Component = 1 := by
  have h := singleEdgeMap.natCard_component_add_natCard_exteriorVertex
  rw [single_exterior_card, single_perimeter] at h
  omega

private theorem loopIsthmus_isExternal (d : Fin 6) :
    loopIsthmusMap.IsExternal d ↔ d = 0 ∨ d = 4 ∨ d = 5 := by
  change SameCycle (loopIsthmusEdge.trans loopIsthmusVertexPerm) (loopIsthmusEdge 4) d ↔ _
  let label : Fin 6 → Bool := fun d => decide (d = 0 ∨ d = 4 ∨ d = 5)
  have hinv : ∀ d, label ((loopIsthmusEdge.trans loopIsthmusVertexPerm) d) = label d := by decide
  constructor
  · intro hd
    have he := eq_of_sameCycle_of_invariant _ label hinv hd
    have hr : label (loopIsthmusEdge 4) = true := by decide
    exact of_decide_eq_true (he.symm.trans hr)
  · rintro (rfl | rfl | rfl)
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact SameCycle.refl _ _

private theorem loopIsthmus_perimeter : loopIsthmusMap.perimeter = 3 := by
  rw [RawBoundaryMap.perimeter, Nat.card_congr (Equiv.subtypeEquivRight loopIsthmus_isExternal),
    Nat.card_eq_fintype_card]
  decide

private theorem loopIsthmus_scoopPerm : ∀ d : loopIsthmusMap.ExternalDart,
    (loopIsthmusMap.scoopPerm d).1 =
      (Equiv.swap (4 : Fin 6) 5) d.1 := by
  rintro ⟨d, hd⟩
  rcases (loopIsthmus_isExternal d).mp hd with rfl | rfl | rfl
  · rw [loopIsthmusMap.scoopPerm_apply]
    obtain ⟨k, hk, hPk, he, hmin⟩ := loopIsthmusMap.scoopFacePerm_apply_of_isExternal hd
    have hbefore (i : ℕ) (hi : 0 < i) (hit : i < 3) : ¬loopIsthmusMap.IsExternal
        ((loopIsthmusMap.rotation.vertex.symm ^ i) (loopIsthmusMap.rotation.facePerm 0)) := by
      rw [loopIsthmus_isExternal]
      interval_cases i <;> decide
    have hgood : loopIsthmusMap.IsExternal
        ((loopIsthmusMap.rotation.vertex.symm ^ 3) (loopIsthmusMap.rotation.facePerm 0)) := by
      rw [loopIsthmus_isExternal]
      decide
    have hle : k ≤ 3 := by
      by_contra! hl
      exact hmin 3 (by omega) hl hgood
    have hge : 3 ≤ k := by
      by_contra! hl
      exact hbefore k hk hl hPk
    rw [he, Nat.le_antisymm hle hge]
    rfl
  · rw [loopIsthmusMap.scoopPerm_apply, loopIsthmusMap.scoopFacePerm_of_isExternal_edge hd
      ((loopIsthmus_isExternal _).mpr (by decide))]
    rfl
  · rw [loopIsthmusMap.scoopPerm_apply, loopIsthmusMap.scoopFacePerm_of_isExternal_edge hd
      ((loopIsthmus_isExternal _).mpr (by decide))]
    rfl

open scoped BigOperators
private theorem fillingEdges_eq_one {m : ℕ} (R : RawBoundaryMap m)
    (hc : Nat.card R.Component = m) (c : R.Component) : R.fillingEdges c = 1 := by
  let _ : Fintype R.Component := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hc
  have hf := R.finsum_fillingEdges
  rw [finsum_eq_sum_of_fintype] at hf
  have hs : (∑ d : R.Component, (1 : ℕ)) = ∑ d : R.Component, R.fillingEdges d := by
    rw [hf]
    simpa using hc
  exact ((Finset.sum_eq_sum_iff_of_le fun d _ => R.fillingEdges_pos d).mp hs
    c (Finset.mem_univ c)).symm

private theorem walkComponent_eq_of_scoopPerm {m : ℕ} (R : RawBoundaryMap m) {i j : ℕ}
    (h : R.scoopPerm (R.externalWalk i) = R.externalWalk j) :
    R.walkComponent i = R.walkComponent j := by
  rw [R.walkComponent_eq, R.walkComponent_eq, ← h, orbit_eq_mk, orbit_eq_mk]
  exact Quotient.sound (SameCycle.refl _ _).apply_right

private theorem pinched_walk (i : Fin 4) :
    (pinchedPath.externalWalk i).1 = (![1, 0, 2, 3] : Fin 4 → Fin 4) i := by
  rw [pinchedPath.externalWalk_apply]
  fin_cases i <;> decide

private theorem pinched_component_01 : pinchedPath.walkComponent 0 = pinchedPath.walkComponent 1 :=
  walkComponent_eq_of_scoopPerm _ (by
    apply Subtype.ext
    rw [pinched_scoopPerm, pinchedPath.externalWalk_apply, pinchedPath.externalWalk_apply]
    decide)
private theorem pinched_component_23 : pinchedPath.walkComponent 2 = pinchedPath.walkComponent 3 :=
  walkComponent_eq_of_scoopPerm _ (by
    apply Subtype.ext
    rw [pinched_scoopPerm, pinchedPath.externalWalk_apply, pinchedPath.externalWalk_apply]
    decide)

private theorem pinched_components_ne :
    pinchedPath.walkComponent 0 ≠ pinchedPath.walkComponent 2 := by
    rw [pinchedPath.walkComponent_eq, pinchedPath.walkComponent_eq, orbit_eq_mk, orbit_eq_mk]
    intro h
    let label : pinchedPath.ExternalDart → Bool := fun d => decide (d.1 = 0 ∨ d.1 = 1)
    have hlabel : ∀ d, label (pinchedPath.scoopPerm d) = label d := by
      intro d
      change decide ((pinchedPath.scoopPerm d).1 = 0 ∨ (pinchedPath.scoopPerm d).1 = 1) =
        decide (d.1 = 0 ∨ d.1 = 1)
      rw [pinched_scoopPerm]
      exact (by decide : ∀ e : Fin 4, decide (pinchedEdge e = 0 ∨ pinchedEdge e = 1) =
        decide (e = 0 ∨ e = 1)) d.1
    have he := eq_of_sameCycle_of_invariant _ label hlabel (Quotient.exact h)
    change decide ((pinchedPath.externalWalk 0).1 = 0 ∨ (pinchedPath.externalWalk 0).1 = 1) =
      decide ((pinchedPath.externalWalk 2).1 = 0 ∨ (pinchedPath.externalWalk 2).1 = 1) at he
    rw [pinchedPath.externalWalk_apply, pinchedPath.externalWalk_apply] at he
    exact (by decide : ¬_) he

private theorem firstDart_of_first_component_visit {m : ℕ} (R : RawBoundaryMap m) {i : ℕ}
    (h : ∀ j < i, R.walkComponent j ≠ R.walkComponent i) :
    R.firstDart (R.walkComponent i) = R.externalWalk i := by
  obtain ⟨j, _, hj, hd, hmin⟩ := R.firstDart_eq_externalWalk (R.walkComponent i)
  have he : j = i := by
    rcases lt_trichotomy j i with hlt | he | hgt
    · exact (h j hlt hj).elim
    · exact he
    · exact (hmin i hgt rfl).elim
  simpa [he] using hd

private theorem oneEdge_trivial_vertex_eq {m : ℕ} (h : m = 1) (S : RawBoundaryMap m)
    (hv : ∀ d, S.rotation.vertex d = d) :
    cast (congrArg BoundaryMap h) (BoundaryMap.ofRaw S) = BoundaryMap.ofRaw singleEdgeMap := by
  subst m
  change BoundaryMap.ofRaw S = BoundaryMap.ofRaw singleEdgeMap
  rw [BoundaryMap.ofRaw_eq_iff, rawBoundaryMapIso_iff]
  let e := Equiv.swap S.rootDart (0 : Fin 2)
  refine ⟨e, ?_, ?_, by simp [e, singleEdgeMap, fixture]⟩
  · intro d
    have h₁ := e.injective.ne (S.rotation.edge_fixedPointFree d)
    have h₂ := singleEdgeMap.rotation.edge_fixedPointFree (e d)
    omega
  · intro d
    rw [hv]
    rfl

private theorem filling_oneEdge_cast {m : ℕ} (R : RawBoundaryMap m)
    (c : R.Component) (h : R.fillingEdges c = 1)
    (hr : R.scoopVertexPerm (R.rotation.edge (R.firstDart c).1) =
      R.rotation.edge (R.firstDart c).1)
    (hαr : R.scoopVertexPerm
        (R.rotation.edge (R.rotation.edge (R.firstDart c).1)) =
      R.rotation.edge (R.rotation.edge (R.firstDart c).1)) :
    cast (congrArg BoundaryMap h) (R.filling c) = BoundaryMap.ofRaw singleEdgeMap := by
  obtain ⟨S, e, hfill, hα, hver, hroot⟩ := R.filling_spec c
  rw [← hfill]
  apply oneEdge_trivial_vertex_eq h S
  have hother : (e (S.rotation.edge S.rootDart)).1 =
      R.rotation.edge (R.rotation.edge (R.firstDart c).1) := by
    rw [hα, hroot]
  have hd (d : Fin (2 * R.fillingEdges c)) :
      d = S.rootDart ∨ d = S.rotation.edge S.rootDart := by
    have hne := S.rotation.edge_fixedPointFree S.rootDart
    have hdlt := d.2
    have hrlt := S.rootDart.2
    have helt := (S.rotation.edge S.rootDart).2
    simp only [h, Nat.mul_one] at hdlt hrlt helt
    omega
  intro d
  apply e.injective
  apply Subtype.ext
  rw [hver]
  rcases hd d with rfl | rfl
  · rw [hroot]
    exact hr
  · rw [hother]
    exact hαr

private theorem boundaryMapSigma_eq {m n : ℕ} (h : m = n)
    {S : BoundaryMap m} {T : BoundaryMap n}
    (hc : cast (congrArg BoundaryMap h) S = T) :
    (⟨m, S⟩ : Σ m, BoundaryMap m) = ⟨n, T⟩ := by
  cases h
  cases hc
  rfl

private theorem pinched_filling_oneEdge (c : pinchedPath.Component) :
    ∃ h : pinchedPath.fillingEdges c = 1,
      cast (congrArg BoundaryMap h) (pinchedPath.filling c) =
        BoundaryMap.ofRaw singleEdgeMap := by
  have h := fillingEdges_eq_one _ pinched_components c
  refine ⟨h, filling_oneEdge_cast pinchedPath c h ?_ ?_⟩ <;>
    rw [pinchedPath.scoopVertexPerm_apply,
      pinchedPath.scoopFacePerm_of_isExternal_edge (pinched_all_external _)
        (pinched_all_external _), pinchedPath.rotation.edge_involutive]

open BGW.PlaneTree

private theorem scoopTree_eq_of_word {m : ℕ} (R : RawBoundaryMap m) {β : Type*}
    (f : β → OrbitClass R.rotation.vertex ⊕ R.Component) (hf : Function.Injective f)
    (l : List β) (t : PlaneTree) (hl : R.scoopContour = l.map f)
    (ht : t.degrees = RawBoundaryMap.contourDegrees l) : R.scoopTree = t := by
  unfold RawBoundaryMap.scoopTree
  rw [hl, RawBoundaryMap.contourDegrees_map_injective f hf,
    PlaneTree.ofDegrees?_eq_some_iff.mpr ht]
  rfl

private def pinchedColor (d : Fin 4) : Fin 3 :=
  if d = 0 then 0 else if d = 3 then 2 else 1

private theorem pinchedColor_eq_of_orbit_eq {d e : Fin 4}
    (h : orbit pinchedVertexPerm d = orbit pinchedVertexPerm e) :
    pinchedColor d = pinchedColor e := by
  rw [orbit_eq_mk, orbit_eq_mk] at h
  exact eq_of_sameCycle_of_invariant _ pinchedColor (by decide) (Quotient.exact h)

private theorem pinched_vertex_21 :
    orbit pinchedVertexPerm 2 = orbit pinchedVertexPerm 1 := by
  rw [orbit_eq_mk, orbit_eq_mk]
  exact Quotient.sound ⟨1, by decide⟩

private def pinchedWhite (i : Fin 3) : OrbitClass pinchedPath.rotation.vertex :=
  orbit pinchedVertexPerm ((![0, 1, 3] : Fin 3 → Fin 4) i)
private def pinchedBlack (i : Fin 2) : pinchedPath.Component :=
  pinchedPath.walkComponent ((![0, 2] : Fin 2 → ℕ) i)

private theorem pinchedWhite_injective : Function.Injective pinchedWhite := by
  intro i j h
  have hround (k : Fin 3) : pinchedColor ((![0, 1, 3] : Fin 3 → Fin 4) k) = k :=
    (by decide : ∀ x, pinchedColor ((![0, 1, 3] : Fin 3 → Fin 4) x) = x) k
  have he := pinchedColor_eq_of_orbit_eq h
  rwa [hround, hround] at he

private theorem pinchedBlack_injective : Function.Injective pinchedBlack := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact (pinched_components_ne hij).elim
  · exact (pinched_components_ne hij.symm).elim
  · rfl

example : pinchedPath.scoopTree = node [node [leaf], node [leaf]] := by
  let w := [Sum.inl (1 : Fin 3), Sum.inr (0 : Fin 2), Sum.inl 0, Sum.inr 0,
    Sum.inl 1, Sum.inr 1, Sum.inl 2, Sum.inr 1]
  apply scoopTree_eq_of_word pinchedPath (Sum.map pinchedWhite pinchedBlack)
    (Sum.map_injective.mpr ⟨pinchedWhite_injective, pinchedBlack_injective⟩) w
  · unfold RawBoundaryMap.scoopContour
    rw [pinched_perimeter]
    change [pinchedPath.contourLabel 0, pinchedPath.contourLabel 1,
      pinchedPath.contourLabel 2, pinchedPath.contourLabel 3,
      pinchedPath.contourLabel 4, pinchedPath.contourLabel 5,
      pinchedPath.contourLabel 6, pinchedPath.contourLabel 7] = _
    have h0 : (pinchedPath.externalWalk 0).1 = 1 := pinched_walk 0
    have h1 : (pinchedPath.externalWalk 1).1 = 0 := pinched_walk 1
    have h2 : (pinchedPath.externalWalk 2).1 = 2 := pinched_walk 2
    have h3 : (pinchedPath.externalWalk 3).1 = 3 := pinched_walk 3
    simp [w, RawBoundaryMap.contourLabel, pinchedWhite, pinchedBlack, h0, h1, h2, h3,
      ← pinched_component_01, ← pinched_component_23]
    simp [pinchedPath, fixture, pinched_vertex_21]
  · norm_num [w, RawBoundaryMap.contourDegrees, leaf, List.filterMap_cons, List.count_cons]

private theorem single_walk (i : Fin 2) :
    (singleEdgeMap.externalWalk i).1 = (![1, 0] : Fin 2 → Fin 2) i := by
  rw [singleEdgeMap.externalWalk_apply]
  fin_cases i <;> decide

private theorem single_component_01 :
    singleEdgeMap.walkComponent 0 = singleEdgeMap.walkComponent 1 :=
  walkComponent_eq_of_scoopPerm _ (by
    apply Subtype.ext
    rw [singleEdgeMap.scoopPerm_apply, singleEdgeMap.scoopFacePerm_of_isExternal_edge
      (single_all_external _) (single_all_external _), singleEdgeMap.externalWalk_apply,
      singleEdgeMap.externalWalk_apply]
    decide)

private def singleWhite (i : Fin 2) : OrbitClass singleEdgeMap.rotation.vertex :=
  orbit singleEdgeMap.rotation.vertex i

private theorem singleWhite_injective : Function.Injective singleWhite := by
  intro i j hij
  change orbit singleEdgeMap.rotation.vertex i = orbit singleEdgeMap.rotation.vertex j at hij
  rw [orbit_eq_mk, orbit_eq_mk] at hij
  have hj := eq_of_sameCycle_of_invariant singleEdgeMap.rotation.vertex id (fun _ => rfl)
    (Quotient.exact hij)
  exact hj

example : singleEdgeMap.scoopTree = node [node [leaf]] := by
  let w := [Sum.inl (1 : Fin 2), Sum.inr (0 : Fin 1), Sum.inl 0, Sum.inr 0]
  apply scoopTree_eq_of_word singleEdgeMap
    (Sum.map singleWhite (fun _ : Fin 1 => singleEdgeMap.walkComponent 0))
    (Sum.map_injective.mpr ⟨singleWhite_injective, fun _ _ _ => Subsingleton.elim _ _⟩) w
  · unfold RawBoundaryMap.scoopContour
    rw [single_perimeter]
    change [singleEdgeMap.contourLabel 0, singleEdgeMap.contourLabel 1,
      singleEdgeMap.contourLabel 2, singleEdgeMap.contourLabel 3] = _
    have h0 : (singleEdgeMap.externalWalk 0).1 = 1 := single_walk 0
    have h1 : (singleEdgeMap.externalWalk 1).1 = 0 := single_walk 1
    simp [w, RawBoundaryMap.contourLabel, singleWhite, h0, h1, ← single_component_01]
  · norm_num [w, RawBoundaryMap.contourDegrees, leaf, List.filterMap_cons, List.count_cons]

private def loopVertexColor (d : Fin 6) : Fin 3 :=
  if d = 3 then 0 else if d = 5 then 1 else 2

private theorem loopVertexColor_eq_of_orbit_eq {d e : Fin 6}
    (h : orbit loopIsthmusVertexPerm d = orbit loopIsthmusVertexPerm e) :
    loopVertexColor d = loopVertexColor e := by
  rw [orbit_eq_mk, orbit_eq_mk] at h
  exact eq_of_sameCycle_of_invariant _ loopVertexColor (by decide) (Quotient.exact h)

private theorem loopIsthmus_walk (i : Fin 3) :
    (loopIsthmusMap.externalWalk i).1 = (![5, 0, 4] : Fin 3 → Fin 6) i := by
  rw [loopIsthmusMap.externalWalk_apply]
  fin_cases i <;> decide

private theorem loop_component_02 :
    loopIsthmusMap.walkComponent 0 = loopIsthmusMap.walkComponent 2 := by
  apply walkComponent_eq_of_scoopPerm
  apply Subtype.ext
  rw [loopIsthmus_scoopPerm, (show (loopIsthmusMap.externalWalk 0).1 = 5 from
    loopIsthmus_walk 0), (show (loopIsthmusMap.externalWalk 2).1 = 4 from loopIsthmus_walk 2)]
  decide

private theorem loop_components_ne :
    loopIsthmusMap.walkComponent 0 ≠ loopIsthmusMap.walkComponent 1 := by
  rw [loopIsthmusMap.walkComponent_eq, loopIsthmusMap.walkComponent_eq, orbit_eq_mk, orbit_eq_mk]
  intro he
  let label : loopIsthmusMap.ExternalDart → Bool := fun d => decide (d.1 = 0)
  have hp : ∀ d, label (loopIsthmusMap.scoopPerm d) = label d := by
    intro d
    change decide ((loopIsthmusMap.scoopPerm d).1 = 0) = decide (d.1 = 0)
    rw [loopIsthmus_scoopPerm]
    exact (by decide : ∀ x : Fin 6, decide (Equiv.swap 4 5 x = 0) = decide (x = 0)) d.1
  have h := eq_of_sameCycle_of_invariant _ label hp (Quotient.exact he)
  change decide ((loopIsthmusMap.externalWalk 0).1 = 0) =
    decide ((loopIsthmusMap.externalWalk 1).1 = 0) at h
  rw [show (loopIsthmusMap.externalWalk 0).1 = 5 from loopIsthmus_walk 0,
    show (loopIsthmusMap.externalWalk 1).1 = 0 from loopIsthmus_walk 1] at h
  exact (by decide : ¬_) h

private def loopWhite (i : Fin 2) : OrbitClass loopIsthmusMap.rotation.vertex :=
  orbit loopIsthmusVertexPerm ((![5, 0] : Fin 2 → Fin 6) i)
private def loopBlack (i : Fin 2) : loopIsthmusMap.Component :=
  loopIsthmusMap.walkComponent i

private theorem loopBlack_injective : Function.Injective loopBlack := by
  intro i j h
  fin_cases i <;> fin_cases j
  · rfl
  · exact (loop_components_ne h).elim
  · exact (loop_components_ne h.symm).elim
  · rfl

example : loopIsthmusMap.scoopTree.degrees = [1, 1, 1, 0] := by
  have hw : Function.Injective loopWhite := by
    intro i j h
    have h' := loopVertexColor_eq_of_orbit_eq h
    fin_cases i <;> fin_cases j <;> first | rfl | exact ((by decide : ¬_) h').elim
  let w := [Sum.inl (0 : Fin 2), Sum.inr (0 : Fin 2), Sum.inl 1, Sum.inr 1, Sum.inl 1, Sum.inr 0]
  have ht : loopIsthmusMap.scoopTree = node [node [node [leaf]]] := by
    apply scoopTree_eq_of_word loopIsthmusMap (Sum.map loopWhite loopBlack)
      (Sum.map_injective.mpr ⟨hw, loopBlack_injective⟩) w
    · unfold RawBoundaryMap.scoopContour
      rw [loopIsthmus_perimeter]
      change [loopIsthmusMap.contourLabel 0, loopIsthmusMap.contourLabel 1,
        loopIsthmusMap.contourLabel 2, loopIsthmusMap.contourLabel 3,
        loopIsthmusMap.contourLabel 4, loopIsthmusMap.contourLabel 5] = _
      have w0 : (loopIsthmusMap.externalWalk 0).1 = 5 := loopIsthmus_walk 0
      have w1 : (loopIsthmusMap.externalWalk 1).1 = 0 := loopIsthmus_walk 1
      have w2 : (loopIsthmusMap.externalWalk 2).1 = 4 := loopIsthmus_walk 2
      have he : orbit loopIsthmusMap.rotation.vertex 4 = orbit loopIsthmusMap.rotation.vertex 0 :=
        by
          rw [orbit_eq_mk, orbit_eq_mk]
          exact Quotient.sound ⟨1, by decide⟩
      simp [w, RawBoundaryMap.contourLabel, loopWhite, loopBlack,
        w0, w1, w2, he, ← loop_component_02]
      simp [loopIsthmusMap, fixture]
    · norm_num [w, RawBoundaryMap.contourDegrees, leaf, List.filterMap_cons, List.count_cons]
  rw [ht]
  rfl

example : loopIsthmusMap.rotation.edge
    (loopIsthmusMap.firstDart (loopIsthmusMap.walkComponent 1)).1 = 1 := by
  have h : ∀ j < 1, loopIsthmusMap.walkComponent j ≠ loopIsthmusMap.walkComponent 1 := by
    intro j hj
    interval_cases j
    exact loop_components_ne
  rw [firstDart_of_first_component_visit _ h,
    show (loopIsthmusMap.externalWalk 1).1 = 0 from loopIsthmus_walk 1]
  decide

private theorem loopIsthmus_scoopVertexPerm (d : Fin 6) :
    loopIsthmusMap.scoopVertexPerm d =
    (Equiv.swap 0 1 * Equiv.swap 0 2 : Perm (Fin 6)) d := by
  rw [loopIsthmusMap.scoopVertexPerm_apply]
  by_cases h : loopIsthmusMap.IsExternal (loopIsthmusMap.rotation.edge d)
  · rw [← loopIsthmusMap.scoopPerm_apply ⟨_, h⟩, loopIsthmus_scoopPerm]
    change Equiv.swap 4 5 (loopIsthmusEdge d) =
      (Equiv.swap 0 1 * Equiv.swap 0 2 : Perm (Fin 6)) d
    rw [loopIsthmus_isExternal] at h
    fin_cases d <;> first | decide | exact ((by decide : ¬_) h).elim
  · rw [loopIsthmusMap.scoopFacePerm_apply_of_not_isExternal h]
    rw [loopIsthmus_isExternal] at h
    fin_cases d <;> first | exact (h (by decide)).elim | decide

private theorem loopBlack_surjective : Function.Surjective loopBlack := by
  intro c
  refine Quotient.inductionOn c ?_
  rintro ⟨d, hd⟩
  rcases (loopIsthmus_isExternal d).mp hd with rfl | rfl | rfl
  · refine ⟨1, ?_⟩
    exact congrArg (orbit loopIsthmusMap.scoopPerm)
      (Subtype.ext (show (loopIsthmusMap.externalWalk 1).1 = 0 from loopIsthmus_walk 1))
  · refine ⟨0, loop_component_02.trans ?_⟩
    exact congrArg (orbit loopIsthmusMap.scoopPerm)
      (Subtype.ext (show (loopIsthmusMap.externalWalk 2).1 = 4 from loopIsthmus_walk 2))
  · refine ⟨0, ?_⟩
    exact congrArg (orbit loopIsthmusMap.scoopPerm)
      (Subtype.ext (show (loopIsthmusMap.externalWalk 0).1 = 5 from loopIsthmus_walk 0))

private theorem loop_components : Nat.card loopIsthmusMap.Component = 2 := by
  let E := Equiv.ofBijective loopBlack ⟨loopBlack_injective, loopBlack_surjective⟩
  simpa [E] using (Nat.card_congr E).symm

private theorem loop_firstDart_mono :
    (loopIsthmusMap.firstDart (loopIsthmusMap.walkComponent 1)).1 = 0 := by
  have h : ∀ j < 1, loopIsthmusMap.walkComponent j ≠ loopIsthmusMap.walkComponent 1 := by
    intro j hj
    interval_cases j
    exact loop_components_ne
  rw [firstDart_of_first_component_visit _ h,
    show (loopIsthmusMap.externalWalk 1).1 = 0 from loopIsthmus_walk 1]

private theorem loop_firstDart_isthmus :
    (loopIsthmusMap.firstDart (loopIsthmusMap.walkComponent 0)).1 = 5 := by
  rw [firstDart_of_first_component_visit _ (by intro j hj; omega),
    show (loopIsthmusMap.externalWalk 0).1 = 5 from loopIsthmus_walk 0]

private theorem loopMono_inFilling (i : Fin 4) :
    loopIsthmusMap.InFilling (loopIsthmusMap.walkComponent 1) (![0, 1, 2, 3] i) := by
  have hin (d : Fin 6) (g : Perm (Fin 6))
      (hg : g ∈ Subgroup.closure ({loopIsthmusMap.rotation.edge,
        loopIsthmusMap.scoopVertexPerm} : Set (Perm (Fin 6))))
      (hgd : g (loopIsthmusMap.firstDart (loopIsthmusMap.walkComponent 1)).1 = d) :
      loopIsthmusMap.InFilling (loopIsthmusMap.walkComponent 1) d :=
    ⟨loopIsthmusMap.firstDart (loopIsthmusMap.walkComponent 1),
      loopIsthmusMap.orbit_firstDart _, g, hg, hgd⟩
  fin_cases i
  · exact hin 0 1 (Subgroup.one_mem _) (by simp [loop_firstDart_mono])
  · apply hin 1 loopIsthmusMap.rotation.edge (Subgroup.subset_closure (by simp))
    rw [loop_firstDart_mono]
    change loopIsthmusEdge 0 = 1
    decide
  · apply hin 2 loopIsthmusMap.scoopVertexPerm (Subgroup.subset_closure (by simp))
    rw [loop_firstDart_mono, loopIsthmus_scoopVertexPerm]
    decide
  · apply hin 3 (loopIsthmusMap.rotation.edge * loopIsthmusMap.scoopVertexPerm)
    · exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
        (Subgroup.subset_closure (by simp))
    · rw [Equiv.Perm.mul_apply, loop_firstDart_mono, loopIsthmus_scoopVertexPerm]
      decide

private def loopMonoDart (i : Fin 4) :
    loopIsthmusMap.FillingDart (loopIsthmusMap.walkComponent 1) :=
  ⟨![0, 1, 2, 3] i, loopMono_inFilling i⟩

private theorem loopMonoDart_injective : Function.Injective loopMonoDart := by
  intro i j hij
  have h := congrArg Subtype.val hij
  fin_cases i <;> fin_cases j <;> simp_all [loopMonoDart]

private theorem loopMono_card_le :
    4 ≤ Nat.card (loopIsthmusMap.FillingDart (loopIsthmusMap.walkComponent 1)) := by
  simpa using Nat.card_le_card_of_injective loopMonoDart loopMonoDart_injective

private theorem loop_filling_edge_counts :
    loopIsthmusMap.fillingEdges (loopIsthmusMap.walkComponent 0) = 1 ∧
      loopIsthmusMap.fillingEdges (loopIsthmusMap.walkComponent 1) = 2 := by
  let _ : Fintype loopIsthmusMap.Component := Fintype.ofFinite _
  have hf := loopIsthmusMap.finsum_fillingEdges
  rw [finsum_eq_sum_of_fintype] at hf
  let E := Equiv.ofBijective loopBlack ⟨loopBlack_injective, loopBlack_surjective⟩
  rw [← E.sum_comp] at hf
  simp [E, Fin.sum_univ_two] at hf
  have hE (i : Fin 2) : E i = loopIsthmusMap.walkComponent i := rfl
  rw [hE 0, hE 1] at hf
  change loopIsthmusMap.fillingEdges (loopIsthmusMap.walkComponent 0) +
    loopIsthmusMap.fillingEdges (loopIsthmusMap.walkComponent 1) = 3 at hf
  have hm := loopMono_card_le
  have hp := loopIsthmusMap.fillingEdges_pos (loopIsthmusMap.walkComponent 0)
  unfold RawBoundaryMap.fillingEdges at hm hp ⊢
  have h0 := loopIsthmusMap.natCard_fillingDart (loopIsthmusMap.walkComponent 0)
  have h1 := loopIsthmusMap.natCard_fillingDart (loopIsthmusMap.walkComponent 1)
  omega

private theorem loop_isthmus_filling_cast (h : loopIsthmusMap.fillingEdges
    (loopIsthmusMap.walkComponent 0) = 1) :
    cast (congrArg BoundaryMap h)
      (loopIsthmusMap.filling (loopIsthmusMap.walkComponent 0)) =
        BoundaryMap.ofRaw singleEdgeMap := by
  have hcast h₁ h₂ := filling_oneEdge_cast loopIsthmusMap
    (loopIsthmusMap.walkComponent 0) h h₁ h₂
  apply hcast <;> rw [loop_firstDart_isthmus] <;>
    rw [loopIsthmusMap.scoopVertexPerm_apply,
      loopIsthmusMap.scoopFacePerm_of_isExternal_edge
        ((loopIsthmus_isExternal _).mpr (by decide))
        ((loopIsthmus_isExternal _).mpr (by decide)),
      loopIsthmusMap.rotation.edge_involutive]

example : (⟨loopIsthmusMap.fillingEdges (loopIsthmusMap.walkComponent 0),
    loopIsthmusMap.filling (loopIsthmusMap.walkComponent 0)⟩ : Σ m, BoundaryMap m) =
      ⟨1, BoundaryMap.ofRaw singleEdgeMap⟩ :=
  boundaryMapSigma_eq loop_filling_edge_counts.1
    (loop_isthmus_filling_cast loop_filling_edge_counts.1)

example : loopIsthmusMap.innerVertexCount = 1 := by
  rw [RawBoundaryMap.innerVertexCount, Nat.card_eq_one_iff_exists]
  let v : OrbitClass loopIsthmusMap.rotation.vertex := orbit loopIsthmusMap.rotation.vertex 3
  have hv (d : Fin 6) : orbit loopIsthmusMap.rotation.vertex d = v →
      ¬ loopIsthmusMap.IsExternal d := by
    intro hd he
    have hc := loopVertexColor_eq_of_orbit_eq hd
    rw [loopIsthmus_isExternal] at he
    rcases he with rfl | rfl | rfl <;> simp [loopVertexColor] at hc
  refine ⟨⟨v, hv⟩, ?_⟩
  rintro ⟨w, hw⟩
  apply Subtype.ext
  induction w using Quotient.inductionOn with
  | _ d =>
    change ∀ e, orbit loopIsthmusMap.rotation.vertex e =
      orbit loopIsthmusMap.rotation.vertex d → ¬ loopIsthmusMap.IsExternal e at hw
    apply Quotient.sound
    have he0 : loopIsthmusMap.IsExternal 0 :=
      (loopIsthmus_isExternal 0).mpr (by decide)
    have hd : d = 3 := by
      by_cases h0 : d = 0
      · subst d
        exact ((hw 0 rfl) he0).elim
      by_cases h1 : d = 1
      · subst d
        have h01 : loopIsthmusMap.rotation.vertex.SameCycle 0 1 := ⟨2, by decide⟩
        exact ((hw 0 (Quotient.sound h01)) he0).elim
      by_cases h2 : d = 2
      · subst d
        have h02 : loopIsthmusMap.rotation.vertex.SameCycle 0 2 := ⟨1, by decide⟩
        exact ((hw 0 (Quotient.sound h02)) he0).elim
      by_cases h4 : d = 4
      · subst d
        exact ((hw 4 rfl) ((loopIsthmus_isExternal 4).mpr (by decide))).elim
      by_cases h5 : d = 5
      · subst d
        exact ((hw 5 rfl) ((loopIsthmus_isExternal 5).mpr (by decide))).elim
      fin_cases d <;> simp_all
    subst d
    exact SameCycle.refl _ _

private theorem loop_mono_perimeter_one :
    (loopIsthmusMap.filling (loopIsthmusMap.walkComponent 1)).perimeter = 1 := by
  rw [loopIsthmusMap.perimeter_filling, loopIsthmusMap.walkComponent_eq]
  let a := loopIsthmusMap.externalWalk 1
  have ha : loopIsthmusMap.scoopPerm a = a := by
    apply Subtype.ext
    rw [loopIsthmus_scoopPerm, show a.1 = 0 from loopIsthmus_walk 1]
    rfl
  refine (Nat.card_congr (Equiv.subtypeEquivRight (fun d => ?_))).trans
    (Nat.card_unique (α := {d : loopIsthmusMap.ExternalDart // d = a}))
  rw [orbit_eq_mk, orbit_eq_mk, Quotient.eq]
  refine ⟨fun hd => ?_, fun hd => hd ▸ SameCycle.refl _ _⟩
  obtain ⟨k, hk⟩ := SameCycle.exists_nat_pow_eq hd.symm
  rw [pow_apply_eq_self_of_apply_eq_self ha] at hk
  exact hk.symm

private theorem card_exterior_add_inner {m : ℕ} (R : RawBoundaryMap m) :
    Nat.card R.ExteriorVertex + R.innerVertexCount = Nat.card (OrbitClass R.rotation.vertex) := by
  classical
  let E : R.ExteriorVertex ⊕ {v : OrbitClass R.rotation.vertex //
      ∀ d, orbit R.rotation.vertex d = v → ¬ R.IsExternal d} ≃
      OrbitClass R.rotation.vertex :=
    (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight (fun v => by
      constructor
      · intro h hex
        obtain ⟨d, he, hd⟩ := hex
        exact h d hd he
      · intro h d hd he
        exact h ⟨d, he, hd⟩))).trans
      (Equiv.sumCompl fun v : OrbitClass R.rotation.vertex =>
        ∃ d, R.IsExternal d ∧ orbit R.rotation.vertex d = v)
  rw [RawBoundaryMap.innerVertexCount, ← Nat.card_congr E, Nat.card_sum]

private theorem loopMono_sameCycle (i : Fin 4) :
    loopIsthmusMap.scoopVertexPerm.SameCycle (loopMonoDart i).1 (loopMonoDart 3).1 ∨
      loopIsthmusMap.scoopVertexPerm.SameCycle (loopMonoDart i).1 (loopMonoDart 0).1 := by
  fin_cases i
  · exact Or.inr (SameCycle.refl _ _)
  · refine Or.inr ⟨1, ?_⟩
    change loopIsthmusMap.scoopVertexPerm 1 = 0
    rw [loopIsthmus_scoopVertexPerm]
    decide
  · refine Or.inr ⟨2, ?_⟩
    change (loopIsthmusMap.scoopVertexPerm ^ 2) 2 = 0
    norm_num [pow_succ, loopIsthmus_scoopVertexPerm]
    decide
  · exact Or.inl (SameCycle.refl _ _)

private theorem loopMono_not_zero_three :
    ¬ loopIsthmusMap.scoopVertexPerm.SameCycle (loopMonoDart 3).1 (loopMonoDart 0).1 := by
  intro h
  let flag : Fin 6 → Bool := fun d => decide (d = 3)
  have hi : ∀ d, flag (loopIsthmusMap.scoopVertexPerm d) = flag d := by
    intro d
    rw [loopIsthmus_scoopVertexPerm]
    fin_cases d <;> decide
  have he := eq_of_sameCycle_of_invariant _ flag hi h
  exact (by decide : flag 3 ≠ flag 0) he

private theorem loop_rawFilling_vertex_card :
    Nat.card (OrbitClass (loopIsthmusMap.rawFilling
      (loopIsthmusMap.walkComponent 1)).rotation.vertex) = 2 := by
  let P := loopIsthmusMap.scoopVertexPerm.subtypePerm
    (loopIsthmusMap.inFilling_scoopVertexPerm_iff (loopIsthmusMap.walkComponent 1))
  let _ : Fintype (loopIsthmusMap.FillingDart (loopIsthmusMap.walkComponent 1)) :=
    Fintype.ofFinite _
  have hc : Nat.card (loopIsthmusMap.FillingDart (loopIsthmusMap.walkComponent 1)) = 4 := by
    rw [loopIsthmusMap.natCard_fillingDart, loop_filling_edge_counts.2]
  have hbij : Function.Bijective loopMonoDart :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨loopMonoDart_injective, by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hc]⟩
  let E := Equiv.ofBijective loopMonoDart hbij
  have hP : Nat.card (OrbitClass P) = 2 := by
    rw [Nat.card_eq_two_iff' (orbit P (loopMonoDart 0))]
    refine ⟨orbit P (loopMonoDart 3), ?_, ?_⟩
    · intro h
      have hs := (sameCycle_subtypePerm_iff _ _ _ _).mp (Quotient.exact h)
      exact loopMono_not_zero_three hs
    · intro y hy
      induction y using Quotient.inductionOn with
      | _ d =>
        obtain ⟨i, hi⟩ := E.surjective d
        have hi' : loopMonoDart i = d := by simpa [E] using hi
        rw [← hi'] at hy ⊢
        rcases loopMono_sameCycle i with hs | hs
        · apply Quotient.sound
          exact (sameCycle_subtypePerm_iff _ _ _ _).mpr hs
        · exact (hy (Quotient.sound ((sameCycle_subtypePerm_iff _ _ _ _).mpr hs))).elim
  have hraw : Nat.card (OrbitClass (loopIsthmusMap.rawFilling
      (loopIsthmusMap.walkComponent 1)).rotation.vertex) = Nat.card (OrbitClass P) := by
    apply Nat.card_congr (orbitEquivOf (loopIsthmusMap.fillingEquiv _) ?_).symm
    intro d
    simp [RawBoundaryMap.rawFilling, RawBoundaryMap.fillingVertexPerm,
      Equiv.permCongr_apply]
    rfl
  exact hraw.trans hP

example : (loopIsthmusMap.filling (loopIsthmusMap.walkComponent 1)).innerVertexCount = 1 := by
  rw [RawBoundaryMap.filling, BoundaryMap.innerVertexCount_ofRaw]
  have hV := loop_rawFilling_vertex_card
  have hs : (loopIsthmusMap.rawFilling (loopIsthmusMap.walkComponent 1)).IsSimpleBoundary := by
    simpa [RawBoundaryMap.filling] using
      loopIsthmusMap.isSimpleBoundary_filling (loopIsthmusMap.walkComponent 1)
  have hp : (loopIsthmusMap.rawFilling (loopIsthmusMap.walkComponent 1)).perimeter = 1 := by
    simpa [RawBoundaryMap.filling] using loop_mono_perimeter_one
  have hc := card_exterior_add_inner (loopIsthmusMap.rawFilling (loopIsthmusMap.walkComponent 1))
  rw [RawBoundaryMap.IsSimpleBoundary, hp] at hs
  omega

end BGW.RandomMaps.ScoopNarrowInternals
