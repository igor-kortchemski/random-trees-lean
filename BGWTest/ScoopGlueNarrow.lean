/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.RandomMaps.Scoop

/-!
# Public narrow fixtures for gluing and the scoop round trips

Every check uses only the public API exported by `BGW.RandomMaps.Scoop`.
-/

noncomputable section

namespace BGW.RandomMaps.ScoopGlueNarrow

open BGW.RandomMaps BGW.PlaneTree BGW.Looptrees Equiv Equiv.Perm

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
    fin_cases d <;> decide +revert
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
    fin_cases d <;> decide +revert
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
    fin_cases d <;> decide +revert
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

private theorem single_all_external (d : Fin 2) : singleEdgeMap.IsExternal d := by
  change SameCycle ((Equiv.swap 0 1 : Perm (Fin 2)).trans (1 : Perm (Fin 2))) 1 d
  fin_cases d
  · exact ⟨1, by decide⟩
  · exact SameCycle.refl _ _

private theorem single_perimeter : singleEdgeMap.perimeter = 2 :=
  perimeter_of_all_external _ single_all_external
private theorem single_exterior_card : Nat.card singleEdgeMap.ExteriorVertex = 2 :=
  (exterior_card_of_all_external _ single_all_external).trans single_vertex_card

example : singleEdgeMap.IsSimpleBoundary := single_exterior_card.trans single_perimeter.symm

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

private theorem pinched_walk (i : Fin 4) :
    (pinchedPath.externalWalk i).1 = (![1, 0, 2, 3] : Fin 4 → Fin 4) i := by
  rw [pinchedPath.externalWalk_apply]
  fin_cases i <;> decide

private theorem orbit_card_of_flag {D : Type*} [Fintype D] (p : Perm D) (flag : D → Bool)
    (hinv : ∀ d, flag (p d) = flag d) (root : D) (side : Bool) (hr : flag root = side)
    (hcover : ∀ d, flag d = side → p.SameCycle root d) :
    Nat.card {d // orbit p d = orbit p root} = Fintype.card {d // flag d = side} := by
  rw [← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro d
  rw [orbit_eq_mk, orbit_eq_mk, Quotient.eq]
  change p.SameCycle d root ↔ flag d = side
  constructor
  · intro hd
    exact (eq_of_sameCycle_of_invariant p flag hinv hd).trans hr
  · exact fun hd => (hcover d hd).symm

private theorem loopIsthmus_triangulation :
    loopIsthmusMap.IsTriangulation := by
  intro f
  refine Quotient.inductionOn f ?_
  intro d hd
  change ⟦d⟧ ≠ loopIsthmusMap.externalFace at hd
  rw [← orbit_eq_mk] at hd
  have hi := mt ((loopIsthmusMap.orbit_eq_externalFace_iff d).mpr) hd
  let flag : Fin 6 → Bool := fun e => decide (e = 0 ∨ e = 4 ∨ e = 5)
  have hr : flag d = false := by simpa [flag, loopIsthmus_isExternal] using hi
  rw [PlanarRotationSystem.faceDegree, ← orbit_eq_mk]
  rw [orbit_card_of_flag _ flag (by decide) d false hr]
  · decide
  · intro e he
    fin_cases d <;> fin_cases e <;> first
      | exact False.elim ((by decide : ¬_) hr)
      | exact False.elim ((by decide : ¬_) he)
      | exact SameCycle.refl _ _
      | exact ⟨1, by decide⟩
      | exact ⟨2, by decide⟩



private def monogonVertexPerm : Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 0 2

private theorem monogon_connected : RotationConnected pinchedEdge monogonVertexPerm := by
  apply (rotationConnected_iff _ _).mpr
  intro d e
  fin_cases d <;> fin_cases e <;>
    first
    | exact ⟨[], by simp, by decide⟩
    | exact ⟨[pinchedEdge], by simp, by decide⟩
    | exact ⟨[monogonVertexPerm], by simp, by decide⟩
    | exact ⟨[monogonVertexPerm, monogonVertexPerm], by simp, by decide⟩
    | exact ⟨[monogonVertexPerm, pinchedEdge], by simp, by decide⟩
    | exact ⟨[pinchedEdge, monogonVertexPerm], by simp, by decide⟩
    | exact ⟨[monogonVertexPerm, monogonVertexPerm, pinchedEdge], by simp, by decide⟩
    | exact ⟨[pinchedEdge, monogonVertexPerm, monogonVertexPerm], by simp, by decide⟩

private theorem monogon_vertex_card : Nat.card (OrbitClass monogonVertexPerm) = 2 := by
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
    Nat.card (OrbitClass (pinchedEdge.trans monogonVertexPerm)) = 2 := by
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
  fixture pinchedEdge monogonVertexPerm 1 (by decide) (by decide) monogon_connected
    (by rw [monogon_vertex_card, monogon_face_card])

private theorem monogon_isExternal (d : Fin 4) : monogonMap.IsExternal d ↔ d = 0 := by
  change SameCycle (pinchedEdge.trans monogonVertexPerm) (pinchedEdge 1) d ↔ _
  let label : Fin 4 → Bool := fun d => decide (d = 0)
  have hinv : ∀ d, label ((pinchedEdge.trans monogonVertexPerm) d) = label d := by decide
  constructor
  · intro hd
    have he := eq_of_sameCycle_of_invariant _ label hinv hd
    have hr : label (pinchedEdge 1) = true := by decide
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

private theorem card_exterior_add_inner {m : ℕ} (R : RawBoundaryMap m) :
    Nat.card R.ExteriorVertex + R.innerVertexCount = Nat.card (OrbitClass R.rotation.vertex) := by
  classical
  let E : R.ExteriorVertex ⊕ {v : OrbitClass R.rotation.vertex //
      ∀ d, orbit R.rotation.vertex d = v → ¬ R.IsExternal d} ≃ OrbitClass R.rotation.vertex :=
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

private theorem monogon_innerVertexCount :
    (BoundaryMap.ofRaw monogonMap).innerVertexCount = 1 := by
  rw [BoundaryMap.innerVertexCount_ofRaw]
  have h := card_exterior_add_inner monogonMap
  rw [monogon_exterior_card] at h
  have hv : Nat.card (OrbitClass monogonMap.rotation.vertex) = 2 := by
    simpa [monogonMap, fixture] using monogon_vertex_card
  rw [hv] at h
  omega

private theorem singleEdgeMap_innerVertexCount :
    (BoundaryMap.ofRaw singleEdgeMap).innerVertexCount = 0 := by
  rw [BoundaryMap.innerVertexCount_ofRaw, RawBoundaryMap.innerVertexCount]
  have hempty : IsEmpty {v : OrbitClass singleEdgeMap.rotation.vertex //
      ∀ d, orbit singleEdgeMap.rotation.vertex d = v → ¬ singleEdgeMap.IsExternal d} := by
    refine ⟨fun v => ?_⟩
    obtain ⟨v, hv⟩ := v
    induction v using Quotient.inductionOn with
    | _ d =>
      apply hv d ?_ (single_all_external d)
      rw [orbit_eq_mk]
  exact Nat.card_eq_zero.mpr (Or.inl hempty)

private theorem singleEdgeMap_eq_singleEdge :
    (⟨1, BoundaryMap.ofRaw singleEdgeMap⟩ : Σ m, BoundaryMap m) = ⟨1, singleEdge⟩ := by
  apply (eq_singleEdge_iff _).mpr
  simp only [BoundaryMap.isSimpleBoundary_ofRaw, BoundaryMap.perimeter_ofRaw,
    BoundaryMap.isTriangulation_ofRaw]
  refine ⟨single_exterior_card.trans single_perimeter.symm, single_perimeter, ?_,
    singleEdgeMap_innerVertexCount⟩
  intro f hf
  induction f using Quotient.inductionOn with
  | _ d =>
    apply (hf ?_).elim
    rw [← orbit_eq_mk]
    exact (singleEdgeMap.orbit_eq_externalFace_iff d).mpr (single_all_external d)

/-! ## Public round-trip fixtures -/

example : (BoundaryMap.ofRaw pinchedPath).scoopSplit.glue =
    ⟨2, BoundaryMap.ofRaw pinchedPath⟩ :=
  glue_scoopSplit ⟨2, BoundaryMap.ofRaw pinchedPath⟩

example : (List.ofFn fun i : Fin 4 => (pinchedPath.externalWalk i).1) = [1, 0, 2, 3] := by
  simp only [pinched_walk]
  decide

example : singleEdge.IsSimpleBoundary ∧ singleEdge.perimeter = 2 ∧
    singleEdge.IsTriangulation ∧ singleEdge.innerVertexCount = 0 :=
  (eq_singleEdge_iff singleEdge).mp rfl

example : ((⟨1, singleEdge⟩ : Σ m, BoundaryMap m).2.scoopSplit).glue = ⟨1, singleEdge⟩ :=
  glue_scoopSplit _

example : singleEdgeMap.externalWalk 2 = singleEdgeMap.externalWalk 0 := by
  apply Subtype.ext
  rw [singleEdgeMap.externalWalk_apply, singleEdgeMap.externalWalk_apply]
  decide

example : (BoundaryMap.ofRaw loopIsthmusMap).scoopSplit.glue =
    ⟨3, BoundaryMap.ofRaw loopIsthmusMap⟩ :=
  glue_scoopSplit ⟨3, BoundaryMap.ofRaw loopIsthmusMap⟩

example : (BoundaryMap.ofRaw loopIsthmusMap).scoopSplit.glue.2.scoopSplit =
    (BoundaryMap.ofRaw loopIsthmusMap).scoopSplit := ScoopData.scoopSplit_glue _

example : ∀ b, ((BoundaryMap.ofRaw loopIsthmusMap).scoopSplit.2 b).1.2.IsTriangulation := by
  apply (isTriangulation_iff_forall_filling _).mp
  rw [BoundaryMap.isTriangulation_ofRaw]
  exact loopIsthmus_triangulation


private def singleTree : PlaneTree := node [node [leaf]]

private def singleBlack : BGW.Looptrees.BlackVertex singleTree :=
  ⟨⟨[0], (PlaneTree.isVertex_singleton_iff _ _).mpr (by decide)⟩, ⟨0, rfl⟩⟩

private theorem singleBlack_unique (b : BGW.Looptrees.BlackVertex singleTree) :
    b = singleBlack := by
  have h := (PlaneTree.mem_vertices_iff _ _).mpr b.1.2
  change b.1.1 ∈ [[], [0], [0, 0]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · have ho := b.2
    rw [h] at ho
    exact (by decide : ¬ Odd ([ ] : List ℕ).length) ho |>.elim
  · exact Subtype.ext (Subtype.ext h)
  · have ho := b.2
    rw [h] at ho
    exact (by decide : ¬ Odd ([0, 0] : List ℕ).length) ho |>.elim

private def singleData : ScoopData :=
  ⟨⟨singleTree, by decide⟩, fun b =>
    ⟨⟨1, singleEdge⟩, (eq_singleEdge_iff singleEdge).mp rfl |>.1, by
      have hb : b.1.1 = [0] := congrArg (fun x => x.1.1) (singleBlack_unique b)
      rw [hb]
      exact (eq_singleEdge_iff singleEdge).mp rfl |>.2.1⟩⟩

private def singleGlueDarts :
    (Σ b : BGW.Looptrees.BlackVertex singleTree, Fin (2 * (singleData.2 b).1.1)) ≃ Fin 2 where
  toFun d := d.2
  invFun d := ⟨singleBlack, d⟩
  left_inv d := by
    obtain ⟨b, d⟩ := d
    rw [singleBlack_unique b]
  right_inv _ := rfl

private theorem singleData_glue_raw :
    singleData.glue = ⟨1, BoundaryMap.ofRaw singleEdgeMap⟩ := by
  refine singleData.glue_eq_ofRaw_of_dartEquiv singleEdgeMap (fun _ => singleEdgeMap)
    (fun _ => eq_of_heq (Sigma.ext_iff.mp singleEdgeMap_eq_singleEdge).2)
      singleGlueDarts ?_ ?_ ?_ singleBlack rfl ?_
  · intro b d
    have h : b = singleBlack := singleBlack_unique b
    subst b
    fin_cases d <;> decide +revert
  · intro _ d hd
    exact (hd (single_all_external d)).elim
  · intro b b' j j' i hi hb hj hb' hj'
    change i < 2 at hi
    have hvals : i = 0 ∨ i = 1 := by omega
    rcases hvals with rfl | rfl
    · have h₀ : b = singleBlack := singleBlack_unique b
      have h₁ : b' = singleBlack := singleBlack_unique b'
      subst b b' j j'
      change singleGlueDarts ⟨singleBlack, (singleEdgeMap.externalWalk 1).1⟩ =
        singleEdgeMap.rotation.facePerm
          (singleGlueDarts ⟨singleBlack, (singleEdgeMap.externalWalk 0).1⟩)
      rw [singleEdgeMap.externalWalk_apply, singleEdgeMap.externalWalk_apply]
      decide
    · have h₀ : b = singleBlack := singleBlack_unique b
      have h₁ : b' = singleBlack := singleBlack_unique b'
      subst b b' j j'
      change singleGlueDarts ⟨singleBlack, (singleEdgeMap.externalWalk 0).1⟩ =
        singleEdgeMap.rotation.facePerm
          (singleGlueDarts ⟨singleBlack, (singleEdgeMap.externalWalk 1).1⟩)
      rw [singleEdgeMap.externalWalk_apply, singleEdgeMap.externalWalk_apply]
      decide
  · decide

private theorem singleData_glue : singleData.glue = ⟨1, singleEdge⟩ :=
  singleData_glue_raw.trans singleEdgeMap_eq_singleEdge

/-- The single-edge split is the expected tree carrying its unique `singleEdge` filling. -/
example : (⟨1, singleEdge⟩ : Σ m, BoundaryMap m).2.scoopSplit = singleData := by
  rw [← singleData_glue]
  exact ScoopData.scoopSplit_glue singleData


private def loopTree : PlaneTree := node [node [node [leaf]]]

private def loopBlackAt (i : Fin 2) : BGW.Looptrees.BlackVertex loopTree := by
  refine ⟨⟨if i = 0 then [0] else [0, 0, 0], ?_⟩, ?_⟩
  · apply (PlaneTree.mem_vertices_iff _ _).mp
    fin_cases i <;> simp [loopTree]
  · fin_cases i
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩

private theorem loopBlack_address (b : BGW.Looptrees.BlackVertex loopTree) :
    b.1.1 = [0] ∨ b.1.1 = [0, 0, 0] := by
  have h := (PlaneTree.mem_vertices_iff _ _).mpr b.1.2
  change b.1.1 ∈ [[], [0], [0, 0], [0, 0, 0]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · have ho := b.2
    rw [h] at ho
    exact (by decide : ¬ Odd ([ ] : List ℕ).length) ho |>.elim
  · exact Or.inl h
  · have ho := b.2
    rw [h] at ho
    exact (by decide : ¬ Odd ([0, 0] : List ℕ).length) ho |>.elim
  · exact Or.inr h

private theorem loopBlack_eq_zero {b : BGW.Looptrees.BlackVertex loopTree}
    (h : b.1.1 = [0]) : b = loopBlackAt 0 := Subtype.ext (Subtype.ext h)

private theorem loopBlack_eq_one {b : BGW.Looptrees.BlackVertex loopTree}
    (h : b.1.1 = [0, 0, 0]) : b = loopBlackAt 1 := Subtype.ext (Subtype.ext h)

private def loopBlackEquiv : BGW.Looptrees.BlackVertex loopTree ≃ Fin 2 where
  toFun b := if b.1.1 = [0] then 0 else 1
  invFun := loopBlackAt
  left_inv b := by
    rcases loopBlack_address b with h | h
    · rw [loopBlack_eq_zero h]
      rfl
    · rw [loopBlack_eq_one h]
      rfl
  right_inv i := by fin_cases i <;> rfl

private def loopFilling (b : BGW.Looptrees.BlackVertex loopTree) : Σ m, BoundaryMap m :=
  if b.1.1 = [0] then
    ⟨1, BoundaryMap.ofRaw singleEdgeMap⟩
  else
    ⟨2, BoundaryMap.ofRaw monogonMap⟩

private theorem loopFilling_zero :
    loopFilling (loopBlackAt 0) = ⟨1, BoundaryMap.ofRaw singleEdgeMap⟩ := by
  simp [loopFilling, loopBlackAt]

private theorem loopFilling_one :
    loopFilling (loopBlackAt 1) = ⟨2, BoundaryMap.ofRaw monogonMap⟩ := by
  simp [loopFilling, loopBlackAt]

private theorem loopFilling_simple (b : BGW.Looptrees.BlackVertex loopTree) :
    (loopFilling b).2.IsSimpleBoundary := by
  rcases loopBlack_address b with hb | hb
  · have h : b = loopBlackAt 0 := loopBlack_eq_zero hb
    subst b
    rw [loopFilling_zero, BoundaryMap.isSimpleBoundary_ofRaw]
    exact single_exterior_card.trans single_perimeter.symm
  · have h : b = loopBlackAt 1 := loopBlack_eq_one hb
    subst b
    rw [loopFilling_one, BoundaryMap.isSimpleBoundary_ofRaw]
    exact monogon_simple

private theorem loopFilling_perimeter (b : BGW.Looptrees.BlackVertex loopTree) :
    (loopFilling b).2.perimeter = childCount loopTree b.1.1 + 1 := by
  by_cases hb : b.1.1 = [0]
  · have hf : loopFilling b = ⟨1, BoundaryMap.ofRaw singleEdgeMap⟩ := by
      simp [loopFilling, hb]
    rw [hf, BoundaryMap.perimeter_ofRaw, single_perimeter, hb]
    decide
  · have hf : loopFilling b = ⟨2, BoundaryMap.ofRaw monogonMap⟩ := by
      simp [loopFilling, hb]
    have hb' : b.1.1 = [0, 0, 0] := (loopBlack_address b).resolve_left hb
    rw [hf, BoundaryMap.perimeter_ofRaw, monogon_perimeter, hb']
    decide

private def loopData : ScoopData :=
  ⟨⟨loopTree, by decide⟩, fun b =>
    ⟨loopFilling b, loopFilling_simple b, loopFilling_perimeter b⟩⟩

private def loopRawFilling (b : BGW.Looptrees.BlackVertex loopTree) :
    RawBoundaryMap (loopData.2 b).1.1 :=
  if hb : b.1.1 = [0] then
    cast (congrArg RawBoundaryMap (by simp [loopData, loopFilling, hb])) singleEdgeMap
  else
    cast (congrArg RawBoundaryMap (by simp [loopData, loopFilling, hb])) monogonMap

private theorem loopRawFilling_zero : loopRawFilling (loopBlackAt 0) = singleEdgeMap := by
  simp [loopRawFilling, loopData, loopFilling, loopBlackAt]
  exact eq_of_heq (cast_heq _ _)

private theorem loopRawFilling_one : loopRawFilling (loopBlackAt 1) = monogonMap := by
  simp [loopRawFilling, loopData, loopFilling, loopBlackAt]
  exact eq_of_heq (cast_heq _ _)

private theorem loopData_zero :
    (loopData.2 (loopBlackAt 0)).1 = ⟨1, BoundaryMap.ofRaw singleEdgeMap⟩ := by
  exact loopFilling_zero

private theorem loopData_one :
    (loopData.2 (loopBlackAt 1)).1 = ⟨2, BoundaryMap.ofRaw monogonMap⟩ := by
  exact loopFilling_one

private def loopGlueDarts :
    (Σ b : BGW.Looptrees.BlackVertex loopTree, Fin (2 * (loopData.2 b).1.1)) ≃ Fin 6 where
  toFun x := if hb : x.1.1.1 = [0] then
    ⟨x.2.1 + 4, by
      have hx := x.2.2
      have hf : loopFilling x.1 = ⟨1, BoundaryMap.ofRaw singleEdgeMap⟩ := by
        simp [loopFilling, hb]
      simp only [loopData, hf] at hx
      omega⟩
  else
    ⟨x.2.1, by
      have hx := x.2.2
      have hf : loopFilling x.1 = ⟨2, BoundaryMap.ofRaw monogonMap⟩ := by
        simp [loopFilling, hb]
      simp only [loopData, hf] at hx
      omega⟩
  invFun d := if hd : d.1 < 4 then
    ⟨loopBlackAt 1, ⟨d.1, by simp only [loopData_one]; omega⟩⟩
  else
    ⟨loopBlackAt 0, ⟨d.1 - 4, by simp only [loopData_zero]; omega⟩⟩
  left_inv x := by
    obtain ⟨b, d⟩ := x
    by_cases hb : b.1.1 = [0]
    · have h : b = loopBlackAt 0 := loopBlack_eq_zero hb
      subst b
      apply Sigma.ext rfl
      apply heq_of_eq
      apply Fin.ext
      simp [hb]
    · have hb' : b.1.1 = [0, 0, 0] := (loopBlack_address b).resolve_left hb
      have h : b = loopBlackAt 1 := loopBlack_eq_one hb'
      subst b
      have hdlt : d.1 < 4 := by
        have hx := d.2
        simp only [loopData_one] at hx
        omega
      simp [hb, hdlt]
  right_inv d := by
    fin_cases d <;> decide +revert

private theorem loopData_glue :
    loopData.glue = ⟨3, BoundaryMap.ofRaw loopIsthmusMap⟩ := by
  refine loopData.glue_eq_ofRaw_of_dartEquiv loopIsthmusMap
    loopRawFilling (fun b => by
      rcases loopBlack_address b with hb | hb
      · have h₀ : b = loopBlackAt 0 := loopBlack_eq_zero hb
        subst b
        rw [loopRawFilling_zero]
        rfl
      · have h₁ : b = loopBlackAt 1 := loopBlack_eq_one hb
        subst b
        rw [loopRawFilling_one]
        rfl) loopGlueDarts ?_ ?_ ?_
      (loopBlackAt 0) rfl ?_
  · intro b d
    rcases loopBlack_address b with hb | hb
    · have h₀ : b = loopBlackAt 0 := loopBlack_eq_zero hb
      subst b
      change Fin 2 at d
      rw [loopRawFilling_zero]
      fin_cases d <;> decide +revert
    · have h₁ : b = loopBlackAt 1 := loopBlack_eq_one hb
      subst b
      change Fin 4 at d
      rw [loopRawFilling_one]
      fin_cases d <;> decide +revert
  · intro b d hd
    by_cases hb : b.1.1 = [0]
    · have h₀ : b = loopBlackAt 0 := loopBlack_eq_zero hb
      subst b
      change Fin 2 at d
      rw [loopRawFilling_zero] at hd ⊢
      exact (hd (single_all_external d)).elim
    · have hb' : b.1.1 = [0, 0, 0] := (loopBlack_address b).resolve_left hb
      have h₁ : b = loopBlackAt 1 := loopBlack_eq_one hb'
      subst b
      change Fin 4 at d
      rw [loopRawFilling_one] at hd ⊢
      fin_cases d
      · exact (hd ((monogon_isExternal 0).mpr rfl)).elim
      all_goals decide +revert
  · intro b b' j j' i hi hb hj hb' hj'
    change i < 3 at hi
    have hvals : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hvals with rfl | rfl | rfl
    · have h₀ : b = loopBlackAt 0 := loopBlack_eq_zero hb.symm
      have h₁ : b' = loopBlackAt 1 := loopBlack_eq_one hb'.symm
      subst b b' j j'
      change loopGlueDarts ⟨loopBlackAt 1, (monogonMap.externalWalk 0).1⟩ =
        loopIsthmusMap.rotation.facePerm
          (loopGlueDarts ⟨loopBlackAt 0, (singleEdgeMap.externalWalk 0).1⟩)
      rw [monogonMap.externalWalk_apply, singleEdgeMap.externalWalk_apply]
      decide
    · have h₀ : b = loopBlackAt 1 := loopBlack_eq_one hb.symm
      have h₁ : b' = loopBlackAt 0 := loopBlack_eq_zero hb'.symm
      subst b b' j j'
      change loopGlueDarts ⟨loopBlackAt 0, (singleEdgeMap.externalWalk 1).1⟩ =
        loopIsthmusMap.rotation.facePerm
          (loopGlueDarts ⟨loopBlackAt 1, (monogonMap.externalWalk 0).1⟩)
      rw [monogonMap.externalWalk_apply, singleEdgeMap.externalWalk_apply]
      decide
    · have h₀ : b = loopBlackAt 0 := loopBlack_eq_zero hb.symm
      have h₁ : b' = loopBlackAt 0 := loopBlack_eq_zero hb'.symm
      subst b b' j j'
      change loopGlueDarts ⟨loopBlackAt 0, (singleEdgeMap.externalWalk 0).1⟩ =
        loopIsthmusMap.rotation.facePerm
          (loopGlueDarts ⟨loopBlackAt 0, (singleEdgeMap.externalWalk 1).1⟩)
      rw [singleEdgeMap.externalWalk_apply, singleEdgeMap.externalWalk_apply]
      decide
  · rw [loopRawFilling_zero]
    decide

private theorem loop_split :
    (BoundaryMap.ofRaw loopIsthmusMap).scoopSplit = loopData := by
  rw [← ScoopData.scoopSplit_glue loopData]
  exact (congrArg (fun M : Σ m, BoundaryMap m => M.2.scoopSplit) loopData_glue).symm

private theorem loop_inner_sum :
    (1 : ℕ) = ∑ᶠ b, (loopData.2 b).1.2.innerVertexCount := by
  let E : Fin 2 ≃ BGW.Looptrees.BlackVertex loopTree := loopBlackEquiv.symm
  let f : BGW.Looptrees.BlackVertex loopTree → ℕ := fun b =>
    (loopData.2 b).1.2.innerVertexCount
  have h0 : E 0 = loopBlackAt 0 := rfl
  have h1 : E 1 = loopBlackAt 1 := rfl
  have hsum : ∑ᶠ i : Fin 2, f (E i) = f (E 0) + f (E 1) := by
    rw [finsum_eq_sum_of_fintype, Fin.sum_univ_two]
  calc
    1 = f (E 0) + f (E 1) := by
      rw [h0, h1]
      exact (by rw [singleEdgeMap_innerVertexCount, monogon_innerVertexCount] :
        1 = (BoundaryMap.ofRaw singleEdgeMap).innerVertexCount +
          (BoundaryMap.ofRaw monogonMap).innerVertexCount)
    _ = ∑ᶠ i : Fin 2, f (E i) := hsum.symm
    _ = ∑ᶠ b : BGW.Looptrees.BlackVertex loopTree, f b := finsum_comp_equiv E
    _ = _ := rfl

/-- The concrete additivity fixture reduces to `1 = 0 + 1` on the two identified fillings. -/
example : (BoundaryMap.ofRaw loopIsthmusMap).innerVertexCount =
    ∑ᶠ b, ((BoundaryMap.ofRaw loopIsthmusMap).scoopSplit.2 b).1.2.innerVertexCount := by
  have h := innerVertexCount_eq_finsum_filling (BoundaryMap.ofRaw loopIsthmusMap)
  rw [loop_split] at h
  calc
    _ = 1 := h.trans loop_inner_sum.symm
    _ = ∑ᶠ b, (loopData.2 b).1.2.innerVertexCount := loop_inner_sum
    _ = _ := by rw [loop_split]

private def pinchedTree : PlaneTree := node [node [leaf], node [leaf]]
private theorem pinchedBlack_address (b : BGW.Looptrees.BlackVertex pinchedTree) :
    b.1.1 = [0] ∨ b.1.1 = [1] := by
  have h := (PlaneTree.mem_vertices_iff _ _).mpr b.1.2
  change b.1.1 ∈ [[], [0], [0, 0], [1], [1, 0]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h
  · have ho := b.2
    rw [h] at ho
    exact (by decide : ¬ Odd ([ ] : List ℕ).length) ho |>.elim
  · exact Or.inl h
  · have ho := b.2
    rw [h] at ho
    exact (by decide : ¬ Odd ([0, 0] : List ℕ).length) ho |>.elim
  · exact Or.inr h
  · have ho := b.2
    rw [h] at ho
    exact (by decide : ¬ Odd ([1, 0] : List ℕ).length) ho |>.elim
private def pinchedBlackAt (i : Fin 2) : BGW.Looptrees.BlackVertex pinchedTree :=
  ⟨⟨[i.val], (PlaneTree.isVertex_singleton_iff _ _).mpr (by
    simpa [pinchedTree, PlaneTree.rootDegree] using i.isLt)⟩, ⟨0, rfl⟩⟩
private def pinchedBlackEquiv : BGW.Looptrees.BlackVertex pinchedTree ≃ Fin 2 where
  toFun b := if b.1.1 = [0] then 0 else 1
  invFun := pinchedBlackAt
  left_inv b := by
    apply Subtype.ext
    apply Subtype.ext
    rcases pinchedBlack_address b with h | h <;> simp [h, pinchedBlackAt]
  right_inv i := by fin_cases i <;> rfl
private def pinchedData : ScoopData :=
  ⟨⟨pinchedTree, by decide⟩, fun b =>
    ⟨⟨1, BoundaryMap.ofRaw singleEdgeMap⟩, by
      rw [BoundaryMap.isSimpleBoundary_ofRaw]
      exact single_exterior_card.trans single_perimeter.symm, by
      rw [BoundaryMap.perimeter_ofRaw, single_perimeter]
      rcases pinchedBlack_address b with h | h <;> rw [h] <;> decide⟩⟩
private def pinchedGlueDarts :
    (Σ b : BGW.Looptrees.BlackVertex pinchedTree, Fin (2 * (pinchedData.2 b).1.1)) ≃ Fin 4 :=
  (Equiv.sigmaCongrLeft (β := fun _ => Fin 2) pinchedBlackEquiv).trans
    ((Equiv.sigmaEquivProd _ _).trans (finProdFinEquiv.trans (Equiv.swap 2 3)))
private theorem pinchedData_glue :
    pinchedData.glue = ⟨2, BoundaryMap.ofRaw pinchedPath⟩ := by
  refine pinchedData.glue_eq_ofRaw_of_dartEquiv pinchedPath (fun _ => singleEdgeMap)
    (fun _ => rfl) pinchedGlueDarts ?_ ?_ ?_ (pinchedBlackAt 0) rfl ?_
  · intro b d
    generalize hq : pinchedBlackEquiv b = q
    have hb : b = pinchedBlackAt q := by
      rw [← hq]
      exact (pinchedBlackEquiv.symm_apply_apply b).symm
    subst b
    fin_cases q <;> fin_cases d <;> decide +revert
  · intro _ d hd
    exact (hd (single_all_external d)).elim
  · intro b b' j j' i hi hb hj hb' hj'
    change i < 4 at hi
    have hvals : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hvals with rfl | rfl | rfl | rfl
    · have h₀ : b = pinchedBlackAt 0 := Subtype.ext (Subtype.ext hb.symm)
      have h₁ : b' = pinchedBlackAt 0 := Subtype.ext (Subtype.ext hb'.symm)
      subst b b' j j'
      change pinchedGlueDarts ⟨pinchedBlackAt 0, (singleEdgeMap.externalWalk 1).1⟩ =
        pinchedPath.rotation.facePerm
          (pinchedGlueDarts ⟨pinchedBlackAt 0, (singleEdgeMap.externalWalk 0).1⟩)
      rw [singleEdgeMap.externalWalk_apply, singleEdgeMap.externalWalk_apply]; decide
    · have h₀ : b = pinchedBlackAt 0 := Subtype.ext (Subtype.ext hb.symm)
      have h₁ : b' = pinchedBlackAt 1 := Subtype.ext (Subtype.ext hb'.symm)
      subst b b' j j'
      change pinchedGlueDarts ⟨pinchedBlackAt 1, (singleEdgeMap.externalWalk 0).1⟩ =
        pinchedPath.rotation.facePerm
          (pinchedGlueDarts ⟨pinchedBlackAt 0, (singleEdgeMap.externalWalk 1).1⟩)
      rw [singleEdgeMap.externalWalk_apply, singleEdgeMap.externalWalk_apply]; decide
    · have h₀ : b = pinchedBlackAt 1 := Subtype.ext (Subtype.ext hb.symm)
      have h₁ : b' = pinchedBlackAt 1 := Subtype.ext (Subtype.ext hb'.symm)
      subst b b' j j'
      change pinchedGlueDarts ⟨pinchedBlackAt 1, (singleEdgeMap.externalWalk 1).1⟩ =
        pinchedPath.rotation.facePerm
          (pinchedGlueDarts ⟨pinchedBlackAt 1, (singleEdgeMap.externalWalk 0).1⟩)
      rw [singleEdgeMap.externalWalk_apply, singleEdgeMap.externalWalk_apply]; decide
    · have h₀ : b = pinchedBlackAt 1 := Subtype.ext (Subtype.ext hb.symm)
      have h₁ : b' = pinchedBlackAt 0 := Subtype.ext (Subtype.ext hb'.symm)
      subst b b' j j'
      change pinchedGlueDarts ⟨pinchedBlackAt 0, (singleEdgeMap.externalWalk 0).1⟩ =
        pinchedPath.rotation.facePerm
          (pinchedGlueDarts ⟨pinchedBlackAt 1, (singleEdgeMap.externalWalk 1).1⟩)
      rw [singleEdgeMap.externalWalk_apply, singleEdgeMap.externalWalk_apply]; decide
  · decide
example : (BoundaryMap.ofRaw pinchedPath).scoopSplit = pinchedData := by
  rw [← ScoopData.scoopSplit_glue pinchedData]
  exact (congrArg (fun M : Σ n, BoundaryMap n => M.2.scoopSplit) pinchedData_glue).symm

end BGW.RandomMaps.ScoopGlueNarrow
