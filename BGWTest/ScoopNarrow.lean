/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.RandomMaps.Scoop


/-!
# Narrow tests for the rotation-system Euler inequality and scoop decomposition

Explicit quotient equivalences compute the orbit counts. No quotient cardinality is evaluated
with `decide`; finite decisions are used only for the permutations and their relations.
-/

noncomputable section

namespace BGW.RandomMaps.ScoopNarrow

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

private theorem torus_vertex_card : Nat.card (OrbitClass torusVertexPerm) = 1 := by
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

private theorem torus_face_card :
    Nat.card (OrbitClass (torusEdge.trans torusVertexPerm)) = 1 := by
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

private theorem disconnected_vertex_card : Nat.card (OrbitClass (1 : Perm (Fin 4))) = 4 := by
  apply orbitCard_of_representatives _ id id
  · intro d
    rfl
  · intro d
    simp
  · intro i
    rfl

private theorem disconnected_face_card :
    Nat.card (OrbitClass (pinchedEdge.trans (1 : Perm (Fin 4)))) = 2 := by
  apply orbitCard_of_representatives _
    (fun d : Fin 4 => if d = 0 ∨ d = 1 then 0 else 1)
    (fun i : Fin 2 => if i = 0 then 0 else 2)
  · intro d
    fin_cases d <;> decide
  · intro d
    fin_cases d <;>
      first
      | exact SameCycle.refl _ _
      | exact ⟨1, by decide⟩
  · intro i
    fin_cases i <;> decide

example : 2 * (3 + 1) = Nat.card (Fin 4) + 4 := by simp

example : 2 * (Nat.card (OrbitClass pinchedVertexPerm) +
    Nat.card (OrbitClass (pinchedEdge.trans pinchedVertexPerm))) ≤ Nat.card (Fin 4) + 4 := by
  rw [pinched_vertex_card, pinched_face_card]
  simp

example :
    2 * (Nat.card (OrbitClass pinchedVertexPerm) +
      Nat.card (OrbitClass (pinchedEdge.trans pinchedVertexPerm))) ≤ Nat.card (Fin 4) + 4 := by
  have h := card_orbitClass_add_card_orbitClass_le pinchedEdge pinchedVertexPerm
    (by decide) (by decide) pinched_connected
  simpa only [pinched_vertex_card, pinched_face_card] using h

example : Nat.card (OrbitClass pinchedVertexPerm) +
    Nat.card (OrbitClass (pinchedEdge.trans pinchedVertexPerm)) = 2 + 2 := by
  apply le_antisymm
  · have h := card_orbitClass_add_card_orbitClass_le_fin (m := 2) pinchedEdge pinchedVertexPerm
      (by decide) (by decide) pinched_connected
    rw [pinched_vertex_card, pinched_face_card] at h ⊢
  · norm_num [pinched_vertex_card, pinched_face_card]

example : 2 * (Nat.card (OrbitClass (1 : Perm (Fin 2))) +
    Nat.card (OrbitClass ((Equiv.swap 0 1).trans (1 : Perm (Fin 2))))) =
      Nat.card (Fin 2) + 4 := by
  apply le_antisymm
  · have h := card_orbitClass_add_card_orbitClass_le_fin (m := 1)
      (Equiv.swap 0 1) (1 : Perm (Fin 2)) (by decide) (by decide) (by
        apply (rotationConnected_iff _ _).mpr
        intro d e
        fin_cases d <;> fin_cases e <;>
          first
          | exact ⟨[], by simp, by decide⟩
          | exact ⟨[Equiv.swap 0 1], by simp, by decide⟩)
    rw [single_vertex_card, single_face_card] at h ⊢
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at h ⊢
    omega
  · rw [single_vertex_card, single_face_card]
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    norm_num

example : Nat.card (OrbitClass loopIsthmusVertexPerm) +
    Nat.card (OrbitClass (loopIsthmusEdge.trans loopIsthmusVertexPerm)) = 3 + 2 := by
  apply le_antisymm
  · have h := card_orbitClass_add_card_orbitClass_le_fin (m := 3)
      loopIsthmusEdge loopIsthmusVertexPerm (by decide) (by decide) loopIsthmus_connected
    rw [loopIsthmus_vertex_card, loopIsthmus_face_card] at h ⊢
  · norm_num [loopIsthmus_vertex_card, loopIsthmus_face_card]

example : Nat.card (OrbitClass torusVertexPerm) +
    Nat.card (OrbitClass (torusEdge.trans torusVertexPerm)) ≤ 2 + 2 := by
  exact card_orbitClass_add_card_orbitClass_le_fin (m := 2) torusEdge torusVertexPerm
    (by decide) (by decide) torus_connected

example : Nat.card (OrbitClass torusVertexPerm) +
    Nat.card (OrbitClass (torusEdge.trans torusVertexPerm)) < 2 + 2 := by
  have h := card_orbitClass_add_card_orbitClass_le_fin (m := 2) torusEdge torusVertexPerm
    (by decide) (by decide) torus_connected
  rw [torus_vertex_card, torus_face_card] at h ⊢
  omega

example : ¬RotationConnected pinchedEdge (1 : Perm (Fin 4)) := by
  intro h
  rw [rotationConnected_iff] at h
  obtain ⟨gs, hgs, hbad⟩ := h 0 2
  have hfold (x : Fin 4) (words : List (Perm (Fin 4)))
      (hw : ∀ g ∈ words, g = pinchedEdge ∨ g = pinchedEdge.symm ∨
        g = (1 : Perm (Fin 4)) ∨ g = (1 : Perm (Fin 4)).symm) :
      words.foldl (fun d g => g d) x = x ∨
        words.foldl (fun d g => g d) x = pinchedEdge x := by
    induction words generalizing x with
    | nil => exact Or.inl rfl
    | cons g words ih =>
      rcases hw g List.mem_cons_self with rfl | rfl | rfl | rfl
      · rw [List.foldl_cons]
        have hi := ih (pinchedEdge x) (fun q hq => hw q (List.mem_cons_of_mem _ hq))
        have hsquare : pinchedEdge (pinchedEdge x) = x := by fin_cases x <;> decide
        rw [hsquare] at hi
        exact hi.symm
      · have he : pinchedEdge.symm x = pinchedEdge x := by fin_cases x <;> decide
        rw [List.foldl_cons, he]
        have hi := ih (pinchedEdge x) (fun q hq => hw q (List.mem_cons_of_mem _ hq))
        have hsquare : pinchedEdge (pinchedEdge x) = x := by fin_cases x <;> decide
        rw [hsquare] at hi
        exact hi.symm
      · exact ih x (fun q hq => hw q (List.mem_cons_of_mem _ hq))
      · exact ih x (fun q hq => hw q (List.mem_cons_of_mem _ hq))
  rcases hfold 0 gs hgs with hzero | hone
  · rw [hbad] at hzero
    exact (by decide : (2 : Fin 4) ≠ 0) hzero
  · rw [hbad] at hone
    norm_num [pinchedEdge, Equiv.swap_apply_def] at hone

example : 2 * (Nat.card (OrbitClass (1 : Perm (Fin 4))) +
    Nat.card (OrbitClass (pinchedEdge.trans (1 : Perm (Fin 4))))) >
      Nat.card (Fin 4) + 4 := by
  rw [disconnected_vertex_card, disconnected_face_card]
  simp

private theorem empty_vertex_card : Nat.card (OrbitClass (1 : Perm (Fin 0))) = 0 := by
  apply orbitCard_of_representatives _ id id
  · intro d
    exact Fin.elim0 d
  · intro d
    exact Fin.elim0 d
  · intro i
    exact Fin.elim0 i

private theorem empty_face_card : Nat.card (OrbitClass ((1 : Perm (Fin 0)).trans 1)) = 0 := by
  apply orbitCard_of_representatives _ id id
  · intro d
    exact Fin.elim0 d
  · intro d
    exact Fin.elim0 d
  · intro i
    exact Fin.elim0 i

private theorem empty_connected : RotationConnected (1 : Perm (Fin 0)) 1 := by
  apply (rotationConnected_iff _ _).mpr
  intro d
  exact Fin.elim0 d

example : 2 * (Nat.card (OrbitClass (1 : Perm (Fin 0))) +
    Nat.card (OrbitClass ((1 : Perm (Fin 0)).trans 1))) ≤ Nat.card (Fin 0) + 4 := by
  have h := card_orbitClass_add_card_orbitClass_le (1 : Perm (Fin 0)) 1
    (by decide) (by decide) empty_connected
  simpa only [empty_vertex_card, empty_face_card] using h

example : Nat.card (OrbitClass (1 : Perm (Fin 0))) +
    Nat.card (OrbitClass ((1 : Perm (Fin 0)).trans 1)) ≤ 0 + 2 := by
  have h := card_orbitClass_add_card_orbitClass_le_fin (m := 0) (1 : Perm (Fin 0)) 1
    (by decide) (by decide) empty_connected
  rw [empty_vertex_card, empty_face_card] at h ⊢
  exact h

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

example : ¬pinchedPath.IsSimpleBoundary := by
  change ¬Nat.card pinchedPath.ExteriorVertex = pinchedPath.perimeter
  rw [pinched_exterior_card, pinched_perimeter]
  decide

private theorem pinched_scoopPerm (d : pinchedPath.ExternalDart) :
    (pinchedPath.scoopPerm d).1 = pinchedPath.rotation.edge d.1 := by
  rw [pinchedPath.scoopPerm_apply]
  exact pinchedPath.scoopFacePerm_of_isExternal_edge d.2 (pinched_all_external _)

private theorem pinched_components : Nat.card pinchedPath.Component = 2 := by
  have h := pinchedPath.natCard_component_add_natCard_exteriorVertex
  rw [pinched_exterior_card, pinched_perimeter] at h
  omega

example : pinchedPath.componentEquiv ⟨⟨[0], pinchedPath.isVertex_zero_scoopTree⟩,
    ⟨0, rfl⟩⟩ = orbit pinchedPath.scoopPerm (⟨1, pinched_all_external 1⟩) := by
  rw [pinchedPath.componentEquiv_firstChild, RawBoundaryMap.rootComponent,
    pinchedPath.walkComponent_eq]
  apply congrArg (orbit pinchedPath.scoopPerm)
  apply Subtype.ext
  rw [pinchedPath.externalWalk_apply]
  decide

example :
    (pinchedPath.exteriorEquiv ⟨⟨[], BGW.PlaneTree.isVertex_nil _⟩, ⟨0, rfl⟩⟩).1 =
      orbit pinchedVertexPerm 1 := by
  rw [pinchedPath.exteriorEquiv_rootWhiteVertex]
  rfl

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

example : ∀ c : pinchedPath.Component, pinchedPath.fillingEdges c = 1 :=
  fillingEdges_eq_one _ pinched_components

example : (pinchedPath.rotation.edge
    (pinchedPath.firstDart (pinchedPath.walkComponent 0)).1) = 0 := by
  rw [firstDart_of_first_component_visit _ (by simp), pinchedPath.externalWalk_apply]
  decide

example : (pinchedPath.rotation.edge
    (pinchedPath.firstDart (pinchedPath.walkComponent 2)).1) = 3 := by
  have h : ∀ j < 2, pinchedPath.walkComponent j ≠ pinchedPath.walkComponent 2 := by
    intro j hj
    interval_cases j
    · exact pinched_components_ne
    · rw [← pinched_component_01]
      exact pinched_components_ne
  rw [firstDart_of_first_component_visit _ h, pinchedPath.externalWalk_apply]
  decide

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

example (c : singleEdgeMap.Component) :
    ∃ h : singleEdgeMap.fillingEdges c = 1,
      cast (congrArg BoundaryMap h) (singleEdgeMap.filling c) = BoundaryMap.ofRaw singleEdgeMap :=
  by
    have h := fillingEdges_eq_one _ single_components c
    obtain ⟨S, e, hfill, _, hver, _⟩ := singleEdgeMap.filling_spec c
    refine ⟨h, ?_⟩
    rw [← hfill]
    apply oneEdge_trivial_vertex_eq h S
    intro d
    apply e.injective
    apply Subtype.ext
    rw [hver, singleEdgeMap.scoopVertexPerm_apply,
      singleEdgeMap.scoopFacePerm_of_isExternal_edge (single_all_external _)
        (single_all_external _), singleEdgeMap.rotation.edge_involutive]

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

example : ∃ h : pinchedPath.fillingEdges (pinchedPath.walkComponent 0) = 1,
    cast (congrArg BoundaryMap h)
      (pinchedPath.filling (pinchedPath.walkComponent 0)) =
        BoundaryMap.ofRaw singleEdgeMap :=
  pinched_filling_oneEdge _

example : ∃ h : pinchedPath.fillingEdges (pinchedPath.walkComponent 2) = 1,
    cast (congrArg BoundaryMap h)
      (pinchedPath.filling (pinchedPath.walkComponent 2)) =
        BoundaryMap.ofRaw singleEdgeMap :=
  pinched_filling_oneEdge _

open BGW.PlaneTree

private def sideVertexPerm : Perm (Fin 6) :=
  Equiv.swap 0 4 * Equiv.swap 0 2 * Equiv.swap 1 3

private theorem side_connected : RotationConnected loopIsthmusEdge sideVertexPerm := by
  apply (rotationConnected_iff _ _).mpr
  intro d e
  fin_cases d <;> fin_cases e <;>
    first
    | exact ⟨[], by simp, by decide⟩
    | exact ⟨[loopIsthmusEdge], by simp, by decide⟩
    | exact ⟨[sideVertexPerm], by simp, by decide⟩
    | exact ⟨[loopIsthmusEdge, sideVertexPerm], by simp, by decide⟩
    | exact ⟨[sideVertexPerm, loopIsthmusEdge], by simp, by decide⟩
    | exact ⟨[loopIsthmusEdge, sideVertexPerm, loopIsthmusEdge], by simp, by decide⟩
    | exact ⟨[sideVertexPerm, loopIsthmusEdge, sideVertexPerm], by simp, by decide⟩
    | exact ⟨[loopIsthmusEdge, sideVertexPerm, loopIsthmusEdge, sideVertexPerm],
        by simp, by decide⟩
    | exact ⟨[sideVertexPerm, loopIsthmusEdge, sideVertexPerm, loopIsthmusEdge],
        by simp, by decide⟩
    | exact ⟨[loopIsthmusEdge, sideVertexPerm, loopIsthmusEdge, sideVertexPerm,
        loopIsthmusEdge], by simp, by decide⟩

private theorem side_vertex_card : Nat.card (OrbitClass sideVertexPerm) = 3 := by
  apply orbitCard_of_representatives _
    (fun d : Fin 6 => if d = 0 ∨ d = 2 ∨ d = 4 then 0 else if d = 5 then 2 else 1)
    (fun i : Fin 3 => if i = 0 then 0 else if i = 2 then 5 else 1)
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

private def sideFacePerm : Perm (Fin 6) := loopIsthmusEdge.trans sideVertexPerm

private theorem side_face_card : Nat.card (OrbitClass sideFacePerm) = 2 := by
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

private def sideRotation : PlanarRotationSystem 3 where
  edge := loopIsthmusEdge
  vertex := sideVertexPerm
  edge_involutive := loopIsthmusMap.rotation.edge_involutive
  edge_fixedPointFree := loopIsthmusMap.rotation.edge_fixedPointFree
  connected := side_connected
  genus_zero := by
    change Nat.card (OrbitClass sideVertexPerm) + Nat.card (OrbitClass sideFacePerm) = 3 + 2
    rw [side_vertex_card, side_face_card]
private def sideMap : RawBoundaryMap 3 := ⟨sideRotation, 0⟩
private def onRightFace (d : Fin 6) : Bool := decide (d = 1 ∨ d = 2)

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

private theorem side_right_card :
    Nat.card {d // orbit sideFacePerm d = orbit sideFacePerm (loopIsthmusEdge 0)} = 2 := by
  rw [orbit_card_of_flag sideFacePerm onRightFace (by decide) (loopIsthmusEdge 0) true (by decide)]
  · decide
  · intro d hd
    fin_cases d <;> first
      | exact False.elim (by revert hd; decide)
      | exact SameCycle.refl _ _
      | exact ⟨1, by decide⟩

example : sideMap.perimeter = 2 := by
  rw [sideMap.perimeter_eq_faceDegree]
  simpa [RawBoundaryMap.externalFace, PlanarRotationSystem.faceDegree,
    PlanarRotationSystem.facePerm, sideMap, sideRotation, sideFacePerm] using side_right_card

example : Nat.card {d // orbit sideFacePerm d = orbit sideFacePerm 0} = 4 := by
  rw [orbit_card_of_flag sideFacePerm onRightFace (by decide) 0 false (by decide)]
  · decide
  · intro d hd
    fin_cases d <;> first
      | exact False.elim (by revert hd; decide)
      | exact SameCycle.refl _ _
      | exact ⟨1, by decide⟩
      | exact ⟨2, by decide⟩
      | exact ⟨3, by decide⟩

example : loopIsthmusMap.IsTriangulation := by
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


end BGW.RandomMaps.ScoopNarrow
