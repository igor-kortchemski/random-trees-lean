/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomMaps.Scoop
import BGW.RandomMaps.ScoopAuxSplit
import all BGW.RandomMaps.ScoopAuxSplitTree
import BGW.Tree.Decode

/-!
# Graph fixtures for the rotation-system Euler inequality and scoop decomposition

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
  congr 1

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

example : loopIsthmusMap.scoopTree.degrees = [1, 1, 1, 0] := by
  have hw : Function.Injective loopWhite := by
    intro i j h
    have h' := loopVertexColor_eq_of_orbit_eq h
    fin_cases i <;> fin_cases j <;> first | rfl | exact ((by decide : ¬_) h').elim
  have hb : Function.Injective loopBlack := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact (loop_components_ne h).elim
    · exact (loop_components_ne h.symm).elim
    · rfl
  let w := [Sum.inl (0 : Fin 2), Sum.inr (0 : Fin 2), Sum.inl 1, Sum.inr 1, Sum.inl 1, Sum.inr 0]
  have ht : loopIsthmusMap.scoopTree = node [node [node [leaf]]] := by
    apply scoopTree_eq_of_word loopIsthmusMap (Sum.map loopWhite loopBlack)
      (Sum.map_injective.mpr ⟨hw, hb⟩) w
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

example (d : Fin 6) : loopIsthmusMap.scoopVertexPerm d =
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

example : (loopIsthmusMap.filling (loopIsthmusMap.walkComponent 1)).perimeter = 1 := by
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

private def pinchedExterior (d : Fin 4) : pinchedPath.ExteriorVertex :=
  ⟨orbit pinchedVertexPerm d, ⟨d, pinched_all_external d, rfl⟩⟩

private theorem pinched_exterior_12 : pinchedExterior 1 = pinchedExterior 2 :=
  Subtype.ext pinched_vertex_21.symm

private theorem pinched_graph_edge (d : Fin 4) :
    pinchedPath.scoopGraph.Adj (pinchedExterior d) (pinchedExterior (pinchedEdge d)) := by
  apply (pinchedPath.scoopGraph_adj_iff _ _).mpr
  refine ⟨?_, Or.inl ⟨⟨d, pinched_all_external d⟩, rfl, rfl⟩⟩
  intro h
  have hc := pinchedColor_eq_of_orbit_eq (congrArg Subtype.val h)
  exact (by decide : ∀ d, pinchedColor d ≠ pinchedColor (pinchedEdge d)) d hc

private theorem pinched_endpoints_not_adj :
    ¬pinchedPath.scoopGraph.Adj (pinchedExterior 0) (pinchedExterior 3) := by
  intro h
  rcases ((pinchedPath.scoopGraph_adj_iff _ _).mp h).2 with
    ⟨d, h0, h3⟩ | ⟨d, h3, h0⟩
  · have h0' := pinchedColor_eq_of_orbit_eq h0
    have h3' := pinchedColor_eq_of_orbit_eq h3
    exact (by decide : ∀ d : Fin 4, pinchedColor d = pinchedColor 0 →
      pinchedColor (pinchedEdge d) ≠ pinchedColor 3) d.1 h0' h3'
  · have h3' := pinchedColor_eq_of_orbit_eq h3
    have h0' := pinchedColor_eq_of_orbit_eq h0
    exact (by decide : ∀ d : Fin 4, pinchedColor d = pinchedColor 3 →
      pinchedColor (pinchedEdge d) ≠ pinchedColor 0) d.1 h3' h0'

example : (BGW.Looptrees.contractedGraph (BGW.Multitype.TwoType.jsCollapseEven
    pinchedPath.scoopTree)).dist (pinchedPath.scoopGraphIsoContracted (pinchedExterior 0))
      (pinchedPath.scoopGraphIsoContracted (pinchedExterior 3)) = 2 := by
  have h01 : pinchedPath.scoopGraph.Adj (pinchedExterior 0) (pinchedExterior 1) :=
    pinched_graph_edge 0
  have h23 : pinchedPath.scoopGraph.Adj (pinchedExterior 2) (pinchedExterior 3) :=
    pinched_graph_edge 2
  have h13 : pinchedPath.scoopGraph.Adj (pinchedExterior 1) (pinchedExterior 3) :=
    pinched_exterior_12.symm ▸ h23
  let p := SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons h13 SimpleGraph.Walk.nil)
  have hle : pinchedPath.scoopGraph.dist (pinchedExterior 0) (pinchedExterior 3) ≤ 2 :=
    pinchedPath.scoopGraph.dist_le p
  have hn1 := SimpleGraph.dist_eq_one_iff_adj.not.mpr pinched_endpoints_not_adj
  have hn0 : pinchedPath.scoopGraph.dist (pinchedExterior 0) (pinchedExterior 3) ≠ 0 := by
    apply SimpleGraph.dist_ne_zero_iff_ne_and_reachable.mpr
    refine ⟨?_, ⟨p⟩⟩
    intro he
    exact (by decide : pinchedColor 0 ≠ pinchedColor 3)
      (pinchedColor_eq_of_orbit_eq (congrArg Subtype.val he))
  have hdist := pinchedPath.dist_scoopGraphIsoContracted (pinchedExterior 0) (pinchedExterior 3)
  have ht : pinchedPath.scoopGraph.dist (pinchedExterior 0) (pinchedExterior 3) = 2 := by omega
  rw [BGW.Looptrees.dist_contracted_eq, ht] at hdist
  exact_mod_cast hdist

private def pinchedPathPoint (i : Fin 3) : pinchedPath.ExteriorVertex :=
  pinchedExterior (![0, 1, 3] i)

private def pinchedPathPointEquiv : Fin 3 ≃ pinchedPath.ExteriorVertex := by
  let _ : Fintype pinchedPath.ExteriorVertex := Fintype.ofFinite _
  exact Equiv.ofBijective pinchedPathPoint
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro i j h
      exact pinchedWhite_injective (congrArg Subtype.val h), by
        rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, pinched_exterior_card]⟩)

private def pinchedPathIso : SimpleGraph.pathGraph 3 ≃g pinchedPath.scoopGraph where
  toEquiv := pinchedPathPointEquiv
  map_rel_iff' := by
    intro i j
    change pinchedPath.scoopGraph.Adj (pinchedPathPoint i) (pinchedPathPoint j) ↔ _
    have h01 : pinchedPath.scoopGraph.Adj (pinchedExterior 0) (pinchedExterior 1) := by
      have h := pinched_graph_edge 0
      rw [show pinchedEdge 0 = 1 by decide] at h
      exact h
    have h12 : pinchedPath.scoopGraph.Adj (pinchedExterior 1) (pinchedExterior 3) :=
      pinched_exterior_12.symm ▸ pinched_graph_edge 2
    have h02 : pinchedPath.scoopGraph.Adj (pinchedExterior 0) (pinchedExterior 2) :=
      pinched_exterior_12 ▸ h01
    have h23 : pinchedPath.scoopGraph.Adj (pinchedExterior 2) (pinchedExterior 3) :=
      pinched_exterior_12 ▸ h12
    have hn0 := pinched_endpoints_not_adj
    have hn0' : ¬ pinchedPath.scoopGraph.Adj (pinchedExterior 3) (pinchedExterior 0) :=
      fun h => hn0 (SimpleGraph.Adj.symm h)
    fin_cases i <;> fin_cases j <;>
      simp [pinchedPathPoint, pinched_exterior_12, h02, h23, SimpleGraph.Adj.symm h02,
        SimpleGraph.Adj.symm h23, hn0, hn0', SimpleGraph.pathGraph_adj]

example : pinchedPath.scoopGraph ≃g SimpleGraph.pathGraph 3 :=
  pinchedPath.scoopGraphIsoContracted.trans
    (pinchedPathIso.trans pinchedPath.scoopGraphIsoContracted).symm

private def loopExterior0 : loopIsthmusMap.ExteriorVertex :=
  ⟨orbit loopIsthmusMap.rotation.vertex 0,
    ⟨0, (loopIsthmus_isExternal 0).mpr (by decide), rfl⟩⟩

private def loopExterior5 : loopIsthmusMap.ExteriorVertex :=
  ⟨orbit loopIsthmusMap.rotation.vertex 5,
    ⟨5, (loopIsthmus_isExternal 5).mpr (by decide), rfl⟩⟩

private def loopPathPoint (i : Fin 2) : loopIsthmusMap.ExteriorVertex :=
  ![loopExterior5, loopExterior0] i

private theorem loopPathPoint_val (i : Fin 2) : (loopPathPoint i).1 =
    orbit loopIsthmusVertexPerm (![5, 0] i) := by
  fin_cases i <;> rfl

private theorem loopPathPoint_injective : Function.Injective loopPathPoint := by
  intro i j h
  have hv : orbit loopIsthmusVertexPerm (![5, 0] i) =
      orbit loopIsthmusVertexPerm (![5, 0] j) :=
    (loopPathPoint_val i).symm.trans ((congrArg Subtype.val h).trans (loopPathPoint_val j))
  have hc := loopVertexColor_eq_of_orbit_eq hv
  fin_cases i <;> fin_cases j <;>
    first | rfl | simp_all [loopPathPoint, loopExterior0, loopExterior5, loopVertexColor]

private theorem loopPathPoint_surjective : Function.Surjective loopPathPoint := by
  rintro ⟨q, d, hd, hq⟩
  subst q
  rcases (loopIsthmus_isExternal d).mp hd with rfl | rfl | rfl
  · exact ⟨1, rfl⟩
  · refine ⟨1, Subtype.ext ?_⟩
    change orbit loopIsthmusMap.rotation.vertex 0 = orbit loopIsthmusMap.rotation.vertex 4
    rw [orbit_eq_mk, orbit_eq_mk]
    exact Quotient.sound ⟨3, by decide⟩
  · exact ⟨0, rfl⟩

private def loopPathPointEquiv : Fin 2 ≃ loopIsthmusMap.ExteriorVertex :=
  Equiv.ofBijective loopPathPoint ⟨loopPathPoint_injective, loopPathPoint_surjective⟩

private theorem loop_graph_edge :
    loopIsthmusMap.scoopGraph.Adj (loopPathPoint 0) (loopPathPoint 1) := by
  apply (loopIsthmusMap.scoopGraph_adj_iff _ _).mpr
  refine ⟨?_, Or.inr ⟨⟨4, (loopIsthmus_isExternal 4).mpr (by decide)⟩, ?_, ?_⟩⟩
  · exact loopPathPoint_injective.ne (by decide)
  · change orbit loopIsthmusMap.rotation.vertex 4 = orbit loopIsthmusMap.rotation.vertex 0
    rw [orbit_eq_mk, orbit_eq_mk]
    exact Quotient.sound ⟨1, by decide⟩
  · rfl

private def loopPathIso : SimpleGraph.pathGraph 2 ≃g loopIsthmusMap.scoopGraph where
  toEquiv := loopPathPointEquiv
  map_rel_iff' := by
    intro i j
    change loopIsthmusMap.scoopGraph.Adj (loopPathPoint i) (loopPathPoint j) ↔ _
    fin_cases i <;> fin_cases j <;>
      simp [loop_graph_edge, loop_graph_edge.symm, SimpleGraph.pathGraph_adj]

example : loopIsthmusMap.scoopGraph ≃g SimpleGraph.pathGraph 2 := loopPathIso.symm

private def sideVertexPerm : Perm (Fin 6) :=
  Equiv.swap 0 4 * Equiv.swap 0 2 * Equiv.swap 1 3
private def sideFacePerm : Perm (Fin 6) := loopIsthmusEdge.trans sideVertexPerm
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

example : Nat.card {d // orbit sideFacePerm d = orbit sideFacePerm (loopIsthmusEdge 0)} = 2 := by
  rw [orbit_card_of_flag sideFacePerm onRightFace (by decide) (loopIsthmusEdge 0) true (by decide)]
  · decide
  · intro d hd
    fin_cases d <;> first
      | exact False.elim (by revert hd; decide)
      | exact SameCycle.refl _ _
      | exact ⟨1, by decide⟩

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
  change orbit loopIsthmusMap.rotation.facePerm d ≠ loopIsthmusMap.externalFace at hd
  have hi := mt ((loopIsthmusMap.orbit_eq_externalFace_iff d).mpr) hd
  let flag : Fin 6 → Bool := fun e => decide (e = 0 ∨ e = 4 ∨ e = 5)
  have hr : flag d = false := by simpa [flag, loopIsthmus_isExternal] using hi
  change Nat.card {e // orbit loopIsthmusMap.rotation.facePerm e =
    orbit loopIsthmusMap.rotation.facePerm d} = 3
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
