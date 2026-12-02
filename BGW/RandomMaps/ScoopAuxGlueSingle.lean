/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomMaps.ScoopAuxGlueCounting
public import BGW.RandomMaps.ScoopAuxSplitFill
import all BGW.RandomMaps.ScoopAuxGlueOrbitCounting
import all BGW.RandomMaps.ScoopAuxGlueCounting

/-!
# The single-edge boundary map

Elementary orbit computations and the uniqueness of the two-dart model.
-/

public section

noncomputable section

namespace BGW.RandomMaps

private theorem singleEdge_involutive (d : Fin (2 * 1)) :
    Equiv.swap (0 : Fin (2 * 1)) 1 (Equiv.swap 0 1 d) = d :=
  Equiv.swap_apply_self 0 1 d

private theorem singleEdge_fixedPointFree (d : Fin (2 * 1)) :
    Equiv.swap (0 : Fin (2 * 1)) 1 d ≠ d := by
  fin_cases d <;> decide

private theorem singleEdge_connected :
    RotationConnected (Equiv.swap (0 : Fin (2 * 1)) 1) 1 := by
  change ∀ d e : Fin (2 * 1), ∃ gs : List (Equiv.Perm (Fin (2 * 1))),
    (∀ g ∈ gs, g = Equiv.swap 0 1 ∨ g = (Equiv.swap 0 1).symm ∨
      g = 1 ∨ g = (1 : Equiv.Perm (Fin (2 * 1))).symm) ∧
    gs.foldl (fun x g => g x) d = e
  intro d e
  fin_cases d <;> fin_cases e
  · exact ⟨[], by simp, rfl⟩
  · exact ⟨[Equiv.swap 0 1], by simp, rfl⟩
  · exact ⟨[Equiv.swap 0 1], by simp, rfl⟩
  · exact ⟨[], by simp, rfl⟩

private theorem singleEdge_vertex_card :
    Nat.card (OrbitClass (1 : Equiv.Perm (Fin (2 * 1)))) = 2 := by
  exact natCard_orbit_of_flag 1 id id (by simp)
    (fun d => Equiv.Perm.SameCycle.refl _ _) (fun i => rfl)

private theorem singleEdge_face_card :
    Nat.card (OrbitClass (Equiv.swap (0 : Fin (2 * 1)) 1)) = 1 := by
  let p : Equiv.Perm (Fin (2 * 1)) := Equiv.swap 0 1
  change Nat.card (OrbitClass p) = 1
  apply natCard_orbit_of_flag p (fun _ => 0) (fun _ => 0)
  · intro d
    rfl
  · intro d
    fin_cases d
    · exact Equiv.Perm.SameCycle.refl _ _
    · exact ⟨1, by decide⟩
  · intro i
    exact Subsingleton.elim _ _

private theorem singleEdge_genus_zero :
    Nat.card (OrbitClass (1 : Equiv.Perm (Fin (2 * 1)))) +
      Nat.card (OrbitClass ((Equiv.swap (0 : Fin (2 * 1)) 1).trans 1)) = 1 + 2 := by
  change Nat.card (OrbitClass (1 : Equiv.Perm (Fin (2 * 1)))) +
    Nat.card (OrbitClass (Equiv.swap (0 : Fin (2 * 1)) 1)) = 1 + 2
  rw [singleEdge_vertex_card, singleEdge_face_card]

/-- The single-edge map `𝕋_{2,2}`: two darts exchanged by `edge`, trivial rotation, root `0`.
In [CurienKortchemski2015, §2.3], it closes a doubled edge into a single one. -/
def singleEdge : BoundaryMap 1 :=
  BoundaryMap.ofRaw
    { rotation :=
        { edge := Equiv.swap 0 1
          vertex := 1
          edge_involutive := singleEdge_involutive
          edge_fixedPointFree := singleEdge_fixedPointFree
          connected := singleEdge_connected
          genus_zero := singleEdge_genus_zero }
      rootDart := 0 }

private def singleEdgeRep : RawBoundaryMap 1 :=
  { rotation :=
      { edge := Equiv.swap 0 1
        vertex := 1
        edge_involutive := singleEdge_involutive
        edge_fixedPointFree := singleEdge_fixedPointFree
        connected := singleEdge_connected
        genus_zero := singleEdge_genus_zero }
    rootDart := 0 }

private theorem singleEdge_eq_ofRaw : singleEdge = BoundaryMap.ofRaw singleEdgeRep := rfl

private theorem singleEdge_external (d : Fin (2 * 1)) : singleEdgeRep.IsExternal d := by
  change (Equiv.swap (0 : Fin (2 * 1)) 1).SameCycle 1 d
  fin_cases d
  · exact ⟨1, by decide⟩
  · exact Equiv.Perm.SameCycle.refl _ _

private theorem singleEdge_perimeter_aux : singleEdge.perimeter = 2 := by
  rw [singleEdge_eq_ofRaw, BoundaryMap.perimeter_ofRaw]
  change Nat.card singleEdgeRep.ExternalDart = 2
  let E : singleEdgeRep.ExternalDart ≃ Fin (2 * 1) :=
    { toFun := Subtype.val
      invFun := fun d => ⟨d, singleEdge_external d⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa using Nat.card_congr E

private theorem singleEdge_innerVertexCount_aux : singleEdge.innerVertexCount = 0 := by
  rw [singleEdge_eq_ofRaw, BoundaryMap.innerVertexCount_ofRaw]
  let P := {v : OrbitClass singleEdgeRep.rotation.vertex //
    ∀ d, orbit singleEdgeRep.rotation.vertex d = v → ¬ singleEdgeRep.IsExternal d}
  let _ : IsEmpty P := ⟨fun v => by
    obtain ⟨d, hd⟩ := Quotient.exists_rep v.1
    exact v.2 d hd (singleEdge_external d)⟩
  exact Nat.card_of_isEmpty

private theorem singleEdge_simple_aux : singleEdge.IsSimpleBoundary := by
  rw [singleEdge_eq_ofRaw, BoundaryMap.isSimpleBoundary_ofRaw]
  have h := singleEdgeRep.natCard_vertex_eq_inner_add_exterior
  have hi : singleEdgeRep.innerVertexCount = 0 := by
    rw [← BoundaryMap.innerVertexCount_ofRaw, ← singleEdge_eq_ofRaw]
    exact singleEdge_innerVertexCount_aux
  change Nat.card singleEdgeRep.ExteriorVertex = singleEdgeRep.perimeter
  change Nat.card (OrbitClass (1 : Equiv.Perm (Fin (2 * 1)))) = _ at h
  rw [singleEdge_vertex_card, hi] at h
  have hp : singleEdgeRep.perimeter = 2 := by
    have h' := singleEdge_perimeter_aux
    rw [singleEdge_eq_ofRaw, BoundaryMap.perimeter_ofRaw] at h'
    exact h'
  omega

private theorem singleEdge_triangulation_aux : singleEdge.IsTriangulation := by
  rw [singleEdge_eq_ofRaw, BoundaryMap.isTriangulation_ofRaw]
  intro f hf
  exfalso
  apply hf
  induction f using Quotient.inductionOn with
  | _ d =>
    apply Quotient.sound
    change (Equiv.swap (0 : Fin (2 * 1)) 1).SameCycle d
      ((Equiv.swap (0 : Fin (2 * 1)) 1) 0)
    fin_cases d
    · exact ⟨-1, by decide⟩
    · exact Equiv.Perm.SameCycle.refl _ _

private theorem perm_finTwo_eq_one_of_two_orbits (p : Equiv.Perm (Fin (2 * 1)))
    (hcard : Nat.card (OrbitClass p) = 2) : p = 1 := by
  apply Equiv.ext
  intro d
  by_contra hd
  have hone (x : Fin (2 * 1)) : p.SameCycle x d := by
    fin_cases d
    · have hp : p 0 = 1 := by
        apply Fin.ext
        have hlt := (p 0).isLt
        have hne : (p 0).val ≠ 0 := fun h => hd (Fin.ext h)
        simp only [Fin.val_one]
        omega
      fin_cases x
      · exact Equiv.Perm.SameCycle.refl _ _
      · refine ⟨-1, ?_⟩
        simp only [zpow_neg, zpow_one]
        apply p.injective
        simpa using hp.symm
    · have hp : p 1 = 0 := by
        apply Fin.ext
        have hlt := (p 1).isLt
        have hne : (p 1).val ≠ 1 := fun h => hd (Fin.ext h)
        simp only [Fin.val_zero]
        omega
      fin_cases x
      · refine ⟨-1, ?_⟩
        simp only [zpow_neg, zpow_one]
        apply p.injective
        simpa using hp.symm
      · exact Equiv.Perm.SameCycle.refl _ _
  have hc : Nat.card (OrbitClass p) = 1 := by
    apply natCard_orbit_of_flag p (fun _ => 0) (fun _ => d)
    · intro x
      rfl
    · exact hone
    · intro i
      exact Subsingleton.elim _ _
  omega

private theorem raw_iso_singleEdgeRep (R : RawBoundaryMap 1)
    (hSimple : R.IsSimpleBoundary) (hp : R.perimeter = 2)
    (hinner : R.innerVertexCount = 0) : RawBoundaryMapIso R singleEdgeRep := by
  have hV := R.natCard_vertex_eq_inner_add_exterior
  rw [hinner, hSimple, hp] at hV
  have hvertex : R.rotation.vertex = 1 := by
    apply perm_finTwo_eq_one_of_two_orbits
    omega
  have hedge : R.rotation.edge = Equiv.swap 0 1 := by
    apply Equiv.ext
    intro d
    fin_cases d
    · have he : R.rotation.edge 0 = 1 := by
        apply Fin.ext
        have hlt := (R.rotation.edge 0).isLt
        have hne : (R.rotation.edge 0).val ≠ 0 := fun h =>
          R.rotation.edge_fixedPointFree 0 (Fin.ext h)
        simp only [Fin.val_one]
        omega
      simpa using he
    · have he : R.rotation.edge 1 = 0 := by
        apply Fin.ext
        have hlt := (R.rotation.edge 1).isLt
        have hne : (R.rotation.edge 1).val ≠ 1 := fun h =>
          R.rotation.edge_fixedPointFree 1 (Fin.ext h)
        simp only [Fin.val_zero]
        omega
      simpa using he
  let e : Equiv.Perm (Fin (2 * 1)) :=
    if R.rootDart = 0 then 1 else Equiv.swap 0 1
  refine ⟨e, ?_, ?_, ?_⟩
  · intro d
    by_cases hr : R.rootDart = 0
    · fin_cases d <;> simp [e, hr, hedge, singleEdgeRep]
    · have hr1 : R.rootDart = 1 := by
        apply Fin.ext
        have hlt := R.rootDart.isLt
        have hne : R.rootDart.val ≠ 0 := fun h => hr (Fin.ext h)
        simp only [Fin.val_one]
        omega
      fin_cases d <;> simp [e, hr1, hedge, singleEdgeRep]
  · intro d
    simp [hvertex, singleEdgeRep]
  · by_cases hr : R.rootDart = 0
    · simp [e, hr, singleEdgeRep]
    · have hr1 : R.rootDart = 1 := by
        apply Fin.ext
        have hlt := R.rootDart.isLt
        have hne : R.rootDart.val ≠ 0 := fun h => hr (Fin.ext h)
        simp only [Fin.val_one]
        omega
      simp [e, hr1, singleEdgeRep]

/-- **The `𝕋_{2,2}` convention as a theorem.** A simple-boundary triangulation of perimeter two
without inner vertices is the single-edge map. -/
theorem eq_singleEdge_iff {m : ℕ} (M : BoundaryMap m) :
    (⟨m, M⟩ : Σ k, BoundaryMap k) = ⟨1, singleEdge⟩ ↔
      (M.IsSimpleBoundary ∧ M.perimeter = 2 ∧
        M.IsTriangulation ∧ M.innerVertexCount = 0) := by
  constructor
  · intro h
    have hm : m = 1 := congrArg Sigma.fst h
    subst m
    cases h
    exact ⟨singleEdge_simple_aux, singleEdge_perimeter_aux,
      singleEdge_triangulation_aux, singleEdge_innerVertexCount_aux⟩
  · rintro ⟨hSimple, hp, htri, hinner⟩
    obtain ⟨R, rfl⟩ := BoundaryMap.ofRaw_surjective M
    rw [BoundaryMap.isSimpleBoundary_ofRaw, BoundaryMap.perimeter_ofRaw,
      BoundaryMap.isTriangulation_ofRaw, BoundaryMap.innerVertexCount_ofRaw] at *
    have hm : m = 1 := R.edges_eq_one_of_simple_perimeter_two_triangulation_no_inner
      hSimple hp htri hinner
    subst m
    have hM : BoundaryMap.ofRaw R = singleEdge :=
      (BoundaryMap.ofRaw_eq_iff.mpr (raw_iso_singleEdgeRep R hSimple hp hinner)).trans
        singleEdge_eq_ofRaw.symm
    exact congrArg (fun N : BoundaryMap 1 => (⟨1, N⟩ : Σ k, BoundaryMap k)) hM

end BGW.RandomMaps

end
