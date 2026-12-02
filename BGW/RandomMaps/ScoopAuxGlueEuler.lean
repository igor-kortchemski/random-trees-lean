/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.RandomMaps.ScoopAuxGlueBase
import all BGW.RandomMaps.ScoopAuxGlueOrbitCounting
import all BGW.RandomMaps.ScoopAuxSplitEulerSplit
import all BGW.RandomMaps.ScoopAuxSplitIso

/-!
# Face orbits in the glued permutation

The internal cycles are the disjoint union of the internal cycles of the fillings, and the
external cycle is the contour.
-/

noncomputable section

open BGW.PlaneTree BGW.Looptrees

namespace BGW.RandomMaps.ScoopData

variable (D : ScoopData)

private abbrev IsGlueExternal (x : D.GlueDart) : Prop :=
  (D.fillingRep x.1).IsExternal x.2

private theorem glueFace_preserves_external (x : D.GlueDart) :
    D.IsGlueExternal (D.glueFacePerm x) ↔ D.IsGlueExternal x := by
  classical
  obtain ⟨b, d⟩ := x
  change D.IsGlueExternal (D.glueFaceFun ⟨b, d⟩) ↔ (D.fillingRep b).IsExternal d
  by_cases hd : (D.fillingRep b).IsExternal d
  · rw [glueFaceFun, glueFaceAux, ite_eq_left hd]
    exact iff_of_true ((D.fillingRep _).externalWalk _).2 hd
  · rw [glueFaceFun, glueFaceAux, ite_eq_right hd]
    exact (D.fillingRep b).isExternal_facePerm_iff d

private def glueInternalDarts :
    {x : D.GlueDart // ¬ D.IsGlueExternal x} ≃
      Σ b : BlackVertex D.1.1, {d // ¬ (D.fillingRep b).IsExternal d} where
  toFun x := ⟨x.1.1, ⟨x.1.2, x.2⟩⟩
  invFun x := ⟨⟨x.1, x.2.1⟩, x.2.2⟩
  left_inv := by rintro ⟨⟨_, _⟩, _⟩; rfl
  right_inv := by rintro ⟨_, _, _⟩; rfl

private theorem glueFace_internal_orbit_card
    [Fintype (BlackVertex D.1.1)] :
    Nat.card (OrbitClass (D.glueFacePerm.subtypePerm
      (p := fun x => ¬ D.IsGlueExternal x)
      (fun x => not_congr (D.glueFace_preserves_external x)))) + Nat.card (BlackVertex D.1.1) =
        ∑ᶠ b : BlackVertex D.1.1, Nat.card (OrbitClass (D.fillingRep b).rotation.facePerm) := by
  classical
  let φ (b : BlackVertex D.1.1) := (D.fillingRep b).rotation.facePerm.subtypePerm
    (p := fun d => ¬ (D.fillingRep b).IsExternal d)
    (fun d => not_congr ((D.fillingRep b).isExternal_facePerm_iff d))
  have h : Nat.card (OrbitClass (D.glueFacePerm.subtypePerm
      (p := fun x => ¬ D.IsGlueExternal x)
      (fun x => not_congr (D.glueFace_preserves_external x))))
      = Nat.card (OrbitClass (Equiv.sigmaCongrRight φ)) :=
    Nat.card_congr (orbitEquivOf D.glueInternalDarts (fun x => by
      obtain ⟨⟨b, d⟩, hd⟩ := x
      have hface : D.glueFacePerm ⟨b, d⟩ =
          ⟨b, (D.fillingRep b).rotation.facePerm d⟩ := by
        change D.glueFaceFun ⟨b, d⟩ = _
        rw [glueFaceFun, glueFaceAux, ite_eq_right hd]
      apply D.glueInternalDarts.symm.injective
      exact Subtype.ext hface))
  rw [h, natCard_orbitClass_sigmaCongrRight, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype]
  simp_rw [← (D.fillingRep _).natCard_orbits_face_internal_add_one]
  rw [Finset.sum_add_distrib]
  simp [φ, Nat.card_eq_fintype_card]

private theorem glueFace_card_of_external_transitive
    [Finite D.GlueDart] [Fintype (BlackVertex D.1.1)]
    (r : {x : D.GlueDart // D.IsGlueExternal x})
    (h : ∀ x : {x : D.GlueDart // D.IsGlueExternal x},
      D.glueFacePerm.SameCycle r.1 x.1) :
    Nat.card (OrbitClass D.glueFacePerm) + Nat.card (BlackVertex D.1.1) =
      (∑ᶠ b : BlackVertex D.1.1,
        Nat.card (OrbitClass (D.fillingRep b).rotation.facePerm)) + 1 := by
  let _ := Fintype.ofFinite {x : D.GlueDart // D.IsGlueExternal x}
  classical
  have hsingle : Nat.card (OrbitClass
      (D.glueFacePerm.subtypePerm D.glueFace_preserves_external)) = 1 := by
    apply natCard_orbit_of_flag _ (fun _ => 0) (fun _ => r)
    · intro x
      rfl
    · intro x
      exact (sameCycle_subtypePerm_iff D.glueFacePerm D.glueFace_preserves_external _ _).mpr
        (h x).symm
    · intro i
      exact Subsingleton.elim _ _
  have hsplit := Nat.card_congr (orbitPartition D.glueFacePerm D.glueFace_preserves_external)
  rw [Nat.card_sum, hsingle] at hsplit
  have hf := D.glueFace_internal_orbit_card
  omega

end BGW.RandomMaps.ScoopData

end
