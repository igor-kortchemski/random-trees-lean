/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomMaps.ScoopAuxSplitBase
import all BGW.RandomMaps.ScoopAuxSplitBase

/-!
# Counts on the external and split permutations

The exterior vertices and simple components form a connected incidence graph. Its edges are
covered by the external darts, yielding a cardinality inequality for the component tree.
-/

@[expose] public section

noncomputable section

namespace BGW.RandomMaps

namespace RawBoundaryMap

variable {m : ℕ} (R : RawBoundaryMap m)

private theorem orbit_vertex_externalWalk_succ (i : ℕ) :
    orbit R.rotation.vertex (R.externalWalk (i + 1)).1 =
      orbit R.rotation.vertex (R.scoopPerm (R.externalWalk i)).1 := by
  have hwalk : (R.externalWalk (i + 1)).1 =
      R.rotation.facePerm (R.externalWalk i).1 := by
    rw [R.externalWalk_apply, R.externalWalk_apply, pow_succ',
      Equiv.Perm.mul_apply]
  rw [hwalk]
  have h := R.orbit_vertex_scoopFacePerm (R.externalWalk i).2
  rw [R.scoopPerm_apply, h]
  apply Quotient.sound
  exact Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _)

private def externalIndexEquiv : Fin R.perimeter ≃ R.ExternalDart :=
  R.externalWalk_finData.choose

private theorem externalIndexEquiv_apply (i : Fin R.perimeter) :
    R.externalIndexEquiv i = R.externalWalk i :=
  R.externalWalk_finData.choose_spec i

private def exteriorAt (i : Fin R.perimeter) : R.ExteriorVertex :=
  ⟨orbit R.rotation.vertex (R.externalIndexEquiv i).1,
    ⟨(R.externalIndexEquiv i).1, (R.externalIndexEquiv i).2, rfl⟩⟩

private def componentAt (i : Fin R.perimeter) : R.Component :=
  orbit R.scoopPerm (R.externalIndexEquiv i)

private theorem exteriorAt_surjective : Function.Surjective R.exteriorAt := by
  rintro ⟨v, d, hd, rfl⟩
  obtain ⟨i, hi⟩ := R.externalIndexEquiv.surjective ⟨d, hd⟩
  exact ⟨i, Subtype.ext (congrArg (orbit R.rotation.vertex) (congrArg Subtype.val hi))⟩

private theorem componentAt_surjective : Function.Surjective R.componentAt := by
  intro c
  refine Quotient.inductionOn c ?_
  intro d
  obtain ⟨i, hi⟩ := R.externalIndexEquiv.surjective d
  exact ⟨i, congrArg (orbit R.scoopPerm) hi⟩

private def previousComponentIndex : Equiv.Perm (Fin R.perimeter) :=
  R.externalIndexEquiv.symm.permCongr R.scoopPerm.symm

private theorem componentAt_previousComponentIndex (i : Fin R.perimeter) :
    R.componentAt (R.previousComponentIndex i) = R.componentAt i := by
  change orbit R.scoopPerm (R.externalIndexEquiv (R.previousComponentIndex i)) = _
  rw [show R.externalIndexEquiv (R.previousComponentIndex i) =
    R.scoopPerm.symm (R.externalIndexEquiv i) by
      simp [previousComponentIndex, Equiv.permCongr_apply]]
  apply Quotient.sound (s := Equiv.Perm.SameCycle.setoid R.scoopPerm)
  change R.scoopPerm.SameCycle (R.scoopPerm.symm (R.externalIndexEquiv i))
    (R.externalIndexEquiv i)
  simpa only [Equiv.apply_symm_apply] using
    (Equiv.Perm.sameCycle_apply_right (f := R.scoopPerm)
      (x := R.scoopPerm.symm (R.externalIndexEquiv i))
      (y := R.scoopPerm.symm (R.externalIndexEquiv i))).mpr
        (Equiv.Perm.SameCycle.refl _ _)

private theorem externalWalk_period :
    R.externalWalk R.perimeter = R.externalWalk 0 := by
  obtain ⟨r, hr, hret, hmin, E, hE⟩ :=
    orbitCycleData R.rotation.facePerm (R.rotation.edge R.rootDart)
  have hcard : r = R.perimeter := by
    have hc := Nat.card_congr E
    change r = Nat.card {e // R.rotation.facePerm.SameCycle
      (R.rotation.edge R.rootDart) e}
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using hc
  apply Subtype.ext
  change (R.rotation.facePerm ^ R.perimeter) (R.rotation.edge R.rootDart) =
    (R.rotation.facePerm ^ 0) (R.rotation.edge R.rootDart)
  rw [← hcard, hret, pow_zero, Equiv.Perm.one_apply]

private theorem externalIndexEquiv_rotate (i : Fin R.perimeter) :
    R.externalIndexEquiv (finRotate R.perimeter i) =
      ⟨R.rotation.facePerm (R.externalIndexEquiv i).1,
        (R.isExternal_facePerm_iff (R.externalIndexEquiv i).1).2
          (R.externalIndexEquiv i).2⟩ := by
  apply Subtype.ext
  rw [R.externalIndexEquiv_apply, R.externalIndexEquiv_apply]
  change (R.rotation.facePerm ^ (finRotate R.perimeter i).1)
    (R.rotation.edge R.rootDart) = R.rotation.facePerm
      ((R.rotation.facePerm ^ i.1) (R.rotation.edge R.rootDart))
  have hval : (finRotate R.perimeter i).1 = (i.1 + 1) % R.perimeter := by
    simp [finRotate_apply, Fin.add_def]
  rw [hval]
  by_cases hi : i.1 + 1 < R.perimeter
  · rw [Nat.mod_eq_of_lt hi, pow_succ', Equiv.Perm.mul_apply]
  · have hip : i.1 + 1 = R.perimeter := by
      have := i.isLt
      omega
    rw [hip, Nat.mod_self]
    have hp := congrArg Subtype.val R.externalWalk_period
    change (R.rotation.facePerm ^ R.perimeter) (R.rotation.edge R.rootDart) =
      (R.rotation.facePerm ^ 0) (R.rotation.edge R.rootDart) at hp
    calc
      _ = (R.rotation.facePerm ^ R.perimeter) (R.rotation.edge R.rootDart) := hp.symm
      _ = (R.rotation.facePerm ^ (i.1 + 1)) (R.rotation.edge R.rootDart) := by rw [hip]
      _ = _ := by rw [pow_succ', Equiv.Perm.mul_apply]

private theorem exteriorAt_rotate_previousComponentIndex (i : Fin R.perimeter) :
    R.exteriorAt (finRotate R.perimeter (R.previousComponentIndex i)) = R.exteriorAt i := by
  apply Subtype.ext
  change orbit R.rotation.vertex
    (R.externalIndexEquiv (finRotate R.perimeter (R.previousComponentIndex i))).1 =
      orbit R.rotation.vertex (R.externalIndexEquiv i).1
  rw [R.externalIndexEquiv_rotate]
  rw [show R.externalIndexEquiv (R.previousComponentIndex i) =
    R.scoopPerm.symm (R.externalIndexEquiv i) by
      simp [previousComponentIndex, Equiv.permCongr_apply]]
  have h := R.orbit_vertex_scoopFacePerm
    (R.scoopPerm.symm (R.externalIndexEquiv i)).2
  rw [← R.scoopPerm_apply, R.scoopPerm.apply_symm_apply] at h
  calc
    _ = orbit R.rotation.vertex
        (R.rotation.edge (R.scoopPerm.symm (R.externalIndexEquiv i)).1) := by
      apply Quotient.sound
      exact Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _)
    _ = _ := h.symm

private theorem natCard_component_add_exterior_le :
    Nat.card R.Component + Nat.card R.ExteriorVertex ≤ R.perimeter + 1 := by
  have hp : 0 < R.perimeter := R.perimeter_pos
  have hc := card_of_connected_indexedIncidenceGraph R.exteriorAt R.componentAt
    (indexedIncidenceGraph_connected_of_rotation hp R.exteriorAt R.componentAt
      R.exteriorAt_surjective R.componentAt_surjective R.previousComponentIndex
      R.componentAt_previousComponentIndex R.exteriorAt_rotate_previousComponentIndex)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.add_comm] using hc

end RawBoundaryMap

end BGW.RandomMaps

end
