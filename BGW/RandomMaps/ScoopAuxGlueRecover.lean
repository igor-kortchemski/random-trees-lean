/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.RandomMaps.ScoopAuxGlueBase
import all BGW.RandomMaps.ScoopAuxGlueRotation
import all BGW.RandomMaps.ScoopAuxSplitFill
import all BGW.RandomMaps.ScoopAuxSplitIsoMore

/-!
# Components recovered from the glued rotation

Glued external darts recover the original filling components and their exterior walks.
-/

noncomputable section

open BGW.PlaneTree BGW.Looptrees

namespace BGW.RandomMaps.ScoopData

variable (D : ScoopData)

private def gluedExternal (b : BlackVertex D.1.1) (d : (D.fillingRep b).ExternalDart) :
    D.rawGlue.ExternalDart :=
  ⟨D.glueEquiv ⟨b, d.1⟩, (D.rawGlue_isExternal_glueEquiv _).mpr d.2⟩

private theorem scoopPerm_gluedExternal (b : BlackVertex D.1.1)
    (d : (D.fillingRep b).ExternalDart) :
    D.rawGlue.scoopPerm (D.gluedExternal b d) =
      D.gluedExternal b ⟨(D.fillingRep b).rotation.facePerm d.1,
        ((D.fillingRep b).isExternal_facePerm_iff _).mpr d.2⟩ := by
  apply Subtype.ext
  rw [RawBoundaryMap.scoopPerm_apply]
  have hf (x) : D.rawGlue.scoopFacePerm x =
      D.rawGlue.scoopVertexPerm (D.rawGlue.rotation.edge x) := by
    rw [RawBoundaryMap.scoopVertexPerm_apply, D.rawGlue.rotation.edge_involutive]
  rw [hf]
  change D.rawGlue.scoopVertexPerm
    (D.rawGlue.rotation.edge (D.glueEquiv ⟨b, d.1⟩)) = _
  rw [D.rawGlue_edge, D.rawGlue_scoopVertex_glueEquiv]
  rfl

private def dartBlack (z : Fin (2 * D.glueEdges)) : BlackVertex D.1.1 :=
  (D.glueEquiv.symm z).1

private theorem dartBlack_glueEquiv (x : D.GlueDart) : D.dartBlack (D.glueEquiv x) = x.1 := by
  simp [dartBlack]

private theorem dartBlack_edge (z : Fin (2 * D.glueEdges)) :
    D.dartBlack (D.rawGlue.rotation.edge z) = D.dartBlack z := by
  obtain ⟨x, rfl⟩ := D.glueEquiv.surjective z
  rw [D.rawGlue_edge, D.dartBlack_glueEquiv, D.dartBlack_glueEquiv]

private theorem dartBlack_scoopVertex (z : Fin (2 * D.glueEdges)) :
    D.dartBlack (D.rawGlue.scoopVertexPerm z) = D.dartBlack z := by
  obtain ⟨x, rfl⟩ := D.glueEquiv.surjective z
  rw [D.rawGlue_scoopVertex_glueEquiv, D.dartBlack_glueEquiv, D.dartBlack_glueEquiv]

private theorem dartBlack_scoopPerm (z : D.rawGlue.ExternalDart) :
    D.dartBlack (D.rawGlue.scoopPerm z).1 = D.dartBlack z.1 := by
  obtain ⟨x, hx⟩ := D.glueEquiv.surjective z.1
  have he := (D.rawGlue_isExternal_glueEquiv x).mp (hx.symm ▸ z.2)
  have hz : z = D.gluedExternal x.1 ⟨x.2, he⟩ := Subtype.ext hx.symm
  rw [hz, D.scoopPerm_gluedExternal]
  change D.dartBlack (D.glueEquiv ⟨x.1, (D.fillingRep x.1).rotation.facePerm x.2⟩) =
    D.dartBlack (D.glueEquiv ⟨x.1, x.2⟩)
  rw [D.dartBlack_glueEquiv, D.dartBlack_glueEquiv]

private def componentBlack : D.rawGlue.Component → BlackVertex D.1.1 :=
  Quotient.lift (fun d : D.rawGlue.ExternalDart => D.dartBlack d.1) (by
    intro x y h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    rw [← hn]
    clear hn
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, D.dartBlack_scoopPerm, ← ih])

private def componentAtBlack (b : BlackVertex D.1.1) : D.rawGlue.Component :=
  orbit D.rawGlue.scoopPerm (D.gluedExternal b ((D.fillingRep b).externalWalk 0))

private theorem componentBlack_atBlack (b : BlackVertex D.1.1) :
    D.componentBlack (D.componentAtBlack b) = b :=
  D.dartBlack_glueEquiv _

private theorem orbit_scoopPerm_gluedExternal (b : BlackVertex D.1.1)
    (d : (D.fillingRep b).ExternalDart) :
    orbit D.rawGlue.scoopPerm (D.gluedExternal b d) = D.componentAtBlack b := by
  let S := D.fillingRep b
  let p := S.rotation.facePerm.subtypePerm S.isExternal_facePerm_iff
  have hstep (a : S.ExternalDart) :
      D.rawGlue.scoopPerm (D.gluedExternal b a) = D.gluedExternal b (p a) :=
    D.scoopPerm_gluedExternal b a
  have hlocal : p.SameCycle (S.externalWalk 0) d := by
    apply (sameCycle_subtypePerm_iff S.rotation.facePerm S.isExternal_facePerm_iff _ _).mpr
    have hstart : (S.externalWalk 0).1 = S.rotation.edge S.rootDart := by
      simp [RawBoundaryMap.externalWalk_apply]
    rw [hstart]
    exact d.2
  obtain ⟨n, hn⟩ := hlocal.exists_nat_pow_eq
  have hpow (k : ℕ) :
      (D.rawGlue.scoopPerm ^ k) (D.gluedExternal b (S.externalWalk 0)) =
        D.gluedExternal b ((p ^ k) (S.externalWalk 0)) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hstep,
        pow_succ', Equiv.Perm.mul_apply]
  exact (Quotient.sound (s := Equiv.Perm.SameCycle.setoid D.rawGlue.scoopPerm)
    ⟨(n : ℤ), by rw [zpow_natCast, hpow, hn]⟩).symm

private theorem componentAtBlack_componentBlack (c : D.rawGlue.Component) :
    D.componentAtBlack (D.componentBlack c) = c := by
  induction c using Quotient.inductionOn with
  | _ d =>
    obtain ⟨x, hx⟩ := D.glueEquiv.surjective d.1
    have h : D.rawGlue.IsExternal (D.glueEquiv x) := hx.symm ▸ d.2
    let y := D.gluedExternal x.1 ⟨x.2, (D.rawGlue_isExternal_glueEquiv x).mp h⟩
    have hd : d = y := Subtype.ext hx.symm
    subst d
    change D.componentAtBlack (D.dartBlack (D.glueEquiv x)) = orbit D.rawGlue.scoopPerm y
    rw [D.dartBlack_glueEquiv]
    exact (D.orbit_scoopPerm_gluedExternal _ _).symm

private theorem inFilling_atBlack (b : BlackVertex D.1.1) (z : Fin (2 * D.glueEdges)) :
    D.rawGlue.InFilling (D.componentAtBlack b) z ↔ D.dartBlack z = b := by
  let R := D.rawGlue
  constructor
  · rintro ⟨e, he, g, hg, rfl⟩
    have hc : ∀ d, D.dartBlack (g d) = D.dartBlack d := by
      induction hg using Subgroup.closure_induction with
      | mem g hg =>
        rcases (show g = R.rotation.edge ∨ g = R.scoopVertexPerm from by
          simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hg) with rfl | rfl
        · exact D.dartBlack_edge
        · exact D.dartBlack_scoopVertex
      | one => intro d; rfl
      | mul g h _ _ hg hh => intro d; exact (hg (h d)).trans (hh d)
      | inv g _ hg => intro d; simpa using (hg (g⁻¹ d)).symm
    rw [hc]
    exact (congrArg D.componentBlack he).trans (D.componentBlack_atBlack b)
  · obtain ⟨⟨b', d⟩, rfl⟩ := D.glueEquiv.surjective z
    rw [D.dartBlack_glueEquiv]
    intro heq
    change b' = b at heq
    subst b'
    let S := D.fillingRep b
    let e := D.gluedExternal b (S.externalWalk 0)
    let Q (x : Fin (2 * (D.2 b).1.1)) := R.InFilling (D.componentAtBlack b) (D.glueEquiv ⟨b, x⟩)
    have hQ : Q (S.externalWalk 0).1 := ⟨e, rfl, 1, Subgroup.one_mem _, rfl⟩
    have hα (x) : Q (S.rotation.edge x) ↔ Q x := by
      unfold Q
      rw [← D.rawGlue_edge ⟨b, x⟩, R.inFilling_edge_iff]
    have hσ (x) : Q (S.rotation.vertex x) ↔ Q x := by
      unfold Q
      rw [← D.rawGlue_scoopVertex_glueEquiv ⟨b, x⟩, R.inFilling_scoopVertexPerm_iff]
    obtain ⟨ws, hw, hwalk⟩ := S.rotation.connected (S.externalWalk 0).1 d
    have hall (x) (ws : List (Equiv.Perm (Fin (2 * (D.2 b).1.1))))
        (hws : ∀ p ∈ ws, p = S.rotation.edge ∨ p = S.rotation.edge.symm ∨
          p = S.rotation.vertex ∨ p = S.rotation.vertex.symm) (hx : Q x) :
        Q (ws.foldl (fun y p => p y) x) := by
      induction ws generalizing x with
      | nil => exact hx
      | cons p ws ih =>
        apply ih _ (fun g hg => hws g (List.mem_cons_of_mem _ hg))
        rcases hws p (List.mem_cons_self ..) with rfl | rfl | rfl | rfl
        · exact (hα x).mpr hx
        · exact (hα (S.rotation.edge.symm x)).mp (by simpa using hx)
        · exact (hσ x).mpr hx
        · exact (hσ (S.rotation.vertex.symm x)).mp (by simpa using hx)
    exact hwalk ▸ hall _ ws hw hQ

private def recoverFillingDarts (b : BlackVertex D.1.1) :
    (D.rawGlue.FillingDart (D.componentAtBlack b)) ≃ Fin (2 * (D.2 b).1.1) :=
  (Equiv.subtypeEquiv (q := fun x : D.GlueDart => x.1 = b) D.glueEquiv.symm
    (D.inFilling_atBlack b)).trans (Equiv.sigmaSubtype b)

private theorem rawGlue_walkComponent (i : ℕ) (hi : i < D.1.1.size - 1) :
    D.rawGlue.walkComponent i = D.componentAtBlack (D.stepBlack i) := by
  have h : D.rawGlue.externalWalk i = D.gluedExternal (D.stepBlack i)
      ((D.fillingRep (D.stepBlack i)).externalWalk (D.stepVisit i)) :=
    Subtype.ext (D.rawGlue_externalWalk i hi)
  rw [RawBoundaryMap.walkComponent_eq, h, D.orbit_scoopPerm_gluedExternal]

private theorem rawGlue_externalWalk_index (i : ℕ) (hi : i < D.1.1.size - 1) :
    D.visitStep (D.glueEquiv.symm (D.rawGlue.externalWalk i).1).1
      (walkIndex (D.fillingRep (D.glueEquiv.symm (D.rawGlue.externalWalk i).1).1)
        (D.glueEquiv.symm (D.rawGlue.externalWalk i).1).2) = i := by
  rw [D.rawGlue_externalWalk i hi, Equiv.symm_apply_apply]
  change D.visitStep (D.stepBlack i)
    (walkIndex (D.fillingRep (D.stepBlack i))
      ((D.fillingRep (D.stepBlack i)).externalWalk (D.stepVisit i)).1) = i
  rw [walkIndex_eq_of_valid _ _ _ (D.stepVisit_lt_perimeter i hi) rfl]
  apply D.visitStep_eq_of_valid _ _ i hi _ rfl
  rw [D.stepBlack_eq_stepAddress i hi]

private theorem rawGlue_perimeter : D.rawGlue.perimeter = D.1.1.size - 1 := by
  let R := D.rawGlue
  let f : Fin (D.1.1.size - 1) → R.ExternalDart := fun i => R.externalWalk i
  have hf : Function.Bijective f := by
    constructor
    · intro i j h
      apply Fin.ext
      rw [← D.rawGlue_externalWalk_index i i.isLt, ← D.rawGlue_externalWalk_index j j.isLt]
      change R.externalWalk i = R.externalWalk j at h
      rw [h]
    · intro z
      obtain ⟨⟨b, x⟩, hx⟩ := D.glueEquiv.surjective z.1
      have he := (D.rawGlue_isExternal_glueEquiv _).mp (hx.symm ▸ z.2)
      let j := walkIndex (D.fillingRep b) x
      have hj := (walkIndex_spec (D.fillingRep b) x he).1
      have hp := hj
      rw [D.fillingRep_perimeter] at hp
      obtain ⟨hi, hb, hv⟩ := D.visitStep_valid b j hp
      let i := D.visitStep b j
      have hb' : D.stepBlack i = b := by
        apply Subtype.ext
        apply Subtype.ext
        rw [D.stepBlack_eq_stepAddress i hi]
        exact hb
      refine ⟨⟨i, hi⟩, Subtype.ext ?_⟩
      change (R.externalWalk i).1 = z.1
      rw [D.rawGlue_externalWalk i hi, contourDart, hb', hv,
        (walkIndex_spec (D.fillingRep b) x he).2]
      exact hx
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm.trans (Nat.card_fin _)

private theorem firstDart_atBlack (b : BlackVertex D.1.1) :
    D.rawGlue.firstDart (D.componentAtBlack b) =
      D.gluedExternal b ((D.fillingRep b).externalWalk 0) := by
  let R := D.rawGlue
  let i := D.visitStep b 0
  have hpos : 0 < childCount D.1.1 b.1.1 + 1 := by omega
  obtain ⟨hi, hb, hv⟩ := D.visitStep_valid b 0 hpos
  have hbi : D.stepBlack i = b := by
    apply Subtype.ext
    apply Subtype.ext
    rw [D.stepBlack_eq_stepAddress i hi]
    exact hb
  obtain ⟨k, hk, hkc, hkf, hmin⟩ := R.firstDart_eq_externalWalk (D.componentAtBlack b)
  have hk' : k < D.1.1.size - 1 := by simpa only [R, D.rawGlue_perimeter] using hk
  have hbk : D.stepBlack k = b := by
    rw [D.rawGlue_walkComponent k hk'] at hkc
    simpa only [D.componentBlack_atBlack] using congrArg D.componentBlack hkc
  have hik : i = k := by
    refine le_antisymm ?_ ?_
    · by_contra! hlt
      have hpos' : 2 * k + 1 < D.1.1.vertexContour.length := by simp; omega
      have hget : D.1.1.vertexContour[2 * k + 1] = b.1.1 := by
        rw [← List.getD_eq_getElem _ _ hpos']
        change D.stepAddress k = _
        have he := congrArg (fun b : BlackVertex D.1.1 => b.1.1) hbk
        rw [D.stepBlack_eq_stepAddress k hk'] at he
        exact he
      have hm : b.1.1 ∈ D.1.1.vertexContour.take (2 * i + 1) := by
        have hn : 2 * k + 1 < (D.1.1.vertexContour.take (2 * i + 1)).length := by
          simp only [List.length_take]
          omega
        rw [← hget, ← List.getElem_take]
        exact List.getElem_mem hn
      have hz : (D.1.1.vertexContour.take (2 * i + 1)).count b.1.1 = 0 := by
        simpa only [stepVisit, hb] using hv
      exact (List.count_pos_iff.mpr hm).ne' hz
    · by_contra! hlt
      exact hmin i hlt (by rw [D.rawGlue_walkComponent i hi, hbi])
  apply Subtype.ext
  rw [hkf, ← hik, D.rawGlue_externalWalk i hi, contourDart, hbi, hv]
  rfl

private theorem filling_atBlack (b : BlackVertex D.1.1) :
    (⟨D.rawGlue.fillingEdges (D.componentAtBlack b),
      D.rawGlue.filling (D.componentAtBlack b)⟩ : Σ k, BoundaryMap k) = (D.2 b).1 := by
  let R := D.rawGlue
  let c := D.componentAtBlack b
  let q := (D.recoverFillingDarts b).symm
  let e := q.trans (R.fillingEquiv c)
  have hq (d) : (q d).1 = D.glueEquiv ⟨b, d⟩ := rfl
  have hcard : R.fillingEdges c = (D.2 b).1.1 := by
    have hc := Nat.card_congr (D.recoverFillingDarts b)
    rw [R.natCard_fillingDart, Nat.card_fin] at hc
    change 2 * R.fillingEdges c = 2 * (D.2 b).1.1 at hc
    omega
  apply Sigma.ext hcard
  have hIso : BoundaryMap.ofRaw (D.fillingRep b) ≍ BoundaryMap.ofRaw (R.rawFilling c) := by
    apply ofRaw_heq_of_isoData _ _ e
    · intro d
      apply congrArg (R.fillingEquiv c)
      apply Subtype.ext
      simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.Perm.subtypePerm_apply]
      change (q ((D.fillingRep b).rotation.edge d)).1 = R.rotation.edge (q d).1
      rw [hq, hq, D.rawGlue_edge]
    · intro d
      apply congrArg (R.fillingEquiv c)
      apply Subtype.ext
      simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.Perm.subtypePerm_apply]
      change (q ((D.fillingRep b).rotation.vertex d)).1 = R.scoopVertexPerm (q d).1
      rw [hq, hq, D.rawGlue_scoopVertex_glueEquiv]
    · apply congrArg (R.fillingEquiv c)
      apply Subtype.ext
      change (q (D.fillingRep b).rootDart).1 = R.rotation.edge (R.firstDart c).1
      rw [hq, D.firstDart_atBlack b]
      change D.glueEquiv ⟨b, (D.fillingRep b).rootDart⟩ =
        R.rotation.edge (D.glueEquiv ⟨b, ((D.fillingRep b).externalWalk 0).1⟩)
      rw [D.rawGlue_edge, RawBoundaryMap.externalWalk_apply, pow_zero,
        Equiv.Perm.one_apply, (D.fillingRep b).rotation.edge_involutive]
  change BoundaryMap.ofRaw (R.rawFilling c) ≍ (D.2 b).1.2
  exact hIso.symm.trans (heq_of_eq
    (Function.surjInv_eq BoundaryMap.ofRaw_surjective (D.2 b).1.2))

end BGW.RandomMaps.ScoopData

end
