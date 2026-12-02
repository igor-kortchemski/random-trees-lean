/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.RandomMaps.ScoopAuxGlueSplitStats

/-!
# Nonexternal faces of a scoop splitting

Private equivalence between a map's nonexternal faces and the nonexternal faces of its filling
components, used only to factor Boltzmann weights.
-/

public section

noncomputable section

open BGW.PlaneTree BGW.Looptrees BGW.Multitype.TwoType
open scoped ENNReal NNReal BigOperators Classical

namespace BGW.RandomMaps

private noncomputable def localFaceToRaw {m : ℕ} (R : RawBoundaryMap m) (c : R.Component) :
    OrbitClass (R.rawFilling c).rotation.facePerm → OrbitClass R.rotation.facePerm :=
  Quotient.lift (fun d => if (R.rawFilling c).IsExternal d then R.externalFace else
    orbit R.rotation.facePerm ((R.fillingEquiv c).symm d).1) (by
    intro d e h
    have hde : orbit (R.rawFilling c).rotation.facePerm d =
        orbit (R.rawFilling c).rotation.facePerm e := Quotient.sound h
    by_cases hd : (R.rawFilling c).IsExternal d
    · have he : (R.rawFilling c).IsExternal e := by
        apply (R.rawFilling c).orbit_eq_externalFace_iff e |>.mp
        rw [← hde]
        exact (R.rawFilling c).orbit_eq_externalFace_iff d |>.mpr hd
      simp [hd, he]
    · have he : ¬ (R.rawFilling c).IsExternal e := by
        intro he
        apply hd
        apply (R.rawFilling c).orbit_eq_externalFace_iff d |>.mp
        rw [hde]
        exact (R.rawFilling c).orbit_eq_externalFace_iff e |>.mpr he
      simp only [hd, he, ite_false]
      obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
      apply Quotient.sound
      refine ⟨n, ?_⟩
      rw [zpow_natCast, ← R.filling_face_pow_internal c d hd n, hn])

private theorem localFaceToRaw_not_external {m : ℕ} (R : RawBoundaryMap m) (c : R.Component)
    (d : Fin (2 * R.fillingEdges c)) (hd : ¬ (R.rawFilling c).IsExternal d) :
    ¬ R.IsExternal ((R.fillingEquiv c).symm d).1 := by
  obtain ⟨label, hl⟩ := R.exists_split_label_eq_reachable
  intro he
  exact hd ((R.filling_external_iff label hl c d).mpr he)

private theorem global_orbit_component {m : ℕ} (R : RawBoundaryMap m) (c : R.Component)
    (d : Fin (2 * R.fillingEdges c)) (hd : ¬ (R.rawFilling c).IsExternal d)
    (e : Fin (2 * m)) (he : R.rotation.facePerm.SameCycle
      ((R.fillingEquiv c).symm d).1 e) :
    R.InFilling c e ∧ ¬ R.IsExternal e := by
  obtain ⟨n, hn⟩ := he.exists_nat_pow_eq
  let dₙ := ((R.rawFilling c).rotation.facePerm ^ n) d
  have hdn : ¬ (R.rawFilling c).IsExternal dₙ := by
    intro hext
    apply hd
    rw [← (R.rawFilling c).orbit_eq_externalFace_iff]
    have hcyc : (R.rawFilling c).rotation.facePerm.SameCycle d dₙ :=
      Equiv.Perm.SameCycle.pow_right (.refl _ _)
    calc
      orbit (R.rawFilling c).rotation.facePerm d =
          orbit (R.rawFilling c).rotation.facePerm dₙ :=
        Quotient.sound hcyc
      _ = (R.rawFilling c).externalFace :=
        (R.rawFilling c).orbit_eq_externalFace_iff dₙ |>.mpr hext
  have heval : e = ((R.fillingEquiv c).symm dₙ).1 :=
    hn.symm.trans (R.filling_face_pow_internal c d hd n).symm
  rw [heval]
  exact ⟨((R.fillingEquiv c).symm dₙ).2, localFaceToRaw_not_external R c dₙ hdn⟩

private theorem localFaceToRaw_internal {m : ℕ} (R : RawBoundaryMap m) (c : R.Component)
    (d : Fin (2 * R.fillingEdges c)) (hd : ¬ (R.rawFilling c).IsExternal d) :
    localFaceToRaw R c (orbit (R.rawFilling c).rotation.facePerm d) =
      orbit R.rotation.facePerm ((R.fillingEquiv c).symm d).1 := by
  unfold localFaceToRaw
  change (if (R.rawFilling c).IsExternal d then R.externalFace else
    orbit R.rotation.facePerm ((R.fillingEquiv c).symm d).1) = _
  rw [ite_eq_right hd]

private noncomputable def nonExternalFaceEquiv {m : ℕ} (R : RawBoundaryMap m) :
    (Σ c : R.Component, {f : OrbitClass (R.rawFilling c).rotation.facePerm //
      f ≠ (R.rawFilling c).externalFace}) ≃
    {f : OrbitClass R.rotation.facePerm // f ≠ R.externalFace} := by
  classical
  let G : (Σ c : R.Component, {f : OrbitClass (R.rawFilling c).rotation.facePerm //
      f ≠ (R.rawFilling c).externalFace}) →
      {f : OrbitClass R.rotation.facePerm // f ≠ R.externalFace} := fun x =>
    ⟨localFaceToRaw R x.1 x.2, by
      obtain ⟨d, hd⟩ := Quotient.exists_rep x.2.1
      have hlocal : ¬ (R.rawFilling x.1).IsExternal d := by
        intro he
        apply x.2.2
        exact hd.symm.trans ((R.rawFilling x.1).orbit_eq_externalFace_iff d |>.mpr he)
      have hmap := (congrArg (localFaceToRaw R x.1) hd.symm).trans
        (localFaceToRaw_internal R x.1 d hlocal)
      rw [hmap]
      intro he
      apply localFaceToRaw_not_external R x.1 d hlocal
      exact (R.orbit_eq_externalFace_iff _).mp he⟩
  apply Equiv.ofBijective G
  constructor
  · rintro ⟨c, f⟩ ⟨c', f'⟩ h
    obtain ⟨d, hd⟩ := Quotient.exists_rep f.1
    obtain ⟨d', hd'⟩ := Quotient.exists_rep f'.1
    have hdi : ¬ (R.rawFilling c).IsExternal d := by
      intro he
      apply f.2
      exact hd.symm.trans ((R.rawFilling c).orbit_eq_externalFace_iff d |>.mpr he)
    have hdi' : ¬ (R.rawFilling c').IsExternal d' := by
      intro he
      apply f'.2
      exact hd'.symm.trans ((R.rawFilling c').orbit_eq_externalFace_iff d' |>.mpr he)
    have hval : orbit R.rotation.facePerm ((R.fillingEquiv c).symm d).1 =
        orbit R.rotation.facePerm ((R.fillingEquiv c').symm d').1 := by
      have hv := congrArg Subtype.val h
      change localFaceToRaw R c f.1 = localFaceToRaw R c' f'.1 at hv
      calc
        orbit R.rotation.facePerm ((R.fillingEquiv c).symm d).1 =
            localFaceToRaw R c (orbit (R.rawFilling c).rotation.facePerm d) :=
          (localFaceToRaw_internal R c d hdi).symm
        _ = localFaceToRaw R c f.1 := congrArg _ hd
        _ = localFaceToRaw R c' f'.1 := hv
        _ = localFaceToRaw R c' (orbit (R.rawFilling c').rotation.facePerm d') :=
          congrArg _ hd'.symm
        _ = orbit R.rotation.facePerm ((R.fillingEquiv c').symm d').1 :=
          localFaceToRaw_internal R c' d' hdi'
    have hcomp : c = c' := by
      obtain ⟨label, hl⟩ := R.exists_split_label_eq_reachable
      have hc : label (((R.fillingEquiv c).symm d).1) = c := by
        apply (hl c _).mpr
        exact ((R.fillingEquiv c).symm d).2
      have hc' : label (((R.fillingEquiv c').symm d').1) = c' := by
        apply (hl c' _).mpr
        exact ((R.fillingEquiv c').symm d').2
      have hnew := global_orbit_component R c d hdi
        ((R.fillingEquiv c').symm d').1 (Quotient.exact hval)
      have hnew' := (hl c _).mpr hnew.1
      exact (hc'.symm.trans hnew').symm
    subst c'
    congr 1
    apply Subtype.ext
    rw [← hd, ← hd']
    apply Quotient.sound
    obtain ⟨n, hn⟩ := (Quotient.exact hval).exists_nat_pow_eq
    refine ⟨n, ?_⟩
    apply (R.fillingEquiv c).symm.injective
    apply Subtype.ext
    exact (R.filling_face_pow_internal c d hdi n).trans hn
  · rintro ⟨f, hf⟩
    obtain ⟨d, hd⟩ := Quotient.exists_rep f
    have hdi : ¬ R.IsExternal d := by
      intro he
      apply hf
      exact hd.symm.trans (R.orbit_eq_externalFace_iff d |>.mpr he)
    obtain ⟨label, hl⟩ := R.exists_split_label_eq_reachable
    let c := label d
    let x : R.FillingDart c := ⟨d, (hl c d).mp rfl⟩
    let a := R.fillingEquiv c x
    have ha : ((R.fillingEquiv c).symm a).1 = d :=
      congrArg Subtype.val ((R.fillingEquiv c).symm_apply_apply x)
    have hlocal : ¬ (R.rawFilling c).IsExternal a := by
      intro he
      apply hdi
      have he' := (R.filling_external_iff label hl c a).mp he
      rwa [ha] at he'
    refine ⟨⟨c, orbit (R.rawFilling c).rotation.facePerm a, ?_⟩, ?_⟩
    · intro hext
      exact hlocal ((R.rawFilling c).orbit_eq_externalFace_iff a |>.mp hext)
    · apply Subtype.ext
      change localFaceToRaw R c (orbit (R.rawFilling c).rotation.facePerm a) = f
      rw [localFaceToRaw_internal R c a hlocal, ha]
      exact hd

private theorem raw_nonExternal_weight_factor {m : ℕ} (q : ℕ → ℝ≥0)
    (R : RawBoundaryMap m) :
    (∏ f ∈ Finset.univ.erase R.externalFace,
      if Even (R.rotation.faceDegree f) then q (R.rotation.faceDegree f / 2) else 0) =
    ∏ c : R.Component, ∏ f ∈ Finset.univ.erase (R.rawFilling c).externalFace,
      if Even ((R.rawFilling c).rotation.faceDegree f) then
        q ((R.rawFilling c).rotation.faceDegree f / 2) else 0 := by
  classical
  let G := nonExternalFaceEquiv R
  rw [Finset.prod_subtype (p := fun f => f ≠ R.externalFace)
    (Finset.univ.erase R.externalFace) (by simp)]
  have hsub (c : R.Component) :
      (∏ f ∈ Finset.univ.erase (R.rawFilling c).externalFace,
        if Even ((R.rawFilling c).rotation.faceDegree f) then
          q ((R.rawFilling c).rotation.faceDegree f / 2) else 0) =
      ∏ f : {f : OrbitClass (R.rawFilling c).rotation.facePerm //
        f ≠ (R.rawFilling c).externalFace},
        if Even ((R.rawFilling c).rotation.faceDegree f.1) then
          q ((R.rawFilling c).rotation.faceDegree f.1 / 2) else 0 := by
    rw [Finset.prod_subtype (p := fun f => f ≠ (R.rawFilling c).externalFace)
      (Finset.univ.erase (R.rawFilling c).externalFace) (by simp)]
  simp_rw [hsub]
  let w : {f : OrbitClass R.rotation.facePerm // f ≠ R.externalFace} → ℝ≥0 := fun f =>
    if Even (R.rotation.faceDegree f.1) then q (R.rotation.faceDegree f.1 / 2) else 0
  let wG : (Σ c : R.Component, {f : OrbitClass (R.rawFilling c).rotation.facePerm //
    f ≠ (R.rawFilling c).externalFace}) → ℝ≥0 := fun x =>
    if Even ((R.rawFilling x.1).rotation.faceDegree x.2.1) then
      q ((R.rawFilling x.1).rotation.faceDegree x.2.1 / 2) else 0
  refine (Fintype.prod_equiv G wG w ?_).symm.trans (Fintype.prod_sigma' (fun c f => wG ⟨c, f⟩))
  rintro ⟨c, f⟩
  obtain ⟨d, hd⟩ := Quotient.exists_rep f.1
  have hdi : ¬ (R.rawFilling c).IsExternal d := by
    intro he
    apply f.2
    exact hd.symm.trans ((R.rawFilling c).orbit_eq_externalFace_iff d |>.mpr he)
  have hlocal := R.filling_faceDegree_internal c d hdi
  have hG : (G ⟨c, f⟩).1 = orbit R.rotation.facePerm ((R.fillingEquiv c).symm d).1 := by
    exact (congrArg (localFaceToRaw R c) hd.symm).trans
      (localFaceToRaw_internal R c d hdi)
  dsimp [wG, w]
  rw [hG, ← hlocal]
  exact congrArg (fun g => if Even ((R.rawFilling c).rotation.faceDegree g) then
    q ((R.rawFilling c).rotation.faceDegree g / 2) else 0) hd.symm

end BGW.RandomMaps

end
