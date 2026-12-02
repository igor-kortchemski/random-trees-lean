/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomMaps.ScoopAuxSplitBase
import all BGW.RandomMaps.ScoopAuxSplitBase

/-!
# Rooted-isomorphism invariance for scoop observables

Private equivalences of darts, vertex orbits and face orbits transport the boundary predicates
and their cardinalities across a rooted isomorphism.
-/

@[expose] public section

noncomputable section

namespace BGW.RandomMaps

private def orbitEquivOf {D E : Type*} {f : Equiv.Perm D} {g : Equiv.Perm E}
    (e : D ≃ E) (h : ∀ d, e (f d) = g (e d)) : OrbitClass f ≃ OrbitClass g where
  toFun := orbitMap e h
  invFun := orbitMap e.symm fun d => by
    apply e.injective
    simpa using (h (e.symm d)).symm
  left_inv := orbitMap_symm e h _
  right_inv := orbitMap_symm e.symm _ h

private theorem rawBoundaryMapIso_symm_aux {m : ℕ} {R S : RawBoundaryMap m}
    (h : RawBoundaryMapIso R S) : RawBoundaryMapIso S R := by
  obtain ⟨e, hα, hσ, hr⟩ := h
  refine ⟨e.symm, ?_, ?_, ?_⟩
  · intro d
    apply e.injective
    simpa using (hα (e.symm d)).symm
  · intro d
    apply e.injective
    simpa using (hσ (e.symm d)).symm
  · apply e.injective
    simpa using hr.symm

private theorem facePerm_iso_aux {m : ℕ} {R S : RawBoundaryMap m}
    (h : RawBoundaryMapIso R S) :
    ∃ e : Fin (2 * m) ≃ Fin (2 * m),
      (∀ d, e (R.rotation.facePerm d) = S.rotation.facePerm (e d)) := by
  obtain ⟨e, hα, hσ, hr⟩ := h
  refine ⟨e, fun d => ?_⟩
  simp only [PlanarRotationSystem.facePerm, Equiv.trans_apply, hα, hσ]

private theorem isExternal_of_data {m : ℕ} {R S : RawBoundaryMap m}
    {e : Fin (2 * m) ≃ Fin (2 * m)}
    (hα : ∀ d, e (R.rotation.edge d) = S.rotation.edge (e d))
    (hσ : ∀ d, e (R.rotation.vertex d) = S.rotation.vertex (e d))
    (hr : e R.rootDart = S.rootDart) (d : Fin (2 * m)) :
    R.IsExternal d ↔ S.IsExternal (e d) := by
  have hφ : ∀ d, e (R.rotation.facePerm d) = S.rotation.facePerm (e d) := by
    intro d
    simp only [PlanarRotationSystem.facePerm, Equiv.trans_apply, hα, hσ]
  let E := orbitEquivOf e hφ
  have hroot : orbitMap e hφ R.externalFace = S.externalFace := by
    change orbit S.rotation.facePerm (e (R.rotation.edge R.rootDart)) = S.externalFace
    rw [hα, hr]
    rfl
  rw [← R.orbit_eq_externalFace_iff, ← S.orbit_eq_externalFace_iff]
  change orbit R.rotation.facePerm d = R.externalFace ↔
    orbitMap e hφ (orbit R.rotation.facePerm d) = S.externalFace
  rw [← hroot]
  exact E.apply_eq_iff_eq.symm

private def externalDartEquivOf {m : ℕ} {R S : RawBoundaryMap m}
    (h : RawBoundaryMapIso R S) : R.ExternalDart ≃ S.ExternalDart := by
  let e := h.choose
  have hα := h.choose_spec.1
  have hσ := h.choose_spec.2.1
  have hr := h.choose_spec.2.2
  exact Equiv.subtypeEquiv e (isExternal_of_data hα hσ hr)

private theorem perimeter_iso_aux {m : ℕ} {R S : RawBoundaryMap m}
    (h : RawBoundaryMapIso R S) : R.perimeter = S.perimeter := by
  exact Nat.card_congr (externalDartEquivOf h)

private def exteriorVertexEquivOf {m : ℕ} {R S : RawBoundaryMap m}
    (h : RawBoundaryMapIso R S) : R.ExteriorVertex ≃ S.ExteriorVertex := by
  let e := h.choose
  have hα := h.choose_spec.1
  have hσ := h.choose_spec.2.1
  have hr := h.choose_spec.2.2
  let E := orbitEquivOf e hσ
  apply Equiv.subtypeEquiv E
  intro v
  refine Quotient.inductionOn v ?_
  intro d₀
  constructor
  · rintro ⟨d, hd, hdv⟩
    have hext : S.IsExternal (e d) := (isExternal_of_data hα hσ hr d).mp hd
    refine ⟨e d, hext, ?_⟩
    change orbitMap e hσ (orbit R.rotation.vertex d) =
      orbitMap e hσ (orbit R.rotation.vertex d₀)
    exact congrArg _ hdv
  · rintro ⟨d, hd, hdv⟩
    have hext : R.IsExternal (e.symm d) := (by
      apply (isExternal_of_data (e := e.symm) ?_ ?_ ?_ d).mp hd
      · intro x
        apply e.injective
        simpa [e] using (hα (e.symm x)).symm
      · intro x
        apply e.injective
        simpa [e] using (hσ (e.symm x)).symm
      · apply e.injective
        simpa [e] using hr.symm)
    refine ⟨e.symm d, hext, ?_⟩
    apply E.injective
    change orbit S.rotation.vertex (e (e.symm d)) = orbitMap e hσ (orbit R.rotation.vertex d₀)
    rw [Equiv.apply_symm_apply]
    exact hdv

private theorem isSimpleBoundary_iso_aux {m : ℕ} {R S : RawBoundaryMap m}
    (h : RawBoundaryMapIso R S) : R.IsSimpleBoundary = S.IsSimpleBoundary := by
  unfold RawBoundaryMap.IsSimpleBoundary
  rw [Nat.card_congr (exteriorVertexEquivOf h), perimeter_iso_aux h]

private def innerVertexEquivOf {m : ℕ} {R S : RawBoundaryMap m}
    (h : RawBoundaryMapIso R S) :
    {v : OrbitClass R.rotation.vertex //
      ∀ d, orbit R.rotation.vertex d = v → ¬ R.IsExternal d} ≃
    {v : OrbitClass S.rotation.vertex //
      ∀ d, orbit S.rotation.vertex d = v → ¬ S.IsExternal d} := by
  let e := h.choose
  have hα := h.choose_spec.1
  have hσ := h.choose_spec.2.1
  have hr := h.choose_spec.2.2
  let E := orbitEquivOf e hσ
  apply Equiv.subtypeEquiv E
  intro v
  refine Quotient.inductionOn v ?_
  intro d₀
  constructor
  · intro hi d hd hnd
    have hext : R.IsExternal (e.symm d) := (by
      apply (isExternal_of_data (e := e.symm) ?_ ?_ ?_ d).mp hnd
      · intro x
        apply e.injective
        simpa [e] using (hα (e.symm x)).symm
      · intro x
        apply e.injective
        simpa [e] using (hσ (e.symm x)).symm
      · apply e.injective
        simpa [e] using hr.symm)
    apply hi (e.symm d) ?_ hext
    apply E.injective
    change orbit S.rotation.vertex (e (e.symm d)) = orbitMap e hσ (orbit R.rotation.vertex d₀)
    rw [Equiv.apply_symm_apply]
    exact hd
  · intro hi d hd hnd
    have hext : S.IsExternal (e d) := (isExternal_of_data hα hσ hr d).mp hnd
    apply hi (e d) ?_ hext
    change orbitMap e hσ (orbit R.rotation.vertex d) =
      orbitMap e hσ (orbit R.rotation.vertex d₀)
    exact congrArg _ hd

private theorem innerVertexCount_iso_aux {m : ℕ} {R S : RawBoundaryMap m}
    (h : RawBoundaryMapIso R S) : R.innerVertexCount = S.innerVertexCount := by
  exact Nat.card_congr (innerVertexEquivOf h)

private theorem faceDegree_iso_aux {m : ℕ} {R S : RawBoundaryMap m}
    (h : RawBoundaryMapIso R S) :
    ∃ (e : Fin (2 * m) ≃ Fin (2 * m))
      (hφ : ∀ d, e (R.rotation.facePerm d) = S.rotation.facePerm (e d)),
      ∀ f, S.rotation.faceDegree (orbitMap e hφ f) = R.rotation.faceDegree f := by
  obtain ⟨e, hα, hσ, hr⟩ := h
  have hφ : ∀ d, e (R.rotation.facePerm d) = S.rotation.facePerm (e d) := by
    intro d
    simp only [PlanarRotationSystem.facePerm, Equiv.trans_apply, hα, hσ]
  refine ⟨e, hφ, fun f => ?_⟩
  unfold PlanarRotationSystem.faceDegree
  apply Nat.card_congr
  exact (Equiv.subtypeEquiv e fun d => (orbitEquivOf e hφ).apply_eq_iff_eq.symm).symm

private theorem isTriangulation_iso_aux {m : ℕ} {R S : RawBoundaryMap m}
    (h : RawBoundaryMapIso R S) : R.IsTriangulation = S.IsTriangulation := by
  have forward : ∀ {R S : RawBoundaryMap m}, RawBoundaryMapIso R S →
      R.IsTriangulation → S.IsTriangulation := by
    intro R S h hR
    obtain ⟨e, hα, hσ, hr⟩ := h
    have hφ : ∀ d, e (R.rotation.facePerm d) = S.rotation.facePerm (e d) := by
      intro d
      simp only [PlanarRotationSystem.facePerm, Equiv.trans_apply, hα, hσ]
    have hroot : orbitMap e hφ R.externalFace = S.externalFace := by
      change orbit S.rotation.facePerm (e (R.rotation.edge R.rootDart)) = S.externalFace
      rw [hα, hr]
      rfl
    have hdeg : ∀ f, S.rotation.faceDegree (orbitMap e hφ f) =
        R.rotation.faceDegree f := by
      intro f
      unfold PlanarRotationSystem.faceDegree
      apply Nat.card_congr
      exact (Equiv.subtypeEquiv e fun d => (orbitEquivOf e hφ).apply_eq_iff_eq.symm).symm
    let E := orbitEquivOf e hφ
    intro f hf
    have hf' : E.symm f ≠ R.externalFace := by
      intro heq
      apply hf
      calc
        f = E (E.symm f) := (E.apply_symm_apply f).symm
        _ = E R.externalFace := congrArg E heq
        _ = S.externalFace := hroot
    calc
      S.rotation.faceDegree f = S.rotation.faceDegree (E (E.symm f)) :=
        congrArg S.rotation.faceDegree (E.apply_symm_apply f).symm
      _ = R.rotation.faceDegree (E.symm f) := hdeg _
      _ = 3 := hR (E.symm f) hf'
  exact propext ⟨forward h, forward (rawBoundaryMapIso_symm_aux h)⟩

end BGW.RandomMaps

end
