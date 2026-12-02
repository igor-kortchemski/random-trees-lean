/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.RandomMaps.ScoopAuxSplitTree

/-!
# Isomorphism transport for scoop fillings

Private dart, subgroup, first-visit and component compatibility lemmas used by quotient
invariance of the scoop decomposition.
-/

@[expose] public section

noncomputable section

open BGW.PlaneTree BGW.Looptrees

namespace BGW.RandomMaps

private theorem scoopVertexPerm_iso_aux {m : ℕ} {R S : RawBoundaryMap m}
    (h : RawBoundaryMapIso R S) (d : Fin (2 * m)) :
    h.choose (R.scoopVertexPerm d) = S.scoopVertexPerm (h.choose d) := by
  calc
    h.choose (R.scoopVertexPerm d) =
        h.choose (R.scoopFacePerm (R.rotation.edge d)) := by
      rw [R.scoopVertexPerm_apply]
    _ = S.scoopFacePerm (h.choose (R.rotation.edge d)) := R.scoopFacePerm_iso h _
    _ = S.scoopFacePerm (S.rotation.edge (h.choose d)) := by rw [h.choose_spec.1]
    _ = S.scoopVertexPerm (h.choose d) := by rw [S.scoopVertexPerm_apply]

private theorem permCongr_mem_closure {m : ℕ} {R S : RawBoundaryMap m}
    (h : RawBoundaryMapIso R S) {g : Equiv.Perm (Fin (2 * m))}
    (hg : g ∈ Subgroup.closure
      ({R.rotation.edge, R.scoopVertexPerm} : Set (Equiv.Perm (Fin (2 * m))))) :
    h.choose.permCongr g ∈ Subgroup.closure
      ({S.rotation.edge, S.scoopVertexPerm} : Set (Equiv.Perm (Fin (2 * m)))) := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · have he : h.choose.permCongr R.rotation.edge = S.rotation.edge := by
        apply Equiv.ext
        intro d
        simp only [Equiv.permCongr_apply]
        exact (h.choose_spec.1 _).trans (congrArg S.rotation.edge
          (h.choose.apply_symm_apply d))
      rw [he]
      exact Subgroup.subset_closure (by simp)
    · have he : h.choose.permCongr R.scoopVertexPerm = S.scoopVertexPerm := by
        apply Equiv.ext
        intro d
        simp only [Equiv.permCongr_apply]
        exact (scoopVertexPerm_iso_aux h _).trans (congrArg S.scoopVertexPerm
          (h.choose.apply_symm_apply d))
      rw [he]
      exact Subgroup.subset_closure (by simp)
  | one =>
    change h.choose.permCongr 1 ∈ Subgroup.closure
      ({S.rotation.edge, S.scoopVertexPerm} : Set (Equiv.Perm (Fin (2 * m))))
    simp
  | mul x y hx hy ihx ihy =>
    have he : h.choose.permCongr (x * y) = h.choose.permCongr x * h.choose.permCongr y := by
      apply Equiv.ext
      intro d
      simp [Equiv.Perm.mul_apply]
    rw [he]
    exact Subgroup.mul_mem _ ihx ihy
  | inv x hx ih =>
    have he : h.choose.permCongr x⁻¹ = (h.choose.permCongr x)⁻¹ := by
      apply Equiv.ext
      intro d
      apply h.choose.injective
      simp
    rw [he]
    exact Subgroup.inv_mem _ ih

private theorem permCongr_symm_mem_closure {m : ℕ} {R S : RawBoundaryMap m}
    (h : RawBoundaryMapIso R S) {g : Equiv.Perm (Fin (2 * m))}
    (hg : g ∈ Subgroup.closure
      ({S.rotation.edge, S.scoopVertexPerm} : Set (Equiv.Perm (Fin (2 * m))))) :
    h.choose.symm.permCongr g ∈ Subgroup.closure
      ({R.rotation.edge, R.scoopVertexPerm} : Set (Equiv.Perm (Fin (2 * m)))) := by
  have hα (d : Fin (2 * m)) : h.choose.symm (S.rotation.edge d) =
      R.rotation.edge (h.choose.symm d) := by
    apply h.choose.injective
    simpa using (h.choose_spec.1 (h.choose.symm d)).symm
  have hσ (d : Fin (2 * m)) : h.choose.symm (S.scoopVertexPerm d) =
      R.scoopVertexPerm (h.choose.symm d) := by
    apply h.choose.injective
    simpa using (scoopVertexPerm_iso_aux h (h.choose.symm d)).symm
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · have he : h.choose.symm.permCongr S.rotation.edge = R.rotation.edge := by
        apply Equiv.ext
        intro d
        simp only [Equiv.permCongr_apply]
        exact (hα _).trans (congrArg R.rotation.edge (h.choose.symm_apply_apply d))
      rw [he]
      exact Subgroup.subset_closure (by simp)
    · have he : h.choose.symm.permCongr S.scoopVertexPerm = R.scoopVertexPerm := by
        apply Equiv.ext
        intro d
        simp only [Equiv.permCongr_apply]
        exact (hσ _).trans (congrArg R.scoopVertexPerm (h.choose.symm_apply_apply d))
      rw [he]
      exact Subgroup.subset_closure (by simp)
  | one =>
    change h.choose.symm.permCongr 1 ∈ Subgroup.closure
      ({R.rotation.edge, R.scoopVertexPerm} : Set (Equiv.Perm (Fin (2 * m))))
    simp
  | mul x y hx hy ihx ihy =>
    have he : h.choose.symm.permCongr (x * y) =
        h.choose.symm.permCongr x * h.choose.symm.permCongr y := by
      apply Equiv.ext
      intro d
      simp [Equiv.Perm.mul_apply]
    rw [he]
    exact Subgroup.mul_mem _ ihx ihy
  | inv x hx ih =>
    have he : h.choose.symm.permCongr x⁻¹ = (h.choose.symm.permCongr x)⁻¹ := by
      apply Equiv.ext
      intro d
      apply h.choose.symm.injective
      simp
    rw [he]
    exact Subgroup.inv_mem _ ih


private theorem walkComponent_iso_aux {m : ℕ} {R S : RawBoundaryMap m}
    (h : RawBoundaryMapIso R S) (i : ℕ) :
    R.componentEquivOfIso h (R.walkComponent i) = S.walkComponent i := by
  change orbit S.scoopPerm (externalDartEquivOf h (R.externalWalk i)) =
    orbit S.scoopPerm (S.externalWalk i)
  apply congrArg (orbit S.scoopPerm)
  apply Subtype.ext
  exact R.externalWalk_iso h i

private theorem firstDart_iso_aux {m : ℕ} {R S : RawBoundaryMap m}
    (h : RawBoundaryMapIso R S) (c : R.Component) :
    externalDartEquivOf h (R.firstDart c) = S.firstDart (R.componentEquivOfIso h c) := by
  obtain ⟨i, hi, hic, hdi, hmini⟩ := R.firstDart_eq_externalWalk c
  obtain ⟨j, hj, hjc, hdj, hminj⟩ := S.firstDart_eq_externalWalk
    (R.componentEquivOfIso h c)
  have hp : R.perimeter = S.perimeter := perimeter_iso_aux h
  have hij : i = j := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hij | hji
    · apply hminj i (by omega)
      calc
        S.walkComponent i = R.componentEquivOfIso h (R.walkComponent i) :=
          (walkComponent_iso_aux h i).symm
        _ = R.componentEquivOfIso h c := congrArg _ hic
    · apply hmini j (by omega)
      apply (R.componentEquivOfIso h).injective
      calc
        R.componentEquivOfIso h (R.walkComponent j) = S.walkComponent j :=
          walkComponent_iso_aux h j
        _ = R.componentEquivOfIso h c := hjc
  have hw : externalDartEquivOf h (R.externalWalk i) = S.externalWalk j := by
    apply Subtype.ext
    change h.choose (R.externalWalk i).1 = (S.externalWalk j).1
    simpa [hij] using R.externalWalk_iso h i
  rw [hdi, hdj, hw]

private theorem ofRaw_heq_of_isoData {kR kS : ℕ}
    (R : RawBoundaryMap kR) (S : RawBoundaryMap kS)
    (e : Fin (2 * kR) ≃ Fin (2 * kS))
    (hα : ∀ d, e (R.rotation.edge d) = S.rotation.edge (e d))
    (hσ : ∀ d, e (R.rotation.vertex d) = S.rotation.vertex (e d))
    (hr : e R.rootDart = S.rootDart) : BoundaryMap.ofRaw R ≍ BoundaryMap.ofRaw S := by
  have hk : kR = kS := by
    have hc : 2 * kR = 2 * kS := by
      simpa only [Fintype.card_fin] using Fintype.card_congr e
    omega
  cases hk
  exact heq_of_eq (BoundaryMap.ofRaw_eq_iff.mpr ⟨e, hα, hσ, hr⟩)


private theorem componentEquiv_iso_aux {m : ℕ} {R S : RawBoundaryMap m}
    (h : RawBoundaryMapIso R S) (b : BlackVertex R.scoopTree)
    (b' : BlackVertex S.scoopTree) (hb : b.1.1 = b'.1.1) :
    R.componentEquivOfIso h (R.componentEquiv b) = S.componentEquiv b' := by
  have hcont : (PlaneTree.vertexContour R.scoopTree).idxOf b.1.1 =
      (PlaneTree.vertexContour S.scoopTree).idxOf b'.1.1 := by
    calc
      _ = (PlaneTree.vertexContour S.scoopTree).idxOf b.1.1 :=
        congrArg (fun t => (PlaneTree.vertexContour t).idxOf b.1.1)
          (R.scoopTree_eq_of_iso h)
      _ = _ := congrArg (fun u => (PlaneTree.vertexContour S.scoopTree).idxOf u) hb
  change R.componentEquivOfIso h
    (R.walkComponent ((PlaneTree.vertexContour R.scoopTree).idxOf b.1.1 / 2)) =
      S.walkComponent ((PlaneTree.vertexContour S.scoopTree).idxOf b'.1.1 / 2)
  rw [walkComponent_iso_aux, hcont]

private theorem blackVertex_addr_eq_of_heq {t u : PlaneTree} (ht : t = u)
    {b : BlackVertex t} {b' : BlackVertex u} (hb : b ≍ b') : b.1.1 = b'.1.1 := by
  cases ht
  exact congrArg (fun v : BlackVertex t => v.1.1) (eq_of_heq hb)


end BGW.RandomMaps

end
