/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.RandomMaps.LabelledMobileAuxBase
import all BGW.RandomMaps.ScoopAuxGlueCounting

/-!
# Auxiliary invariance proofs for scoop weights

Private proof-only lemmas transporting face products across rooted isomorphisms.
-/

public section

noncomputable section

open BGW.PlaneTree
open scoped ENNReal NNReal BigOperators Classical

namespace BGW.RandomMaps

private def orbitEquivScoopLaw {D E : Type*} {f : Equiv.Perm D} {g : Equiv.Perm E}
    (e : D ≃ E) (h : ∀ d, e (f d) = g (e d)) : OrbitClass f ≃ OrbitClass g where
  toFun := orbitMap e h
  invFun := orbitMap e.symm fun d => by
    apply e.injective
    simpa using (h (e.symm d)).symm
  left_inv := orbitMap_symm e h _
  right_inv := orbitMap_symm e.symm _ h

private theorem faceProduct_eq_of_iso (q : ℕ → ℝ≥0) {m : ℕ}
    {R S : RawBoundaryMap m} (h : RawBoundaryMapIso R S) :
    (∏ f : OrbitClass R.rotation.facePerm,
      if Even (R.rotation.faceDegree f) then q (R.rotation.faceDegree f / 2) else 0) =
    ∏ f : OrbitClass S.rotation.facePerm,
      if Even (S.rotation.faceDegree f) then q (S.rotation.faceDegree f / 2) else 0 := by
  classical
  rw [rawBoundaryMapIso_iff] at h
  obtain ⟨e, hα, hσ, _⟩ := h
  have hφ : ∀ d, e (R.rotation.facePerm d) = S.rotation.facePerm (e d) := by
    intro d
    simp only [PlanarRotationSystem.facePerm, Equiv.trans_apply, hα, hσ]
  let E := orbitEquivScoopLaw e hφ
  apply Fintype.prod_equiv E
  intro f
  have hdeg : R.rotation.faceDegree f = S.rotation.faceDegree (E f) := by
    apply Nat.card_congr (e.subtypeEquiv ?_)
    intro d
    change orbit R.rotation.facePerm d = f ↔ E (orbit R.rotation.facePerm d) = E f
    exact E.injective.eq_iff.symm
  rw [hdeg]

private theorem fillingProduct_eq_of_iso (q : ℕ → ℝ≥0) {m : ℕ}
    {R S : RawBoundaryMap m} (h : RawBoundaryMapIso R S) :
    (∏ f ∈ Finset.univ.erase R.externalFace,
      if Even (R.rotation.faceDegree f) then q (R.rotation.faceDegree f / 2) else 0) =
    ∏ f ∈ Finset.univ.erase S.externalFace,
      if Even (S.rotation.faceDegree f) then q (S.rotation.faceDegree f / 2) else 0 := by
  classical
  rw [rawBoundaryMapIso_iff] at h
  obtain ⟨e, hα, hσ, hr⟩ := h
  have hφ : ∀ d, e (R.rotation.facePerm d) = S.rotation.facePerm (e d) := by
    intro d
    simp only [PlanarRotationSystem.facePerm, Equiv.trans_apply, hα, hσ]
  let E := orbitEquivScoopLaw e hφ
  have hroot : E R.externalFace = S.externalFace := by
    change orbit S.rotation.facePerm (e (R.rotation.edge R.rootDart)) = S.externalFace
    rw [hα, hr]
    rfl
  have hdeg (f : OrbitClass R.rotation.facePerm) :
      R.rotation.faceDegree f = S.rotation.faceDegree (E f) := by
    apply Nat.card_congr (e.subtypeEquiv ?_)
    intro d
    change orbit R.rotation.facePerm d = f ↔ E (orbit R.rotation.facePerm d) = E f
    exact E.injective.eq_iff.symm
  let E' : {f : OrbitClass R.rotation.facePerm // f ≠ R.externalFace} ≃
      {f : OrbitClass S.rotation.facePerm // f ≠ S.externalFace} :=
    Equiv.subtypeEquiv E fun f => by rw [← hroot]; exact E.injective.eq_iff.not.symm
  rw [Finset.prod_subtype (p := fun f => f ≠ R.externalFace)
      (Finset.univ.erase R.externalFace) (by simp),
    Finset.prod_subtype (p := fun f => f ≠ S.externalFace)
      (Finset.univ.erase S.externalFace) (by simp)]
  apply Fintype.prod_equiv E'
  intro f
  exact congrArg (fun n => if Even n then q (n / 2) else 0) (hdeg f.1)


private theorem faceProduct_eq_zero_of_odd (q : ℕ → ℝ≥0) {m : ℕ}
    (R : RawBoundaryMap m) (hp : ¬ Even R.perimeter) :
    (∏ f : OrbitClass R.rotation.facePerm,
      if Even (R.rotation.faceDegree f) then q (R.rotation.faceDegree f / 2) else 0) = 0 := by
  classical
  apply Finset.prod_eq_zero (Finset.mem_univ R.externalFace)
  rw [R.perimeter_eq_faceDegree] at hp
  simp [hp]

private theorem fillingProduct_eq_zero_of_odd (q : ℕ → ℝ≥0) {m : ℕ}
    (R : RawBoundaryMap m) (hp : ¬ Even R.perimeter) :
    (∏ f ∈ Finset.univ.erase R.externalFace,
      if Even (R.rotation.faceDegree f) then q (R.rotation.faceDegree f / 2) else 0) = 0 := by
  classical
  by_contra hne
  have hfac := Finset.prod_ne_zero_iff.mp hne
  have heven (f : OrbitClass R.rotation.facePerm) (hf : f ≠ R.externalFace) :
      Even (R.rotation.faceDegree f) := by
    by_contra hodd
    exact hfac f (Finset.mem_erase.mpr ⟨hf, Finset.mem_univ _⟩) (by simp [hodd])
  have hsum := R.finsum_faceDegree
  rw [finsum_eq_sum_of_fintype] at hsum
  have hsplit : R.rotation.faceDegree R.externalFace +
      (∑ f ∈ Finset.univ.erase R.externalFace, R.rotation.faceDegree f) = 2 * m :=
    (Finset.add_sum_erase Finset.univ R.rotation.faceDegree
      (Finset.mem_univ R.externalFace)).trans hsum
  rw [← R.perimeter_eq_faceDegree] at hsplit
  have hsEven : Even (∑ f ∈ Finset.univ.erase R.externalFace, R.rotation.faceDegree f) :=
    Finset.even_sum _ fun f hf => heven f (Finset.mem_erase.mp hf).1
  rw [Nat.even_iff] at hsEven
  have hpEven : Even R.perimeter := by
    rw [Nat.even_iff]
    omega
  exact hp hpEven

private theorem tree_size_odd_of_weight_ne_zero (ν : ℕ → ℝ≥0∞)
    (hν : ∀ n, ¬ Even n → ν n = 0) (t : PlaneTree) :
    PlaneTree.weight ν t ≠ 0 → Odd t.size := by
  induction t with
  | node ts ih =>
    intro hw
    rw [PlaneTree.weight_node] at hw
    have hroot : ν ts.length ≠ 0 := by
      intro hzero
      rw [hzero, zero_mul] at hw
      exact hw rfl
    have hprod : (ts.map (PlaneTree.weight ν)).prod ≠ 0 := by
      intro hzero
      rw [hzero, mul_zero] at hw
      exact hw rfl
    have hlen : Even ts.length := by
      by_contra hodd
      exact hroot (hν ts.length hodd)
    have hchild (u : PlaneTree) (hu : u ∈ ts) : Odd u.size := by
      apply ih u hu
      intro hzero
      apply hprod
      exact List.prod_eq_zero_iff.mpr (List.mem_map.mpr ⟨u, hu, hzero⟩)
    have hlist : ∀ l : List PlaneTree, (∀ u ∈ l, Odd u.size) →
        (l.map PlaneTree.size).sum % 2 = l.length % 2 := by
      intro l
      induction l with
      | nil => simp
      | cons u l ihl =>
        intro hl
        obtain ⟨j, hj⟩ := hl u (by simp)
        have htail := ihl (fun v hv => hl v (by simp [hv]))
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        rw [Nat.add_mod, hj, htail]
        omega
    have hpar := hlist ts hchild
    rw [PlaneTree.size_node, Nat.odd_iff, Nat.add_mod, hpar]
    rw [Nat.even_iff] at hlen
    simp [hlen]

end BGW.RandomMaps

end
