/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomMaps.ScoopAuxSplitBase

/-!
# Orbit counting for gluing

Private cardinality lemmas for the vertex and face orbits of a boundary map.
-/

public section

noncomputable section

namespace BGW.RandomMaps.RawBoundaryMap

open BGW.RandomMaps

variable {m : ℕ} (R : RawBoundaryMap m)

private theorem natCard_vertex_eq_inner_add_exterior :
    Nat.card (OrbitClass R.rotation.vertex) =
      R.innerVertexCount + Nat.card R.ExteriorVertex := by
  classical
  let P : OrbitClass R.rotation.vertex → Prop := fun v =>
    ∃ d, R.IsExternal d ∧ orbit R.rotation.vertex d = v
  have hP (v : OrbitClass R.rotation.vertex) :
      ¬ P v ↔ ∀ d, orbit R.rotation.vertex d = v → ¬ R.IsExternal d := by
    constructor
    · intro h d hd he
      exact h ⟨d, he, hd⟩
    · rintro h ⟨d, he, hd⟩
      exact h d hd he
  let E : R.ExteriorVertex ⊕
      {v : OrbitClass R.rotation.vertex //
        ∀ d, orbit R.rotation.vertex d = v → ¬ R.IsExternal d} ≃
        OrbitClass R.rotation.vertex :=
    (Equiv.sumCongr (Equiv.refl {v // P v})
      (Equiv.subtypeEquivRight fun v => (hP v).symm)).trans
      (Equiv.sumCompl P : {v // P v} ⊕ {v // ¬ P v} ≃ OrbitClass R.rotation.vertex)
  have h := Nat.card_congr E
  rw [Nat.card_sum] at h
  exact h.symm.trans (Nat.add_comm _ _)

private theorem finsum_faceDegree :
    ∑ᶠ f, R.rotation.faceDegree f = 2 * m := by
  classical
  let _ := Fintype.ofFinite (OrbitClass R.rotation.facePerm)
  let E : (Σ f : OrbitClass R.rotation.facePerm,
      {d // orbit R.rotation.facePerm d = f}) ≃ Fin (2 * m) :=
    Equiv.sigmaFiberEquiv (fun d => orbit R.rotation.facePerm d)
  have h := Nat.card_congr E
  rw [Nat.card_sigma] at h
  simpa only [finsum_eq_sum_of_fintype, PlanarRotationSystem.faceDegree,
    Nat.card_eq_fintype_card, Fintype.card_fin] using h

private theorem edges_eq_one_of_simple_perimeter_two_triangulation_no_inner
    (hSimple : R.IsSimpleBoundary) (hp : R.perimeter = 2)
    (htri : R.IsTriangulation) (hinner : R.innerVertexCount = 0) : m = 1 := by
  let _ := Fintype.ofFinite (OrbitClass R.rotation.facePerm)
  let _ := Classical.decEq (OrbitClass R.rotation.facePerm)
  have hV := R.natCard_vertex_eq_inner_add_exterior
  rw [hinner, hSimple, hp] at hV
  have hF : Nat.card (OrbitClass R.rotation.facePerm) = m := by
    have h := R.rotation.genus_zero
    change Nat.card (OrbitClass R.rotation.vertex) +
      Nat.card (OrbitClass R.rotation.facePerm) = m + 2 at h
    rw [hV] at h
    omega
  have hsum := R.finsum_faceDegree
  rw [finsum_eq_sum_of_fintype] at hsum
  let s := (Finset.univ : Finset (OrbitClass R.rotation.facePerm)).erase R.externalFace
  have hs : ∑ f ∈ s, R.rotation.faceDegree f = 3 * s.card := by
    calc
      _ = ∑ _f ∈ s, 3 := by
        apply Finset.sum_congr rfl
        intro f hf
        exact htri f (Finset.mem_erase.mp hf).1
      _ = _ := by simp [Nat.mul_comm]
  have hsplit : (∑ f ∈ s, R.rotation.faceDegree f) +
      R.rotation.faceDegree R.externalFace = 2 * m := by
    simpa only [s] using (Finset.sum_erase_add _ _
      (Finset.mem_univ R.externalFace)).trans hsum
  have hext : R.rotation.faceDegree R.externalFace = 2 := by
    rw [← R.perimeter_eq_faceDegree, hp]
  have hcard : s.card = Nat.card (OrbitClass R.rotation.facePerm) - 1 := by
    simp only [s, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Nat.card_eq_fintype_card]
  rw [hs, hext, hcard, hF] at hsplit
  have hm : 0 < m := by
    have : 0 < R.perimeter := R.perimeter_pos
    omega
  omega

end BGW.RandomMaps.RawBoundaryMap

end
