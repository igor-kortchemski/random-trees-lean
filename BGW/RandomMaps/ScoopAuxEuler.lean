/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomMaps.LabelledMobileAuxBase
import all BGW.RandomMaps.ScoopAuxEulerOrbits
import all BGW.RandomMaps.ScoopAuxEulerGraph

/-!
# The Euler inequality for connected rotation systems

Let `α` be a fixed-point-free involution and `σ` any permutation of a finite dart type `D`,
generating a transitive action. Its vertices are the `σ`-orbits and its faces are the orbits of
`α.trans σ`, which applies `α` first. Then the vertex and face counts satisfy
`2 * (V + F) ≤ |D| + 4`. Equivalently, with `|D| = 2m` darts, `V + F ≤ m + 2`; in other words,
`V - E + F ≤ 2`. No bipartiteness, rooting or genus hypothesis is assumed. The statement concerns
raw permutations, independently of any map carrier.
-/

public section

noncomputable section

namespace BGW.RandomMaps

/-- **Euler inequality.** For a fixed-point-free involution `α` and a permutation `σ` of a finite
dart type generating a transitive action, the vertices `V` are the `σ`-orbits and the faces `F`
are the orbits of `α.trans σ`, explicitly the map `d ↦ σ (α d)`. They satisfy
`2 * (V + F) ≤ |D| + 4`, that is `V - E + F ≤ 2` with `|D| = 2E`. Empty `D` gives `0 ≤ 4`.
Without `hconn`, two disjoint edges give `V = 4` and `F = 2`, so
`2 * (V + F) = 12 > 8 = |D| + 4`. Together with `hα`, `hfix` partitions the darts into
pairs, identified with edges; consequently `m` is the edge count in the `_fin` formulation. -/
theorem card_orbitClass_add_card_orbitClass_le {D : Type*} [Finite D]
    (α σ : Equiv.Perm D) (hα : ∀ d, α (α d) = d) (hfix : ∀ d, α d ≠ d)
    (hconn : RotationConnected α σ) :
    2 * (Nat.card (OrbitClass σ) + Nat.card (OrbitClass (α.trans σ))) ≤ Nat.card D + 4 := by
  classical
  cases isEmpty_or_nonempty D with
  | inl h =>
    let _ := h
    have hv : Nat.card (OrbitClass σ) = 0 := Nat.card_of_isEmpty
    have hf : Nat.card (OrbitClass (α.trans σ)) = 0 := Nat.card_of_isEmpty
    rw [hv, hf]
    simp
  | inr h =>
    let _ := h
    let _ := Fintype.ofFinite D
    let _ := Classical.decEq D
    have hsq : α ^ 2 = 1 := by
      ext d
      simp [pow_two, Equiv.Perm.mul_apply, hα]
    obtain ⟨l, hl, hprod, hlength⟩ := ScoopEuler.exists_swap_list_of_sq_eq_one α hsq
    have hconn' : RotationConnected (l.map fun p => Equiv.swap p.1 p.2).prod σ := by
      rwa [hprod]
    have he := ScoopEuler.card_orbitClass_add_le_of_swap_list σ l hl hconn' h.some
    rw [hprod] at he
    have hsupport : α.support = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun d => Equiv.Perm.mem_support.mpr (hfix d)
    have hcard : 2 * l.length = Nat.card D := by
      rw [Nat.card_eq_fintype_card, hlength, hsupport, Finset.card_univ]
    have hface : α.trans σ = σ * (α * σ) * σ⁻¹ := by
      ext d
      simp
    rw [hface, ← ScoopEuler.card_orbitClass_conj σ (α * σ)]
    omega

/-- The Euler inequality on the dart type `Fin (2 * m)` of a map with `m` edges. The vertices `V`
are the `σ`-orbits and the faces `F` are the orbits of `α.trans σ`, explicitly the map
`d ↦ σ (α d)`; they satisfy `V + F ≤ m + 2`. Together with `hα`, `hfix` partitions the darts
into the `m` pairs forming the edges; the type `Fin (2 * m)` already fixes the dart count. At
`m = 0`, both orbit counts are zero and the conclusion reads `0 ≤ 2`. -/
theorem card_orbitClass_add_card_orbitClass_le_fin {m : ℕ}
    (α σ : Equiv.Perm (Fin (2 * m))) (hα : ∀ d, α (α d) = d) (hfix : ∀ d, α d ≠ d)
    (hconn : RotationConnected α σ) :
    Nat.card (OrbitClass σ) + Nat.card (OrbitClass (α.trans σ)) ≤ m + 2 := by
  have h := card_orbitClass_add_card_orbitClass_le α σ hα hfix hconn
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at h ⊢
  omega

end BGW.RandomMaps

end
