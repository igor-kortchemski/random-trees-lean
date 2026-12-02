/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.RandomMaps.LabelledMobileAuxBase

/-!
# Root orientation fibres

A point-preserving isomorphism of a connected bipartite rotation system preserves the
colour determined at the point. Its root dart can therefore never be sent to its partner.
-/

namespace BGW.RandomMaps

private theorem orbit_edge_eq_iff {m : ℕ} (R : BDGJSRotationSystem m)
    (a b : Fin (2 * m)) : orbit R.edge a = orbit R.edge b ↔ a = b ∨ a = R.edge b := by
  have hinv (d : Fin (2 * m)) : R.edge.symm d = R.edge d := by
    apply R.edge.injective
    rw [R.edge.apply_symm_apply, R.edge_involutive]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Quotient.eq.mp h.symm
    have hor (i : ℤ) : (R.edge ^ i) b = b ∨ (R.edge ^ i) b = R.edge b := by
      induction i using Int.induction_on with
      | zero => exact Or.inl rfl
      | succ i ih =>
        rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
        rcases ih with h | h
        · exact Or.inr (congrArg R.edge h)
        · rw [h, R.edge_involutive]
          exact Or.inl rfl
      | pred i ih =>
        rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
        change R.edge.symm ((R.edge ^ (-(i : ℤ))) b) = b ∨
          R.edge.symm ((R.edge ^ (-(i : ℤ))) b) = R.edge b
        simp only [hinv]
        rcases ih with h | h
        · exact Or.inr (congrArg R.edge h)
        · rw [h, R.edge_involutive]
          exact Or.inl rfl
    simpa only [hk] using hor k
  · rintro (rfl | rfl)
    · rfl
    · exact Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr
        (Equiv.Perm.SameCycle.refl R.edge b))

private theorem color_eq_of_orbit {D : Type*} (p : Equiv.Perm D) (color : D → Bool)
    (hp : ∀ d, color (p d) = color d) {a b : D}
    (h : orbit p a = orbit p b) : color a = color b := by
  obtain ⟨i, hi⟩ := Quotient.eq.mp h
  have hpow (j : ℤ) (d : D) : color ((p ^ j) d) = color d := by
    induction j using Int.induction_on generalizing d with
    | zero => rfl
    | succ j ih =>
      rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hp]
    | pred j ih =>
      rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
      change color (p.symm d) = color d
      rw [← hp (p.symm d), p.apply_symm_apply]
  rw [← hi, hpow]

private theorem rawPointed_no_edge_reversal {m : ℕ} (O : RawOrientedPointedMap m) :
    ¬ RawOrientedMapIso O O.reverse := by
  rintro ⟨e, hα, hσ, hr, hp⟩
  let R := O.rotation
  change ∀ d, e (R.edge d) = R.edge (e d) at hα
  change ∀ d, e (R.vertex d) = R.vertex (e d) at hσ
  change orbitMap e hσ O.point = O.point at hp
  change e O.rootDart = R.edge O.rootDart at hr
  obtain ⟨color, he, hv⟩ := R.bipartite
  obtain ⟨p, hp'⟩ := Quotient.exists_rep O.point
  change orbit R.vertex p = O.point at hp'
  have hpColor : color (e p) = color p := by
    apply color_eq_of_orbit R.vertex color hv
    change orbitMap e hσ (orbit R.vertex p) = orbit R.vertex p
    simpa only [hp'] using hp
  have hcomm {f : Equiv.Perm (Fin (2 * m))} (hf : ∀ d, e (f d) = f (e d))
      (d : Fin (2 * m)) : e (f.symm d) = f.symm (e d) := by
    apply f.injective
    rw [← hf, f.apply_symm_apply, f.apply_symm_apply]
  have hαinv (d : Fin (2 * m)) : color (R.edge.symm d) = !color d := by
    have h := he (R.edge.symm d)
    rw [R.edge.apply_symm_apply] at h
    cases hd : color d <;> cases hd' : color (R.edge.symm d) <;> simp_all
  have hσinv (d : Fin (2 * m)) : color (R.vertex.symm d) = color d := by
    rw [← hv (R.vertex.symm d), R.vertex.apply_symm_apply]
  obtain ⟨gs, hgs, hd⟩ := R.connected p O.rootDart
  have hstep (g : Equiv.Perm (Fin (2 * m))) (hg : g ∈ gs) (d : Fin (2 * m))
      (h : color (e d) = color d) : color (e (g d)) = color (g d) := by
    rcases hgs g hg with rfl | rfl | rfl | rfl
    · rw [hα, he, he, h]
    · rw [hcomm hα, hαinv, hαinv, h]
    · rw [hσ, hv, hv, h]
    · rw [hcomm hσ, hσinv, hσinv, h]
  have hfold (l : List (Equiv.Perm (Fin (2 * m)))) (hl : l ⊆ gs) (d : Fin (2 * m))
      (hin : color (e d) = color d) :
      color (e (l.foldl (fun d g => g d) d)) = color (l.foldl (fun d g => g d) d) := by
    induction l generalizing d with
    | nil => exact hin
    | cons g l ih =>
      exact ih (fun f hf => hl (List.mem_cons_of_mem g hf)) (g d)
        (hstep g (hl List.mem_cons_self) d hin)
  have h := hfold gs (fun _ h => h) p hpColor
  rw [hd, hr, he] at h
  cases hi : color O.rootDart <;> simp [hi] at h

private theorem card_roots_of_raw {m : ℕ} (O : RawOrientedPointedMap m) :
    Nat.card (rootOrientations (RootedPointedBipartiteMap.ofRaw O.forget)) = 2 := by
  let M := RootedPointedBipartiteMap.ofRaw O.forget
  let P := OrientedRootedPointedBipartiteMap.ofRaw O
  let Q := OrientedRootedPointedBipartiteMap.ofRaw O.reverse
  have hn : P ≠ Q := fun h =>
    rawPointed_no_edge_reversal O (OrientedRootedPointedBipartiteMap.ofRaw_eq_iff.mp h)
  have hq : forgetRootOrientation Q = M := forgetRootOrientation_reverseRootOrientation P
  let f : Bool → rootOrientations M := fun b =>
    if b then ⟨Q, hq⟩ else ⟨P, rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      cases a <;> cases b
      · rfl
      · exact (hn (congrArg Subtype.val h)).elim
      · exact (hn (congrArg Subtype.val h).symm).elim
      · rfl
    · rintro ⟨X, hx⟩
      revert hx
      refine Quotient.inductionOn X ?_
      intro S hs
      change RootedPointedBipartiteMap.ofRaw S.forget = M at hs
      obtain ⟨e, hα, hσ, hr, hp⟩ := RootedPointedBipartiteMap.ofRaw_eq_iff.mp hs
      change orbit O.rotation.edge (e S.rootDart) = orbit O.rotation.edge O.rootDart at hr
      rcases (orbit_edge_eq_iff O.rotation _ _).mp hr with hd | hd
      · refine ⟨false, Subtype.ext ?_⟩
        exact (OrientedRootedPointedBipartiteMap.ofRaw_eq_iff.mpr
          ⟨e, hα, hσ, hd, hp⟩).symm
      · refine ⟨true, Subtype.ext ?_⟩
        change OrientedRootedPointedBipartiteMap.ofRaw O.reverse =
          OrientedRootedPointedBipartiteMap.ofRaw S
        have hiso : RawOrientedMapIso S O.reverse := ⟨e, hα, hσ, hd, hp⟩
        exact (OrientedRootedPointedBipartiteMap.ofRaw_eq_iff.mpr hiso).symm
  rw [← Nat.card_congr (Equiv.ofBijective f hf)]
  rw [Nat.card_eq_fintype_card, Fintype.card_bool]

/-- An un-oriented pointed map has exactly two oriented roots. -/
private theorem card_rootOrientations_proof {m : ℕ} (M : RootedPointedBipartiteMap m) :
    Nat.card (rootOrientations M) = 2 := by
  induction M using Quotient.inductionOn with
  | _ R =>
    obtain ⟨d, hd⟩ := Quotient.exists_rep R.rootEdge
    let O : RawOrientedPointedMap m := ⟨R.rotation, d, R.point⟩
    have he : O.forget = R := by
      cases R with
      | mk rotation rootEdge point =>
        change orbit rotation.edge d = rootEdge at hd
        subst rootEdge
        rfl
    change Nat.card (rootOrientations (RootedPointedBipartiteMap.ofRaw R)) = _
    rw [← he]
    exact card_roots_of_raw O

end BGW.RandomMaps
