/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.RandomMaps.ScoopAuxSplitBase
import all BGW.RandomMaps.ScoopAuxSplitOrbits

/-!
# Cutting a rotation whose external corners were joined

The local rotation has at most one marked dart in each cycle. Joining the cycles can change
the rotation at the steps entering marked darts. Splitting the resulting rotation recovers
the local cycles by searching backwards from each of those steps.
-/

noncomputable section

namespace BGW.RandomMaps.RawBoundaryMap

variable {m : ℕ} (R : RawBoundaryMap m)

private theorem scoopVertexPerm_eq_of_single_external (p : Equiv.Perm (Fin (2 * m)))
    (hmark : ∀ d, R.IsExternal (p d) ↔ R.IsExternal (R.rotation.vertex d))
    (hstep : ∀ d, ¬ R.IsExternal (p d) → R.rotation.vertex d = p d)
    (hone : ∀ {d e}, R.IsExternal d → R.IsExternal e → p.SameCycle d e → d = e) :
    R.scoopVertexPerm = p := by
  apply Equiv.ext
  intro d
  have hface : R.rotation.facePerm (R.rotation.edge d) = R.rotation.vertex d := by
    simp [PlanarRotationSystem.facePerm, R.rotation.edge_involutive]
  rw [R.scoopVertexPerm_apply]
  by_cases hd : R.IsExternal (p d)
  · have he : R.IsExternal (R.rotation.edge d) :=
      (R.isExternal_facePerm_iff _).mp (hface.symm ▸ (hmark d).mp hd)
    obtain ⟨k, hk, hhit, hval, hmin⟩ := R.scoopFacePerm_apply_of_isExternal he
    rw [hface] at hhit hval hmin
    let q := R.rotation.vertex.symm
    obtain ⟨n, hn, hreturn, hnmin, _, _⟩ := orbitCycleData p.symm (p d)
    have hnon (i : ℕ) (hi : 0 < i) (hin : i < n) :
        ¬ R.IsExternal ((p.symm ^ i) (p d)) := by
      intro h
      have hs : p.SameCycle (p d) ((p.symm ^ i) (p d)) := by
        refine ⟨-(i : ℤ), ?_⟩
        rw [zpow_neg, zpow_natCast, ← inv_pow]
        rfl
      have heq : p d = (p.symm ^ i) (p d) := hone hd h hs
      exact hnmin i hi hin heq.symm
    have hinv (x : Fin (2 * m)) (hx : ¬ R.IsExternal x) : q x = p.symm x := by
      apply R.rotation.vertex.injective
      rw [Equiv.apply_symm_apply, hstep]
      · exact (p.apply_symm_apply x).symm
      · simpa only [Equiv.apply_symm_apply] using hx
    have hpow (i : ℕ) (hi : 0 < i) (hin : i ≤ n) :
        (q ^ i) (R.rotation.vertex d) = (p.symm ^ i) (p d) := by
      induction i with
      | zero => omega
      | succ i ih =>
        by_cases hzero : i = 0
        · subst i
          simp [q]
        · have hi' : 0 < i := Nat.pos_of_ne_zero hzero
          rw [pow_succ', Equiv.Perm.mul_apply, ih hi' (by omega),
            hinv _ (hnon i hi' (by omega)), pow_succ', Equiv.Perm.mul_apply]
    have hkn : k = n := by
      apply le_antisymm
      · by_contra! h
        exact hmin n hn h (by rw [hpow n hn le_rfl, hreturn]; exact hd)
      · by_contra! h
        exact hnon k hk h (by rwa [← hpow k hk (by omega)])
    rw [hval, hkn, hpow n hn le_rfl, hreturn]
  · have he : ¬ R.IsExternal (R.rotation.edge d) := by
      intro h
      apply hd
      apply (hmark d).mpr
      rw [← hface]
      exact (R.isExternal_facePerm_iff _).mpr h
    rw [R.scoopFacePerm_apply_of_not_isExternal he, hface, hstep d hd]

end BGW.RandomMaps.RawBoundaryMap

end
