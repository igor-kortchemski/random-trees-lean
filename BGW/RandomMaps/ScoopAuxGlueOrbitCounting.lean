/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomMaps.ScoopAuxGlueCounting
import all BGW.RandomMaps.ScoopAuxSplitEulerSplit

/-!
# Restricted and indexed orbit counts

Private lemmas for orbits of permutation families and for the internal and external orbits of a
boundary map.
-/

public section

noncomputable section

namespace BGW.RandomMaps

private theorem natCard_orbit_of_flag {D : Type*} [Fintype D]
    {n : ℕ} (p : Equiv.Perm D) (flag : D → Fin n) (rep : Fin n → D)
    (hstep : ∀ d, flag (p d) = flag d)
    (hrep : ∀ d, p.SameCycle d (rep (flag d)))
    (hflag : ∀ i, flag (rep i) = i) : Nat.card (OrbitClass p) = n := by
  have hpow (k : ℕ) (d : D) : flag ((p ^ k) d) = flag d := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, hstep, ih]
  let f : OrbitClass p → Fin n := Quotient.lift flag (fun {a b} hab => by
    change p.SameCycle a b at hab
    obtain ⟨k, hk⟩ := hab.exists_nat_pow_eq
    rw [← hk, hpow])
  let g : Fin n → OrbitClass p := fun i => orbit p (rep i)
  let e : OrbitClass p ≃ Fin n :=
    { toFun := f
      invFun := g
      left_inv := by
        intro c
        refine Quotient.inductionOn c ?_
        intro d
        apply Quotient.sound
        exact (hrep d).symm
      right_inv := hflag }
  simpa using Nat.card_congr e

private theorem sigmaCongrRight_pow {ι : Type*} {β : ι → Type*}
    (p : ∀ i, Equiv.Perm (β i)) (n : ℕ) (i : ι) (x : β i) :
    ((Equiv.sigmaCongrRight p) ^ n) ⟨i, x⟩ = ⟨i, (p i ^ n) x⟩ := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    change (⟨i, p i ((p i ^ n) x)⟩ : Σ i, β i) = ⟨i, (p i ^ (n + 1)) x⟩
    rw [pow_succ', Equiv.Perm.mul_apply]

private theorem sameCycle_sigmaCongrRight_same_index {ι : Type*} {β : ι → Type*}
    [Fintype ι] [∀ i, Finite (β i)] (p : ∀ i, Equiv.Perm (β i)) (i : ι)
    (x y : β i) :
    Equiv.Perm.SameCycle (Equiv.sigmaCongrRight p) ⟨i, x⟩ ⟨i, y⟩ ↔
      (p i).SameCycle x y := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    rw [sigmaCongrRight_pow] at hn
    exact ⟨n, by simpa only [zpow_natCast] using eq_of_heq (Sigma.ext_iff.mp hn).2⟩
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    exact ⟨n, by rw [zpow_natCast, sigmaCongrRight_pow, hn]⟩

private def orbitClass_sigmaCongrRight {ι : Type*} {β : ι → Type*}
    [Fintype ι] [∀ i, Finite (β i)] (p : ∀ i, Equiv.Perm (β i)) :
    OrbitClass (Equiv.sigmaCongrRight p) ≃ Σ i, OrbitClass (p i) where
  toFun := Quotient.lift (fun x => ⟨x.1, orbit (p x.1) x.2⟩) (by
    intro x y h
    obtain ⟨i, x⟩ := x
    obtain ⟨j, y⟩ := y
    have hij : i = j := by
      obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
      rw [sigmaCongrRight_pow] at hn
      exact congrArg Sigma.fst hn
    subst j
    exact congrArg (fun o => (⟨i, o⟩ : Σ i, OrbitClass (p i)))
      (Quotient.sound ((sameCycle_sigmaCongrRight_same_index p i x y).mp h)))
  invFun x := Quotient.lift (fun d => orbit (Equiv.sigmaCongrRight p) ⟨x.1, d⟩)
    (fun _ _ h => Quotient.sound ((sameCycle_sigmaCongrRight_same_index p x.1 _ _).mpr h)) x.2
  left_inv o := by
    induction o using Quotient.inductionOn with
    | _ x => rcases x with ⟨i, d⟩; rfl
  right_inv x := by
    rcases x with ⟨i, o⟩
    induction o using Quotient.inductionOn with
    | _ d => rfl

private theorem natCard_orbitClass_sigmaCongrRight {ι : Type*} {β : ι → Type*}
    [Fintype ι] [∀ i, Finite (β i)] (p : ∀ i, Equiv.Perm (β i)) :
    Nat.card (OrbitClass (Equiv.sigmaCongrRight p)) =
      ∑ᶠ i, Nat.card (OrbitClass (p i)) := by
  calc
    _ = Nat.card (Σ i, OrbitClass (p i)) := Nat.card_congr (orbitClass_sigmaCongrRight p)
    _ = _ := by rw [Nat.card_sigma, finsum_eq_sum_of_fintype]

namespace RawBoundaryMap

variable {m : ℕ} (R : RawBoundaryMap m)

private theorem natCard_orbits_face_external : Nat.card (OrbitClass
    (R.rotation.facePerm.subtypePerm R.isExternal_facePerm_iff)) = 1 := by
  classical
  let _ := Fintype.ofFinite {d // R.IsExternal d}
  let root : {d // R.IsExternal d} := ⟨R.rotation.edge R.rootDart,
    Equiv.Perm.SameCycle.refl _ _⟩
  apply natCard_orbit_of_flag _ (fun _ => 0) (fun _ => root)
  · intro d
    rfl
  · intro d
    apply (sameCycle_subtypePerm_iff R.rotation.facePerm R.isExternal_facePerm_iff _ _).mpr
    exact d.2.symm
  · intro i
    exact Subsingleton.elim _ _

private theorem natCard_orbits_face_internal_add_one : Nat.card (OrbitClass
    (R.rotation.facePerm.subtypePerm (p := fun d => ¬ R.IsExternal d)
      (fun d => not_congr (R.isExternal_facePerm_iff d)))) + 1 =
        Nat.card (OrbitClass R.rotation.facePerm) := by
  have h := Nat.card_congr (orbitPartition R.rotation.facePerm R.isExternal_facePerm_iff)
  rw [Nat.card_sum, R.natCard_orbits_face_external] at h
  omega


end RawBoundaryMap

end BGW.RandomMaps

end
