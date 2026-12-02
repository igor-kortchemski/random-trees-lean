/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.RandomMaps.LabelledMobileAuxTurnOrder
import all BGW.RandomMaps.LabelledMobileAuxTurns
import all BGW.RandomMaps.LabelledMobileAuxInverseIncidence
import all BGW.RandomMaps.LabelledMobileAuxForwardContour

/-!
# Uniqueness of the map rotation from its incidence orders

The preceding ascending dart in a face determines the predecessor at an ascending
dart using rotations at strictly higher vertices. Once these predecessors are
known, the first returns to the descents determine the remaining arrows.
-/

noncomputable section
namespace BGW.RandomMaps

private theorem faceReverse_apply {D : Type*} (α σ : Equiv.Perm D)
    (hα : Function.Involutive α) (x : D) : (α.trans σ).symm x = α (σ.symm x) := by
  apply (α.trans σ).injective
  rw [Equiv.apply_symm_apply, Equiv.trans_apply, hα, Equiv.apply_symm_apply]

private theorem forwardPow_from_reversePow {D : Type*} (p : Equiv.Perm D)
    (a b : D) (k j : ℕ) (hj : j ≤ k) (h : (p.symm ^ k) a = b) :
    (p ^ j) b = (p.symm ^ (k - j)) a := by
  have hp : p.symm ^ j = (p ^ j).symm := by
    simp only [← Equiv.Perm.inv_def, inv_pow]
  have h' : (p.symm ^ (j + (k - j))) a = b := by rwa [Nat.add_sub_of_le hj]
  rw [pow_add, Equiv.Perm.mul_apply, hp] at h'
  rw [← h', Equiv.apply_symm_apply]

private theorem faceReturn_height {D : Type*} (α σ : Equiv.Perm D)
    (hα : Function.Involutive α) (z : D → ℤ) (sel : D → Bool)
    (hz : ∀ d, z (σ d) = z d)
    (hstep : ∀ d, z (α d) = z d + (if sel d then -1 else 1))
    (a b : D) (hb : sel b = false) (k : ℕ) (hk : 0 < k)
    (hret : ((α.trans σ).symm ^ k) a = b)
    (hprior : ∀ j, 0 < j → j < k → (!sel (((α.trans σ).symm ^ j) a)) = false) :
    z b = z a + k - 2 ∧ ∀ j, j < k - 1 → z a < z (α (((α.trans σ) ^ j) b)) := by
  let p := α.trans σ
  have hsymm (d : D) : z (α (p.symm d)) = z d := by
    rw [faceReverse_apply _ _ hα, hα]
    rw [← hz (σ.symm d), Equiv.apply_symm_apply]
  have hclimb (j : ℕ) (hj : j < k) : z ((p.symm ^ j) a) = z a + j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hsel : (!sel ((p.symm ^ (j + 1)) a)) = false := hprior _ (by omega) hj
      have hs : sel ((p.symm ^ (j + 1)) a) = true := by
        cases he : sel ((p.symm ^ (j + 1)) a) <;> simp_all
      have hh := hstep ((p.symm ^ (j + 1)) a)
      rw [hs] at hh
      change _ = _ + -1 at hh
      have he : z (α ((p.symm ^ (j + 1)) a)) = z ((p.symm ^ j) a) := by
        rw [pow_succ', Equiv.Perm.mul_apply, hsymm]
      rw [he, ih (by omega)] at hh
      omega
  have hbefore : z (α b) = z a + (k - 1 : ℕ) := by
    rw [← hret, show k = (k - 1) + 1 by omega, pow_succ', Equiv.Perm.mul_apply, hsymm]
    exact hclimb (k - 1) (by omega)
  have hlast := hstep b
  rw [hb] at hlast
  change _ = _ + 1 at hlast
  have hdist : z b = z a + k - 2 := by omega
  refine ⟨hdist, ?_⟩
  intro j hj
  cases j with
  | zero => simp only [pow_zero, Equiv.Perm.one_apply]; omega
  | succ j =>
    have hi : j + 1 ≤ k := by omega
    have he := forwardPow_from_reversePow p a b k (j + 1) hi hret
    change z a < z (α ((p ^ (j + 1)) b))
    rw [he]
    have hsel : (!sel ((p.symm ^ (k - (j + 1))) a)) = false := hprior _ (by omega) (by omega)
    have hs : sel ((p.symm ^ (k - (j + 1))) a) = true := by
      cases he : sel ((p.symm ^ (k - (j + 1))) a) <;> simp_all
    have hc := hclimb (k - (j + 1)) (by omega)
    rw [hstep, hs, hc]
    change z a < z a + ↑(k - (j + 1)) + -1
    omega

private theorem rotation_eq_of_common_returns {D : Type*} [Finite D]
    (α σ τ : Equiv.Perm D) (hα : Function.Involutive α) (z : D → ℤ) (sel : D → Bool)
    (hnonneg : ∀ d, 0 ≤ z d) (hσ : ∀ d, z (σ d) = z d) (hτ : ∀ d, z (τ d) = z d)
    (hstep : ∀ d, z (α d) = z d + (if sel d then -1 else 1))
    (hwhite : ∀ a, sel a = true → ∃ b, sel b = true ∧
      SelectedTurn σ sel a b ∧ SelectedTurn τ sel a b)
    (hblack : ∀ a, sel a = false → ∃ b, sel b = false ∧
      SelectedTurn (α.trans σ).symm (fun x => !sel x) a b ∧
      SelectedTurn (α.trans τ).symm (fun x => !sel x) a b) :
    ∀ a, σ a = τ a := by
  classical
  let : Fintype D := Fintype.ofFinite D
  let M := (Finset.univ : Finset D).sup fun d => (z d).toNat
  have hM (d : D) : (z d).toNat ≤ M :=
    Finset.le_sup (f := fun d : D => (z d).toNat) (Finset.mem_univ d)
  let q := α.trans σ
  let r := α.trans τ
  suffices hh : ∀ k d, M - (z d).toNat = k → σ d = τ d from fun d => hh _ _ rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro d hd
    have hhigh (x : D) (hx : z d < z x) : σ x = τ x := by
      have h₁ := hnonneg d
      have h₂ := hM x
      exact ih _ (by omega) x rfl
    have hasc (a : D) (ha : z a = z d) (has : sel a = false) : σ.symm a = τ.symm a := by
      obtain ⟨b, hb, hq, hr⟩ := hblack a has
      obtain ⟨j, hj, heq, hpq⟩ := (selectedTurn_iff_powers q.symm _ a b).mp hq
      obtain ⟨l, hl, her, hpr⟩ := (selectedTurn_iff_powers r.symm _ a b).mp hr
      have hqH := faceReturn_height α σ hα z sel hσ hstep a b hb j hj heq hpq
      have hrH := faceReturn_height α τ hα z sel hτ hstep a b hb l hl her hpr
      have hjl : l = j := by have h₁ := hqH.1; have h₂ := hrH.1; omega
      subst l
      have he (i : ℕ) (hi : i ≤ j - 1) : (q ^ i) b = (r ^ i) b := by
        induction i with
        | zero => rfl
        | succ i ih =>
          rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← ih (by omega)]
          have h := hqH.2 i (by omega)
          exact hhigh (α ((q ^ i) b)) (by rw [← ha]; exact h)
      have hpq := forwardPow_from_reversePow q a b j (j - 1) (by omega) heq
      have hpr := forwardPow_from_reversePow r a b j (j - 1) (by omega) her
      rw [show j - (j - 1) = 1 by omega, pow_one] at hpq hpr
      have hsame : q.symm a = r.symm a := hpq.symm.trans ((he _ le_rfl).trans hpr)
      rw [show q.symm a = α (σ.symm a) from faceReverse_apply _ _ hα _,
        show r.symm a = α (τ.symm a) from faceReverse_apply _ _ hα _] at hsame
      exact α.injective hsame
    have harrow (x : D) (hx : z x = z d) (hs : sel (σ x) = false) : σ x = τ x := by
      have h := hasc (σ x) ((hσ x).trans hx) hs
      rw [Equiv.symm_apply_apply] at h
      exact (τ.eq_symm_apply.mp h).symm
    cases hds : sel (σ d) with
    | false => exact harrow d rfl hds
    | true =>
      have hts : sel (τ d) = true := by
        cases hts : sel (τ d) with
        | true => rfl
        | false =>
          have h := hasc (τ d) (hτ d) hts
          rw [Equiv.symm_apply_apply] at h
          have he : τ d = σ d := σ.symm_apply_eq.mp h
          rw [he, hds] at hts
          cases hts
      obtain ⟨l, hl, hsel, hprior⟩ :=
        rotation_first_positive σ.symm (σ d) (fun a => sel a = true) hds
      let a := (σ.symm ^ l) (σ d)
      have hturn : SelectedTurn σ.symm sel (σ d) a :=
        (selectedTurn_iff_powers _ _ _ _).mpr ⟨l, hl, rfl,
          fun i hi hil => Bool.eq_false_iff.mpr (hprior i hi hil)⟩
      obtain ⟨j, hj, hret, hprev⟩ :=
        (selectedTurn_iff_powers σ sel a (σ d)).mp (selectedTurn_reverse hturn)
      have hlast : (σ ^ (j - 1)) a = d := by
        apply σ.injective
        rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ j)]
        exact hret
      have hheight (i : ℕ) : z ((σ ^ i) a) = z a := by
        induction i with
        | zero => rfl
        | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, hσ, ih]
      have hza : z a = z d := by rw [← hheight (j - 1), hlast]
      have hpow (i : ℕ) (hi : i < j) : (σ ^ i) a = (τ ^ i) a := by
        induction i with
        | zero => rfl
        | succ i ih =>
          rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← ih (by omega)]
          refine harrow _ ((hheight i).trans hza) ?_
          rw [← Equiv.Perm.mul_apply, ← pow_succ']
          exact hprev (i + 1) (by omega) hi
      have ht : SelectedTurn τ sel a (τ d) := by
        apply (selectedTurn_iff_powers _ _ _ _).mpr
        refine ⟨j, hj, ?_, ?_⟩
        · have he := hpow (j - 1) (by omega)
          rw [hlast] at he
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ j), pow_succ',
            Equiv.Perm.mul_apply, ← he]
        · intro i hi hij
          rw [← hpow i hij]
          exact hprev i hi hij
      obtain ⟨b, hb, hs, ht'⟩ := hwhite a hsel
      exact (selectedTurn_unique hds hb (selectedTurn_reverse hturn) hs).trans
        (selectedTurn_unique hts hb ht ht').symm

end BGW.RandomMaps
