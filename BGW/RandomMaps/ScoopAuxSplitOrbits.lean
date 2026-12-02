/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.RandomMaps.LabelledMobileAuxDartCycles
public import Mathlib.Data.List.NodupEquivFin
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Finite-orbit searches

Private supporting lemmas enumerate a permutation orbit by its least positive period and
characterize the first successful entry of a bounded list search.
-/

public section

noncomputable section

namespace BGW.RandomMaps

private theorem orbitCycleData {n : ℕ} (p : Equiv.Perm (Fin n)) (d : Fin n) :
    ∃ r : ℕ, 0 < r ∧ (p ^ r) d = d ∧
      (∀ j : ℕ, 0 < j → j < r → (p ^ j) d ≠ d) ∧
      ∃ E : Fin r ≃ {e // p.SameCycle d e},
        ∀ i, (E i).1 = (p ^ (i : ℕ)) d := by
  classical
  obtain ⟨r, hr, hret, hmin, hc⟩ := dartCycle_period p d
  obtain ⟨hnd, hmem⟩ := dartCycle_nodup_mem p d
  let l := dartCycle p d
  have hlen : l.length = r := by simp [l, hc]
  let E₀ : Fin r ≃ {e // e ∈ l} :=
    (finCongr hlen.symm).trans (List.Nodup.getEquiv l hnd)
  let E : Fin r ≃ {e // p.SameCycle d e} :=
    E₀.trans (Equiv.subtypeEquivRight hmem)
  refine ⟨r, hr, hret, hmin, E, ?_⟩
  intro i
  change l[(finCongr hlen.symm i)] = (p ^ (i : ℕ)) d
  simp [l, hc]

private theorem orbitCycleDataOfFinite {D : Type*} [Finite D]
    (p : Equiv.Perm D) (d : D) :
    ∃ r : ℕ, 0 < r ∧ (p ^ r) d = d ∧
      (∀ j : ℕ, 0 < j → j < r → (p ^ j) d ≠ d) ∧
      ∃ E : Fin r ≃ {e // p.SameCycle d e},
        ∀ i, (E i).1 = (p ^ (i : ℕ)) d := by
  let e : D ≃ Fin (Nat.card D) := Finite.equivFin D
  let q : Equiv.Perm (Fin (Nat.card D)) := e.permCongr p
  have hpow (z : ℤ) (x : D) : e ((p ^ z) x) = (q ^ z) (e x) := by
    induction z using Int.induction_on generalizing x with
    | zero => rfl
    | succ z ih =>
      rw [zpow_add_one, zpow_add_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
      simp [q, Equiv.permCongr_apply]
    | pred z ih =>
      have hs (y : D) : e (p.symm y) = q.symm (e y) := by
        apply q.injective
        simp [q, Equiv.permCongr_apply]
      rw [zpow_sub_one, zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
      exact congrArg (q ^ (-z : ℤ)) (by simpa only [Equiv.Perm.inv_def] using hs x)
  obtain ⟨r, hr, hret, hmin, E, hE⟩ := orbitCycleData q (e d)
  have hret' : (p ^ r) d = d := by
    apply e.injective
    simpa only [zpow_natCast] using (hpow (r : ℤ) d).trans hret
  have hmin' : ∀ j : ℕ, 0 < j → j < r → (p ^ j) d ≠ d := by
    intro j hj hjr heq
    apply hmin j hj hjr
    calc
      (q ^ j) (e d) = e ((p ^ j) d) := by
        simpa only [zpow_natCast] using (hpow (j : ℤ) d).symm
      _ = e d := congrArg e heq
  let E' : Fin r ≃ {x : D // p.SameCycle d x} := E.trans
    (Equiv.subtypeEquiv e.symm fun y => by
      constructor
      · rintro ⟨z, hz⟩
        refine ⟨z, ?_⟩
        apply e.injective
        rw [hpow, Equiv.apply_symm_apply]
        exact hz
      · rintro ⟨z, hz⟩
        refine ⟨z, ?_⟩
        rw [← hpow z d]
        simpa only [Equiv.apply_symm_apply] using congrArg e hz)
  refine ⟨r, hr, hret', hmin', E', ?_⟩
  intro i
  change e.symm (E i).1 = (p ^ (i : ℕ)) d
  apply e.injective
  rw [Equiv.apply_symm_apply]
  calc
    (E i).1 = (q ^ (i : ℕ)) (e d) := hE i
    _ = e ((p ^ (i : ℕ)) d) := by
      simpa only [zpow_natCast] using (hpow (i : ℤ) d).symm

private theorem positive_period_le {n : ℕ} (p : Equiv.Perm (Fin n)) (d : Fin n) :
    ∃ r : ℕ, 0 < r ∧ r ≤ n ∧ (p ^ r) d = d ∧
      ∀ j : ℕ, 0 < j → j < r → (p ^ j) d ≠ d := by
  classical
  obtain ⟨r, hr, hret, hmin, E, _⟩ := orbitCycleData p d
  have hcard : r ≤ n := by
    have h := Nat.card_congr E
    have hle := Fintype.card_subtype_le (fun e : Fin n => p.SameCycle d e)
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at h
    rw [h]
    simpa using hle
  exact ⟨r, hr, hcard, hret, hmin⟩

open scoped Classical in
private theorem firstIteratedData {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Fin n)
    (P : Fin n → Prop) (hex : ∃ k, P ((p ^ k) x)) :
    ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ P ((p ^ k) x) ∧
      (((List.range n).map fun j => (p ^ (j + 1)) x).find?
        fun y => decide (P y)).getD x = (p ^ k) x ∧
      ∀ j, 0 < j → j < k → ¬ P ((p ^ j) x) := by
  obtain ⟨r, hr, hrn, hret, hperiod⟩ := positive_period_le p x
  have hexpos : ∃ k, 0 < k ∧ P ((p ^ k) x) := by
    obtain ⟨k, hk⟩ := hex
    by_cases hzero : k = 0
    · subst k
      exact ⟨r, hr, by rwa [hret]⟩
    · exact ⟨k, Nat.pos_of_ne_zero hzero, hk⟩
  let k := Nat.find hexpos
  obtain ⟨hk, hPk⟩ := Nat.find_spec hexpos
  have hmin : ∀ j, 0 < j → j < k → ¬ P ((p ^ j) x) := by
    intro j hj hjk hP
    exact Nat.find_min hexpos hjk ⟨hj, hP⟩
  have hshort0 : ∀ q, 0 < q → P ((p ^ q) x) →
      ∃ a, 0 < a ∧ a ≤ r ∧ P ((p ^ a) x) := by
    intro q
    induction q using Nat.strong_induction_on with
    | _ q ih =>
      intro hq hPq
      by_cases hqr : q ≤ r
      · exact ⟨q, hq, hqr, hPq⟩
      · have he : (p ^ (q - r)) x = (p ^ q) x := by
          conv_rhs => rw [← Nat.sub_add_cancel (le_of_not_ge hqr), pow_add,
            Equiv.Perm.mul_apply, hret]
        exact ih (q - r) (by omega) (by omega) (he ▸ hPq)
  have hshort : ∃ q, 0 < q ∧ q ≤ r ∧ P ((p ^ q) x) := by
    obtain ⟨q, hq, hPq⟩ := hexpos
    exact hshort0 q hq hPq
  have hkr : k ≤ r := by
    obtain ⟨q, hq, hqr, hPq⟩ := hshort
    by_contra! h
    exact hmin q hq (by omega) hPq
  have hkn : k ≤ n := hkr.trans hrn
  let l := (List.range n).map fun j => (p ^ (j + 1)) x
  have hget (j : ℕ) (hj : j < l.length) : l[j] = (p ^ (j + 1)) x := by
    simp only [l, List.getElem_map, List.getElem_range]
  have hmem : (p ^ k) x ∈ l := by
    change (p ^ k) x ∈ (List.range n).map fun j => (p ^ (j + 1)) x
    rw [List.mem_map]
    refine ⟨k - 1, List.mem_range.mpr (by omega), ?_⟩
    congr 2
    omega
  cases hfind : l.find? (fun y => decide (P y)) with
  | none => exact (List.find?_eq_none.mp hfind _ hmem (decide_eq_true hPk)).elim
  | some y =>
    obtain ⟨hy, j, hj, he, hbefore⟩ := List.find?_eq_some_iff_getElem.mp hfind
    rw [hget j hj] at he
    have hjk : j + 1 = k := by
      have hPj : P y := of_decide_eq_true hy
      rw [← he] at hPj
      have hjN : j + 1 ≤ n := by
        have : j < n := by simpa only [l, List.length_map, List.length_range] using hj
        omega
      have hkj : k ≤ j + 1 := by
        by_contra! h
        exact hmin (j + 1) (by omega) h hPj
      have hjk' : j + 1 ≤ k := by
        by_contra! h
        have hfalse := hbefore (k - 1) (by omega)
        have hlt : k - 1 < l.length := by
          simpa only [l, List.length_map, List.length_range] using (show k - 1 < n by omega)
        rw [hget (k - 1) hlt, show k - 1 + 1 = k by omega] at hfalse
        exact (by simpa using hfalse : ¬ P ((p ^ k) x)) hPk
      omega
    refine ⟨k, hk, hkn, hPk, ?_, hmin⟩
    rw [← he, hjk]
    rfl

private theorem firstRangeData {α : Type*} {n : ℕ} (f : ℕ → α) (P : α → Prop)
    [DecidablePred P] {k : ℕ} (hk : k < n) (hPk : P (f k)) :
    ∃ i : ℕ, i ≤ k ∧ P (f i) ∧
      ((List.range n).find? fun j => decide (P (f j))).getD 0 = i ∧
      ∀ j < i, ¬ P (f j) := by
  cases hfind : (List.range n).find? (fun j => decide (P (f j))) with
  | none =>
    have hmem' : k ∈ List.range n := List.mem_range.mpr hk
    exact (List.find?_eq_none.mp hfind k hmem' (decide_eq_true hPk)).elim
  | some i =>
    obtain ⟨hy, j, hj, he, hbefore⟩ := List.find?_eq_some_iff_getElem.mp hfind
    simp only [List.getElem_range] at he hj
    have hPi : P (f i) := of_decide_eq_true hy
    rw [← he] at hPi
    have hjk : j ≤ k := by
      by_contra! h
      have hb := hbefore k h
      simp only [List.getElem_range] at hb
      exact (by simpa using hb : ¬ P (f k)) hPk
    refine ⟨j, hjk, hPi, ?_, ?_⟩
    · exact he.symm
    · intro a ha
      have hb := hbefore a (by omega)
      have hget : (List.range n)[a]'(by simp; omega) = a := by simp
      rw [hget] at hb
      simpa using hb

private theorem pow_apply_pow_symm_sub {D : Type*} (p : Equiv.Perm D) {j k : ℕ}
    (hjk : j ≤ k) (x : D) :
    (p ^ j) ((p.symm ^ k) x) = (p.symm ^ (k - j)) x := by
  rw [← Equiv.Perm.mul_apply]
  have he : p ^ j * p.symm ^ k = p.symm ^ (k - j) := by
    rw [show k = j + (k - j) by omega, pow_add]
    change p ^ j * ((p⁻¹) ^ j * p.symm ^ (k - j)) = _
    have hi : p ^ j * p⁻¹ ^ j = 1 := by
      have hi' : (p⁻¹) ^ j = (p ^ j)⁻¹ := inv_pow p j
      rw [hi']
      simp
    rw [← mul_assoc, hi, one_mul]
    simp
  rw [he]

end BGW.RandomMaps

end

