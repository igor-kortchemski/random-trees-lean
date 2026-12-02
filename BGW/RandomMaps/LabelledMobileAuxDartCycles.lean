/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.RandomMaps.LabelledMobileAuxReconstruction
import all BGW.RandomMaps.LabelledMobileAuxInverseIncidence

/-!
# Enumerating a dart orbit

The bounded walk in `dartCycle` lists the orbit without repetition, starting at its seed.
-/

noncomputable section
namespace BGW.RandomMaps

private theorem dartCycle_period {D : ℕ} (p : Equiv.Perm (Fin D)) (d : Fin D) :
    ∃ r : ℕ, 0 < r ∧ (p ^ r) d = d ∧
      (∀ j : ℕ, 0 < j → j < r → (p ^ j) d ≠ d) ∧
      dartCycle p d = (List.range r).map (fun i => (p ^ i) d) := by
  obtain ⟨r, hr, hret, hmin⟩ := rotation_first_positive p d (· = d) rfl
  have hin (i j : ℕ) (hi : i < r) (hj : j < r) (he : (p ^ i) d = (p ^ j) d) : i = j := by
    wlog hij : i ≤ j generalizing i j
    · exact (this j i hj hi he.symm (by omega)).symm
    by_contra! hne
    have hpow : (p ^ j) d = (p ^ i) ((p ^ (j - i)) d) := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hij]
    rw [hpow] at he
    exact hmin (j - i) (by omega) (by omega) ((p ^ i).injective he).symm
  have hrD : r ≤ D := by
    have h := Fintype.card_le_of_injective (fun i : Fin r => (p ^ i.1) d)
      (fun i j h => Fin.ext (hin i.1 j.1 i.2 j.2 h))
    simpa only [Fintype.card_fin] using h
  let f (i : ℕ) := (p ^ (i + 1)) d
  let l := (List.range (D - 1)).map f
  let keep (x : Fin D) := x != d
  have hlen : l.length = D - 1 := by simp [l]
  have hget (i : ℕ) (hi : i < l.length) : l[i] = (p ^ (i + 1)) d := by
    simp only [l, List.getElem_map, List.getElem_range, f]
  have hbefore (i : ℕ) (hi : i < l.length) (hir : i < r - 1) : (!keep l[i]) = false := by
    have he : keep l[i] = true := by
      unfold keep
      rw [hget]
      exact bne_iff_ne.mpr (hmin _ (by omega) (by omega))
    rw [he]
    rfl
  have hfind : l.findIdx (fun x => !keep x) = r - 1 := by
    rcases eq_or_lt_of_le hrD with he | hlt
    · rw [he, ← hlen]
      apply List.findIdx_eq_length_of_false
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      exact hbefore i hi (by omega)
    · have hb : r - 1 < l.length := by omega
      apply (List.findIdx_eq hb).mpr
      refine ⟨?_, fun i hi => hbefore i _ hi⟩
      have he : l[r - 1] = d := by
        rw [hget, show r - 1 + 1 = r by omega, hret]
      rw [he]
      simp [keep]
  have hc : dartCycle p d = (List.range r).map (fun i => (p ^ i) d) := by
    unfold dartCycle
    simp only [p.iterate_eq_pow]
    change d :: l.takeWhile keep = _
    rw [List.takeWhile_eq_take_findIdx_not, hfind]
    have hre : r - 1 + 1 = r := by omega
    conv_rhs => rw [← hre, List.range_succ_eq_map, List.map_cons, List.map_map]
    rw [← List.map_take, List.take_range, min_eq_left (by omega : r - 1 ≤ D - 1)]
    simp [f, Function.comp_def]
  exact ⟨r, hr, hret, hmin, hc⟩

private theorem dartCycle_nodup_mem {D : ℕ} (p : Equiv.Perm (Fin D)) (d : Fin D) :
    (dartCycle p d).Nodup ∧ ∀ e, e ∈ dartCycle p d ↔ p.SameCycle d e := by
  obtain ⟨r, hr, hret, hmin, hc⟩ := dartCycle_period p d
  have hin (i j : ℕ) (hi : i < r) (hj : j < r) (he : (p ^ i) d = (p ^ j) d) : i = j := by
    wlog hij : i ≤ j generalizing i j
    · exact (this j i hj hi he.symm (by omega)).symm
    by_contra! hne
    have hpow : (p ^ j) d = (p ^ i) ((p ^ (j - i)) d) := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hij]
    rw [hpow] at he
    exact hmin (j - i) (by omega) (by omega) ((p ^ i).injective he).symm
  have hpow (k : ℕ) : ∃ j < r, (p ^ j) d = (p ^ k) d := by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < r
      · exact ⟨k, hk, rfl⟩
      · have hrk : r ≤ k := le_of_not_gt hk
        obtain ⟨j, hj, he⟩ := ih (k - r) (by omega)
        refine ⟨j, hj, he.trans ?_⟩
        conv_rhs => rw [← Nat.sub_add_cancel hrk, pow_add, Equiv.Perm.mul_apply, hret]
  rw [hc]
  constructor
  · rw [List.nodup_iff_injective_getElem]
    intro i j he
    have hi : i.1 < r := by simpa only [List.length_map, List.length_range] using i.2
    have hj : j.1 < r := by simpa only [List.length_map, List.length_range] using j.2
    apply Fin.ext
    simp only [List.getElem_map, List.getElem_range] at he
    exact hin i.1 j.1 hi hj he
  · intro e
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, _, rfl⟩
      exact (Equiv.Perm.SameCycle.refl p d).pow_right (n := i)
    · intro h
      obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
      obtain ⟨j, hj, he⟩ := hpow i
      exact ⟨j, hj, he.trans hi⟩

end BGW.RandomMaps
