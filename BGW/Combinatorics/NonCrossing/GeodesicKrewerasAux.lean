/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.NonCrossing.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# Auxiliary cycle and graph calculations

Private list formulas describe products of disjoint cycles and the splitting of one cycle by a
transposition. A forest-rank estimate bounds the cycle defect of every transposition word.
-/

@[expose] public section

open BGW BGW.Combinatorics
open scoped BigOperators

namespace BGW.Combinatorics.NonCrossing

noncomputable section

private lemma sameCycle_mul_of_commute_of_apply_right_eq_self {α : Type*}
    {f g : Equiv.Perm α} (h : Commute f g) {a : α} (ha : g a = a) (b : α) :
    (f * g).SameCycle a b ↔ f.SameCycle a b := by
  constructor <;> rintro ⟨k, hk⟩ <;> refine ⟨k, ?_⟩
  · simpa only [h.mul_zpow, Equiv.Perm.mul_apply,
      Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self ha] using hk
  · simpa only [h.mul_zpow, Equiv.Perm.mul_apply,
      Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self ha] using hk

private lemma list_prod_formPerm_apply_of_notMem {α : Type*} [DecidableEq α]
    (l : List (List α)) {a : α} (ha : ∀ s ∈ l, a ∉ s) :
    (l.map List.formPerm).prod a = a := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply,
      ih (fun t ht => ha t (by simp [ht])),
      List.formPerm_apply_of_notMem (ha s (by simp))]

private lemma sameCycle_formPerm_of_mem {α : Type*} [DecidableEq α]
    {l : List α} (hl : l.Nodup) {a b : α} (ha : a ∈ l) (hb : b ∈ l) :
    l.formPerm.SameCycle a b := by
  exact hl.isCycleOn_formPerm.2 (by simpa using ha) (by simpa using hb)

private lemma mem_of_sameCycle_formPerm {α : Type*} [DecidableEq α]
    {l : List α} {a b : α} (ha : a ∈ l)
    (hab : l.formPerm.SameCycle a b) : b ∈ l := by
  obtain ⟨k, hk⟩ := hab
  have hm := l.form_perm_zpow_apply_mem_imp_mem a ha k
  rwa [hk] at hm

private lemma disjoint_formPerm_prod_of_disjoint {α : Type*} [DecidableEq α]
    {s : List α} {l : List (List α)} (hd : ∀ t ∈ l, s.Disjoint t) :
    Equiv.Perm.Disjoint s.formPerm (l.map List.formPerm).prod := by
  intro a
  by_cases ha : a ∈ s
  · right
    apply list_prod_formPerm_apply_of_notMem
    intro t ht hat
    exact (hd t ht) ha hat
  · exact Or.inl (List.formPerm_apply_of_notMem ha)

private lemma sameCycle_prod_formPerm {α : Type*} [DecidableEq α]
    (l : List (List α)) (hn : ∀ s ∈ l, s.Nodup)
    (hd : l.Pairwise List.Disjoint) {a : α}
    (ha : ∃ s ∈ l, a ∈ s) (b : α) :
    (l.map List.formPerm).prod.SameCycle a b ↔ ∃ s ∈ l, a ∈ s ∧ b ∈ s := by
  induction l with
  | nil => simp at ha
  | cons s l ih =>
    have hdis : Equiv.Perm.Disjoint s.formPerm (l.map List.formPerm).prod :=
      disjoint_formPerm_prod_of_disjoint (by
        intro t ht
        exact (List.pairwise_cons.mp hd).1 t ht)
    rcases ha with ⟨t, ht, hat⟩
    by_cases hts : t = s
    · subst t
      rw [List.map_cons, List.prod_cons,
        sameCycle_mul_of_commute_of_apply_right_eq_self hdis.commute
          (list_prod_formPerm_apply_of_notMem l (by
            intro u hu hau
            exact (List.pairwise_cons.mp hd).1 u hu hat hau))]
      constructor
      · intro hab
        exact ⟨s, by simp, hat, mem_of_sameCycle_formPerm hat hab⟩
      · rintro ⟨u, hu, hau, hbu⟩
        by_cases hus : u = s
        · subst u
          exact sameCycle_formPerm_of_mem (hn s (by simp)) hau hbu
        · have hu' : u ∈ l := (List.mem_cons.mp hu).resolve_left hus
          exact False.elim ((List.pairwise_cons.mp hd).1 u hu' hat hau)
    · have ht' : t ∈ l := (List.mem_cons.mp ht).resolve_left hts
      have hsa : s.formPerm a = a := List.formPerm_apply_of_notMem (by
        intro has
        exact (List.pairwise_cons.mp hd).1 t ht' has hat)
      rw [List.map_cons, List.prod_cons, hdis.commute.eq,
        sameCycle_mul_of_commute_of_apply_right_eq_self hdis.symm.commute hsa,
        ih (fun u hu => hn u (by simp [hu])) (List.pairwise_cons.mp hd).2 ⟨t, ht', hat⟩]
      constructor
      · rintro ⟨u, hu, hau, hbu⟩
        exact ⟨u, by simp [hu], hau, hbu⟩
      · rintro ⟨u, hu, hau, hbu⟩
        by_cases hus : u = s
        · subst u
          exact False.elim ((List.pairwise_cons.mp hd).1 t ht' hau hat)
        · exact ⟨u, (List.mem_cons.mp hu).resolve_left hus, hau, hbu⟩

private lemma sameCycle_increasingProduct_iff {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (i j : Fin n) :
    (P.parts.toList.map fun B => List.formPerm (B.sort (· ≤ ·))).prod.SameCycle i j ↔
      ∃ B ∈ P.parts, i ∈ B ∧ j ∈ B := by
  classical
  let L := P.parts.toList.map fun B => B.sort (· ≤ ·)
  have hn : ∀ l ∈ L, l.Nodup := by
    intro l hl
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hl
    exact B.sort_nodup _
  have hd : L.Pairwise List.Disjoint := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ P.parts.nodup_toList
    intro B C hB hC hBC
    rw [List.disjoint_left]
    intro x hxB hxC
    rw [Finset.mem_sort] at hxB hxC
    exact Finset.disjoint_left.mp (P.disjoint (Finset.mem_toList.mp hB)
      (Finset.mem_toList.mp hC) hBC) hxB hxC
  have hi : ∃ l ∈ L, i ∈ l := by
    obtain ⟨B, hB, hiB⟩ := P.exists_mem (Finset.mem_univ i)
    exact ⟨B.sort (· ≤ ·), List.mem_map.mpr ⟨B, Finset.mem_toList.mpr hB, rfl⟩,
      by simpa only [Finset.mem_sort] using hiB⟩
  have hL : (P.parts.toList.map fun B => List.formPerm (B.sort (· ≤ ·))) =
      L.map List.formPerm := by simp [L, List.map_map]
  rw [hL, sameCycle_prod_formPerm L hn hd hi j]
  constructor
  · rintro ⟨l, hl, hil, hjl⟩
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hl
    exact ⟨B, Finset.mem_toList.mp hB, by simpa only [Finset.mem_sort] using hil,
      by simpa only [Finset.mem_sort] using hjl⟩
  · rintro ⟨B, hB, hiB, hjB⟩
    exact ⟨B.sort (· ≤ ·), List.mem_map.mpr ⟨B, Finset.mem_toList.mpr hB, rfl⟩,
      by simpa only [Finset.mem_sort] using hiB,
      by simpa only [Finset.mem_sort] using hjB⟩

private lemma swap_mul_formPerm_split {α : Type*} [DecidableEq α]
    (A B C : List α) (x y : α)
    (hl : (A ++ [x] ++ B ++ [y] ++ C).Nodup) :
    Equiv.swap x y * (A ++ [x] ++ B ++ [y] ++ C).formPerm =
      (x :: B).formPerm * (y :: C ++ A).formPerm := by
  let l := A ++ [x] ++ B ++ [y] ++ C
  let r := x :: B ++ y :: (C ++ A)
  have hr : r = l.rotate A.length := by
    simpa only [l, r, List.singleton_append, List.cons_append, List.nil_append,
      List.append_assoc] using (List.rotate_append_length_eq A ([x] ++ B ++ [y] ++ C)).symm
  have hrot : l ~r r := ⟨A.length, hr.symm⟩
  have hform : l.formPerm = r.formPerm := List.formPerm_eq_of_isRotated hl hrot
  have hrnodup : r.Nodup := by rw [hr, List.nodup_rotate]; exact hl
  rw [hform]
  let l₁ := x :: B
  let l₂ := y :: C ++ A
  change Equiv.swap x y * (l₁ ++ l₂).formPerm = l₁.formPerm * l₂.formPerm
  change (l₁ ++ l₂).Nodup at hrnodup
  have hl₁ : l₁.Nodup := (List.nodup_append.mp hrnodup).1
  have hl₂ : l₂.Nodup := (List.nodup_append.mp hrnodup).2.1
  have hd : ∀ a ∈ l₁, ∀ b ∈ l₂, a ≠ b := (List.nodup_append.mp hrnodup).2.2
  ext z
  by_cases hz : z ∈ l₁ ++ l₂
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
    by_cases hi₁ : i < l₁.length
    · have hz₂ : (l₁ ++ l₂)[i] ∉ l₂ := by
        intro hmem
        rw [List.getElem_append_left hi₁] at hmem
        exact hd _ (List.getElem_mem hi₁) _ hmem rfl
      simp only [Equiv.Perm.mul_apply]
      rw [List.formPerm_apply_of_notMem hz₂,
        List.formPerm_apply_getElem (l₁ ++ l₂) hrnodup i hi,
        List.getElem_append_left hi₁, List.formPerm_apply_getElem l₁ hl₁ i hi₁]
      by_cases hnext : i + 1 < l₁.length
      · have hnext' : i + 1 < (l₁ ++ l₂).length := by simp only [List.length_append]; omega
        simp only [Nat.mod_eq_of_lt hnext, Nat.mod_eq_of_lt hnext',
          List.getElem_append_left hnext]
        apply Equiv.swap_apply_of_ne_of_ne
        · intro heq
          have heq' : l₁[i + 1] = l₁[0]'(Nat.zero_lt_of_lt hnext) := by simpa [l₁] using heq
          have := hl₁.getElem_inj_iff.mp heq'
          omega
        · intro heq
          have hy : y ∈ l₂ := by simp [l₂]
          exact hd _ (List.getElem_mem hnext) y hy heq
      · have hil : i + 1 = l₁.length := by omega
        have hlt : l₁.length < (l₁ ++ l₂).length := by
          simp only [List.length_append, l₂, List.length_cons]
          omega
        have hmod : l₁.length % (l₁ ++ l₂).length = l₁.length := Nat.mod_eq_of_lt hlt
        simp only [hil, Nat.mod_self, hmod]
        have hget : (l₁ ++ l₂)[l₁.length] = y := by
          rw [List.getElem_append_right (Nat.le_refl l₁.length)]
          simp [l₂]
        rw [hget]
        simp [l₁]
    · have hi' : i < l₁.length + l₂.length := by simpa only [List.length_append] using hi
      obtain ⟨j, hj, rfl⟩ : ∃ j, j < l₂.length ∧ i = l₁.length + j := by
        exact ⟨i - l₁.length, by omega, by omega⟩
      have hjz : (l₁ ++ l₂)[l₁.length + j] = l₂[j] := by
        simpa only [Nat.add_sub_cancel_left] using
          (List.getElem_append_right (as := l₁) (bs := l₂) (i := l₁.length + j)
            (h₁ := by omega) (h₂ := by simpa only [List.length_append] using hi))
      simp only [Equiv.Perm.mul_apply]
      rw [List.formPerm_apply_getElem (l₁ ++ l₂) hrnodup,
        hjz, List.formPerm_apply_getElem l₂ hl₂ j hj]
      have hl₂pos : 0 < l₂.length := by simp [l₂]
      have hmodlt : (j + 1) % l₂.length < l₂.length := Nat.mod_lt _ hl₂pos
      have hnmem : l₂[(j + 1) % l₂.length] ∉ l₁ := by
        intro hmem
        exact hd _ hmem _ (List.getElem_mem hmodlt) rfl
      rw [List.formPerm_apply_of_notMem hnmem]
      by_cases hnext : j + 1 < l₂.length
      · have hnext' : l₁.length + (j + 1) < (l₁ ++ l₂).length := by
          simp only [List.length_append]
          omega
        simp only [Nat.add_assoc, Nat.mod_eq_of_lt hnext', Nat.mod_eq_of_lt hnext,
          List.getElem_append_right (by omega : l₁.length ≤ l₁.length + (j + 1)),
          Nat.add_sub_cancel_left]
        apply Equiv.swap_apply_of_ne_of_ne
        · intro heq
          have hx : x ∈ l₁ := by simp [l₁]
          exact hd x hx _ (List.getElem_mem hnext) heq.symm
        · intro heq
          have heq' : l₂[j + 1] = l₂[0]'(Nat.zero_lt_of_lt hnext) := by
            simpa [l₂] using heq
          have := hl₂.getElem_inj_iff.mp heq'
          omega
      · have hjl : j + 1 = l₂.length := by omega
        have hmod : (l₁.length + j + 1) % (l₁ ++ l₂).length = 0 := by
          rw [show l₁.length + j + 1 = (l₁ ++ l₂).length by
            simp only [List.length_append]; omega, Nat.mod_self]
        simp only [hmod, hjl, Nat.mod_self]
        have hget : (l₁ ++ l₂)[0]'(by simp [l₂]) = x := by
          rw [List.getElem_append_left (by simp [l₁] : 0 < l₁.length)]
          simp [l₁]
        rw [hget]
        simp [l₂]
  · have hz₁ : z ∉ l₁ := fun h => hz (List.mem_append_left l₂ h)
    have hz₂ : z ∉ l₂ := fun h => hz (List.mem_append_right l₁ h)
    have hzx : z ≠ x := by intro h; subst z; exact hz₁ (by simp [l₁])
    have hzy : z ≠ y := by intro h; subst z; exact hz₂ (by simp [l₂])
    simp only [Equiv.Perm.mul_apply]
    rw [List.formPerm_apply_of_notMem hz, Equiv.swap_apply_of_ne_of_ne hzx hzy,
      List.formPerm_apply_of_notMem hz₂, List.formPerm_apply_of_notMem hz₁]

end

end BGW.Combinatorics.NonCrossing
