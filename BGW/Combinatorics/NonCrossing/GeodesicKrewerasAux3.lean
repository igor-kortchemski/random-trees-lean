/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.NonCrossing.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.GroupTheory.Perm.Cycle.Concrete

import all BGW.Combinatorics.NonCrossing.GeodesicKrewerasAux

/-!
# Splitting a cycle of a noncrossing partition

The construction refines the block of `x` at two ordered points `x < y`. The two new blocks are
membership classes of the first arc inside the original block. Lists keep track of the increasing
cyclic order and of noncrossingness.
-/

@[expose] public section

open BGW BGW.Combinatorics

namespace BGW.Combinatorics.NonCrossing

noncomputable section

private lemma split_order {n : ℕ} (A D C : List (Fin n)) (x y : Fin n)
    (hl : (A ++ [x] ++ D ++ [y] ++ C).Pairwise (· < ·)) :
    (∀ z ∈ A, z < x ∧ z < y) ∧
      (∀ z ∈ D, x < z ∧ z < y) ∧
      (∀ z ∈ C, x < z ∧ y < z) := by
  simp only [List.pairwise_append, List.pairwise_cons, List.mem_append, List.mem_cons]
    at hl
  aesop

private lemma disjoint_formPerm_of_disjoint {α : Type*} [DecidableEq α]
    {l₁ l₂ : List α} (h : l₁.Disjoint l₂) :
    Equiv.Perm.Disjoint l₁.formPerm l₂.formPerm := by
  intro a
  by_cases ha : a ∈ l₁
  · exact Or.inr (List.formPerm_apply_of_notMem (fun ha₂ => h ha ha₂))
  · exact Or.inl (List.formPerm_apply_of_notMem ha)

private lemma prod_map_formPerm_eq_of_perm {α : Type*} [DecidableEq α]
    {L M : List (List α)} (hd : L.Pairwise List.Disjoint)
    (hp : List.Perm L M) : (L.map List.formPerm).prod = (M.map List.formPerm).prod := by
  apply Equiv.Perm.disjoint_prod_perm (l₁ := L.map List.formPerm) _ (hp.map _)
  apply List.pairwise_map.mpr
  refine List.Pairwise.imp_of_mem ?_ hd
  intro a b ha hb hab
  exact disjoint_formPerm_of_disjoint hab

private lemma pairwise_disjoint_sort {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
      (P.parts.toList.map fun B => B.sort (· ≤ ·)).Pairwise List.Disjoint := by
  apply List.pairwise_map.mpr
  refine List.Pairwise.imp_of_mem ?_ P.parts.nodup_toList
  intro B C hB hC hBC
  rw [List.disjoint_left]
  intro z hzB hzC
  rw [Finset.mem_sort] at hzB hzC
  exact Finset.disjoint_left.mp (P.disjoint (Finset.mem_toList.mp hB)
    (Finset.mem_toList.mp hC) hBC) hzB hzC

private noncomputable def arcRefinement {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (B₁ : Finset (Fin n)) :
    Finpartition (Finset.univ : Finset (Fin n)) := by
  classical
  exact Finpartition.ofSetoid (Setoid.ker fun a =>
    (P.part a, decide (a ∈ B₁)))

private lemma mem_arcRefinement_part_iff {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (B₁ : Finset (Fin n)) (a b : Fin n) :
    b ∈ (arcRefinement P B₁).part a ↔
      P.part b = P.part a ∧ decide (b ∈ B₁) = decide (a ∈ B₁) := by
  classical
  change b ∈ (Finpartition.ofSetoid (Setoid.ker fun a : Fin n =>
    (P.part a, decide (a ∈ B₁)))).part a ↔ _
  rw [Finpartition.mem_part_ofSetoid_iff_rel
    (s := Setoid.ker fun a : Fin n => (P.part a, decide (a ∈ B₁))) (a := a) (b := b)]
  change (P.part a, decide (a ∈ B₁)) = (P.part b, decide (b ∈ B₁)) ↔ _
  simp only [Prod.mk.injEq, eq_comm]

private lemma mem_arcRefinement_part_iff_mem {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (B₁ : Finset (Fin n))
    (a b : Fin n) : b ∈ (arcRefinement P B₁).part a ↔
      P.part b = P.part a ∧ (b ∈ B₁ ↔ a ∈ B₁) := by
  classical
  rw [mem_arcRefinement_part_iff]
  simp only [decide_eq_decide]

private lemma split_increasingProduct_exists {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (x y : Fin n)
    (hxy : x < y) (hy : y ∈ P.part x) (hP : IsNonCrossing P) :
    ∃ Q : Finpartition (Finset.univ : Finset (Fin n)),
      IsNonCrossing Q ∧
        (Q.parts.toList.map fun B => List.formPerm (B.sort (· ≤ ·))).prod =
          Equiv.swap x y * (P.parts.toList.map fun B =>
            List.formPerm (B.sort (· ≤ ·))).prod := by
  classical
  let B := P.part x
  let l := B.sort (· ≤ ·)
  have hB : B ∈ P.parts := P.part_mem.mpr (Finset.mem_univ x)
  have hxB : x ∈ B := P.mem_part (Finset.mem_univ x)
  have hxl : x ∈ l := by simpa only [l, Finset.mem_sort] using hxB
  have hyl : y ∈ l := by simpa only [l, Finset.mem_sort] using hy
  obtain ⟨A, E, hAE⟩ := List.mem_iff_append.mp hxl
  have hs : (A ++ x :: E).Pairwise (· < ·) := by
    rw [← hAE]
    exact B.sortedLT_sort.pairwise
  have hAx : ∀ z ∈ A, z < x := by
    intro z hz
    exact (List.pairwise_append.mp hs).2.2 z hz x (by simp)
  have hyE : y ∈ E := by
    have hym : y ∈ A ++ x :: E := by rwa [← hAE]
    rcases List.mem_append.mp hym with hyA | hym
    · exact False.elim ((Nat.not_lt_of_ge hxy.le) (hAx y hyA))
    · rcases List.mem_cons.mp hym with hyx | hyE
      · exact False.elim (hxy.ne hyx.symm)
      · exact hyE
  obtain ⟨D, C, hDC⟩ := List.mem_iff_append.mp hyE
  have hl : l = A ++ [x] ++ D ++ [y] ++ C := by
    rw [hAE, hDC]
    simp only [List.nil_append, List.cons_append, List.append_assoc]
  have hsorted : (A ++ [x] ++ D ++ [y] ++ C).Pairwise (· < ·) := by
    rw [← hl]
    exact B.sortedLT_sort.pairwise
  have hrel := split_order A D C x y hsorted
  let B₁ := (x :: D).toFinset
  let B₂ := (y :: C ++ A).toFinset
  have hB₁ord : ∀ z ∈ B₁, x ≤ z ∧ z < y := by
    intro z hz
    simp only [B₁, List.mem_toFinset, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ⟨le_rfl, hxy⟩
    · exact ⟨(hrel.2.1 z hz).1.le, (hrel.2.1 z hz).2⟩
  have hB₂ord : ∀ z ∈ B₂, z < x ∨ y ≤ z := by
    intro z hz
    simp only [B₂, List.mem_toFinset, List.mem_cons, List.mem_append] at hz
    rcases hz with (rfl | hz) | hz
    · exact Or.inr le_rfl
    · exact Or.inr (hrel.2.2 z hz).2.le
    · exact Or.inl (hrel.1 z hz).1
  have hB₁B : B₁ ⊆ B := by
    intro z hz
    have hzl : z ∈ l := by
      simp only [B₁, List.mem_toFinset, List.mem_cons] at hz
      rw [hl]
      rcases hz with rfl | hz
      · simp
      · simp [hz]
    simpa only [l, Finset.mem_sort] using hzl
  have hB₂B : B₂ ⊆ B := by
    intro z hz
    have hzl : z ∈ l := by
      simp only [B₂, List.mem_toFinset, List.mem_cons, List.mem_append] at hz
      rw [hl]
      rcases hz with (rfl | hz) | hz
      · simp
      · simp [hz]
      · simp [hz]
    simpa only [l, Finset.mem_sort] using hzl
  have hcover : ∀ z ∈ B, z ∈ B₁ ∨ z ∈ B₂ := by
    intro z hz
    have hzl : z ∈ l := by simpa only [l, Finset.mem_sort] using hz
    rw [hl] at hzl
    simp only [B₁, B₂, List.mem_toFinset, List.mem_cons, List.mem_append]
    simp only [List.mem_append, List.mem_cons] at hzl
    aesop
  have hB₁B₂ : B₁ ∩ B₂ = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z hz
    have h₁ := hB₁ord z (Finset.mem_inter.mp hz).1
    have h₂ := hB₂ord z (Finset.mem_inter.mp hz).2
    omega
  have hpartB (z : Fin n) : P.part z = B ↔ z ∈ B := P.part_eq_iff_mem hB
  let Q := arcRefinement P B₁
  have hQ₁ : Q.part x = B₁ := by
    ext z
    rw [mem_arcRefinement_part_iff_mem]
    constructor
    · intro hz
      exact hz.2.mpr (by simp [B₁])
    · intro hz
      exact ⟨(hpartB z).mpr (hB₁B hz), iff_of_true hz (by simp [B₁])⟩
  have hQ₂ : Q.part y = B₂ := by
    ext z
    rw [mem_arcRefinement_part_iff_mem]
    have hy₁ : y ∉ B₁ := by
      intro hy₁
      have h := hB₁ord y hy₁
      exact (Nat.lt_irrefl y) h.2
    constructor
    · intro hz
      have hzB : z ∈ B := (hpartB z).mp
        (hz.1.trans ((hpartB y).mpr hy))
      by_cases hz₁ : z ∈ B₁
      · exact False.elim (hy₁ (hz.2.mp hz₁))
      · exact (hcover z hzB).resolve_left hz₁
    · intro hz
      have hz₁ : z ∉ B₁ := by
        intro hz₁
        have h₁ := hB₁ord z hz₁
        have h₂ := hB₂ord z hz
        omega
      exact ⟨((hpartB z).mpr (hB₂B hz)).trans ((hpartB y).mpr hy).symm,
        iff_of_false hz₁ hy₁⟩
  have hQother (i : Fin n) (hi : i ∉ B) : Q.part i = P.part i := by
    ext z
    rw [mem_arcRefinement_part_iff_mem]
    constructor
    · intro hz
      rw [← hz.1]
      exact P.mem_part (Finset.mem_univ z)
    · intro hz
      have hzpart : P.part z = P.part i :=
        (P.part_eq_iff_mem (P.part_mem.mpr (Finset.mem_univ i))).mpr hz
      have hz₁ : z ∉ B₁ := by
        intro hz₁
        have hzB := hB₁B hz₁
        exact hi ((hpartB i).mp (hzpart.symm.trans ((hpartB z).mpr hzB)))
      have hi₁ : i ∉ B₁ := fun hi₁ => hi (hB₁B hi₁)
      exact ⟨hzpart, iff_of_false hz₁ hi₁⟩
  have hQparts : Q.parts = insert B₁ (insert B₂ (P.parts.erase B)) := by
    ext E
    constructor
    · intro hE
      obtain ⟨i, hi⟩ := Q.nonempty_of_mem_parts hE
      have hEi : Q.part i = E := Q.part_eq_of_mem hE hi
      rw [← hEi]
      by_cases hiB : i ∈ B
      · by_cases hi₁ : i ∈ B₁
        · have hix : i ∈ Q.part x := by rw [hQ₁]; exact hi₁
          rw [Q.part_eq_of_mem (Q.part_mem.mpr (Finset.mem_univ x)) hix, hQ₁]
          simp
        · have hi₂ := (hcover i hiB).resolve_left hi₁
          have hiy : i ∈ Q.part y := by rw [hQ₂]; exact hi₂
          rw [Q.part_eq_of_mem (Q.part_mem.mpr (Finset.mem_univ y)) hiy, hQ₂]
          simp
      · rw [hQother i hiB]
        have hp : P.part i ∈ P.parts := P.part_mem.mpr (Finset.mem_univ i)
        have hne : P.part i ≠ B := fun h => hiB ((hpartB i).mp h)
        simp [hp, hne]
    · intro hE
      rw [Finset.mem_insert, Finset.mem_insert] at hE
      rcases hE with rfl | rfl | hE
      · rw [← hQ₁]
        exact Q.part_mem.mpr (Finset.mem_univ x)
      · rw [← hQ₂]
        exact Q.part_mem.mpr (Finset.mem_univ y)
      · obtain ⟨i, hi⟩ := P.nonempty_of_mem_parts (Finset.mem_of_mem_erase hE)
        have hEi : P.part i = E := P.part_eq_of_mem (Finset.mem_of_mem_erase hE) hi
        have hiB : i ∉ B := by
          intro hiB
          have hEB : E = B := by rw [← hEi, (hpartB i).mpr hiB]
          exact (Finset.ne_of_mem_erase hE) hEB
        rw [← hEi, ← hQother i hiB]
        exact Q.part_mem.mpr (Finset.mem_univ i)
  have hB₁ne : B₁ ≠ B := by
    intro h
    have hy₁ : y ∈ B₁ := h.symm ▸ hy
    exact (Nat.lt_irrefl y) (hB₁ord y hy₁).2
  have hB₂ne : B₂ ≠ B := by
    intro h
    have hx₂ : x ∈ B₂ := h.symm ▸ hxB
    have h := hB₂ord x hx₂
    omega
  have hB₁not : B₁ ∉ P.parts := by
    intro h
    exact hB₁ne (P.eq_of_mem_parts h hB (by simp [B₁]) hxB)
  have hB₂not : B₂ ∉ P.parts := by
    intro h
    exact hB₂ne (P.eq_of_mem_parts h hB (by simp [B₂]) hy)
  have hQcases (E : Finset (Fin n)) (hE : E ∈ Q.parts) :
      E = B₁ ∨ E = B₂ ∨ (E ∈ P.parts ∧ E ≠ B) := by
    rw [hQparts] at hE
    rcases Finset.mem_insert.mp hE with hE | hE
    · exact Or.inl hE
    · rcases Finset.mem_insert.mp hE with hE | hE
      · exact Or.inr (Or.inl hE)
      · exact Or.inr (Or.inr ⟨Finset.mem_of_mem_erase hE, Finset.ne_of_mem_erase hE⟩)
  let parent : Finset (Fin n) → Finset (Fin n) := fun E =>
    if E = B₁ ∨ E = B₂ then B else E
  have hparent_spec (E : Finset (Fin n)) (hE : E ∈ Q.parts) :
      parent E ∈ P.parts ∧ E ⊆ parent E := by
    rcases hQcases E hE with rfl | rfl | hE
    · simp [parent, hB, hB₁B]
    · simp [parent, hB, hB₂B]
    · have hnot : ¬(E = B₁ ∨ E = B₂) := by
        rintro (rfl | rfl)
        · exact hB₁not hE.1
        · exact hB₂not hE.1
      simp [parent, hnot, hE.1]
  have hparent_split (E : Finset (Fin n)) (hE : E = B₁ ∨ E = B₂) :
      parent E = B := by simp [parent, hE]
  have hparent_orig (E : Finset (Fin n)) (hE : E ∈ P.parts ∧ E ≠ B) :
      parent E = E := by
    have hnot : ¬(E = B₁ ∨ E = B₂) := by
      rintro (rfl | rfl)
      · exact hB₁not hE.1
      · exact hB₂not hE.1
    simp [parent, hnot]
  refine ⟨Q, ?_, ?_⟩
  · intro E hE F hF a b c d hab hbc hcd haE hcE hbF hdF
    have h := hP (parent E) (hparent_spec E hE).1 (parent F) (hparent_spec F hF).1
      a b c d hab hbc hcd ((hparent_spec E hE).2 haE)
      ((hparent_spec E hE).2 hcE) ((hparent_spec F hF).2 hbF)
      ((hparent_spec F hF).2 hdF)
    rcases hQcases E hE with hE₁ | hE₂ | hEorig
    · rw [hparent_split E (Or.inl hE₁)] at h
      rcases hQcases F hF with hF₁ | hF₂ | hForig
      · rw [hE₁, hF₁]
      · exfalso
        rw [hE₁] at haE hcE
        rw [hF₂] at hbF hdF
        have h₁ := hB₁ord a haE
        have h₃ := hB₁ord c hcE
        have h₂ := hB₂ord b hbF
        have h₄ := hB₂ord d hdF
        omega
      · rw [hparent_orig F hForig] at h
        exact False.elim (hForig.2 h.symm)
    · rw [hparent_split E (Or.inr hE₂)] at h
      rcases hQcases F hF with hF₁ | hF₂ | hForig
      · exfalso
        rw [hE₂] at haE hcE
        rw [hF₁] at hbF hdF
        have h₁ := hB₂ord a haE
        have h₃ := hB₂ord c hcE
        have h₂ := hB₁ord b hbF
        have h₄ := hB₁ord d hdF
        omega
      · rw [hE₂, hF₂]
      · rw [hparent_orig F hForig] at h
        exact False.elim (hForig.2 h.symm)
    · rw [hparent_orig E hEorig] at h
      rcases hQcases F hF with hF₁ | hF₂ | hForig
      · rw [hparent_split F (Or.inl hF₁)] at h
        exact False.elim (hEorig.2 h)
      · rw [hparent_split F (Or.inr hF₂)] at h
        exact False.elim (hEorig.2 h)
      · rw [hparent_orig F hForig] at h
        exact h
  · have hs₁ : (x :: D).Pairwise (· < ·) := by
      have h := hsorted
      simp only [List.pairwise_append, List.pairwise_cons, List.mem_append,
        List.mem_cons] at h ⊢
      aesop
    have hs₂ : (A ++ [y] ++ C).Pairwise (· < ·) := by
      have h := hsorted
      simp only [List.pairwise_append, List.pairwise_cons, List.mem_cons] at h ⊢
      aesop
    have hB₁sort : B₁.sort (· ≤ ·) = x :: D := by
      exact (List.toFinset_sort (· ≤ ·) hs₁.nodup).mpr (hs₁.imp fun h => h.le)
    have hB₂sort : B₂.sort (· ≤ ·) = A ++ [y] ++ C := by
      have hset : B₂ = (A ++ [y] ++ C).toFinset := by
        ext z
        simp only [B₂, List.mem_toFinset, List.mem_cons, List.mem_append]
        aesop
      rw [hset]
      exact (List.toFinset_sort (· ≤ ·) hs₂.nodup).mpr (hs₂.imp fun h => h.le)
    have hrotate : (y :: C ++ A).rotate (C.length + 1) = A ++ [y] ++ C := by
      rw [List.rotate_eq_drop_append_take (by simp)]
      simp
    have hform₂ : (y :: C ++ A).formPerm = (A ++ [y] ++ C).formPerm := by
      rw [← hrotate]
      have hnrot := hs₂.nodup
      rw [← hrotate] at hnrot
      have hn : (y :: C ++ A).Nodup := List.nodup_rotate.mp hnrot
      exact (List.formPerm_rotate _ hn (C.length + 1)).symm
    have hpP : List.Perm P.parts.toList (B :: (P.parts.erase B).toList) := by
      apply (List.perm_ext_iff_of_nodup P.parts.nodup_toList
        (List.nodup_cons.mpr ⟨by simp, (P.parts.erase B).nodup_toList⟩)).mpr
      intro E
      simp only [Finset.mem_toList, List.mem_cons, Finset.mem_erase]
      constructor
      · intro hE
        by_cases hEB : E = B
        · exact Or.inl hEB
        · exact Or.inr ⟨hEB, hE⟩
      · rintro (rfl | ⟨hE, hEP⟩)
        · exact hB
        · exact hEP
    have hB₁₂ne : B₁ ≠ B₂ := by
      intro h
      have hx₂ : x ∈ B₂ := h ▸ (by simp [B₁])
      have hh := hB₂ord x hx₂
      omega
    have hpQ : List.Perm Q.parts.toList
        (B₁ :: B₂ :: (P.parts.erase B).toList) := by
      rw [hQparts]
      apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (by
        apply List.nodup_cons.mpr
        constructor
        · intro hm
          rcases List.mem_cons.mp hm with heq | hm
          · exact hB₁₂ne heq
          · exact hB₁not (Finset.mem_of_mem_erase (Finset.mem_toList.mp hm))
        apply List.nodup_cons.mpr
        refine ⟨?_, (P.parts.erase B).nodup_toList⟩
        intro hm
        exact hB₂not (Finset.mem_of_mem_erase (Finset.mem_toList.mp hm)))).mpr
      intro E
      simp only [Finset.mem_insert, List.mem_cons, Finset.mem_toList]
    have hPprod : (P.parts.toList.map fun B => List.formPerm (B.sort (· ≤ ·))).prod =
        l.formPerm * ((P.parts.erase B).toList.map fun E =>
          List.formPerm (E.sort (· ≤ ·))).prod := by
      have hp := hpP.map (fun E : Finset (Fin n) => E.sort (· ≤ ·))
      have h := prod_map_formPerm_eq_of_perm (pairwise_disjoint_sort P) hp
      simpa only [l, List.map_cons, List.prod_cons, List.map_map, Function.comp_def] using h
    have hQprod : (Q.parts.toList.map fun E => List.formPerm (E.sort (· ≤ ·))).prod =
        (B₁.sort (· ≤ ·)).formPerm * ((A ++ [y] ++ C).formPerm *
          ((P.parts.erase B).toList.map fun E =>
            List.formPerm (E.sort (· ≤ ·))).prod) := by
      have hp := hpQ.map (fun E : Finset (Fin n) => E.sort (· ≤ ·))
      simp only [List.map_cons] at hp
      rw [hB₂sort] at hp
      have h := prod_map_formPerm_eq_of_perm (pairwise_disjoint_sort Q) hp
      simpa only [List.map_cons, List.prod_cons, List.map_map, Function.comp_def] using h
    rw [hQprod, hPprod, hB₁sort, ← hform₂, hl]
    conv_rhs => rw [← mul_assoc, swap_mul_formPerm_split A D C x y (by
      rw [← hl]
      exact B.sort_nodup _)]
    rw [mul_assoc]

end

end BGW.Combinatorics.NonCrossing
