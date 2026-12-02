/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.MinimalTranspositionFactorization
public import BGW.Combinatorics.NonCrossing.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.GroupTheory.Perm.Fin

import all BGW.Combinatorics.NonCrossing.GeodesicKrewerasAux3

/-! # Backward Biane construction

Private adjacent-block merges extend every noncrossing increasing-cycle permutation to a minimal
transposition factorization of the long cycle. -/

@[expose] public section

open BGW BGW.Combinatorics
open scoped BigOperators

namespace BGW.Combinatorics.NonCrossing

noncomputable section

private lemma swap_mul_swap_eq {α : Type*} [DecidableEq α] {x y z : α}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Equiv.swap x y * Equiv.swap x z = Equiv.swap x z * Equiv.swap z y := by
  ext a
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

private lemma swap_mul_formPerm_append {α : Type*} [DecidableEq α]
    (x y : α) (xs ys : List α) (hn : (x :: xs).Nodup)
    (hd : (x :: xs).Disjoint (y :: ys)) :
    Equiv.swap x y * ((x :: xs).formPerm * (y :: ys).formPerm) =
      ((x :: xs) ++ y :: ys).formPerm := by
  induction xs generalizing x with
  | nil => rfl
  | cons z zs ih =>
    have hxy : x ≠ y := fun h => (List.disjoint_left.mp hd) (show x ∈ x :: z :: zs by simp)
      (show x ∈ y :: ys by simp [h])
    have hxz : x ≠ z := fun h => (List.nodup_cons.mp hn).1 (by simp [h])
    have hyz : y ≠ z := fun h => (List.disjoint_left.mp hd) (show z ∈ x :: z :: zs by simp)
      (show z ∈ y :: ys by simp [← h])
    have hd' : (z :: zs).Disjoint (y :: ys) := (List.disjoint_cons_left.mp hd).2
    have hswap := swap_mul_swap_eq hxy hxz hyz
    simp only [List.cons_append, List.formPerm_cons_cons]
    calc
      Equiv.swap x y * ((Equiv.swap x z * (z :: zs).formPerm) * (y :: ys).formPerm) =
          (Equiv.swap x y * Equiv.swap x z) *
            ((z :: zs).formPerm * (y :: ys).formPerm) := by simp only [mul_assoc]
      _ = (Equiv.swap x z * Equiv.swap z y) *
            ((z :: zs).formPerm * (y :: ys).formPerm) := by rw [hswap]
      _ = Equiv.swap x z * (Equiv.swap z y *
            ((z :: zs).formPerm * (y :: ys).formPerm)) := by simp only [mul_assoc]
      _ = Equiv.swap x z * ((z :: zs) ++ y :: ys).formPerm := by rw [ih z hn.of_cons hd']
      _ = (x :: z :: (zs ++ y :: ys)).formPerm := rfl

private noncomputable def mergePartition {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (B C : Finset (Fin n)) :
    Finpartition (Finset.univ : Finset (Fin n)) := by
  classical
  exact Finpartition.ofSetoid (Setoid.ker fun a => if P.part a = B then C else P.part a)

private lemma mem_mergePartition_part_iff {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (B C : Finset (Fin n))
    (hBC : B ≠ C) (a z : Fin n) :
    z ∈ (mergePartition P B C).part a ↔
      if P.part a = B ∨ P.part a = C then P.part z = B ∨ P.part z = C
      else P.part z = P.part a := by
  classical
  change z ∈ (Finpartition.ofSetoid (Setoid.ker fun a : Fin n =>
    if P.part a = B then C else P.part a)).part a ↔ _
  rw [Finpartition.mem_part_ofSetoid_iff_rel]
  change ((if P.part a = B then C else P.part a) =
    if P.part z = B then C else P.part z) ↔ _
  by_cases haB : P.part a = B <;> by_cases haC : P.part a = C <;>
    by_cases hzB : P.part z = B <;> by_cases hzC : P.part z = C <;>
    simp_all [eq_comm]

private lemma mergePartition_parts {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (B C : Finset (Fin n))
    (hB : B ∈ P.parts) (hC : C ∈ P.parts) (hBC : B ≠ C) :
    (mergePartition P B C).parts = insert (B ∪ C) ((P.parts.erase B).erase C) := by
  classical
  let Q := mergePartition P B C
  have hpartB (z : Fin n) : P.part z = B ↔ z ∈ B := P.part_eq_iff_mem hB
  have hpartC (z : Fin n) : P.part z = C ↔ z ∈ C := P.part_eq_iff_mem hC
  obtain ⟨x, hxB⟩ := P.nonempty_of_mem_parts hB
  obtain ⟨y, hyC⟩ := P.nonempty_of_mem_parts hC
  have hQmerge (a : Fin n) (ha : a ∈ B ∪ C) : Q.part a = B ∪ C := by
    ext z
    rw [mem_mergePartition_part_iff P B C hBC]
    have hPa : P.part a = B ∨ P.part a = C := by
      simpa only [Finset.mem_union, ← hpartB, ← hpartC] using ha
    simp only [hPa, ↓reduceIte]
    simpa only [Finset.mem_union] using or_congr (hpartB z) (hpartC z)
  have hQother (a : Fin n) (haB : a ∉ B) (haC : a ∉ C) : Q.part a = P.part a := by
    ext z
    rw [mem_mergePartition_part_iff P B C hBC]
    have hPa : ¬(P.part a = B ∨ P.part a = C) := by
      simpa only [hpartB, hpartC, not_or] using And.intro haB haC
    simp only [hPa, ↓reduceIte]
    exact P.part_eq_iff_mem (P.part_mem.mpr (Finset.mem_univ a))
  have hunion : Q.part x = B ∪ C := hQmerge x (Finset.mem_union_left C hxB)
  ext E
  constructor
  · intro hE
    obtain ⟨a, ha⟩ := Q.nonempty_of_mem_parts hE
    have hEa := Q.part_eq_of_mem hE ha
    by_cases haU : a ∈ B ∪ C
    · rw [← hEa, hQmerge a haU]
      simp
    · have haB : a ∉ B := fun h => haU (Finset.mem_union_left C h)
      have haC : a ∉ C := fun h => haU (Finset.mem_union_right B h)
      rw [← hEa, hQother a haB haC]
      have hpa : P.part a ∈ P.parts := P.part_mem.mpr (Finset.mem_univ a)
      have hneB : P.part a ≠ B := fun h => haB ((hpartB a).mp h)
      have hneC : P.part a ≠ C := fun h => haC ((hpartC a).mp h)
      simp [hpa, hneB, hneC]
  · intro hE
    simp only [Finset.mem_insert, Finset.mem_erase] at hE
    rcases hE with rfl | ⟨hEC, hEB, hEP⟩
    · rw [← hunion]
      exact Q.part_mem.mpr (Finset.mem_univ x)
    · obtain ⟨a, ha⟩ := P.nonempty_of_mem_parts hEP
      have hEa := P.part_eq_of_mem hEP ha
      have haB : a ∉ B := fun hBmem => hEB (by rw [← hEa, (hpartB a).mpr hBmem])
      have haC : a ∉ C := fun hCmem => hEC (by rw [← hEa, (hpartC a).mpr hCmem])
      rw [← hEa, ← hQother a haB haC]
      exact Q.part_mem.mpr (Finset.mem_univ a)

private lemma sort_eq_cons_of_min {n : ℕ} (S : Finset (Fin n)) (x : Fin n)
    (hx : x ∈ S) (hmin : ∀ z ∈ S, x ≤ z) : ∃ l, S.sort (· ≤ ·) = x :: l := by
  classical
  cases hs : S.sort (· ≤ ·) with
  | nil =>
      have hx' : x ∈ S.sort (· ≤ ·) := by simpa only [Finset.mem_sort] using hx
      rw [hs] at hx'
      simp at hx'
  | cons a l =>
      have hx' : x ∈ a :: l := by
        rw [← hs]
        simpa only [Finset.mem_sort] using hx
      rcases List.mem_cons.mp hx' with hxa | hxl
      · exact ⟨l, congrArg (fun t => t :: l) hxa.symm⟩
      · have ha : a ∈ S.sort (· ≤ ·) := by
          rw [hs]
          simp
        have haS : a ∈ S := by simpa only [Finset.mem_sort] using ha
        have hxa : x ≤ a := hmin a haS
        have hax : a < x := by
          have hsort : (a :: l).Pairwise (· < ·) := by
            rw [← hs]
            exact S.sortedLT_sort.pairwise
          exact (List.pairwise_cons.mp hsort).1 x hxl
        omega

private lemma mergePartition_increasingProduct {n : ℕ} [NeZero n]
    (P : Finpartition (Finset.univ : Finset (Fin n))) (B C : Finset (Fin n)) (b y : Fin n)
    (hB : B ∈ P.parts) (hC : C ∈ P.parts) (hBC : B ≠ C)
    (hzero : (0 : Fin n) ∈ B) (hbmax : ∀ z ∈ B, z ≤ b)
    (hby : b < y) (hyC : y ∈ C) (hCge : ∀ z ∈ C, y ≤ z) :
    ((mergePartition P B C).parts.toList.map fun E =>
      List.formPerm (E.sort (· ≤ ·))).prod =
        Equiv.swap 0 y * (P.parts.toList.map fun E =>
          List.formPerm (E.sort (· ≤ ·))).prod := by
  classical
  obtain ⟨xs, hBs⟩ := sort_eq_cons_of_min B 0 hzero (fun z _ => Fin.zero_le z)
  obtain ⟨ys, hCs⟩ := sort_eq_cons_of_min C y hyC hCge
  have hBC' (u : Fin n) (hu : u ∈ B) (v : Fin n) (hv : v ∈ C) : u < v :=
    (hbmax u hu).trans_lt (hby.trans_le (hCge v hv))
  have hsB : (0 :: xs).Pairwise (· < ·) := by
    rw [← hBs]
    exact B.sortedLT_sort.pairwise
  have hsC : (y :: ys).Pairwise (· < ·) := by
    rw [← hCs]
    exact C.sortedLT_sort.pairwise
  have hs : ((0 :: xs) ++ y :: ys).Pairwise (· < ·) := by
    apply List.pairwise_append.mpr
    refine ⟨hsB, hsC, ?_⟩
    intro u hu v hv
    apply hBC'
    · rw [← hBs, Finset.mem_sort] at hu
      exact hu
    · rw [← hCs, Finset.mem_sort] at hv
      exact hv
  have hto : ((0 :: xs) ++ y :: ys).toFinset = B ∪ C := by
    ext z
    simp only [List.mem_toFinset, List.mem_append, Finset.mem_union]
    rw [← hBs, ← hCs, Finset.mem_sort, Finset.mem_sort]
  have hUs : (B ∪ C).sort (· ≤ ·) = (0 :: xs) ++ y :: ys := by
    rw [← hto]
    exact (List.toFinset_sort (· ≤ ·) hs.nodup).mpr (hs.imp fun h => h.le)
  let R := (P.parts.erase B).erase C
  have hnodupR : (B :: C :: R.toList).Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨by simp [R, hBC], ?_⟩
    apply List.nodup_cons.mpr
    exact ⟨by simp [R], R.nodup_toList⟩
  have hpP : List.Perm P.parts.toList (B :: C :: R.toList) := by
    apply (List.perm_ext_iff_of_nodup P.parts.nodup_toList hnodupR).mpr
    intro E
    simp only [Finset.mem_toList, List.mem_cons, R, Finset.mem_erase]
    constructor
    · intro hEP
      by_cases hEB : E = B
      · exact Or.inl hEB
      by_cases hEC : E = C
      · exact Or.inr (Or.inl hEC)
      · exact Or.inr (Or.inr ⟨hEC, hEB, hEP⟩)
    · rintro (rfl | rfl | ⟨hEC, hEB, hEP⟩)
      · exact hB
      · exact hC
      · exact hEP
  have hUR : B ∪ C ∉ R := by
    intro hU
    have hUP : B ∪ C ∈ P.parts := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hU)
    have hEq : B ∪ C = B :=
      P.eq_of_mem_parts hUP hB (Finset.mem_union_left C hzero) hzero
    exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hU)).1 hEq
  have hpQ : List.Perm (mergePartition P B C).parts.toList ((B ∪ C) :: R.toList) := by
    rw [mergePartition_parts P B C hB hC hBC]
    apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
      (List.nodup_cons.mpr ⟨by simpa only [Finset.mem_toList] using hUR, R.nodup_toList⟩)).mpr
    intro E
    simp only [Finset.mem_toList, List.mem_cons, Finset.mem_insert, R]
  have hPprod : (P.parts.toList.map fun E => List.formPerm (E.sort (· ≤ ·))).prod =
      (B.sort (· ≤ ·)).formPerm * ((C.sort (· ≤ ·)).formPerm *
        (R.toList.map fun E => List.formPerm (E.sort (· ≤ ·))).prod) := by
    have hp := hpP.map (fun E : Finset (Fin n) => E.sort (· ≤ ·))
    have h := prod_map_formPerm_eq_of_perm (pairwise_disjoint_sort P) hp
    simpa only [List.map_cons, List.prod_cons, List.map_map, Function.comp_def] using h
  have hQprod : ((mergePartition P B C).parts.toList.map fun E =>
      List.formPerm (E.sort (· ≤ ·))).prod =
        ((B ∪ C).sort (· ≤ ·)).formPerm *
          (R.toList.map fun E => List.formPerm (E.sort (· ≤ ·))).prod := by
    have hp := hpQ.map (fun E : Finset (Fin n) => E.sort (· ≤ ·))
    have h := prod_map_formPerm_eq_of_perm
      (pairwise_disjoint_sort (mergePartition P B C)) hp
    simpa only [List.map_cons, List.prod_cons, List.map_map, Function.comp_def] using h
  have hd : (0 :: xs).Disjoint (y :: ys) := by
    rw [List.disjoint_left]
    intro u hu hv
    rw [← hBs, Finset.mem_sort] at hu
    rw [← hCs, Finset.mem_sort] at hv
    exact Finset.disjoint_left.mp (P.disjoint hB hC hBC) hu hv
  rw [hQprod, hPprod, hUs, hBs, hCs]
  calc
    ((0 :: xs) ++ y :: ys).formPerm *
        (R.toList.map fun E => List.formPerm (E.sort (· ≤ ·))).prod =
      (Equiv.swap 0 y * ((0 :: xs).formPerm * (y :: ys).formPerm)) *
        (R.toList.map fun E => List.formPerm (E.sort (· ≤ ·))).prod := by
          rw [swap_mul_formPerm_append 0 y xs ys
            (by rw [← hBs]; exact B.sort_nodup _) hd]
    _ = Equiv.swap 0 y * ((0 :: xs).formPerm * ((y :: ys).formPerm *
        (R.toList.map fun E => List.formPerm (E.sort (· ≤ ·))).prod)) := by
          simp only [mul_assoc]

private lemma isNonCrossing_mergePartition_of_minSecond {n : ℕ} [NeZero n]
    (P : Finpartition (Finset.univ : Finset (Fin n))) (B C : Finset (Fin n)) (y : Fin n)
    (hP : IsNonCrossing P) (hB : B ∈ P.parts) (hC : C ∈ P.parts) (hBC : B ≠ C)
    (hzero : (0 : Fin n) ∈ B) (hyB : y ∉ B) (hyC : y ∈ C)
    (hmin : ∀ E ∈ P.parts, E ≠ B → E ≠ C → ∀ z ∈ E, y ≤ z) :
    IsNonCrossing (mergePartition P B C) := by
  classical
  have hy0 : (0 : Fin n) < y := by
    have hy : (0 : Fin n) ≠ y := fun h => hyB (h ▸ hzero)
    exact lt_of_le_of_ne (Fin.zero_le y) hy
  have hforward (F : Finset (Fin n)) (hFP : F ∈ P.parts) (hFB : F ≠ B) (hFC : F ≠ C)
      (i j k l : Fin n) (hij : i < j) (hjk : j < k) (hkl : k < l)
      (hi : i ∈ B ∪ C) (hk : k ∈ B ∪ C) (hj : j ∈ F) (hl : l ∈ F) : False := by
    have hyj := hmin F hFP hFB hFC j hj
    simp only [Finset.mem_union] at hi hk
    rcases hi with hiB | hiC <;> rcases hk with hkB | hkC
    · exact hFB (hP B hB F hFP i j k l hij hjk hkl hiB hkB hj hl).symm
    · have hyj' : y < j := by
        rcases hyj.eq_or_lt with h | h
        · exact False.elim (hFC (P.eq_of_mem_parts hFP hC hj (h ▸ hyC)))
        · exact h
      exact hFC (hP C hC F hFP y j k l hyj' hjk hkl hyC hkC hj hl).symm
    · exact hFB (hP B hB F hFP 0 j k l (hy0.trans_le hyj) hjk hkl hzero hkB hj hl).symm
    · exact hFC (hP C hC F hFP i j k l hij hjk hkl hiC hkC hj hl).symm
  have hreverse (F : Finset (Fin n)) (hFP : F ∈ P.parts) (hFB : F ≠ B) (hFC : F ≠ C)
      (i j k l : Fin n) (hij : i < j) (hjk : j < k) (hkl : k < l)
      (hi : i ∈ F) (hk : k ∈ F) (hj : j ∈ B ∪ C) (hl : l ∈ B ∪ C) : False := by
    have hyi := hmin F hFP hFB hFC i hi
    simp only [Finset.mem_union] at hj hl
    rcases hj with hjB | hjC <;> rcases hl with hlB | hlC
    · exact hFB (hP F hFP B hB i j k l hij hjk hkl hi hk hjB hlB)
    · exact hFB (hP B hB F hFP 0 i j k (hy0.trans_le hyi) hij hjk hzero hjB hi hk).symm
    · have hyi' : y < i := by
        rcases hyi.eq_or_lt with h | h
        · exact False.elim (hFC (P.eq_of_mem_parts hFP hC hi (h ▸ hyC)))
        · exact h
      exact hFC (hP C hC F hFP y i j k hyi' hij hjk hyC hjC hi hk).symm
    · exact hFC (hP F hFP C hC i j k l hij hjk hkl hi hk hjC hlC)
  intro E hE F hF i j k l hij hjk hkl hiE hkE hjF hlF
  rw [mergePartition_parts P B C hB hC hBC] at hE hF
  simp only [Finset.mem_insert, Finset.mem_erase] at hE hF
  rcases hE with rfl | ⟨hEC, hEB, hEP⟩ <;> rcases hF with rfl | ⟨hFC, hFB, hFP⟩
  · rfl
  · exact False.elim (hforward F hFP hFB hFC i j k l hij hjk hkl hiE hkE hjF hlF)
  · exact False.elim (hreverse E hEP hEB hEC i j k l hij hjk hkl hiE hkE hjF hlF)
  · exact hP E hEP F hFP i j k l hij hjk hkl hiE hkE hjF hlF

private lemma mergePartition_increasingProduct_minSecond {n : ℕ} [NeZero n]
    (P : Finpartition (Finset.univ : Finset (Fin n))) (B C : Finset (Fin n)) (y : Fin n)
    (hP : IsNonCrossing P) (hB : B ∈ P.parts) (hC : C ∈ P.parts) (hBC : B ≠ C)
    (hzero : (0 : Fin n) ∈ B) (hyB : y ∉ B) (hyC : y ∈ C)
    (hCmin : ∀ z ∈ C, y ≤ z) :
    ∃ t : Equiv.Perm (Fin n), t.IsSwap ∧
      ((mergePartition P B C).parts.toList.map fun E =>
        List.formPerm (E.sort (· ≤ ·))).prod =
          t * (P.parts.toList.map fun E => List.formPerm (E.sort (· ≤ ·))).prod := by
  classical
  obtain ⟨ys, hCs⟩ := sort_eq_cons_of_min C y hyC hCmin
  let S := B.filter (fun z => y < z)
  by_cases hS : S.Nonempty
  · let z := S.min' hS
    have hzS : z ∈ S := S.min'_mem hS
    have hzB : z ∈ B := (Finset.mem_filter.mp hzS).1
    have hyz : y < z := Finset.mem_filter.mp hzS |>.2
    have hzmin : ∀ w ∈ B, y < w → z ≤ w := by
      intro w hwB hyw
      exact S.min'_le w (Finset.mem_filter.mpr ⟨hwB, hyw⟩)
    have hzsort : z ∈ B.sort (· ≤ ·) := by simpa only [Finset.mem_sort] using hzB
    obtain ⟨A, D, hAD⟩ := List.mem_iff_append.mp hzsort
    have hBs : B.sort (· ≤ ·) = A ++ [z] ++ D := by
      simpa only [List.singleton_append, List.append_assoc] using hAD
    have mem_of_mem_AD {w : Fin n} (hw : w ∈ A ++ [z] ++ D) : w ∈ B := by
      have hw' : w ∈ B.sort (· ≤ ·) := by rw [hBs]; exact hw
      simpa only [Finset.mem_sort] using hw'
    have hsB : (A ++ [z] ++ D).Pairwise (· < ·) := by
      rw [← hBs]
      exact B.sortedLT_sort.pairwise
    have hsB' : (A ++ ([z] ++ D)).Pairwise (· < ·) := by
      simpa only [List.append_assoc] using hsB
    have hsZD : ([z] ++ D).Pairwise (· < ·) := (List.pairwise_append.mp hsB').2.1
    have hAz : ∀ a ∈ A, a < z := by
      intro a ha
      exact (List.pairwise_append.mp hsB').2.2 a ha z (by simp)
    have hzD : ∀ d ∈ D, z < d := by
      intro d hd
      exact (List.pairwise_cons.mp hsZD).1 d hd
    have hAy : ∀ a ∈ A, a < y := by
      intro a ha
      have haB : a ∈ B := mem_of_mem_AD (by simp only [List.mem_append, List.mem_cons]; aesop)
      have hay : a < y := by
        by_contra hya
        have hya' : y < a := by
          rcases (not_lt.mp hya).eq_or_lt with h | h
          · exact False.elim (hyB (h ▸ haB))
          · exact h
        exact (Nat.not_lt_of_ge (hzmin a haB hya')) (hAz a ha)
      exact hay
    have hCz : ∀ c ∈ C, c < z := by
      intro c hcC
      have hy0 : (0 : Fin n) < y := by
        have hy : (0 : Fin n) ≠ y := fun h => hyB (h ▸ hzero)
        exact lt_of_le_of_ne (Fin.zero_le y) hy
      rcases lt_trichotomy c z with hcz | hcz | hcz
      · exact hcz
      · exact False.elim (hBC (P.eq_of_mem_parts hB hC hzB (hcz ▸ hcC)))
      · exact False.elim (hBC (hP B hB C hC 0 y z c hy0 hyz hcz hzero hzB hyC hcC))
    have hAC (a : Fin n) (ha : a ∈ A) (c : Fin n) (hc : c ∈ C) : a < c :=
      (hAy a ha).trans_le (hCmin c hc)
    have hCA (c : Fin n) (hc : c ∈ C) (a : Fin n) (ha : a ∈ [z] ++ D) : c < a := by
      simp only [List.singleton_append, List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact hCz c hc
      · exact (hCz c hc).trans (hzD a ha)
    have hAA (a : Fin n) (ha : a ∈ A) (d : Fin n) (hd : d ∈ [z] ++ D) : a < d := by
      simp only [List.singleton_append, List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact hAz a ha
      · exact (hAz a ha).trans (hzD d hd)
    have hsA : A.Pairwise (· < ·) := (List.pairwise_append.mp hsB').1
    have hsC : C.sort (· ≤ ·) |>.Pairwise (· < ·) := C.sortedLT_sort.pairwise
    have hsAC : (A ++ C.sort (· ≤ ·)).Pairwise (· < ·) := by
      apply List.pairwise_append.mpr
      refine ⟨hsA, hsC, ?_⟩
      intro a ha c hc
      apply hAC a ha c
      simpa only [Finset.mem_sort] using hc
    have hsAll : ((A ++ C.sort (· ≤ ·)) ++ ([z] ++ D)).Pairwise (· < ·) := by
      apply List.pairwise_append.mpr
      refine ⟨hsAC, hsZD, ?_⟩
      intro a ha d hd
      rcases List.mem_append.mp ha with ha | ha
      · exact hAA a ha d hd
      · have haC : a ∈ C := by simpa only [Finset.mem_sort] using ha
        exact hCA a haC d hd
    have hs : (A ++ C.sort (· ≤ ·) ++ [z] ++ D).Pairwise (· < ·) := by
      simpa only [List.append_assoc] using hsAll
    have hto : (A ++ C.sort (· ≤ ·) ++ [z] ++ D).toFinset = B ∪ C := by
      ext w
      have hBmem : w ∈ B.sort (· ≤ ·) ↔ w ∈ B := by simp only [Finset.mem_sort]
      have hBiff : (w ∈ A ∨ w = z ∨ w ∈ D) ↔ w ∈ B := by
        rw [← hBmem, hBs]
        simp only [List.mem_append, List.mem_cons]
        tauto
      have hCiff : w ∈ C.sort (· ≤ ·) ↔ w ∈ C := by simp only [Finset.mem_sort]
      simp only [List.mem_toFinset, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, Finset.mem_union]
      tauto
    have hUs : (B ∪ C).sort (· ≤ ·) = A ++ C.sort (· ≤ ·) ++ [z] ++ D := by
      rw [← hto]
      exact (List.toFinset_sort (· ≤ ·) hs.nodup).mpr (hs.imp fun h => h.le)
    let R := (P.parts.erase B).erase C
    have hnodupR : (B :: C :: R.toList).Nodup := by
      apply List.nodup_cons.mpr
      refine ⟨by simp [R, hBC], ?_⟩
      apply List.nodup_cons.mpr
      exact ⟨by simp [R], R.nodup_toList⟩
    have hpP : List.Perm P.parts.toList (B :: C :: R.toList) := by
      apply (List.perm_ext_iff_of_nodup P.parts.nodup_toList hnodupR).mpr
      intro E
      simp only [Finset.mem_toList, List.mem_cons, R, Finset.mem_erase]
      constructor
      · intro hEP
        by_cases hEB : E = B
        · exact Or.inl hEB
        by_cases hEC : E = C
        · exact Or.inr (Or.inl hEC)
        · exact Or.inr (Or.inr ⟨hEC, hEB, hEP⟩)
      · rintro (rfl | rfl | ⟨hEC, hEB, hEP⟩)
        · exact hB
        · exact hC
        · exact hEP
    have hUR : B ∪ C ∉ R := by
      intro hU
      have hUP : B ∪ C ∈ P.parts := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hU)
      have hEq : B ∪ C = B :=
        P.eq_of_mem_parts hUP hB (Finset.mem_union_left C hzero) hzero
      exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hU)).1 hEq
    have hpQ : List.Perm (mergePartition P B C).parts.toList ((B ∪ C) :: R.toList) := by
      rw [mergePartition_parts P B C hB hC hBC]
      apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
        (List.nodup_cons.mpr ⟨by simpa only [Finset.mem_toList] using hUR,
          R.nodup_toList⟩)).mpr
      intro E
      simp only [Finset.mem_toList, List.mem_cons, Finset.mem_insert, R]
    have hPprod : (P.parts.toList.map fun E => List.formPerm (E.sort (· ≤ ·))).prod =
        (B.sort (· ≤ ·)).formPerm * ((C.sort (· ≤ ·)).formPerm *
          (R.toList.map fun E => List.formPerm (E.sort (· ≤ ·))).prod) := by
      have hp := hpP.map (fun E : Finset (Fin n) => E.sort (· ≤ ·))
      have h := prod_map_formPerm_eq_of_perm (pairwise_disjoint_sort P) hp
      simpa only [List.map_cons, List.prod_cons, List.map_map, Function.comp_def] using h
    have hQprod : ((mergePartition P B C).parts.toList.map fun E =>
        List.formPerm (E.sort (· ≤ ·))).prod =
          ((B ∪ C).sort (· ≤ ·)).formPerm *
            (R.toList.map fun E => List.formPerm (E.sort (· ≤ ·))).prod := by
      have hp := hpQ.map (fun E : Finset (Fin n) => E.sort (· ≤ ·))
      have h := prod_map_formPerm_eq_of_perm
        (pairwise_disjoint_sort (mergePartition P B C)) hp
      simpa only [List.map_cons, List.prod_cons, List.map_map, Function.comp_def] using h
    have hd : (z :: D ++ A).Disjoint (y :: ys) := by
      rw [List.disjoint_left]
      intro w hwB hwC
      rw [← hCs, Finset.mem_sort] at hwC
      have hwB' : w ∈ B := by
        apply mem_of_mem_AD
        simp only [List.mem_cons, List.mem_append] at hwB ⊢
        rcases hwB with (rfl | hwD) | hwA
        · simp
        · simp [hwD]
        · simp [hwA]
      exact Finset.disjoint_left.mp (P.disjoint hB hC hBC) hwB' hwC
    have hRotList : z :: D ++ A = (A ++ [z] ++ D).rotate A.length := by
      simpa only [List.singleton_append, List.append_assoc, List.nil_append] using
        (List.rotate_append_length_eq A ([z] ++ D)).symm
    have hmerge := swap_mul_formPerm_append z y (D ++ A) ys (by
      have hn := B.sort_nodup (· ≤ ·)
      rw [hBs] at hn
      have hnrot : ((A ++ [z] ++ D).rotate A.length).Nodup := List.nodup_rotate.mpr hn
      have hRotList' : z :: (D ++ A) = (A ++ [z] ++ D).rotate A.length := by
        simpa only [List.cons_append] using hRotList
      exact hRotList'.symm ▸ hnrot) hd
    have hrotB : (B.sort (· ≤ ·)).formPerm = (z :: D ++ A).formPerm := by
      calc
        (B.sort (· ≤ ·)).formPerm = (A ++ [z] ++ D).formPerm := congrArg _ hBs
        _ = (z :: D ++ A).formPerm := by
          rw [hRotList]
          exact (List.formPerm_rotate _ (by rw [← hBs]; exact B.sort_nodup _) _).symm
    have hrot : ((z :: D ++ A) ++ C.sort (· ≤ ·)).rotate (D.length + 1) =
        A ++ C.sort (· ≤ ·) ++ [z] ++ D := by
      rw [List.rotate_eq_drop_append_take (by simp)]
      simp [List.append_assoc]
    have hforms : ((z :: D ++ A) ++ C.sort (· ≤ ·)).formPerm =
        (A ++ C.sort (· ≤ ·) ++ [z] ++ D).formPerm := by
      have hnrot : (((z :: D ++ A) ++ C.sort (· ≤ ·)).rotate
        (D.length + 1)).Nodup := hrot.symm ▸ hs.nodup
      calc
        ((z :: D ++ A) ++ C.sort (· ≤ ·)).formPerm =
            (((z :: D ++ A) ++ C.sort (· ≤ ·)).rotate (D.length + 1)).formPerm :=
          (List.formPerm_rotate _ (List.nodup_rotate.mp hnrot) _).symm
        _ = (A ++ C.sort (· ≤ ·) ++ [z] ++ D).formPerm := congrArg _ hrot
    refine ⟨Equiv.swap z y, ⟨z, y, hyz.ne', rfl⟩, ?_⟩
    rw [hQprod, hPprod, hUs, ← hforms, hrotB, hCs]
    calc
      ((z :: D ++ A) ++ y :: ys).formPerm *
          (R.toList.map fun E => List.formPerm (E.sort (· ≤ ·))).prod =
        (Equiv.swap z y * ((z :: D ++ A).formPerm * (y :: ys).formPerm)) *
          (R.toList.map fun E => List.formPerm (E.sort (· ≤ ·))).prod :=
            congrArg (fun t => t * (R.toList.map fun E =>
              List.formPerm (E.sort (· ≤ ·))).prod) hmerge.symm
      _ = Equiv.swap z y * ((z :: D ++ A).formPerm * ((y :: ys).formPerm *
          (R.toList.map fun E => List.formPerm (E.sort (· ≤ ·))).prod)) := by
        simp only [mul_assoc]
  · have hBy : ∀ w ∈ B, w < y := by
      intro w hwB
      have hnot : ¬y < w := fun hyw => hS ⟨w, Finset.mem_filter.mpr ⟨hwB, hyw⟩⟩
      rcases (not_lt.mp hnot).eq_or_lt with h | h
      · exact False.elim (hyB (h ▸ hwB))
      · exact h
    have hBne : B.Nonempty := ⟨0, hzero⟩
    let b := B.max' hBne
    have hb : b ∈ B := B.max'_mem hBne
    have hbmax : ∀ w ∈ B, w ≤ b := fun w hw => B.le_max' w hw
    refine ⟨Equiv.swap 0 y, ⟨0, y, (hBy 0 hzero).ne, rfl⟩, ?_⟩
    exact mergePartition_increasingProduct P B C b y hB hC hBC hzero hbmax
      (hBy b hb) hyC hCmin

private lemma sameCycle_finRotate_backward {n : ℕ} (i j : Fin n) :
    (finRotate n).SameCycle i j := by
  by_cases hn : 2 ≤ n
  · apply (isCycle_finRotate_of_le hn).sameCycle <;>
      apply Equiv.Perm.mem_support.mp <;>
      rw [support_finRotate_of_le hn] <;> exact Finset.mem_univ _
  · have hn' : n = 0 ∨ n = 1 := by omega
    rcases hn' with rfl | rfl
    · exact Fin.elim0 i
    · exact (Subsingleton.elim i j).sameCycle _

private lemma card_parts_finRotate_backward {n : ℕ} :
    (cyclePartition (finRotate n)).parts.card = if n = 0 then 0 else 1 := by
  classical
  split_ifs with hn
  · subst n
    simp only [Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro B hB
    obtain ⟨i, _⟩ := (cyclePartition (finRotate 0)).nonempty_of_mem_parts hB
    exact Fin.elim0 i
  · have hpart (i : Fin n) : (cyclePartition (finRotate n)).part i = Finset.univ := by
      ext j
      simp only [mem_cyclePartition_part_iff, Finset.mem_univ, iff_true]
      exact sameCycle_finRotate_backward i j
    have hne : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    have hmem : (Finset.univ : Finset (Fin n)) ∈ (cyclePartition (finRotate n)).parts := by
      let i : Fin n := Classical.choice hne
      have hm := (cyclePartition (finRotate n)).part_mem.mpr (Finset.mem_univ i)
      simpa only [hpart] using hm
    rw [show (cyclePartition (finRotate n)).parts = {Finset.univ} by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨hmem, fun B hB => ?_⟩
      obtain ⟨i, hi⟩ := (cyclePartition (finRotate n)).nonempty_of_mem_parts hB
      exact ((cyclePartition (finRotate n)).part_eq_of_mem hB hi).symm.trans (hpart i),
      Finset.card_singleton]

private lemma nonempty_minimalFactorization_backward {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Nonempty (MinimalFactorization σ) := by
  classical
  rw [← Fintype.card_pos_iff, card_minimalFactorization_eq_multinomial_mul_prod]
  apply Nat.mul_pos (Nat.multinomial_pos _ _)
  apply Finset.prod_pos
  intro B hB
  exact pow_pos ((cyclePartition σ).nonempty_of_mem_parts hB).card_pos _

private lemma cyclePartition_increasingProduct_backward {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    cyclePartition (P.parts.toList.map fun B =>
      List.formPerm (B.sort (· ≤ ·))).prod = P := by
  classical
  let σ := (P.parts.toList.map fun B => List.formPerm (B.sort (· ≤ ·))).prod
  have hpart (i : Fin n) : (cyclePartition σ).part i = P.part i := by
    ext j
    rw [mem_cyclePartition_part_iff]
    change (P.parts.toList.map fun B => List.formPerm (B.sort (· ≤ ·))).prod.SameCycle i j ↔ _
    rw [sameCycle_increasingProduct_iff]
    constructor
    · rintro ⟨B, hB, hiB, hjB⟩
      have hBi : P.part i = B := P.part_eq_of_mem hB hiB
      rwa [hBi]
    · intro hj
      exact ⟨P.part i, P.part_mem.mpr (Finset.mem_univ i),
        P.mem_part (Finset.mem_univ i), hj⟩
  apply Finpartition.ext
  ext B
  constructor
  · intro hB
    obtain ⟨i, hi⟩ := (cyclePartition σ).nonempty_of_mem_parts hB
    rw [← (cyclePartition σ).part_eq_of_mem hB hi, hpart]
    exact P.part_mem.mpr (Finset.mem_univ i)
  · intro hB
    obtain ⟨i, hi⟩ := P.nonempty_of_mem_parts hB
    rw [← P.part_eq_of_mem hB hi, ← hpart]
    exact (cyclePartition σ).part_mem.mpr (Finset.mem_univ i)

private lemma formPerm_finRange_backward (n : ℕ) :
    (List.finRange n).formPerm = finRotate n := by
  ext i
  have hi : i.val < (List.finRange n).length := by simp
  have hget : (List.finRange n)[i.val] = i := by simp
  rw [← hget, List.formPerm_apply_getElem _ (List.nodup_finRange n) i.val hi]
  simp [Fin.val_add]

private lemma increasingProduct_eq_finRotate_of_card_eq_one {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (hcard : P.parts.card = 1) :
    (P.parts.toList.map fun B => List.formPerm (B.sort (· ≤ ·))).prod = finRotate n := by
  classical
  obtain ⟨B, hB⟩ := Finset.card_eq_one.mp hcard
  have hsup := P.sup_parts
  rw [hB, Finset.sup_singleton] at hsup
  have hBU : B = Finset.univ := hsup
  rw [hB, hBU]
  simpa only [Finset.toList_singleton, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, Fin.sort_univ] using formPerm_finRange_backward n

private lemma exists_backward_suffix {n : ℕ} [NeZero n] (P : NonCrossingPartition n) :
    ∃ l : List (Equiv.Perm (Fin n)),
      (∀ t ∈ l, t.IsSwap) ∧ l.length = P.1.parts.card - 1 ∧
        l.reverse.prod * (P.1.parts.toList.map fun B =>
          List.formPerm (B.sort (· ≤ ·))).prod = finRotate n := by
  classical
  induction hcard : P.1.parts.card using Nat.strong_induction_on generalizing P with
  | h k ih =>
    by_cases hk : k = 1
    · have hcard1 : P.1.parts.card = 1 := hcard.trans hk
      exact ⟨[], by simp, by simp only [List.length_nil]; omega, by
        simpa using increasingProduct_eq_finRotate_of_card_eq_one P.1 hcard1⟩
    · have hkpos : 0 < k := by
        rw [← hcard, Finset.card_pos]
        exact P.1.parts_nonempty (by exact Finset.univ_nonempty.ne_empty)
      have hkgt : 1 < k := by omega
      let B := P.1.part 0
      have hB : B ∈ P.1.parts := P.1.part_mem.mpr (Finset.mem_univ 0)
      have hU : (P.1.parts.erase B).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hB, hcard]
        omega
      obtain ⟨E, hE⟩ := hU
      have hEP : E ∈ P.1.parts := Finset.mem_of_mem_erase hE
      have hEB : E ≠ B := Finset.ne_of_mem_erase hE
      have hEne : E.Nonempty := P.1.nonempty_of_mem_parts hEP
      let e := E.min' hEne
      have heE : e ∈ E := E.min'_mem hEne
      let S := Finset.univ.filter fun y : Fin n => y ∉ B ∧ ∀ z ∈ P.1.part y, y ≤ z
      have heB : e ∉ B := fun heB => hEB (P.1.eq_of_mem_parts hEP hB heE heB)
      have hepart : P.1.part e = E := P.1.part_eq_of_mem hEP heE
      have hS : S.Nonempty := by
        refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, heB, ?_⟩⟩
        intro z hz
        rw [hepart] at hz
        exact E.min'_le z hz
      let y := S.min' hS
      have hyS : y ∈ S := S.min'_mem hS
      have hyB : y ∉ B := (Finset.mem_filter.mp hyS).2.1
      have hymin : ∀ z ∈ P.1.part y, y ≤ z := (Finset.mem_filter.mp hyS).2.2
      let C := P.1.part y
      have hC : C ∈ P.1.parts := P.1.part_mem.mpr (Finset.mem_univ y)
      have hyC : y ∈ C := P.1.mem_part (Finset.mem_univ y)
      have hBC : B ≠ C := fun h => hyB (h ▸ hyC)
      have hmin : ∀ F ∈ P.1.parts, F ≠ B → ∀ z ∈ F, y ≤ z := by
        intro F hF hFB z hz
        by_contra hyz
        have hzy : z < y := by omega
        let D := P.1.part z
        have hDne : D.Nonempty := ⟨z, P.1.mem_part (Finset.mem_univ z)⟩
        let d := D.min' hDne
        have hdD : d ∈ D := D.min'_mem hDne
        have hdF : d ∈ F := by
          have hpart : P.1.part z = F := P.1.part_eq_of_mem hF hz
          rwa [← hpart]
        have hdB : d ∉ B := fun hdB => hFB (P.1.eq_of_mem_parts hF hB hdF hdB)
        have hdpart : P.1.part d = D :=
          P.1.part_eq_of_mem (P.1.part_mem.mpr (Finset.mem_univ z)) hdD
        have hdS : d ∈ S := by
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ d, hdB, ?_⟩
          intro w hw
          rw [hdpart] at hw
          exact D.min'_le w hw
        have hyd := S.min'_le d hdS
        have hdz : d ≤ z := D.min'_le z (P.1.mem_part (Finset.mem_univ z))
        omega
      let Q : NonCrossingPartition n := ⟨mergePartition P.1 B C,
        isNonCrossing_mergePartition_of_minSecond P.1 B C y P.2 hB hC hBC
          (P.1.mem_part (Finset.mem_univ 0)) hyB hyC
          (fun F hF hFB _ => hmin F hF hFB)⟩
      obtain ⟨t, ht, hprod⟩ := mergePartition_increasingProduct_minSecond
        P.1 B C y P.2 hB hC hBC (P.1.mem_part (Finset.mem_univ 0)) hyB hyC hymin
      have hUR : B ∪ C ∉ (P.1.parts.erase B).erase C := by
        intro hU
        have hUP : B ∪ C ∈ P.1.parts := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hU)
        have hEq : B ∪ C = B := P.1.eq_of_mem_parts hUP hB
          (Finset.mem_union_left C (P.1.mem_part (Finset.mem_univ 0)))
          (P.1.mem_part (Finset.mem_univ 0))
        exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hU)).1 hEq
      have hQcard : Q.1.parts.card + 1 = k := by
        rw [show Q.1.parts = insert (B ∪ C) ((P.1.parts.erase B).erase C) from
          mergePartition_parts P.1 B C hB hC hBC, Finset.card_insert_of_notMem hUR,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hBC.symm, hC⟩),
          Finset.card_erase_of_mem hB, hcard]
        omega
      obtain ⟨l, hl, hlen, hfin⟩ := ih Q.1.parts.card (by omega) Q rfl
      refine ⟨t :: l, ?_, ?_, ?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ht
        · exact hl r hr
      · simp only [List.length_cons, hlen]
        change Q.1.parts.card - 1 + 1 = k - 1 + 1 - 1
        omega
      · simp only [List.reverse_cons, List.prod_append, List.prod_singleton]
        change l.reverse.prod * t * (P.1.parts.toList.map fun B =>
          List.formPerm (B.sort (· ≤ ·))).prod = finRotate n
        rw [mul_assoc, ← hprod]
        exact hfin

private lemma backward_biane {n : ℕ} (P : NonCrossingPartition n) :
    ∃ f : MinimalFactorization (finRotate n),
      (f.1.1.take (n - (cyclePartition
        ((P.1.parts.toList.map fun B =>
        List.formPerm (B.sort (· ≤ ·))).prod)).parts.card)).reverse.prod =
        (P.1.parts.toList.map fun B => List.formPerm (B.sort (· ≤ ·))).prod := by
  classical
  by_cases hn : n = 0
  · subst n
    refine ⟨nonempty_minimalFactorization_backward (finRotate 0) |>.some, ?_⟩
    apply Subsingleton.elim
  · let _ : NeZero n := ⟨hn⟩
    let σ := (P.1.parts.toList.map fun B => List.formPerm (B.sort (· ≤ ·))).prod
    let p := nonempty_minimalFactorization_backward σ |>.some
    obtain ⟨l, hl, hlen, hfin⟩ := exists_backward_suffix P
    let w := p.1.1 ++ l
    have hσparts : cyclePartition σ = P.1 := cyclePartition_increasingProduct_backward P.1
    have hkpos : 0 < P.1.parts.card :=
      Finset.card_pos.mpr (P.1.parts_nonempty (by exact Finset.univ_nonempty.ne_empty))
    have hkle : P.1.parts.card ≤ n := by simpa using P.1.card_parts_le_card
    have hwlen : w.length = n - (cyclePartition (finRotate n)).parts.card := by
      rw [show w.length = p.1.1.length + l.length from List.length_append,
        p.1.2, hlen, hσparts, card_parts_finRotate_backward]
      simp only [hn, ↓reduceIte]
      omega
    have hwprod : w.reverse.prod = finRotate n := by
      rw [show w.reverse.prod = l.reverse.prod * p.1.1.reverse.prod by
        simp only [w, List.reverse_append, List.prod_append], p.2.2]
      exact hfin
    have hwswaps : ∀ t ∈ w, t.IsSwap := by
      intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · exact p.2.1 t ht
      · exact hl t ht
    refine ⟨⟨⟨w, hwlen⟩, hwswaps, hwprod⟩, ?_⟩
    change ((p.1.1 ++ l).take (n - (cyclePartition σ).parts.card)).reverse.prod = σ
    have hplen : p.1.1.length = n - (cyclePartition σ).parts.card := p.1.2
    have htake : (p.1.1 ++ l).take (n - (cyclePartition σ).parts.card) = p.1.1 :=
      (List.take_append_of_le_length hplen.ge).trans (List.take_of_length_le hplen.le)
    exact (congrArg (fun u : List (Equiv.Perm (Fin n)) => u.reverse.prod) htake).trans p.2.2

end

end BGW.Combinatorics.NonCrossing
