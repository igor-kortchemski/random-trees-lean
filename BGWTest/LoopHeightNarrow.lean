/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Looptrees.LoopHeight
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Fin
import Lean.Elab.Tactic.Omega

/-!
# Narrow concrete checks for deterministic looptree height

The examples use small plane trees to exercise the root and saturation conventions, the coded
sum, the two height bounds, ancestral additivity, the binary case and both window estimates.
-/

@[expose] public section

open BGW BGW.PlaneTree

namespace BGW.Looptrees

private def tau0 : PlaneTree := node [leaf, node [leaf, leaf, leaf]]

private def tau0Root : Fin tau0.size := ⟨0, by decide⟩

private def tau0A : Fin tau0.size := ⟨2, by decide⟩

private def tau0B : Fin tau0.size := ⟨4, by decide⟩

private def tau0C : Fin tau0.size := ⟨5, by decide⟩

private def star4 : PlaneTree := node [leaf, leaf, leaf, leaf]

private def binary : PlaneTree := node [node [leaf, leaf], leaf]

private def unary3 : PlaneTree := node [node [node [leaf]]]

private def tower : ℕ → PlaneTree
  | 0 => leaf
  | n + 1 => node [leaf, leaf, leaf, tower n, leaf, leaf, leaf]

example : loopHeight tau0 0 = 0 := loopHeight_zero tau0

example : loopHeight star4 0 = 0 := loopHeight_zero star4

example : loopHeight tau0 6 = 0 := loopHeight_of_size_le (by decide)

example : loopHeight tau0 1 = 1 := by
  rw [loopHeight_eq_sum tau0 ⟨1, by decide⟩]
  norm_num [Finset.sum_filter, Fin.sum_univ_succ, tau0, PlaneTree.dfsEquiv_apply_val,
    lukasiewiczCoord, PlaneTree.lukasiewicz, cycleDist]
  decide


example : loopHeight tau0 2 = 1 := by
  rw [loopHeight_eq_sum tau0 ⟨2, by decide⟩]
  norm_num [Finset.sum_filter, Fin.sum_univ_succ, tau0, PlaneTree.dfsEquiv_apply_val,
    lukasiewiczCoord, PlaneTree.lukasiewicz, cycleDist]
  decide

example : loopHeight tau0 3 = 2 := by
  rw [loopHeight_eq_sum tau0 ⟨3, by decide⟩]
  norm_num [Finset.sum_filter, Fin.sum_univ_succ, tau0, PlaneTree.dfsEquiv_apply_val,
    lukasiewiczCoord, PlaneTree.lukasiewicz, cycleDist]
  decide

example : loopHeight tau0 4 = 3 := by
  rw [loopHeight_eq_sum tau0 ⟨4, by decide⟩]
  norm_num [Finset.sum_filter, Fin.sum_univ_succ, tau0, PlaneTree.dfsEquiv_apply_val,
    lukasiewiczCoord, PlaneTree.lukasiewicz, cycleDist]
  decide

example : loopHeight tau0 5 = 2 := by
  rw [loopHeight_eq_sum tau0 ⟨5, by decide⟩]
  norm_num [Finset.sum_filter, Fin.sum_univ_succ, tau0, PlaneTree.dfsEquiv_apply_val,
    lukasiewiczCoord, PlaneTree.lukasiewicz, cycleDist]
  decide

example : loopHeight star4 3 = 2 := by
  rw [loopHeight_eq_sum star4 ⟨3, by decide⟩]
  norm_num [Finset.sum_filter, Fin.sum_univ_succ, star4, PlaneTree.dfsEquiv_apply_val,
    lukasiewiczCoord, PlaneTree.lukasiewicz, cycleDist]
  decide


example : loopHeight star4 1 = 1 := by
  rw [loopHeight_eq_sum star4 ⟨1, by decide⟩]
  norm_num [Finset.sum_filter, Fin.sum_univ_succ, star4, PlaneTree.dfsEquiv_apply_val,
    lukasiewiczCoord, PlaneTree.lukasiewicz, cycleDist]
  decide

example : loopHeight star4 2 = 2 := by
  rw [loopHeight_eq_sum star4 ⟨2, by decide⟩]
  norm_num [Finset.sum_filter, Fin.sum_univ_succ, star4, PlaneTree.dfsEquiv_apply_val,
    lukasiewiczCoord, PlaneTree.lukasiewicz, cycleDist]
  decide

example : loopHeight star4 4 = 1 := by
  rw [loopHeight_eq_sum star4 ⟨4, by decide⟩]
  norm_num [Finset.sum_filter, Fin.sum_univ_succ, star4, PlaneTree.dfsEquiv_apply_val,
    lukasiewiczCoord, PlaneTree.lukasiewicz, cycleDist]
  decide

example : loopHeight binary 4 = binary.height ⟨4, by decide⟩ := by
  apply loopHeight_eq_height_of_maxDegree_le_two (i := ⟨4, by decide⟩)
  decide

example : loopHeight binary 0 = 0 :=
  (loopHeight_eq_height_of_maxDegree_le_two (τ := binary) (by decide)
    ⟨0, by decide⟩).trans (by decide)

example : loopHeight binary 1 = 1 := by
  simpa [binary, PlaneTree.height, PlaneTree.dfsEquiv_apply_val] using
    (loopHeight_eq_height_of_maxDegree_le_two (τ := binary) (by decide) ⟨1, by decide⟩)

example : loopHeight binary 2 = 2 := by
  simpa [binary, PlaneTree.height, PlaneTree.dfsEquiv_apply_val] using
    (loopHeight_eq_height_of_maxDegree_le_two (τ := binary) (by decide) ⟨2, by decide⟩)

example : loopHeight binary 3 = 2 := by
  simpa [binary, PlaneTree.height, PlaneTree.dfsEquiv_apply_val] using
    (loopHeight_eq_height_of_maxDegree_le_two (τ := binary) (by decide) ⟨3, by decide⟩)

example : loopHeight binary 4 = 1 := by
  simpa [binary, PlaneTree.height, PlaneTree.dfsEquiv_apply_val] using
    (loopHeight_eq_height_of_maxDegree_le_two (τ := binary) (by decide) ⟨4, by decide⟩)

example : loopHeight unary3 0 = 0 :=
  (loopHeight_eq_height_of_maxDegree_le_two (τ := unary3) (by decide)
    ⟨0, by decide⟩).trans (by decide)

example : loopHeight unary3 1 = 1 := by
  simpa [unary3, PlaneTree.height, PlaneTree.dfsEquiv_apply_val] using
    (loopHeight_eq_height_of_maxDegree_le_two (τ := unary3) (by decide) ⟨1, by decide⟩)

example : loopHeight unary3 2 = 2 := by
  simpa [unary3, PlaneTree.height, PlaneTree.dfsEquiv_apply_val] using
    (loopHeight_eq_height_of_maxDegree_le_two (τ := unary3) (by decide) ⟨2, by decide⟩)

example : loopHeight unary3 3 = 3 := by
  simpa [unary3, PlaneTree.height, PlaneTree.dfsEquiv_apply_val] using
    (loopHeight_eq_height_of_maxDegree_le_two (τ := unary3) (by decide) ⟨3, by decide⟩)

example (τ : PlaneTree) (i : Fin τ.size) :
    loopHeight τ i =
      (loopPrimeGraph τ).dist ⟨⟨[], isVertex_nil τ⟩⟩ ⟨τ.dfsEquiv i⟩ :=
  loopHeight_eq_dist τ i

example (τ : PlaneTree) (i : Fin τ.size) : τ.height i ≤ loopHeight τ i :=
  height_le_loopHeight τ i

example (τ : PlaneTree) (i : Fin τ.size) :
    (loopHeight τ i : ℤ) ≤ τ.height i + τ.lukasiewicz i :=
  loopHeight_le_height_add_lukasiewicz τ i

example (i : Fin tau0.size) : tau0.height i ≤ loopHeight tau0 i := by
  have h := height_le_loopHeight tau0 i
  rw [loopHeight_eq_sum tau0 i] at h ⊢
  fin_cases i <;>
    norm_num [loopHeight_eq_sum, Finset.sum_filter, Fin.sum_univ_succ, tau0,
      PlaneTree.height, PlaneTree.dfsEquiv_apply_val, lukasiewiczCoord,
      PlaneTree.lukasiewicz, cycleDist] at h ⊢
  all_goals exact h

example (i : Fin tau0.size) :
    (loopHeight tau0 i : ℤ) ≤ tau0.height i + tau0.lukasiewicz i := by
  have h := loopHeight_le_height_add_lukasiewicz tau0 i
  rw [loopHeight_eq_sum tau0 i] at h ⊢
  fin_cases i <;>
    norm_num [loopHeight_eq_sum, Finset.sum_filter, Fin.sum_univ_succ, tau0,
      PlaneTree.height, PlaneTree.dfsEquiv_apply_val, lukasiewiczCoord,
      PlaneTree.lukasiewicz, cycleDist] at h ⊢
  all_goals exact h

example : (loopHeight tau0 tau0A : ℤ) = tau0.height tau0A + tau0.lukasiewicz tau0A := by
  rw [loopHeight_eq_sum tau0 tau0A]
  norm_num [loopHeight_eq_sum, Finset.sum_filter, Fin.sum_univ_succ, tau0A, tau0,
    PlaneTree.height, PlaneTree.dfsEquiv_apply_val, lukasiewiczCoord,
    PlaneTree.lukasiewicz, cycleDist]
  decide

example : (loopHeight tau0 tau0B : ℤ) = tau0.height tau0B + tau0.lukasiewicz tau0B := by
  rw [loopHeight_eq_sum tau0 tau0B]
  norm_num [loopHeight_eq_sum, Finset.sum_filter, Fin.sum_univ_succ, tau0B, tau0,
    PlaneTree.height, PlaneTree.dfsEquiv_apply_val, lukasiewiczCoord,
    PlaneTree.lukasiewicz, cycleDist]
  decide

example : (loopHeight tau0 tau0C : ℤ) = tau0.height tau0C + tau0.lukasiewicz tau0C := by
  rw [loopHeight_eq_sum tau0 tau0C]
  norm_num [loopHeight_eq_sum, Finset.sum_filter, Fin.sum_univ_succ, tau0,
    tau0C, PlaneTree.height, PlaneTree.dfsEquiv_apply_val, lukasiewiczCoord,
    PlaneTree.lukasiewicz, cycleDist]
  decide

example : tau0.height tau0B < loopHeight tau0 tau0B := by
  rw [loopHeight_eq_sum tau0 tau0B]
  norm_num [loopHeight_eq_sum, Finset.sum_filter, Fin.sum_univ_succ, tau0B, tau0,
    PlaneTree.height, PlaneTree.dfsEquiv_apply_val, lukasiewiczCoord,
    PlaneTree.lukasiewicz, cycleDist]
  decide

example (τ : PlaneTree) (i j : Fin τ.size)
    (hij : (τ.dfsEquiv i).1 <+: (τ.dfsEquiv j).1) :
    loopHeight τ j =
      loopHeight τ i + (loopPrimeGraph τ).dist ⟨τ.dfsEquiv i⟩ ⟨τ.dfsEquiv j⟩ :=
  loopHeight_eq_add_dist_of_prefix τ i j hij

private theorem tau0Root_prefix_tau0B :
    (tau0.dfsEquiv tau0Root).1 <+: (tau0.dfsEquiv tau0B).1 := by
  norm_num [tau0Root, tau0B, tau0, PlaneTree.dfsEquiv_apply_val]

private theorem tau0_root_dist_four :
    (loopPrimeGraph tau0).dist ⟨⟨[], isVertex_nil tau0⟩⟩ ⟨tau0.dfsEquiv tau0B⟩ = 3 := by
  have hroot : (⟨⟨[], isVertex_nil tau0⟩⟩ : LoopPrimePoint tau0) =
      ⟨tau0.dfsEquiv tau0Root⟩ := by
    apply LoopPrimePoint.ext
    exact Subtype.ext (dfsEquiv_zero_val tau0).symm
  rw [hroot, dist_loopPrime_eq_of_prefix tau0 tau0Root tau0B tau0Root_prefix_tau0B]
  norm_num [Finset.sum_filter, Fin.sum_univ_succ, tau0Root, tau0B, tau0,
    PlaneTree.dfsEquiv_apply_val, lukasiewiczCoord, PlaneTree.lukasiewicz, cycleDist]
  decide

example : loopHeight tau0 tau0B = 3 := by
  rw [loopHeight_eq_dist tau0 tau0B]
  exact tau0_root_dist_four

private theorem tau0A_prefix_tau0B :
    (tau0.dfsEquiv tau0A).1 <+: (tau0.dfsEquiv tau0B).1 := by
  norm_num [tau0A, tau0B, tau0, PlaneTree.dfsEquiv_apply_val]

private theorem tau0_dist_two_four :
    (loopPrimeGraph tau0).dist ⟨tau0.dfsEquiv tau0A⟩ ⟨tau0.dfsEquiv tau0B⟩ = 2 := by
  rw [dist_loopPrime_eq_of_prefix tau0 tau0A tau0B tau0A_prefix_tau0B]
  norm_num [Finset.sum_filter, Fin.sum_univ_succ, tau0A, tau0B, tau0,
    PlaneTree.dfsEquiv_apply_val, lukasiewiczCoord, PlaneTree.lukasiewicz, cycleDist]
  decide

example : loopHeight tau0 tau0B = loopHeight tau0 tau0A + 2 := by
  rw [← tau0_dist_two_four]
  exact loopHeight_eq_add_dist_of_prefix tau0 tau0A tau0B tau0A_prefix_tau0B

example : ((loopPrimeGraph tau0).dist ⟨tau0.dfsEquiv tau0A⟩
    ⟨tau0.dfsEquiv tau0B⟩ : ℤ) =
      (tau0.height tau0B : ℤ) - tau0.height tau0A +
        tau0.lukasiewicz tau0B - tau0.lukasiewicz tau0A := by
  rw [tau0_dist_two_four]
  norm_num [tau0A, tau0B, tau0, PlaneTree.height, PlaneTree.dfsEquiv_apply_val,
    PlaneTree.lukasiewicz]
  decide

example : ((loopPrimeGraph tau0).dist ⟨tau0.dfsEquiv tau0A⟩
    ⟨tau0.dfsEquiv tau0B⟩ : ℤ) ≤
      (tau0.height tau0B : ℤ) - tau0.height tau0A +
        tau0.lukasiewicz tau0B - tau0.lukasiewicz tau0A := by
  have h := dist_loopPrime_le_of_prefix tau0 tau0A tau0B tau0A_prefix_tau0B
  rw [tau0_dist_two_four] at h ⊢
  norm_num [tau0A, tau0B, tau0, PlaneTree.height, PlaneTree.dfsEquiv_apply_val,
    PlaneTree.lukasiewicz] at h ⊢
  exact h

example (τ : PlaneTree) {p q : Fin τ.size} (hpq : p ≤ q) {a b : ℤ}
    (hW : ∀ r ∈ Set.Icc (p : ℕ) q, ∀ s ∈ Set.Icc (p : ℕ) q,
      |τ.lukasiewicz r - τ.lukasiewicz s| ≤ a)
    (hH : ∀ r ∈ Set.Icc p q, ∀ s ∈ Set.Icc p q,
      |(τ.height r : ℤ) - τ.height s| ≤ b) :
    ((loopPrimeGraph τ).dist ⟨τ.dfsEquiv p⟩ ⟨τ.dfsEquiv q⟩ : ℤ) ≤
      2 * a + 2 * b + τ.maxDegree :=
  dist_loopPrime_le_window τ hpq hW hH

example (τ : PlaneTree) {p q : Fin τ.size} (hpq : p ≤ q) {a b : ℤ}
    (hW : ∀ r ∈ Set.Icc (p : ℕ) q, ∀ s ∈ Set.Icc (p : ℕ) q,
      |τ.lukasiewicz r - τ.lukasiewicz s| ≤ a)
    (hH : ∀ r ∈ Set.Icc p q, ∀ s ∈ Set.Icc p q,
      |(τ.height r : ℤ) - τ.height s| ≤ b) :
    |(loopHeight τ p : ℤ) - loopHeight τ q| ≤ 2 * a + 2 * b + τ.maxDegree :=
  abs_loopHeight_sub_le_window τ hpq hW hH


private def tau0P : Fin tau0.size := ⟨1, by decide⟩

private def tau0Q : Fin tau0.size := ⟨4, by decide⟩

private theorem tau0_window_walk : ∀ r ∈ Set.Icc (tau0P : ℕ) tau0Q,
    ∀ s ∈ Set.Icc (tau0P : ℕ) tau0Q,
      |tau0.lukasiewicz r - tau0.lukasiewicz s| ≤ 2 := by
  intro r hr s hs
  simp only [Set.mem_Icc, tau0P, tau0Q] at hr hs
  have hr1 : 1 ≤ r := hr.1
  have hr4 : r ≤ 4 := hr.2
  have hs1 : 1 ≤ s := hs.1
  have hs4 : s ≤ 4 := hs.2
  interval_cases r <;> interval_cases s <;>
    norm_num [tau0, PlaneTree.lukasiewicz] <;> decide

private theorem tau0_window_height : ∀ r ∈ Set.Icc tau0P tau0Q,
    ∀ s ∈ Set.Icc tau0P tau0Q, |(tau0.height r : ℤ) - tau0.height s| ≤ 1 := by
  intro r hr s hs
  fin_cases r <;> fin_cases s
  all_goals norm_num [tau0P, tau0Q, tau0, PlaneTree.height, PlaneTree.dfsEquiv_apply_val] at *

private theorem tau0_ancestor_window_walk : ∀ r ∈ Set.Icc (tau0A : ℕ) tau0B,
    ∀ s ∈ Set.Icc (tau0A : ℕ) tau0B, |tau0.lukasiewicz r - tau0.lukasiewicz s| ≤ 2 := by
  intro r hr s hs
  apply tau0_window_walk r ?_ s ?_
  · exact Set.mem_Icc.mpr ⟨(show (tau0P : ℕ) ≤ tau0A by decide).trans hr.1,
      hr.2.trans (show (tau0B : ℕ) ≤ tau0Q by decide)⟩
  · exact Set.mem_Icc.mpr ⟨(show (tau0P : ℕ) ≤ tau0A by decide).trans hs.1,
      hs.2.trans (show (tau0B : ℕ) ≤ tau0Q by decide)⟩

private theorem tau0_ancestor_window_height : ∀ r ∈ Set.Icc tau0A tau0B,
    ∀ s ∈ Set.Icc tau0A tau0B, |(tau0.height r : ℤ) - tau0.height s| ≤ 1 := by
  intro r hr s hs
  apply tau0_window_height r ?_ s ?_
  · exact Set.mem_Icc.mpr ⟨(show tau0P ≤ tau0A by decide).trans hr.1,
      hr.2.trans (show tau0B ≤ tau0Q by decide)⟩
  · exact Set.mem_Icc.mpr ⟨(show tau0P ≤ tau0A by decide).trans hs.1,
      hs.2.trans (show tau0B ≤ tau0Q by decide)⟩

example : ((loopPrimeGraph tau0).dist ⟨tau0.dfsEquiv tau0A⟩
    ⟨tau0.dfsEquiv tau0B⟩ : ℤ) ≤ 9 := by
  have h := dist_loopPrime_le_window tau0 (p := tau0A) (q := tau0B)
    (by decide) tau0_ancestor_window_walk tau0_ancestor_window_height
  have hdeg : tau0.maxDegree = 3 := by decide
  norm_num [hdeg] at h ⊢
  exact h

example : ((loopPrimeGraph tau0).dist ⟨tau0.dfsEquiv tau0P⟩
    ⟨tau0.dfsEquiv tau0Q⟩ : ℤ) ≤ 9 := by
  have h := dist_loopPrime_le_window tau0 (p := tau0P) (q := tau0Q)
    (by decide) tau0_window_walk tau0_window_height
  have hdeg : tau0.maxDegree = 3 := by decide
  norm_num [hdeg] at h ⊢
  exact h

example : |(loopHeight tau0 tau0P : ℤ) - loopHeight tau0 tau0Q| ≤ 9 := by
  have h := abs_loopHeight_sub_le_window tau0 (p := tau0P) (q := tau0Q)
    (by decide) tau0_window_walk tau0_window_height
  have hdeg : tau0.maxDegree = 3 := by decide
  norm_num [hdeg] at h ⊢
  exact h

private def unaryP : Fin unary3.size := ⟨0, by decide⟩

private def unaryQ : Fin unary3.size := ⟨3, by decide⟩

private theorem unary_window_walk : ∀ r ∈ Set.Icc (unaryP : ℕ) unaryQ,
    ∀ s ∈ Set.Icc (unaryP : ℕ) unaryQ,
      |unary3.lukasiewicz r - unary3.lukasiewicz s| ≤ 0 := by
  intro r hr s hs
  simp only [Set.mem_Icc, unaryP, unaryQ] at hr hs
  have hr0 : 0 ≤ r := hr.1
  have hr3 : r ≤ 3 := hr.2
  have hs0 : 0 ≤ s := hs.1
  have hs3 : s ≤ 3 := hs.2
  interval_cases r <;> interval_cases s <;>
    norm_num [unary3, PlaneTree.lukasiewicz]

private theorem unary_window_height : ∀ r ∈ Set.Icc unaryP unaryQ,
    ∀ s ∈ Set.Icc unaryP unaryQ, |(unary3.height r : ℤ) - unary3.height s| ≤ 3 := by
  intro r hr s hs
  fin_cases r <;> fin_cases s
  all_goals norm_num [unaryP, unaryQ, unary3, PlaneTree.height, PlaneTree.dfsEquiv_apply_val] at *

example : ((loopPrimeGraph unary3).dist ⟨unary3.dfsEquiv unaryP⟩
    ⟨unary3.dfsEquiv unaryQ⟩ : ℤ) ≤ 7 := by
  have h := dist_loopPrime_le_window unary3 (p := unaryP) (q := unaryQ)
    (by decide) unary_window_walk unary_window_height
  have hdeg : unary3.maxDegree = 1 := by decide
  norm_num [hdeg] at h ⊢
  exact h

example : |(loopHeight unary3 unaryP : ℤ) - loopHeight unary3 unaryQ| ≤ 7 := by
  have h := abs_loopHeight_sub_le_window unary3 (p := unaryP) (q := unaryQ)
    (by decide) unary_window_walk unary_window_height
  have hdeg : unary3.maxDegree = 1 := by decide
  norm_num [hdeg] at h ⊢
  exact h


example : loopHeight tau0 tau0B = loopHeight tau0 tau0A +
    (loopPrimeGraph tau0).dist ⟨tau0.dfsEquiv tau0A⟩ ⟨tau0.dfsEquiv tau0B⟩ := by
  apply loopHeight_eq_add_dist_of_prefix tau0 tau0A tau0B
  norm_num [tau0A, tau0B, tau0, PlaneTree.dfsEquiv_apply_val]

private def towerP : Fin (tower 4).size := ⟨0, by decide⟩

private def towerQ : Fin (tower 4).size := ⟨16, by decide⟩

private theorem tower_walk_bounds : ∀ r ∈ Set.Icc (towerP : ℕ) towerQ,
    0 ≤ (tower 4).lukasiewicz r ∧ (tower 4).lukasiewicz r ≤ 15 := by
  intro r hr
  simp only [Set.mem_Icc, towerP, towerQ] at hr
  have hr16 : r ≤ 16 := hr.2
  interval_cases r <;> norm_num [tower, PlaneTree.lukasiewicz] <;> decide

private theorem tower_height_bounds : ∀ r ∈ Set.Icc towerP towerQ,
    0 ≤ ((tower 4).height r : ℤ) ∧ ((tower 4).height r : ℤ) ≤ 4 := by
  intro r hr
  fin_cases r
  all_goals norm_num [towerP, towerQ, tower, PlaneTree.height,
    PlaneTree.dfsEquiv_apply_val] at *

private theorem tower_window_walk : ∀ r ∈ Set.Icc (towerP : ℕ) towerQ,
    ∀ s ∈ Set.Icc (towerP : ℕ) towerQ,
      |(tower 4).lukasiewicz r - (tower 4).lukasiewicz s| ≤ 15 := by
  intro r hr s hs
  obtain ⟨hr0, hr15⟩ := tower_walk_bounds r hr
  obtain ⟨hs0, hs15⟩ := tower_walk_bounds s hs
  rw [abs_le]
  omega

private theorem tower_window_height : ∀ r ∈ Set.Icc towerP towerQ,
    ∀ s ∈ Set.Icc towerP towerQ,
      |((tower 4).height r : ℤ) - (tower 4).height s| ≤ 4 := by
  intro r hr s hs
  obtain ⟨hr0, hr4⟩ := tower_height_bounds r hr
  obtain ⟨hs0, hs4⟩ := tower_height_bounds s hs
  rw [abs_le]
  omega

example : ((loopPrimeGraph (tower 4)).dist ⟨(tower 4).dfsEquiv towerP⟩
    ⟨(tower 4).dfsEquiv towerQ⟩ : ℤ) ≤ 45 := by
  have h := dist_loopPrime_le_window (tower 4) (p := towerP) (q := towerQ)
    (by decide) tower_window_walk tower_window_height
  have hdeg : (tower 4).maxDegree = 7 := by decide
  norm_num [hdeg] at h ⊢
  exact h

example : |(loopHeight (tower 4) towerP : ℤ) - loopHeight (tower 4) towerQ| ≤ 45 := by
  have h := abs_loopHeight_sub_le_window (tower 4) (p := towerP) (q := towerQ)
    (by decide) tower_window_walk tower_window_height
  have hdeg : (tower 4).maxDegree = 7 := by decide
  norm_num [hdeg] at h ⊢
  exact h

end BGW.Looptrees
