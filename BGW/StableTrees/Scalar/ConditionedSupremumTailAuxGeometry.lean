/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import Mathlib.Data.List.Rotate
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Range and downward deviations of bridge words

The range changes by at most one under rotation of a word of total sum minus one.
A large range then forces a downward deviation in a prefix or suffix of either half.
See [Kortchemski2017], Theorem 9.
-/

namespace BGW.StableTrees.Scalar

private abbrev prefixLevel (w : List ℤ) (i : ℕ) : ℝ := (w.take i).sum

private abbrev hasDrop (x : ℝ) (w : List ℤ) : Prop :=
  ∃ i ≤ w.length, prefixLevel w i ≤ -x

private abbrev hasRange (x : ℝ) (w : List ℤ) : Prop :=
  ∃ i ≤ w.length, ∃ j ≤ w.length, x ≤ prefixLevel w i - prefixLevel w j

private theorem prefixLevel_append_left (l r : List ℤ) {i : ℕ} (hi : i ≤ l.length) :
    prefixLevel (l ++ r) i = prefixLevel l i := by
  simp only [prefixLevel, List.take_append_of_le_length hi]

private theorem prefixLevel_append_right (l r : List ℤ) (j : ℕ) :
    prefixLevel (l ++ r) (l.length + j) = (l.sum : ℝ) + prefixLevel r j := by
  simp only [prefixLevel, List.take_length_add_append, List.sum_append, Int.cast_add]

private theorem prefixLevel_rotate {w : List ℤ} (hw : w.sum = -1) (i k : ℕ)
    (hk : k ≤ w.length) :
    ∃ j ≤ w.length, ∃ b : ℝ, (b = 0 ∨ b = -1) ∧
      prefixLevel (w.rotate i) k = prefixLevel w j - prefixLevel w (i % w.length) + b := by
  set l := w.take (i % w.length)
  set r := w.drop (i % w.length)
  have hsplit : l ++ r = w := List.take_append_drop _ _
  have hrotate : w.rotate i = r ++ l := List.rotate_eq_drop_append_take_mod
  have hlength : l.length + r.length = w.length := by
    rw [← List.length_append, hsplit]
  have hlv : prefixLevel w (i % w.length) = (l.sum : ℝ) := rfl
  rw [hlv, hrotate]
  by_cases hkr : k ≤ r.length
  · refine ⟨l.length + k, by omega, 0, Or.inl rfl, ?_⟩
    rw [prefixLevel_append_left r l hkr, ← hsplit, prefixLevel_append_right]
    ring
  · refine ⟨k - r.length, by omega, -1, Or.inr rfl, ?_⟩
    have hj : k - r.length ≤ l.length := by omega
    have hk' : r.length + (k - r.length) = k := by omega
    have hsum : l.sum + r.sum = -1 := by
      rw [← List.sum_append, hsplit, hw]
    have hsumR : (l.sum : ℝ) + (r.sum : ℝ) = -1 := by exact_mod_cast hsum
    conv_lhs => rw [← hk', prefixLevel_append_right]
    rw [← hsplit, prefixLevel_append_left _ _ hj]
    linarith

private theorem rotation_hasRange {x : ℝ} {w : List ℤ} (hw : w.sum = -1)
    (H : ∃ i : ℕ, hasRange (x + 1) (w.rotate i)) : hasRange x w := by
  obtain ⟨i, j, hj, k, hk, hle⟩ := H
  rw [List.length_rotate] at hj hk
  obtain ⟨j', hj', b, hb, heqj⟩ := prefixLevel_rotate hw i j hj
  obtain ⟨k', hk', c, hc, heqk⟩ := prefixLevel_rotate hw i k hk
  refine ⟨j', hj', k', hk', ?_⟩
  rw [heqj, heqk] at hle
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> linarith

private theorem exists_rotate_hasRange_iff (x : ℝ) (w : List ℤ) (i : ℕ) :
    (∃ j : ℕ, hasRange x ((w.rotate i).rotate j)) ↔
      ∃ j : ℕ, hasRange x (w.rotate j) := by
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨i + j, by rwa [List.rotate_rotate] at hj⟩
  · rintro ⟨j, hj⟩
    refine ⟨w.length - i % w.length + j, ?_⟩
    have hback : (w.rotate i).rotate (w.length - i % w.length) = w := by
      simpa only [List.length_rotate] using
        (List.rotate_eq_iff.mp (rfl : w.rotate i = w.rotate i)).symm
    rwa [← List.rotate_rotate, hback]

private theorem prefixLevel_lower {x : ℝ} {w : List ℤ} (h : ¬ hasDrop x w) {i : ℕ}
    (hi : i ≤ w.length) : -x < prefixLevel w i :=
  lt_of_not_ge fun hle => h ⟨i, hi, hle⟩

private theorem prefixLevel_upper {x : ℝ} {w : List ℤ} (h : ¬ hasDrop x w.reverse)
    {i : ℕ} (hi : i ≤ w.length) : prefixLevel w i < (w.sum : ℝ) + x := by
  have hrev := prefixLevel_lower h (i := w.length - i) (by simp)
  have heq : prefixLevel w.reverse (w.length - i) = ((w.drop i).sum : ℝ) := by
    rw [prefixLevel, List.take_reverse, Nat.sub_sub_self hi, List.sum_reverse]
  rw [heq] at hrev
  have hsum := congrArg List.sum (List.take_append_drop i w)
  rw [List.sum_append] at hsum
  have hsumR : prefixLevel w i + ((w.drop i).sum : ℝ) = (w.sum : ℝ) := by exact_mod_cast hsum
  linarith

private theorem hasRange_four_blocks {x : ℝ} (l r : List ℤ)
    (hs : (l ++ r).sum = -1) (hrange : hasRange x (l ++ r)) :
    (hasDrop (x / 4) l ∨ hasDrop (x / 4) l.reverse) ∨
      (hasDrop (x / 4) r ∨ hasDrop (x / 4) r.reverse) := by
  by_contra h
  have hl : ¬ hasDrop (x / 4) l := fun hh => h (Or.inl (Or.inl hh))
  have hlr : ¬ hasDrop (x / 4) l.reverse := fun hh => h (Or.inl (Or.inr hh))
  have hr : ¬ hasDrop (x / 4) r := fun hh => h (Or.inr (Or.inl hh))
  have hrr : ¬ hasDrop (x / 4) r.reverse := fun hh => h (Or.inr (Or.inr hh))
  have hsum : (l.sum : ℝ) + (r.sum : ℝ) = -1 := by
    rw [List.sum_append] at hs
    exact_mod_cast hs
  have hl0 := prefixLevel_lower hl (i := l.length) le_rfl
  have hr0 := prefixLevel_lower hr (i := r.length) le_rfl
  simp only [prefixLevel, List.take_length] at hl0 hr0
  obtain ⟨i, hi, j, hj, hij⟩ := hrange
  have bounds (k : ℕ) (hk : k ≤ (l ++ r).length) :
      (- (x / 4) < prefixLevel (l ++ r) k ∧
        prefixLevel (l ++ r) k < (l.sum : ℝ) + x / 4) ∨
      ((l.sum : ℝ) - x / 4 < prefixLevel (l ++ r) k ∧
        prefixLevel (l ++ r) k < -1 + x / 4) := by
    by_cases hkl : k ≤ l.length
    · rw [prefixLevel_append_left l r hkl]
      exact Or.inl ⟨prefixLevel_lower hl hkl, prefixLevel_upper hlr hkl⟩
    · have heq : l.length + (k - l.length) = k := by omega
      have hkr : k - l.length ≤ r.length := by simp only [List.length_append] at hk; omega
      have hlo := prefixLevel_lower hr hkr
      have hup := prefixLevel_upper hrr hkr
      rw [← heq, prefixLevel_append_right]
      exact Or.inr ⟨by linarith, by linarith⟩
  rcases bounds i hi with ⟨hil, hiu⟩ | ⟨hil, hiu⟩ <;>
    rcases bounds j hj with ⟨hjl, hju⟩ | ⟨hjl, hju⟩ <;>
    linarith

end BGW.StableTrees.Scalar
