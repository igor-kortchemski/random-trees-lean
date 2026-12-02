/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Looptrees.LoopHeight
import all BGW.Looptrees.GaussianHeightAuxLaw

/-!
# Discrete window bounds for Gaussian looptree height
-/

noncomputable section

open Set
open BGW.PlaneTree BGW.StableTrees BGW.Skorokhod

namespace BGW.Looptrees

private theorem heightSeq_rescale (τ : PlaneTree) {B : ℕ → ℝ}
    (hb : 0 < B τ.size) (x : ℝ) :
    x = ((τ.size : ℝ) / (B τ.size) ^ 2 * B τ.size) * (B τ.size / τ.size * x) := by
  have hn : (τ.size : ℝ) ≠ 0 := by exact_mod_cast τ.size_pos.ne'
  field_simp [hn, hb.ne']

private theorem heightSeq_bound (τ : PlaneTree) {B : ℕ → ℝ} (hb : 0 < B τ.size)
    {C M δ η : ℝ} (hC : (τ.size : ℝ) / (B τ.size) ^ 2 ≤ C)
    (hM : 0 ≤ M)
    (h : PathBounds M δ η (TailPair.treeHeightPath B τ.size 1 τ.toLocallyFinite))
    {i : ℕ} (hi : i ≤ τ.size) :
    (τ.heightSeq i : ℝ) ≤ C * M * B τ.size := by
  have hv := (le_abs_self _).trans (h.1 (heightNodeTime τ i hi))
  rw [treeHeightPath_heightNodeTime B τ hi] at hv
  calc
    _ = ((τ.size : ℝ) / (B τ.size) ^ 2 * B τ.size) *
          (B τ.size / τ.size * (τ.heightSeq i : ℝ)) := heightSeq_rescale τ hb _
    _ ≤ ((τ.size : ℝ) / (B τ.size) ^ 2 * B τ.size) * M :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ ≤ _ := by
      rw [mul_right_comm _ (B τ.size) M]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hM) hb.le

private theorem heightSeq_window (τ : PlaneTree) {B : ℕ → ℝ} (hb : 0 < B τ.size)
    {C M δ η : ℝ} (hC : (τ.size : ℝ) / (B τ.size) ^ 2 ≤ C) (hη : 0 ≤ η)
    (h : PathBounds M δ η (TailPair.treeHeightPath B τ.size 1 τ.toLocallyFinite))
    {i j : ℕ} (hi : i ≤ τ.size) (hj : j ≤ τ.size)
    (hij : |(i : ℝ) - j| ≤ τ.size * δ) :
    |(τ.heightSeq i : ℝ) - τ.heightSeq j| ≤ C * η * B τ.size := by
  have hn : (0 : ℝ) < τ.size := by exact_mod_cast τ.size_pos
  have hd := h.2 (heightNodeTime τ i hi) (heightNodeTime τ j hj) (by
    rw [heightNodeTime_dist]
    exact (div_le_iff₀ hn).2 (by simpa only [mul_comm δ] using hij))
  rw [treeHeightPath_heightNodeTime B τ hi, treeHeightPath_heightNodeTime B τ hj, ← mul_sub,
    abs_mul, abs_of_pos (div_pos hb hn)] at hd
  calc
    _ = ((τ.size : ℝ) / (B τ.size) ^ 2 * B τ.size) *
        (B τ.size / τ.size * |(τ.heightSeq i : ℝ) - τ.heightSeq j|) :=
      heightSeq_rescale τ hb _
    _ ≤ ((τ.size : ℝ) / (B τ.size) ^ 2 * B τ.size) * η :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ ≤ _ := by
      rw [mul_right_comm _ (B τ.size) η]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hη) hb.le

private theorem lukasiewicz_window (τ : PlaneTree) {b : ℝ} (hb : 0 < b)
    {M δ η : ℝ} (h : PathBounds M δ η (stepPath τ.increments b))
    {i j : ℕ} (hi : i ≤ τ.size) (hj : j ≤ τ.size)
    (hij : |(i : ℝ) - j| ≤ τ.size * δ) :
    |(τ.lukasiewicz i : ℝ) - τ.lukasiewicz j| ≤ η * b := by
  have hn : (0 : ℝ) < τ.size := by exact_mod_cast τ.size_pos
  have hd := h.2 (heightNodeTime τ i hi) (heightNodeTime τ j hj) (by
    rw [heightNodeTime_dist]
    exact (div_le_iff₀ hn).2 (by simpa only [mul_comm δ] using hij))
  rw [stepPath_heightNodeTime τ b hi, stepPath_heightNodeTime τ b hj, ← sub_div, abs_div,
    abs_of_pos hb] at hd
  exact (div_le_iff₀ hb).mp hd

private theorem loopHeight_discrete_window (τ : PlaneTree) {d a b : ℝ}
    (hd : 0 ≤ d) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hW : ∀ i ≤ τ.size, ∀ j ≤ τ.size, |(i : ℝ) - j| ≤ d →
      |(τ.lukasiewicz i : ℝ) - τ.lukasiewicz j| ≤ a)
    (hH : ∀ i ≤ τ.size, ∀ j ≤ τ.size, |(i : ℝ) - j| ≤ d →
      |(τ.heightSeq i : ℝ) - τ.heightSeq j| ≤ b)
    {i j : ℕ} (hij : |(i : ℝ) - j| ≤ d) :
    |(loopHeight τ i : ℝ) - loopHeight τ j| ≤ 2 * a + 2 * b + τ.maxDegree := by
  have hclip (k : ℕ) : loopHeight τ (min k τ.size) = loopHeight τ k := by
    rcases le_total k τ.size with hk | hk
    · rw [min_eq_left hk]
    · rw [min_eq_right hk, loopHeight_of_size_le le_rfl, loopHeight_of_size_le hk]
  rw [← hclip i, ← hclip j]
  have hwindow : |((min i τ.size : ℕ) : ℝ) - (min j τ.size : ℕ)| ≤ d := by
    push_cast
    exact (abs_min_sub_min_le_max (i : ℝ) τ.size j τ.size).trans
      (max_le hij (by simpa using hd))
  clear hij hclip
  generalize hei : min i τ.size = p at hwindow ⊢
  generalize hej : min j τ.size = q at hwindow ⊢
  have hp : p ≤ τ.size := hei ▸ min_le_right i _
  have hq : q ≤ τ.size := hej ▸ min_le_right j _
  clear hei hej i j
  wlog hpq : p ≤ q generalizing p q
  · rw [abs_sub_comm]
    exact this q p (by rwa [abs_sub_comm]) hq hp (by omega)
  by_cases hq' : q < τ.size
  · let u : Fin τ.size := ⟨p, hpq.trans_lt hq'⟩
    let v : Fin τ.size := ⟨q, hq'⟩
    have hgap {r s : ℕ} (hr : r ∈ Icc p q) (hs : s ∈ Icc p q) :
        |(r : ℝ) - s| ≤ d := by
      have h1 : (p : ℝ) ≤ r := by exact_mod_cast hr.1
      have h2 : (r : ℝ) ≤ q := by exact_mod_cast hr.2
      have h3 : (p : ℝ) ≤ s := by exact_mod_cast hs.1
      have h4 : (s : ℝ) ≤ q := by exact_mod_cast hs.2
      rw [abs_le] at hwindow ⊢
      constructor <;> linarith [hwindow.1]
    have hw r (hr : r ∈ Icc (u : ℕ) v) s (hs : s ∈ Icc (u : ℕ) v) :
        |τ.lukasiewicz r - τ.lukasiewicz s| ≤ ⌊a⌋ := by
      apply Int.le_floor.mpr
      push_cast
      exact hW r (hr.2.trans hq) s (hs.2.trans hq) (hgap hr hs)
    have hh (r : Fin τ.size) (hr : r ∈ Icc u v) (s : Fin τ.size) (hs : s ∈ Icc u v) :
        |(τ.height r : ℤ) - τ.height s| ≤ ⌊b⌋ := by
      apply Int.le_floor.mpr
      push_cast
      rw [← heightSeq_of_lt τ r.isLt, ← heightSeq_of_lt τ s.isLt]
      exact hH r r.isLt.le s s.isLt.le (hgap hr hs)
    have hest := abs_loopHeight_sub_le_window τ (p := u) (q := v) hpq hw hh
    have he : |(loopHeight τ p : ℝ) - loopHeight τ q| ≤
        2 * (⌊a⌋ : ℝ) + 2 * (⌊b⌋ : ℝ) + τ.maxDegree := by exact_mod_cast hest
    linarith [Int.floor_le a, Int.floor_le b]
  · have he : q = τ.size := le_antisymm hq (le_of_not_gt hq')
    subst q
    rw [loopHeight_of_size_le le_rfl, Nat.cast_zero, sub_zero,
      abs_of_nonneg (Nat.cast_nonneg _)]
    by_cases hp' : p < τ.size
    · have hw := hW p hp τ.size le_rfl hwindow
      have hh := hH p hp τ.size le_rfl hwindow
      have hlast : τ.lukasiewicz τ.size = -1 := by
        rw [PlaneTree.lukasiewicz, ← length_increments, List.take_length, sum_increments]
      rw [hlast, Int.cast_neg, Int.cast_one] at hw
      rw [heightSeq_of_le τ le_rfl, heightSeq_of_lt τ hp'] at hh
      have ht : (loopHeight τ p : ℝ) ≤ (τ.height ⟨p, hp'⟩ : ℝ) + τ.lukasiewicz p := by
        exact_mod_cast loopHeight_le_height_add_lukasiewicz τ ⟨p, hp'⟩
      have hdeg : (0 : ℝ) ≤ τ.maxDegree := Nat.cast_nonneg _
      push_cast at hh
      linarith [le_abs_self ((τ.height ⟨p, hp'⟩ : ℝ) - 0),
        le_abs_self ((τ.lukasiewicz p : ℝ) - -1)]
    · rw [loopHeight_of_size_le (le_of_not_gt hp'), Nat.cast_zero]
      positivity

private theorem abs_interpolate_le {u x y R : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hx : |x| ≤ R) (hy : |y| ≤ R) : |(1 - u) * x + u * y| ≤ R := by
  calc
    _ ≤ |(1 - u) * x| + |u * y| := abs_add_le _ _
    _ = (1 - u) * |x| + u * |y| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hu'), abs_of_nonneg hu]
    _ ≤ (1 - u) * R + u * R := add_le_add
      (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hu'))
      (mul_le_mul_of_nonneg_left hy hu)
    _ = R := by ring

private theorem abs_interpolation_sub_le (a : ℕ → ℝ) {u v R : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : ∀ i j : ℕ, |(i : ℝ) - j| ≤ |u - v| + 2 → |a i - a j| ≤ R) :
    |((1 - (u - ⌊u⌋₊)) * a ⌊u⌋₊ + (u - ⌊u⌋₊) * a (⌊u⌋₊ + 1)) -
      ((1 - (v - ⌊v⌋₊)) * a ⌊v⌋₊ + (v - ⌊v⌋₊) * a (⌊v⌋₊ + 1))| ≤ R := by
  have hul := Nat.floor_le hu
  have huh := Nat.lt_floor_add_one u
  have hvl := Nat.floor_le hv
  have hvh := Nat.lt_floor_add_one v
  have hpair (i j : ℕ) (hi : |(i : ℝ) - u| ≤ 1) (hj : |(j : ℝ) - v| ≤ 1) :
      |a i - a j| ≤ R := by
    apply h
    rw [abs_le] at hi hj ⊢
    constructor <;> linarith [le_abs_self (u - v), neg_abs_le (u - v)]
  have hfloor (i : ℕ) (hi : |(i : ℝ) - u| ≤ 1) :
      |a i - ((1 - (v - ⌊v⌋₊)) * a ⌊v⌋₊ +
        (v - ⌊v⌋₊) * a (⌊v⌋₊ + 1))| ≤ R := by
    rw [show a i -
        ((1 - (v - ⌊v⌋₊)) * a ⌊v⌋₊ +
          (v - ⌊v⌋₊) * a (⌊v⌋₊ + 1)) =
      (1 - (v - ⌊v⌋₊)) * (a i - a ⌊v⌋₊) +
        (v - ⌊v⌋₊) * (a i - a (⌊v⌋₊ + 1)) by ring]
    apply abs_interpolate_le (sub_nonneg.mpr hvl) (by linarith)
    · apply hpair i _ hi
      rw [abs_le]
      constructor <;> linarith
    · apply hpair i _ hi
      rw [abs_le, Nat.cast_add, Nat.cast_one]
      constructor <;> linarith
  let y := (1 - (v - ⌊v⌋₊)) * a ⌊v⌋₊ + (v - ⌊v⌋₊) * a (⌊v⌋₊ + 1)
  change |(1 - (u - ⌊u⌋₊)) * a ⌊u⌋₊ + (u - ⌊u⌋₊) * a (⌊u⌋₊ + 1) - y| ≤ R
  rw [show (1 - (u - ⌊u⌋₊)) * a ⌊u⌋₊ + (u - ⌊u⌋₊) * a (⌊u⌋₊ + 1) - y =
    (1 - (u - ⌊u⌋₊)) * (a ⌊u⌋₊ - y) +
      (u - ⌊u⌋₊) * (a (⌊u⌋₊ + 1) - y) by ring]
  apply abs_interpolate_le (sub_nonneg.mpr hul) (by linarith)
  · apply hfloor
    rw [abs_le]
    constructor <;> linarith
  · apply hfloor
    rw [abs_le, Nat.cast_add, Nat.cast_one]
    constructor <;> linarith

end BGW.Looptrees
