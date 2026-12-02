/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Geometry.Dimension.CoveringExponent

/-!
# Narrow checks for covering-exponent bounds

This file checks the real and nonnegative-real client forms of the covering-exponent bridge,
together with the empty, finite-set, pair, and unit-interval examples.
-/

@[expose] public section

open scoped ENNReal NNReal Topology

open BGW.Geometry.Dimension

private theorem hasCoveringExponent_Icc_zero_one :
    Metric.HasCoveringExponent (Set.Icc (0 : ℝ) 1) 2 1 := by
  classical
  refine ⟨by simp, fun ε hε_le => ?_⟩
  by_cases hε : ε = 0
  · subst ε
    simp
  have hεpos : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hε)
  have hε_one : (ε : ℝ) ≤ 1 := by
    have h : (ε : ℝ≥0∞) ≤ 1 := by simpa using hε_le
    exact_mod_cast h
  let N : ℕ := ⌊1 / (ε : ℝ)⌋₊
  let C : Finset ℝ := (Finset.range (N + 1)).image fun k : ℕ => (k : ℝ) * (ε : ℝ)
  have hN_le : (N : ℝ) * (ε : ℝ) ≤ 1 := by
    apply (le_div_iff₀ hεpos).mp
    dsimp [N]
    exact Nat.floor_le (by positivity)
  have hC_subset : (C : Set ℝ) ⊆ Set.Icc 0 1 := by
    intro x hx
    simp only [C, Finset.mem_coe, Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    have hkN : k ≤ N := by omega
    constructor
    · positivity
    · calc
        (k : ℝ) * (ε : ℝ) ≤ (N : ℝ) * (ε : ℝ) := by
          gcongr
        _ ≤ 1 := hN_le
  have hC_cover : Metric.IsCover ε (Set.Icc 0 1) (C : Set ℝ) := by
    intro x hx
    let k : ℕ := ⌊x / (ε : ℝ)⌋₊
    have hkN : k ≤ N := by
      apply Nat.floor_le_floor
      exact (div_le_div_iff_of_pos_right hεpos).mpr hx.2
    have hk_left : (k : ℝ) * (ε : ℝ) ≤ x := by
      apply (le_div_iff₀ hεpos).mp
      dsimp [k]
      exact Nat.floor_le (div_nonneg hx.1 hεpos.le)
    have hk_right : x < ((k : ℝ) + 1) * (ε : ℝ) := by
      apply (div_lt_iff₀ hεpos).mp
      dsimp [k]
      exact Nat.lt_floor_add_one _
    refine ⟨(k : ℝ) * (ε : ℝ), ?_, ?_⟩
    · simp only [C, Finset.mem_coe, Finset.mem_image, Finset.mem_range]
      exact ⟨k, by omega, rfl⟩
    · have hdist : |x - (k : ℝ) * (ε : ℝ)| ≤ (ε : ℝ) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hk_left)]
        linarith
      change edist x ((k : ℝ) * (ε : ℝ)) ≤ (ε : ℝ≥0∞)
      simpa only [edist_dist, Real.dist_eq, ENNReal.ofReal_coe_nnreal] using
        ENNReal.ofReal_le_ofReal hdist
  have hcard_real : ((N + 1 : ℕ) : ℝ) ≤ 2 * (ε : ℝ)⁻¹ := by
    have hN : (N : ℝ) ≤ (ε : ℝ)⁻¹ := by
      dsimp [N]
      simpa only [one_div] using Nat.floor_le (show 0 ≤ 1 / (ε : ℝ) by positivity)
    have hone : (1 : ℝ) ≤ (ε : ℝ)⁻¹ := by
      rw [← one_div]
      exact (le_div_iff₀ hεpos).mpr (by simpa using hε_one)
    push_cast
    linarith
  have hcard_nnreal : ((N + 1 : ℕ) : ℝ≥0) ≤ 2 * ε⁻¹ := by
    exact_mod_cast hcard_real
  have hcard : ((N + 1 : ℕ) : ℝ≥0∞) ≤ 2 * (ε : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.coe_inv hε]
    exact_mod_cast hcard_nnreal
  calc
    (Metric.coveringNumber ε (Set.Icc (0 : ℝ) 1) : ℝ≥0∞)
        ≤ ((C : Set ℝ).encard : ℝ≥0∞) := by
          exact_mod_cast hC_cover.coveringNumber_le_encard hC_subset
    _ = (C.card : ℝ≥0∞) := by simp
    _ ≤ ((N + 1 : ℕ) : ℝ≥0∞) := by
      exact_mod_cast (Finset.card_image_le.trans_eq (Finset.card_range (N + 1)))
    _ ≤ 2 * (ε : ℝ≥0∞)⁻¹ := hcard
    _ = 2 * (ε : ℝ≥0∞)⁻¹ ^ (1 : ℝ) := by simp

example : dimH (Set.Icc (0 : ℝ) 1) ≤ 1 := by
  simpa using
    (dimH_le_of_hasCoveringExponent
      (A := Set.Icc (0 : ℝ) 1) (c := 2) (d := 1)
      hasCoveringExponent_Icc_zero_one (by norm_num) (by norm_num))

example : dimH ({(0 : ℝ), 1} : Set ℝ) = 0 :=
  dimH_pair_via_coveringExponent 0 1

example
    {X : Type*} [EMetricSpace X]
    {A : Set X} {c : ℝ≥0∞} {d : ℝ≥0}
    (hA : Metric.HasCoveringExponent A c (d : ℝ))
    (hc : c ≠ ∞) :
    dimH A ≤ (d : ℝ≥0∞) :=
  dimH_le_of_hasCoveringExponent_nnreal hA hc

example {X : Type*} [EMetricSpace X] (d : ℝ) :
    Metric.HasCoveringExponent (∅ : Set X) 0 d :=
  hasCoveringExponent_empty d

example {X : Type*} [EMetricSpace X] {A : Set X}
    (hA : A.Finite) (hdiam : Metric.ediam A < ∞) :
    Metric.HasCoveringExponent A (A.ncard : ℝ≥0∞) 0 :=
  hasCoveringExponent_finite_zero hA hdiam

example {X : Type*} [EMetricSpace X] {A : Set X} {c : ℝ≥0∞}
    (hA : Metric.HasCoveringExponent A c 0) (hc : c ≠ ∞) :
    dimH A = 0 :=
  dimH_eq_zero_of_hasCoveringExponent_zero hA hc
