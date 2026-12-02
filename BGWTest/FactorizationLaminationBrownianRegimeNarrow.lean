/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.FactorizationBrownianRegime

/-!
# Narrow tests for the [FerayKortchemski2018] Brownian-regime random assembly

The three-quarter-power fixture `K_n = ⌊n^(3/4)⌋₊` and its complementary prefix index
`n - K_n - 1` eventually satisfy the Brownian-regime hypotheses; the main theorem applies to both,
with the diagonal limit `brownianTriangulationLaw.map (fun L => (L, L))`. This file is test
scaffolding, not library API.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology TopologicalSpace
open BGW BGW.Skorokhod
open scoped ENNReal NNReal Topology BGW.Laminations

namespace BGW.Laminations.LongCycleFactorization

open BGW.Combinatorics.NonCrossing
open BGW.Multitype.TwoType

noncomputable section

/-- The three-quarter-power prefix length, using real exponentiation before taking the floor. -/
private noncomputable def factorizationThreeQuarterK (n : ℕ) : ℕ :=
  ⌊(n : ℝ) ^ (3 / 4 : ℝ)⌋₊

/-- The complementary prefix index. Natural subtraction makes this zero at `n = 0, 1`. -/
private def factorizationThreeQuarterComplementK (n : ℕ) : ℕ :=
  n - factorizationThreeQuarterK n - 1

private theorem factorizationThreeQuarterK_lt {n : ℕ} (hn : 2 ≤ n) : factorizationThreeQuarterK n < n := by
  have hm : (1 : ℝ) < n := by exact_mod_cast hn
  apply (Nat.floor_lt (by positivity)).mpr
  simpa only [Real.rpow_one] using
    Real.rpow_lt_rpow_of_exponent_lt hm (show (3 / 4 : ℝ) < 1 by norm_num)

private theorem factorizationThreeQuarter_floor :
    Tendsto (fun n : ℕ => (factorizationThreeQuarterK n : ℝ) / (n : ℝ) ^ (3 / 4 : ℝ)) atTop (𝓝 1) :=
  (tendsto_nat_floor_div_atTop (R := ℝ)).comp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp tendsto_natCast_atTop_atTop)

private theorem factorizationThreeQuarter_density :
    Tendsto (fun n : ℕ => (factorizationThreeQuarterK n : ℝ) / n) atTop (𝓝 0) := by
  have h := factorizationThreeQuarter_floor.mul
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hx : (0 : ℝ) < n := by exact_mod_cast hn
  have he : (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = n := by
    rw [← Real.rpow_add hx]
    norm_num
  have h2 : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx _
  have h3 : 0 < (n : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hx _
  simp only [Function.comp_apply]
  rw [Real.rpow_neg hx.le]
  nth_rewrite 3 [← he]
  field_simp

private theorem factorizationThreeQuarter_sqrt :
    Tendsto (fun n : ℕ => (factorizationThreeQuarterK n : ℝ) / Real.sqrt n) atTop atTop := by
  have h := factorizationThreeQuarter_floor.pos_mul_atTop one_pos
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hx : (0 : ℝ) < n := by exact_mod_cast hn
  have hsplit : (n : ℝ) ^ (3 / 4 : ℝ) = Real.sqrt n * (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]
    norm_num
  have h1 : 0 < Real.sqrt n := Real.sqrt_pos.mpr hx
  have h2 : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx _
  simp only [Function.comp_apply]
  rw [hsplit]
  field_simp

private theorem factorizationThreeQuarter_sqrtComplement :
    Tendsto (fun n : ℕ => ((n - factorizationThreeQuarterK n : ℕ) : ℝ) / Real.sqrt n) atTop atTop := by
  have hg : Tendsto (fun n : ℕ => 1 - (factorizationThreeQuarterK n : ℝ) / n) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub factorizationThreeQuarter_density
    rwa [sub_zero] at h
  have h := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_pos one_pos hg
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hK := factorizationThreeQuarterK_lt hn
  have hx : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [Nat.cast_sub hK.le]
  simp only [Function.comp_apply]
  have hs : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hx.le
  have h1 : 0 < Real.sqrt n := Real.sqrt_pos.mpr hx
  set s := Real.sqrt (n : ℝ)
  rw [← hs]
  field_simp

/-- The three-quarter fixture eventually satisfies the Brownian-regime hypotheses. Zero linear
density is included for this fixture check. -/
private theorem factorizationThreeQuarterK_regime :
    (∀ᶠ n in atTop, factorizationThreeQuarterK n < n) ∧
    Tendsto (fun n => (factorizationThreeQuarterK n : ℝ) / n) atTop (𝓝 0) ∧
    Tendsto (fun n => (factorizationThreeQuarterK n : ℝ) / Real.sqrt n) atTop atTop ∧
    Tendsto (fun n => ((n - factorizationThreeQuarterK n : ℕ) : ℝ) / Real.sqrt n)
      atTop atTop := by
  refine ⟨?_, factorizationThreeQuarter_density, factorizationThreeQuarter_sqrt, factorizationThreeQuarter_sqrtComplement⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact factorizationThreeQuarterK_lt hn

/-- The complementary three-quarter-power index also has both divergent square-root ratios. -/
private theorem factorizationThreeQuarterComplementK_regime :
    (∀ᶠ n in atTop, factorizationThreeQuarterComplementK n < n) ∧
    Tendsto (fun n => (factorizationThreeQuarterComplementK n : ℝ) / Real.sqrt n)
      atTop atTop ∧
    Tendsto (fun n => ((n - factorizationThreeQuarterComplementK n : ℕ) : ℝ) /
      Real.sqrt n) atTop atTop := by
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    unfold factorizationThreeQuarterComplementK
    omega
  · refine tendsto_atTop_mono' atTop ?_
      (tendsto_atTop_add_const_right _ (-1) factorizationThreeQuarter_sqrtComplement)
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hK := factorizationThreeQuarterK_lt hn
    have hsq : (1 : ℝ) ≤ Real.sqrt n := by
      rw [Real.one_le_sqrt]
      exact_mod_cast (show 1 ≤ n by omega)
    have hsq0 : (0 : ℝ) < Real.sqrt n := lt_of_lt_of_le one_pos hsq
    have hcast : (factorizationThreeQuarterComplementK n : ℝ) =
        ((n - factorizationThreeQuarterK n : ℕ) : ℝ) - 1 := by
      unfold factorizationThreeQuarterComplementK
      rw [Nat.cast_sub (show 1 ≤ n - factorizationThreeQuarterK n by omega), Nat.cast_one]
    rw [hcast, sub_div]
    have hinv : 1 / Real.sqrt n ≤ 1 := by
      rw [div_le_one hsq0]
      exact hsq
    linarith
  · refine tendsto_atTop_mono' atTop ?_ factorizationThreeQuarter_sqrt
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hK := factorizationThreeQuarterK_lt hn
    have he : n - factorizationThreeQuarterComplementK n = factorizationThreeQuarterK n + 1 := by
      unfold factorizationThreeQuarterComplementK
      omega
    rw [he]
    gcongr
    exact_mod_cast Nat.le_succ _

example : factorizationThreeQuarterK 0 = 0 := by
  unfold factorizationThreeQuarterK
  rw [Nat.cast_zero, Real.zero_rpow (by norm_num), Nat.floor_zero]

example : factorizationThreeQuarterK 1 = 1 := by
  unfold factorizationThreeQuarterK
  rw [Nat.cast_one, Real.one_rpow, Nat.floor_one]

example : factorizationThreeQuarterK 16 = 8 := by
  have h16 : ((16 : ℕ) : ℝ) = (2 : ℝ) ^ ((4 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    norm_num
  have h : ((16 : ℕ) : ℝ) ^ (3 / 4 : ℝ) = ((8 : ℕ) : ℝ) := by
    rw [h16, ← Real.rpow_mul (by norm_num),
      show ((4 : ℕ) : ℝ) * (3 / 4 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  unfold factorizationThreeQuarterK
  rw [h, Nat.floor_natCast]

example :
    factorizationThreeQuarterK 4 = 2 ∧ factorizationThreeQuarterComplementK 4 = 1 := by
  have hpow : (((4 : ℕ) : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) = 64 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show (3 / 4 : ℝ) * ((4 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have h0 : (0 : ℝ) ≤ ((4 : ℕ) : ℝ) ^ (3 / 4 : ℝ) := by positivity
  have hK : factorizationThreeQuarterK 4 = 2 := by
    unfold factorizationThreeQuarterK
    rw [Nat.floor_eq_iff h0]
    constructor
    · by_contra hlt
      have := pow_lt_pow_left₀ (not_le.mp hlt) h0 (by norm_num : (4 : ℕ) ≠ 0)
      rw [hpow] at this
      norm_num at this
    · by_contra hge
      have := pow_le_pow_left₀ (by norm_num) (not_lt.mp hge) 4
      rw [hpow] at this
      norm_num at this
  refine ⟨hK, ?_⟩
  unfold factorizationThreeQuarterComplementK
  rw [hK]

/-- Consumer application, not a library theorem. -/
example :
    Tendsto (fun n => prefixChordsAndDottedPartitionLaw n (factorizationThreeQuarterK n)) atTop
      (𝓝 (brownianTriangulationLaw.map fun L => (L, L))) := by
  apply tendsto_prefixChordsAndDottedPartitionLaw_brownianRegime
  · exact factorizationThreeQuarterK_regime.1
  · exact factorizationThreeQuarterK_regime.2.2.1
  · exact factorizationThreeQuarterK_regime.2.2.2

/-- Consumer application at the complementary index, not a library theorem. -/
example :
    Tendsto (fun n => prefixChordsAndDottedPartitionLaw n (factorizationThreeQuarterComplementK n)) atTop
      (𝓝 (brownianTriangulationLaw.map fun L => (L, L))) := by
  apply tendsto_prefixChordsAndDottedPartitionLaw_brownianRegime
  · exact factorizationThreeQuarterComplementK_regime.1
  · exact factorizationThreeQuarterComplementK_regime.2.1
  · exact factorizationThreeQuarterComplementK_regime.2.2

end

end BGW.Laminations.LongCycleFactorization
