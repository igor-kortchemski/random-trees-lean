/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Multitype.TwoType.BorelOffspringRows
import BGW.Multitype.TwoType.BorelOffspringRowsAuxLimits

/-! Private exact scale and elementary asymptotic calculations for zero-density
[FerayKortchemski2018] rows. -/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace BGW.Multitype.TwoType.LongCycleFactorization

open Asymptotics

private theorem zeroDensity_K_top (m K : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt (m n : ℝ)) atTop atTop) :
    Tendsto K atTop atTop := by
  have hmR : Tendsto (fun n => (m n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm
  have hsm := Real.tendsto_sqrt_atTop.comp hmR
  rw [← tendsto_natCast_atTop_iff (R := ℝ)]
  apply (hsqrt.atTop_mul_atTop₀ hsm).congr'
  filter_upwards [hmR.eventually_gt_atTop 0] with n hn
  have hs : Real.sqrt (m n : ℝ) ≠ 0 := by positivity
  exact div_mul_cancel₀ _ hs

private theorem zeroDensity_count_data (m K : ℕ → ℕ) (hKm : ∀ n, K n < m n)
    (hm : Tendsto m atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / (m n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => ((m n - K n : ℕ) : ℝ) / (m n : ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun n => ((K n + 1 : ℕ) : ℝ) / (m n : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun n => (((m n - K n : ℕ) : ℝ) + ((K n + 1 : ℕ) : ℝ)) /
      (m n : ℝ)) atTop (𝓝 1) := by
  obtain ⟨hN, hA⟩ := tendsto_countRatios m K hKm hm hratio
  refine ⟨by simpa using hN, by simpa using hA, ?_⟩
  have h := hN.add hA
  norm_num at h
  apply h.congr'
  filter_upwards with n
  push_cast
  ring

private theorem zeroDensity_AK_data (m K : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt (m n : ℝ)) atTop atTop) :
    Tendsto (fun n => ((K n + 1 : ℕ) : ℝ) / (K n : ℝ)) atTop (𝓝 1) := by
  have hKR := (tendsto_natCast_atTop_iff (R := ℝ)).mpr (zeroDensity_K_top m K hm hsqrt)
  have h := (tendsto_const_nhds (x := (1 : ℝ))).add
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hKR)
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [hKR.eventually_gt_atTop (0 : ℝ)] with n hn
  have hk : (0 : ℝ) < K n := by exact_mod_cast hn
  change (1 : ℝ) + 1 / (K n : ℝ) = ((K n + 1 : ℕ) : ℝ) / (K n : ℝ)
  push_cast
  rw [add_div, div_self hk.ne']


private theorem variance_even_exact {m K : ℕ} (hKm : K < m) :
    variance (parameter (m - K) (K + 1) .even) = ((K + 1 : ℕ) : ℝ) *
      (((m - K : ℕ) : ℝ) + ((K + 1 : ℕ) : ℝ)) ^ 2 / ((m - K : ℕ) : ℝ) ^ 3 := by
  have hN : 0 < m - K := by omega
  have hA : 0 < K + 1 := by omega
  have hn : (0 : ℝ) < ((m - K : ℕ) : ℝ) := by exact_mod_cast hN
  have ha : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by exact_mod_cast hA
  rw [variance_eq (parameter_lt_one hN hA .even)]
  simp only [parameter, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add, Nat.cast_add,
    Nat.cast_one]
  norm_num [Nat.cast_add, Nat.cast_one]
  field_simp [hn.ne', ha.ne', (add_pos hn ha).ne'] ; ring

private theorem variance_odd_exact {m K : ℕ} (hKm : K < m) :
    variance (parameter (m - K) (K + 1) .odd) = ((m - K : ℕ) : ℝ) *
      (((m - K : ℕ) : ℝ) + ((K + 1 : ℕ) : ℝ)) ^ 2 / ((K + 1 : ℕ) : ℝ) ^ 3 := by
  have hN : 0 < m - K := by omega
  have hA : 0 < K + 1 := by omega
  have hn : (0 : ℝ) < ((m - K : ℕ) : ℝ) := by exact_mod_cast hN
  have ha : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by exact_mod_cast hA
  rw [variance_eq (parameter_lt_one hN hA .odd)]
  simp only [parameter, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add, Nat.cast_add,
    Nat.cast_one]
  norm_num [Nat.cast_add, Nat.cast_one]
  field_simp [hn.ne', ha.ne', (add_pos hn ha).ne'] ; ring

private theorem zeroDensity_even_variance_ratio (m K : ℕ → ℕ) (hKm : ∀ n, K n < m n)
    (hm : Tendsto m atTop atTop)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt (m n : ℝ)) atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / (m n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => variance (parameter (m n - K n) (K n + 1) .even) /
      ((K n : ℝ) / (m n : ℝ))) atTop (𝓝 1) := by
  obtain ⟨hN, -, hm1⟩ := zeroDensity_count_data m K hKm hm hratio
  have hAK := zeroDensity_AK_data m K hm hsqrt
  have hmN : Tendsto (fun n => (m n : ℝ) / ((m n - K n : ℕ) : ℝ)) atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using hN.inv₀ one_ne_zero
  have h := hAK.mul ((hm1.pow 2).mul (hmN.pow 3))
  norm_num at h
  apply h.congr'
  filter_upwards [(zeroDensity_K_top m K hm hsqrt).eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop.comp hm).eventually_gt_atTop (0 : ℝ)] with n hkn hmn
  have hN : 0 < m n - K n := Nat.sub_pos_of_lt (hKm n)
  have hA : 0 < K n + 1 := by omega
  have hk : (0 : ℝ) < K n := by exact_mod_cast hkn
  have hm' : (0 : ℝ) < m n := hmn
  have hn : (0 : ℝ) < ((m n - K n : ℕ) : ℝ) := by exact_mod_cast hN
  have ha : (0 : ℝ) < ((K n + 1 : ℕ) : ℝ) := by exact_mod_cast hA
  rw [variance_even_exact (hKm n)]
  norm_num [Nat.cast_add, Nat.cast_one]
  field_simp [hk.ne', hm'.ne', hn.ne', ha.ne']

private theorem zeroDensity_odd_variance_ratio (m K : ℕ → ℕ) (hKm : ∀ n, K n < m n)
    (hm : Tendsto m atTop atTop)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt (m n : ℝ)) atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / (m n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => variance (parameter (m n - K n) (K n + 1) .odd) /
      (((m n : ℝ) / (K n : ℝ)) ^ 3)) atTop (𝓝 1) := by
  obtain ⟨hN, -, hm1⟩ := zeroDensity_count_data m K hKm hm hratio
  have hKA : Tendsto (fun n => (K n : ℝ) / ((K n + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using (zeroDensity_AK_data m K hm hsqrt).inv₀ one_ne_zero
  have h := hN.mul ((hm1.pow 2).mul (hKA.pow 3))
  norm_num at h
  apply h.congr'
  filter_upwards [(zeroDensity_K_top m K hm hsqrt).eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop.comp hm).eventually_gt_atTop (0 : ℝ)] with n hkn hmn
  have hN : 0 < m n - K n := Nat.sub_pos_of_lt (hKm n)
  have hA : 0 < K n + 1 := by omega
  have hk : (0 : ℝ) < K n := by exact_mod_cast hkn
  have hm' : (0 : ℝ) < m n := hmn
  have hn : (0 : ℝ) < ((m n - K n : ℕ) : ℝ) := by exact_mod_cast hN
  have ha : (0 : ℝ) < ((K n + 1 : ℕ) : ℝ) := by exact_mod_cast hA
  rw [variance_odd_exact (hKm n)]
  norm_num [Nat.cast_add, Nat.cast_one]
  field_simp [hk.ne', hm'.ne', hn.ne', ha.ne']

private theorem zeroDensity_recombination (m K : ℕ → ℕ) (hKm : ∀ n, K n < m n)
    (hm : Tendsto m atTop atTop)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt (m n : ℝ)) atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / (m n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => (((m n - K n : ℕ) : ℝ) * Dbullet (m n) (K n) /
      (((K n + 1 : ℕ) : ℝ) * Dcirc (m n) (K n))) ^ 2) atTop (𝓝 0) := by
  obtain ⟨hN, -, -⟩ := zeroDensity_count_data m K hKm hm hratio
  have hAK := zeroDensity_AK_data m K hm hsqrt
  have hKN : Tendsto (fun n => (K n : ℝ) / ((m n - K n : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h := hratio.div hN one_ne_zero
    rw [zero_div] at h
    apply h.congr'
    filter_upwards [(tendsto_natCast_atTop_atTop.comp hm).eventually_gt_atTop (0 : ℝ)]
      with n hmn
    have hnR : (0 : ℝ) < ((m n - K n : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt (hKm n)
    have hn : ((m n - K n : ℕ) : ℝ) ≠ 0 := hnR.ne'
    have hm' : (0 : ℝ) < m n := hmn
    change ((K n : ℝ) / (m n : ℝ)) / (((m n - K n : ℕ) : ℝ) / (m n : ℝ)) =
      (K n : ℝ) / ((m n - K n : ℕ) : ℝ)
    field_simp [hm'.ne', hn]
  have hsq := (hAK.pow 2).mul hKN
  rw [mul_zero] at hsq
  have hQ : Tendsto (fun n => ((K n + 1 : ℕ) : ℝ) ^ 2 /
      ((K n : ℝ) * ((m n - K n : ℕ) : ℝ))) atTop (𝓝 0) := by
    apply hsq.congr'
    filter_upwards [(zeroDensity_K_top m K hm hsqrt).eventually_gt_atTop 0] with n hkn
    have hk : (0 : ℝ) < K n := by exact_mod_cast hkn
    have hn : (0 : ℝ) < ((m n - K n : ℕ) : ℝ) := by
      exact_mod_cast (Nat.sub_pos_of_lt (hKm n))
    field_simp [hk.ne', hn.ne']
  apply hQ.congr'
  filter_upwards [(zeroDensity_K_top m K hm hsqrt).eventually_gt_atTop 0] with n hkn
  exact (recombination_sq (hKm n) hkn).symm

private theorem zero_tendsto_of_sq {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (h : Tendsto (fun n => (f n) ^ 2) atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  have hs := (Real.continuous_sqrt.tendsto 0).comp h
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (hf _)] using hs

private theorem zeroDensity_scale_limits (m K : ℕ → ℕ) (hKm : ∀ n, K n < m n)
    (hm : Tendsto m atTop atTop)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt (m n : ℝ)) atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / (m n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => ((m n - K n : ℕ) : ℝ) * Dbullet (m n) (K n) /
      (((K n + 1 : ℕ) : ℝ) * Dcirc (m n) (K n))) atTop (𝓝 0) ∧
    Tendsto (fun n => Real.sqrt (1 + (((m n - K n : ℕ) : ℝ) * Dbullet (m n) (K n) /
      (((K n + 1 : ℕ) : ℝ) * Dcirc (m n) (K n))) ^ 2)) atTop (𝓝 1) ∧
    Tendsto (fun n => Dbullet (m n) (K n) / (K n : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun n => Dcirc (m n) (K n)) atTop atTop := by
  have hmR : Tendsto (fun n => (m n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm
  have hK := zeroDensity_K_top m K hm hsqrt
  have hKR := (tendsto_natCast_atTop_iff (R := ℝ)).mpr hK
  have hrhosq := zeroDensity_recombination m K hKm hm hsqrt hratio
  have hrho : Tendsto (fun n => ((m n - K n : ℕ) : ℝ) * Dbullet (m n) (K n) /
      (((K n + 1 : ℕ) : ℝ) * Dcirc (m n) (K n))) atTop ( 𝓝 0) :=
    zero_tendsto_of_sq (fun n => by unfold Dbullet Dcirc; positivity) hrhosq
  refine ⟨hrho, ?_, ?_, ?_⟩
  · have hadd : Tendsto (fun n => 1 + (((m n - K n : ℕ) : ℝ) * Dbullet (m n) (K n) /
        (((K n + 1 : ℕ) : ℝ) * Dcirc (m n) (K n))) ^ 2) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hrhosq
    have h := (Real.continuous_sqrt.tendsto 1).comp hadd
    simpa only [Function.comp_def, Real.sqrt_one] using h
  · apply zero_tendsto_of_sq (fun n => div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _))
    have hb := zeroDensity_even_variance_ratio m K hKm hm hsqrt hratio
    obtain ⟨hN, -, -⟩ := zeroDensity_count_data m K hKm hm hratio
    have hbK := hb.mul hN
    rw [mul_one] at hbK
    have hK0 : Tendsto (fun n => (1 : ℝ) / (K n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hKR
    have h := hbK.mul hK0
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [hK.eventually_gt_atTop 0, hmR.eventually_gt_atTop 0] with n hkn hmn
    have hk : (0 : ℝ) < K n := by exact_mod_cast hkn
    have hn : (0 : ℝ) < ((m n - K n : ℕ) : ℝ) := by
      exact_mod_cast (Nat.sub_pos_of_lt (hKm n))
    have hvar : 0 ≤ variance (parameter (m n - K n) (K n + 1) .even) := by
      rw [variance_even_exact (hKm n)]
      positivity
    change variance (parameter (m n - K n) (K n + 1) .even) / ((K n : ℝ) / (m n : ℝ)) *
      (((m n - K n : ℕ) : ℝ) / (m n : ℝ)) * (1 / (K n : ℝ)) =
        (Real.sqrt (variance (parameter (m n - K n) (K n + 1) .even) *
          ((m n - K n : ℕ) : ℝ)) / (K n : ℝ)) ^ 2
    rw [div_pow, Real.sq_sqrt (mul_nonneg hvar (Nat.cast_nonneg _)),
      variance_even_exact (hKm n)]
    norm_num [Nat.cast_add, Nat.cast_one]
    field_simp [hk.ne', hmn.ne', hn.ne']
  · have hratio' : Tendsto (fun n => (K n : ℝ) / (m n : ℝ)) atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨hratio, ?_⟩
      filter_upwards [hK.eventually_gt_atTop 0, hmR.eventually_gt_atTop 0] with n hkn hmn
      exact div_pos (by exact_mod_cast hkn) hmn
    have hMK : Tendsto (fun n => (m n : ℝ) / (K n : ℝ)) atTop atTop := by
      apply hratio'.inv_tendsto_nhdsGT_zero.congr'
      filter_upwards [hK.eventually_gt_atTop 0, hmR.eventually_gt_atTop 0] with n hkn hmn
      have hk : (0 : ℝ) < K n := by exact_mod_cast hkn
      change ((K n : ℝ) / (m n : ℝ))⁻¹ = (m n : ℝ) / (K n : ℝ)
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev, inv_inv]
    have hbase := ((tendsto_pow_atTop (α := ℝ) (by norm_num : (3 : ℕ) ≠ 0)).comp hMK)
      |>.atTop_mul_atTop₀ hKR
    have hvar := zeroDensity_odd_variance_ratio m K hKm hm hsqrt hratio
    have hsq : Tendsto (fun n => variance (parameter (m n - K n) (K n + 1) .odd) *
        (K n : ℝ)) atTop atTop := by
      apply (hvar.pos_mul_atTop one_pos hbase).congr'
      filter_upwards [hK.eventually_gt_atTop 0, hmR.eventually_gt_atTop (0 : ℝ)]
        with n hkn hmn
      have hk : (0 : ℝ) < K n := by exact_mod_cast hkn
      change (variance (parameter (m n - K n) (K n + 1) .odd) / ((m n : ℝ) / (K n : ℝ)) ^ 3) *
        (((m n : ℝ) / (K n : ℝ)) ^ 3 * (K n : ℝ)) =
          variance (parameter (m n - K n) (K n + 1) .odd) * (K n : ℝ)
      field_simp [hk.ne', hmn.ne']
    simpa only [Dcirc, Function.comp_def] using Real.tendsto_sqrt_atTop.comp hsq


private theorem zeroDensity_Dcirc_equiv (m K : ℕ → ℕ) (hKm : ∀ n, K n < m n)
    (hm : Tendsto m atTop atTop)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt (m n : ℝ)) atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / (m n : ℝ)) atTop (𝓝 0)) :
    (fun n => Dcirc (m n) (K n)) ~[atTop]
      (fun n => (m n : ℝ) ^ (3 / 2 : ℝ) / (K n : ℝ)) := by
  have hK := zeroDensity_K_top m K hm hsqrt
  have hmR : Tendsto (fun n => (m n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm
  have hvar := zeroDensity_odd_variance_ratio m K hKm hm hsqrt hratio
  have hsq : Tendsto (fun n => (Dcirc (m n) (K n) /
      ((m n : ℝ) ^ (3 / 2 : ℝ) / (K n : ℝ))) ^ 2) atTop (𝓝 1) := by
    apply hvar.congr'
    filter_upwards [hK.eventually_gt_atTop 0, hmR.eventually_gt_atTop 0] with n hkn hmn
    have hk : (0 : ℝ) < K n := by exact_mod_cast hkn
    have hm' : (0 : ℝ) < m n := hmn
    have hrpow : (m n : ℝ) ^ (3 / 2 : ℝ) = (m n : ℝ) * Real.sqrt (m n : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add' hm'.le (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
    calc
      variance (parameter (m n - K n) (K n + 1) .odd) / ((m n : ℝ) / (K n : ℝ)) ^ 3 =
          (variance (parameter (m n - K n) (K n + 1) .odd) * (K n : ℝ)) /
            ((m n : ℝ) ^ 3 / (K n : ℝ) ^ 2) := by
        field_simp [hk.ne']
      _ = (Dcirc (m n) (K n) / ((m n : ℝ) ^ (3 / 2 : ℝ) / (K n : ℝ))) ^ 2 := by
        rw [div_pow, Dcirc_sq (hKm n), variance_odd_exact (hKm n), hrpow]
        have hn : (0 : ℝ) < ((m n - K n : ℕ) : ℝ) := by
          exact_mod_cast (Nat.sub_pos_of_lt (hKm n))
        have ha : (0 : ℝ) < ((K n + 1 : ℕ) : ℝ) := by positivity
        field_simp [hk.ne', hm'.ne', hn.ne', ha.ne', (add_pos hn ha).ne',
          (Real.sqrt_pos.2 hm').ne']
        rw [Real.sq_sqrt (Nat.cast_nonneg _)]
  have hs := (Real.continuous_sqrt.tendsto 1).comp hsq
  rw [Real.sqrt_one] at hs
  apply isEquivalent_of_tendsto_one
  apply hs.congr'
  filter_upwards [hK.eventually_gt_atTop 0, hmR.eventually_gt_atTop 0] with n hkn hmn
  have hk : (0 : ℝ) < K n := by exact_mod_cast hkn
  have hm' : (0 : ℝ) < m n := hmn
  change Real.sqrt ((Dcirc (m n) (K n) /
    ((m n : ℝ) ^ (3 / 2 : ℝ) / (K n : ℝ))) ^ 2) =
      Dcirc (m n) (K n) / ((m n : ℝ) ^ (3 / 2 : ℝ) / (K n : ℝ))
  exact Real.sqrt_sq (by unfold Dcirc; positivity)


private theorem zeroDensity_white_gap (m K : ℕ → ℕ) (hKm : ∀ n, K n < m n)
    (hm : Tendsto m atTop atTop)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt (m n : ℝ)) atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / (m n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => ((K n + 1 : ℕ) : ℝ) *
      (1 - (parameter (m n - K n) (K n + 1) .odd : ℝ))) atTop atTop := by
  let N n := m n - K n
  let A n := K n + 1
  let p n := parameter (N n) (A n) .odd
  have hA n : 0 < A n := Nat.succ_pos _
  have htotal := (zeroDensity_count_data m K hKm hm hratio).2.2
  have hAK := zeroDensity_AK_data m K hm hsqrt
  change Tendsto (fun n => (A n : ℝ) * (1 - (p n : ℝ))) atTop atTop
  have hf : Tendsto (fun n => ((A n : ℝ) / K n) ^ 2 /
      (((N n : ℝ) + A n) / m n)) atTop (𝓝 1) := by
    have h := (hAK.pow 2).div htotal one_ne_zero
    rw [one_pow, div_one] at h
    exact h.congr fun n => rfl
  apply ((hsqrt.atTop_mul_atTop₀ hsqrt).atTop_mul_pos one_pos hf).congr'
  filter_upwards [(zeroDensity_K_top m K hm hsqrt).eventually_gt_atTop 0] with n hn
  have hk : (K n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hm' : (0 : ℝ) < (m n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt (hKm n)
  have hNa : 0 < (N n : ℝ) + A n := by
    have hAr : (0 : ℝ) < (A n : ℝ) := by exact_mod_cast hA n
    positivity
  change (K n : ℝ) / Real.sqrt (m n : ℝ) * ((K n : ℝ) / Real.sqrt (m n : ℝ)) *
      (((A n : ℝ) / K n) ^ 2 / (((N n : ℝ) + A n) / m n)) = _
  rw [← sq, div_pow, Real.sq_sqrt hm'.le]
  simp only [p, parameter, NNReal.coe_div, NNReal.coe_natCast, Nat.cast_add, NNReal.coe_add]
  field_simp [hk, hm'.ne', hNa.ne']
  ring

private theorem zeroDensity_black_scale_top (m K : ℕ → ℕ) (hKm : ∀ n, K n < m n)
    (hm : Tendsto m atTop atTop)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt (m n : ℝ)) atTop atTop) :
    Tendsto (fun n => Dbullet (m n) (K n)) atTop atTop := by
  let N n := m n - K n
  let A n := K n + 1
  have hAtop : Tendsto A atTop atTop :=
    (tendsto_add_atTop_nat 1).comp (zeroDensity_K_top m K hm hsqrt)
  apply tendsto_atTop_mono (f := fun n => Real.sqrt (A n : ℝ)) ?_
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hAtop))
  intro n
  have hNr : (0 : ℝ) < (N n : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt (hKm n)
  have hAr : (0 : ℝ) < (A n : ℝ) := by dsimp [A]; positivity
  change Real.sqrt (A n : ℝ) ≤
    Real.sqrt (variance (parameter (N n) (A n) .even) * (N n : ℝ))
  apply Real.sqrt_le_sqrt
  rw [show variance (parameter (N n) (A n) .even) =
    (A n : ℝ) * ((N n : ℝ) + A n) ^ 2 / (N n : ℝ) ^ 3 from variance_even_exact (hKm n)]
  have hv : (N n : ℝ) ^ 2 ≤ ((N n : ℝ) + A n) ^ 2 :=
    pow_le_pow_left₀ hNr.le (le_add_of_nonneg_right hAr.le) _
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  simpa only [pow_succ, mul_assoc] using
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv hNr.le) hAr.le

end BGW.Multitype.TwoType.LongCycleFactorization
