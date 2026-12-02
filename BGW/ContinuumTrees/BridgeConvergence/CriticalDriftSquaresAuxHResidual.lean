/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.StableTrees.Attraction.Norming
import BGW.StableTrees.Attraction.LaplaceExpansion
import BGW.Analysis.RegularVariation.SlowVariation
import BGW.Analysis.RegularVariation.Bridges

/-!
# Attraction estimates for critical-drift residual squares

The canonical slowly varying norming controls the quadratic centering correction for every
attracting norming. Subsequent residual estimates use the same canonical-tail comparison.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace BGW.Probability.BridgeConvergence.CriticalDriftSquaresH

open BGW.Probability.RandomWalk
open BGW.StableTrees.Attraction
open BGW.StableTrees.Attraction.GaussianBranch
open BGW.Analysis.RegularVariation
open BGW.Analysis.RegularVariation.SlowVariation

private theorem tendsto_nat_truncSecondMoment_div_canonical_sq {ν : Measure ℤ}
    [IsProbabilityMeasure ν] {α : ℝ} (hα : 1 < α ∧ α < 2)
    (hstep : ν {z : ℤ | z < -1} = 0)
    (hT : IsRegVaryAtTop (fun x : ℝ => ν.real {z : ℤ | x < (z : ℝ)}) (-α))
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (n : ℝ) * truncSecondMoment ν (c * norming ν α n) /
      norming ν α n ^ 2) atTop
      (𝓝 (c ^ 2 / (-Real.Gamma (1 - α)) *
        (α / (2 - α) * (1 / c) ^ α))) := by
  let B := norming ν α
  let T : ℝ → ℝ := fun x => ν.real {z : ℤ | x < (z : ℝ)}
  let C := -Real.Gamma (1 - α)
  let η := α / (2 - α)
  have hC : 0 < C := (negGamma_eq hα.1 hα.2).2.2
  have hBpos : ∀ᶠ n : ℕ in atTop, 0 < B n := by
    have hpos := (LaplaceExpansion.tailNorming_tendsto_atTop hα.1 hα.2 hT).eventually_gt_atTop 0
    dsimp [B]
    rw [LaplaceExpansion.norming_eq_tailNorming hstep hα.1 hα.2 hT]
    exact hpos
  have hBtop : Tendsto B atTop atTop := by
    dsimp [B]
    rw [LaplaceExpansion.norming_eq_tailNorming hstep hα.1 hα.2 hT]
    exact LaplaceExpansion.tailNorming_tendsto_atTop hα.1 hα.2 hT
  have hcB : Tendsto (fun n => c * B n) atTop atTop := hBtop.const_mul_atTop hc
  have hK := (MonotoneDensity.truncSecondMoment_div_tendsto ν hstep hα.1 hα.2 hT).comp hcB
  have hTail0 := LaplaceExpansion.canonical_mul_tail_tendsto hα.1 hα.2 hT
    (inv_pos.mpr hc)
  have hTail : Tendsto (fun n : ℕ => (n : ℝ) * C * T (c * B n)) atTop
      (𝓝 ((1 / c) ^ α)) := by
    rw [← LaplaceExpansion.norming_eq_tailNorming hstep hα.1 hα.2 hT] at hTail0
    simp only [inv_eq_one_div] at hTail0 ⊢
    apply hTail0.congr
    intro n
    dsimp [B, T, C]
    rw [show norming ν α n / (1 / c) = c * norming ν α n by field_simp]
  have hprod := hK.mul hTail
  have hmain := hprod.const_mul (c ^ 2 / C)
  have hTne : ∀ᶠ x : ℝ in atTop, T x ≠ 0 := by
    have hne := (hT 1 one_pos).eventually
      (isOpen_ne.mem_nhds (show ((1 : ℝ) ^ (-α)) ≠ 0 by simp))
    filter_upwards [hne] with x hx h0
    apply hx
    simp [T, h0]
  apply hmain.congr'
  filter_upwards [hBpos, hcB.eventually hTne] with n hnB hnT
  have hB : B n ≠ 0 := hnB.ne'
  dsimp [B, T, C, η] at *
  field_simp [hB, hnT, hC.ne', neg_ne_zero.mp hC.ne', hc.ne']

private theorem residualBound_tendsto_zero_right {α : ℝ} (hα : 1 < α ∧ α < 2) :
    Tendsto (fun c : ℝ => 8 * ((2 * c) ^ 2 / (-Real.Gamma (1 - α)) *
      (α / (2 - α) * (1 / (2 * c)) ^ α))) (𝓝[>] 0) (𝓝 0) := by
  let K : ℝ := 8 * (α / (2 - α)) / (-Real.Gamma (1 - α)) * 2 ^ (2 - α)
  have hq : 0 < 2 - α := by linarith
  have hpow0 : Tendsto (fun c : ℝ => c ^ (2 - α)) (𝓝 0) (𝓝 (0 ^ (2 - α))) := by
    exact continuousAt_id.rpow_const (Or.inr hq.le)
  have hpow : Tendsto (fun c : ℝ => c ^ (2 - α)) (𝓝[>] 0) (𝓝 0) := by
    have h := hpow0.mono_left (show 𝓝[>] 0 ≤ 𝓝 0 from nhdsWithin_le_nhds)
    simpa only [Real.zero_rpow hq.ne'] using h
  have hK := hpow.const_mul K
  rw [mul_zero] at hK
  apply hK.congr'
  filter_upwards [self_mem_nhdsWithin] with c hc
  have hc0 : 0 < c := hc
  have hc2 : 0 < 2 * c := by positivity
  have hrec1 : (1 / (2 * c)) ^ α = ((2 * c) ^ α)⁻¹ := by
    calc
      (1 / (2 * c)) ^ α = ((2 * c)⁻¹) ^ α := by rw [one_div]
      _ = (2 * c) ^ (-α) := (Real.rpow_neg_eq_inv_rpow _ _).symm
      _ = ((2 * c) ^ α)⁻¹ := Real.rpow_neg hc2.le α
  have hrec2 : (2 * c) ^ (2 - α) = (2 * c) ^ (2 : ℕ) / (2 * c) ^ α := by
    have h := Real.rpow_sub hc2 (2 : ℝ) α
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    exact h
  dsimp [K]
  have hgroup : 8 * (α / (2 - α)) / (-Real.Gamma (1 - α)) *
      (2 ^ (2 - α) * c ^ (2 - α)) =
      8 * (α / (2 - α)) / (-Real.Gamma (1 - α)) * (2 * c) ^ (2 - α) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hc0.le]
  calc
    _ = 8 * (α / (2 - α)) / (-Real.Gamma (1 - α)) *
        (2 ^ (2 - α) * c ^ (2 - α)) := by ring
    _ = _ := hgroup
    _ = _ := by rw [hrec1, hrec2]; ring

private theorem eventually_nat_truncSecondMoment_div_attracted_sq_le {ν : Measure ℤ}
    [IsProbabilityMeasure ν] {α : ℝ} {r : ℕ → ℝ} (hα : 1 < α ∧ α < 2)
    (hstep : ν {z : ℤ | z < -1} = 0)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ν)
    (hatt : IsStableAttracted ν α (mean ν) r)
    (hT : IsRegVaryAtTop (fun x : ℝ => ν.real {z : ℤ | x < (z : ℝ)}) (-α))
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) * truncSecondMoment ν (c * r n) / r n ^ 2 ≤
      8 * ((2 * c) ^ 2 / (-Real.Gamma (1 - α)) *
        (α / (2 - α) * (1 / (2 * c)) ^ α)) := by
  let L : ℝ := (2 * c) ^ 2 / (-Real.Gamma (1 - α)) *
    (α / (2 - α) * (1 / (2 * c)) ^ α)
  have hC : 0 < -Real.Gamma (1 - α) := (negGamma_eq hα.1 hα.2).2.2
  have hL : 0 < L := by
    dsimp [L]
    have hc2 : 0 < 2 * c := by positivity
    have hη : 0 < α / (2 - α) := div_pos (by linarith : (0 : ℝ) < α) (by linarith)
    positivity
  have hlim := tendsto_nat_truncSecondMoment_div_canonical_sq hα hstep hT
    (show 0 < 2 * c by positivity)
  have hlimL : Tendsto (fun n : ℕ => (n : ℝ) *
      truncSecondMoment ν ((2 * c) * norming ν α n) / norming ν α n ^ 2) atTop
      (𝓝 L) := hlim
  have hlim_bound := hlimL.eventually_lt_const (show L < 2 * L by linarith)
  have hratio := Norming.norming_isEquivalent ν hstep hint hatt
  have hratio_lo := hratio.eventually_const_lt (by norm_num : (1 : ℝ) / 2 < 1)
  have hratio_hi := hratio.eventually_lt_const (by norm_num : (1 : ℝ) < 2)
  obtain ⟨N, hN⟩ := hatt.pos
  filter_upwards [hlim_bound, hratio_lo, hratio_hi, eventually_ge_atTop N] with n hnL hnlo hnhi hnR
  have hr : 0 < r n := hN n hnR
  have hBr : 0 < norming ν α n / r n := lt_trans (by norm_num) hnlo
  have hB : 0 < norming ν α n := (div_pos_iff_of_pos_right hr).mp hBr
  have hrB : r n ≤ 2 * norming ν α n := by
    have h := (lt_div_iff₀ hr).mp hnlo
    nlinarith
  have hBr' : norming ν α n ≤ 2 * r n := by
    have h := (div_lt_iff₀ hr).mp hnhi
    nlinarith
  have hK : truncSecondMoment ν (c * r n) ≤
      truncSecondMoment ν ((2 * c) * norming ν α n) :=
    truncSecondMoment_mono (by nlinarith)
  have hnum : (n : ℝ) * truncSecondMoment ν (c * r n) ≤
      (n : ℝ) * truncSecondMoment ν ((2 * c) * norming ν α n) :=
    mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg _)
  have hnum0 : 0 ≤ (n : ℝ) * truncSecondMoment ν (c * r n) :=
    mul_nonneg (Nat.cast_nonneg _) (truncSecondMoment_nonneg' _)
  have hden : norming ν α n ^ 2 / 4 ≤ r n ^ 2 := by nlinarith [sq_nonneg (norming ν α n)]
  calc
    (n : ℝ) * truncSecondMoment ν (c * r n) / r n ^ 2 ≤
        (n : ℝ) * truncSecondMoment ν (c * r n) / (norming ν α n ^ 2 / 4) :=
      div_le_div_of_nonneg_left hnum0 (by positivity) hden
    _ ≤ (n : ℝ) * truncSecondMoment ν ((2 * c) * norming ν α n) /
        (norming ν α n ^ 2 / 4) := div_le_div_of_nonneg_right hnum (by positivity)
    _ = 4 * ((n : ℝ) * truncSecondMoment ν ((2 * c) * norming ν α n) /
        norming ν α n ^ 2) := by field_simp
    _ ≤ 4 * (2 * L) := mul_le_mul_of_nonneg_left hnL.le (by norm_num)
    _ = 8 * L := by ring

private theorem tendsto_norming_sq_div_nat {ν : Measure ℤ} [IsProbabilityMeasure ν]
    {α : ℝ} (hα : 1 < α ∧ α < 2) (hstep : ν {z : ℤ | z < -1} = 0)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ν)
    (hDA : ∃ b, IsStableAttracted ν α (mean ν) b) :
    Tendsto (fun n : ℕ => norming ν α n ^ 2 / (n : ℝ)) atTop atTop := by
  obtain ⟨- , hL⟩ := Norming.locallimit_ii ν hstep hint hDA
  let L : ℝ → ℝ := fun x => norming ν α ⌊x⌋₊ / x ^ (1 / α)
  have hLs : SlowlyVarying L := hL
  have hLsq : SlowlyVarying (fun x => (L x) ^ 2) := by
    intro c hc
    simpa only [one_pow, div_pow] using (hLs c hc).pow 2
  have hmeas : Measurable (fun x => (L x) ^ 2) :=
    (measurable_floor_ratio (norming ν α) (1 / α)).pow_const 2
  have hε : 0 < 2 / α - 1 := by
    apply sub_pos.mpr
    exact (lt_div_iff₀ (by linarith : 0 < α)).mpr (by linarith)
  have hg := slow_rpow_mul_tendsto_atTop hmeas
    (fun x _ => sq_nonneg (L x)) hLsq hε
  have hgN : Tendsto (fun x : ℝ => x ^ (2 / α - 1) * (L x) ^ 2) atTop atTop := hg
  have hn := hgN.comp tendsto_natCast_atTop_atTop
  apply hn.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  dsimp [L]
  rw [Nat.floor_natCast]
  have hp : (n : ℝ) ^ (1 / α) ≠ 0 := (Real.rpow_pos_of_pos hnR _).ne'
  rw [div_pow]
  field_simp [hp]
  have hpow : (n : ℝ) ^ (2 / α - 1) * n = ((n : ℝ) ^ (1 / α)) ^ 2 := by
    calc
      (n : ℝ) ^ (2 / α - 1) * n = (n : ℝ) ^ (2 / α - 1) * n ^ (1 : ℝ) := by
        rw [Real.rpow_one]
      _ = (n : ℝ) ^ (2 / α - 1 + 1) := (Real.rpow_add hnR _ _).symm
      _ = (n : ℝ) ^ ((1 / α) * 2) := by
        congr 1
        field_simp
        ring
      _ = ((n : ℝ) ^ (1 / α)) ^ (2 : ℝ) := Real.rpow_mul hnR.le _ _
      _ = ((n : ℝ) ^ (1 / α)) ^ (2 : ℕ) := Real.rpow_natCast _ _
  calc
    _ = norming ν α n ^ 2 * ((n : ℝ) ^ (2 / α - 1) * n) := by ring
    _ = _ := by rw [hpow]

private theorem tendsto_nat_div_norming_sq {ν : Measure ℤ} [IsProbabilityMeasure ν]
    {α : ℝ} (hα : 1 < α ∧ α < 2) (hstep : ν {z : ℤ | z < -1} = 0)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ν)
    (hDA : ∃ b, IsStableAttracted ν α (mean ν) b) :
    Tendsto (fun n : ℕ => (n : ℝ) / norming ν α n ^ 2) atTop (𝓝 0) := by
  have htop := tendsto_norming_sq_div_nat hα hstep hint hDA
  have h := tendsto_inv_atTop_zero.comp htop
  apply h.congr
  intro n
  simp [div_eq_mul_inv, mul_comm]

private theorem tendsto_nat_div_attracted_norming_sq {ν : Measure ℤ} [IsProbabilityMeasure ν]
    {α : ℝ} {r : ℕ → ℝ} (hα : 1 < α ∧ α < 2) (hstep : ν {z : ℤ | z < -1} = 0)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ν)
    (hatt : IsStableAttracted ν α (mean ν) r) :
    Tendsto (fun n : ℕ => (n : ℝ) / r n ^ 2) atTop (𝓝 0) := by
  have hsmall := tendsto_nat_div_norming_sq hα hstep hint ⟨r, hatt⟩
  have hratio := Norming.norming_isEquivalent ν hstep hint hatt
  have hprod := hsmall.mul (hratio.pow 2)
  rw [zero_mul] at hprod
  have hcan := Norming.locallimit_i ν hstep hint ⟨r, hatt⟩
  obtain ⟨NB, hNB⟩ := hcan.pos
  obtain ⟨NR, hNR⟩ := hatt.pos
  apply hprod.congr'
  filter_upwards [eventually_ge_atTop NB, eventually_ge_atTop NR] with n hnB hnR
  have hB : norming ν α n ≠ 0 := (hNB n hnB).ne'
  have hr : r n ≠ 0 := (hNR n hnR).ne'
  field_simp

end BGW.Probability.BridgeConvergence.CriticalDriftSquaresH
