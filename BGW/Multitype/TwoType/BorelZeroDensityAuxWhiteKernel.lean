/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Multitype.TwoType.BorelZeroDensityAuxBorelTanner
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Stirling estimates for the Borel–Tanner kernel. -/

open Filter
open scoped NNReal Topology
open BGW.Probability.BridgeConvergence BGW.Probability.WeightedBridge

namespace BGW.Multitype.TwoType.LongCycleFactorization

private theorem zeroDensity_stirling_atom (p : ℝ≥0) (hp0 : 0 < p) (hp1 : p < 1)
    {ell k : ℕ} (hell : 0 < ell) (hk : 0 < k) :
    let q : ℝ := (p : ℝ) * (ell + k : ℕ)
    (normalizer (stepWeights (rowPMF p)) ell k : ℝ) =
      (ell : ℝ) / (ell + k : ℕ) *
        (Real.exp ((k : ℝ) * Real.log (q / k) + k - q) /
          (Real.sqrt (2 * (k : ℝ)) * Stirling.stirlingSeq k)) := by
  dsimp only
  rw [borelZeroDensity_normalizer_real p hp1 hell]
  let q : ℝ := (p : ℝ) * (ell + k : ℕ)
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hq : 0 < q := by dsimp [q]; positivity
  congr 1
  change Real.exp (-q) * q ^ k / k.factorial =
    Real.exp ((k : ℝ) * Real.log (q / k) + k - q) /
      (Real.sqrt (2 * (k : ℝ)) * Stirling.stirlingSeq k)
  rw [Stirling.stirlingSeq, sub_eq_add_neg, Real.exp_add, Real.exp_add,
    Real.exp_nat_mul, Real.exp_log (div_pos hq hkR), div_pow, div_pow]
  rw [show Real.exp (k : ℝ) = Real.exp 1 ^ k by
    rw [← Real.exp_nat_mul, mul_one]]
  have hs : 0 < Real.sqrt (2 * (k : ℝ)) := by positivity
  field_simp

private theorem zeroDensity_poisson_log_kernel_le {q k : ℝ} (hq : 0 < q) (hk : 0 < k) :
    k * Real.log (q / k) + k - q ≤ -(Real.sqrt q - Real.sqrt k) ^ 2 := by
  have hs : 0 < Real.sqrt (q / k) := by positivity
  have hlog := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt (by positivity)] at hlog
  have hbound := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2 * k by positivity)
  have he : k * Real.sqrt (q / k) = Real.sqrt q * Real.sqrt k := by
    rw [Real.sqrt_div hq.le]
    rw [← mul_div_assoc]
    apply (div_eq_iff (Real.sqrt_pos.mpr hk).ne').mpr
    rw [mul_assoc, ← sq, Real.sq_sqrt hk.le, mul_comm]
  rw [mul_sub, mul_one, show 2 * k * Real.sqrt (q / k) =
    2 * (k * Real.sqrt (q / k)) by ring, he] at hbound
  nlinarith [Real.sq_sqrt hq.le, Real.sq_sqrt hk.le]

private theorem zeroDensity_stirling_atom_le (p : ℝ≥0) (hp0 : 0 < p) (hp1 : p < 1)
    {ell k : ℕ} (hell : 0 < ell) (hk : 0 < k) :
    let q : ℝ := (p : ℝ) * (ell + k : ℕ)
    (normalizer (stepWeights (rowPMF p)) ell k : ℝ) ≤
      (ell : ℝ) / (ell + k : ℕ) *
        (Real.exp (-(Real.sqrt q - Real.sqrt k) ^ 2) /
          (Real.sqrt (2 * (k : ℝ)) * Real.sqrt Real.pi)) := by
  dsimp only
  rw [zeroDensity_stirling_atom p hp0 hp1 hell hk]
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  gcongr
  · exact zeroDensity_poisson_log_kernel_le (by positivity) hkR
  · exact Stirling.sqrt_pi_le_stirlingSeq hk.ne'

/-- The log kernel differs from its quadratic term by a cubic remainder. -/
private theorem zeroDensity_log_kernel_quadratic {t : ℝ} (ht : |t| < 1) :
    |Real.log (1 + t) - t + t ^ 2 / 2| ≤ |t| ^ 3 / (1 - |t|) := by
  have he := Real.abs_log_sub_add_sum_range_le (x := -t) (by simpa only [abs_neg] using ht) 2
  norm_num [Finset.sum_range_succ, abs_neg] at he
  convert he using 2
  ring

private theorem zeroDensity_log_kernel_limit (k t : ℕ → ℝ) {y : ℝ}
    (hk : ∀ᶠ n in atTop, 0 ≤ k n) (ht : Tendsto t atTop (𝓝 0))
    (hkt : Tendsto (fun n => k n * t n ^ 2) atTop (𝓝 y)) :
    Tendsto (fun n => k n * (Real.log (1 + t n) - t n)) atTop (𝓝 (-y / 2)) := by
  have hat : Tendsto (fun n => |t n|) atTop (𝓝 0) := by simpa using ht.abs
  have hrem : Tendsto (fun n => k n * (Real.log (1 + t n) - t n + t n ^ 2 / 2))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hden := (tendsto_const_nhds (x := (1 : ℝ))).sub hat
    rw [sub_zero] at hden
    have hbound := (hkt.mul hat).div hden one_ne_zero
    rw [mul_zero, zero_div] at hbound
    apply squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) ?_ hbound
    filter_upwards [hk, hat.eventually_lt_const zero_lt_one] with n hkn htn
    rw [abs_mul, abs_of_nonneg hkn]
    calc
      _ ≤ k n * (|t n| ^ 3 / (1 - |t n|)) :=
        mul_le_mul_of_nonneg_left (zeroDensity_log_kernel_quadratic htn) hkn
      _ = _ := by change _ = (k n * t n ^ 2 * |t n|) / _; rw [pow_succ, sq_abs]; ring
  have h := hrem.sub (hkt.div_const 2)
  rw [zero_sub] at h
  rw [neg_div]
  refine h.congr fun n => ?_
  ring

private theorem zeroDensity_stirling_peak (p : ℕ → ℝ≥0) (ell k : ℕ → ℕ)
    (hp : ∀ᶠ n in atTop, 0 < p n ∧ p n < 1)
    (hell : ∀ᶠ n in atTop, 0 < ell n)
    (a μ B : ℕ → ℝ)
    (ha : ∀ n, a n = 1 - (p n : ℝ))
    (hμ : ∀ n, μ n = (ell n : ℝ) * p n / a n)
    (hB : ∀ n, B n = Real.sqrt (μ n) / a n)
    (hμtop : Tendsto μ atTop atTop)
    (hBμ : Tendsto (fun n => B n / μ n) atTop (𝓝 0))
    {x : ℝ} (hx : Tendsto (fun n => ((k n : ℝ) - μ n) / B n) atTop (𝓝 x)) :
    Tendsto (fun n => B n * (normalizer (stepWeights (rowPMF (p n))) (ell n) (k n) : ℝ))
      atTop (𝓝 (normalDensity 1 x)) := by
  let z n := ((k n : ℝ) - μ n) / B n
  let q n : ℝ := (p n : ℝ) * (ell n + k n : ℕ)
  let t n := (q n - (k n : ℝ)) / k n
  have hpos : ∀ᶠ n in atTop, 0 < a n ∧ 0 < μ n ∧ 0 < B n := by
    filter_upwards [hp, hμtop.eventually_gt_atTop 0] with n hn hμn
    have hpa : (p n : ℝ) < 1 := by exact_mod_cast hn.2
    have hapos : 0 < a n := by rw [ha]; linarith
    exact ⟨hapos, hμn, by rw [hB]; positivity⟩
  have hkr : Tendsto (fun n => (k n : ℝ) / μ n) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add (hx.mul hBμ)
    simp only [mul_zero, add_zero] at h
    apply h.congr'
    filter_upwards [hpos] with n hn
    change 1 + z n * (B n / μ n) = _
    dsimp only [z]
    field_simp [hn.2.1.ne', hn.2.2.ne']
    ring
  have hktop : Tendsto k atTop atTop := by
    rw [← tendsto_natCast_atTop_iff (R := ℝ)]
    apply (hμtop.atTop_mul_pos one_pos hkr).congr'
    filter_upwards [hpos] with n hn
    exact mul_div_cancel₀ _ hn.2.1.ne'
  have hcalc : ∀ᶠ n in atTop, 0 < (k n : ℝ) ∧
      t n = -(z n * Real.sqrt (μ n)) / k n ∧ q n / k n = 1 + t n := by
    filter_upwards [hpos, hktop.eventually_gt_atTop 0] with n hn hk
    have hkR : (0 : ℝ) < (k n : ℝ) := by exact_mod_cast hk
    have hmul : μ n * a n = (ell n : ℝ) * p n := by rw [hμ]; exact div_mul_cancel₀ _ hn.1.ne'
    have hq : q n - (k n : ℝ) = -(a n * ((k n : ℝ) - μ n)) := by
      dsimp only [q]
      push_cast
      rw [mul_add, mul_comm (p n : ℝ) (ell n : ℝ), ← hmul, ha]
      ring
    refine ⟨hkR, ?_, ?_⟩
    · dsimp only [t, z]
      rw [hq, hB]
      field_simp [hn.1.ne', (Real.sqrt_pos.mpr hn.2.1).ne']
    · dsimp only [t]
      rw [sub_div, div_self hkR.ne']
      ring
  have ht : Tendsto t atTop (𝓝 0) := by
    have ht₁ := hx.div_atTop (Real.tendsto_sqrt_atTop.comp hμtop)
    have h := ht₁.neg.div hkr one_ne_zero
    simp only [neg_zero, zero_div] at h
    apply h.congr'
    filter_upwards [hpos, hcalc] with n hn hc
    change -(z n / Real.sqrt (μ n)) / ((k n : ℝ) / μ n) = _
    rw [hc.2.1]
    have hs := Real.sqrt_pos.mpr hn.2.1
    have hsq := Real.sq_sqrt hn.2.1.le
    field_simp [hs.ne', hc.1.ne']
    nlinarith [congrArg (fun y : ℝ => z n * y) hsq]
  have hkt : Tendsto (fun n => (k n : ℝ) * t n ^ 2) atTop (𝓝 (x ^ 2)) := by
    apply (by simpa only [div_one] using (hx.pow 2).div hkr one_ne_zero :
      Tendsto _ atTop (𝓝 (x ^ 2))).congr'
    filter_upwards [hpos, hcalc] with n hn hc
    change z n ^ 2 / ((k n : ℝ) / μ n) = (k n : ℝ) * t n ^ 2
    rw [hc.2.1, show (-(z n * Real.sqrt (μ n)) / (k n : ℝ)) ^ 2 =
        z n ^ 2 * μ n / (k n : ℝ) ^ 2 by
      rw [div_pow, neg_sq, mul_pow, Real.sq_sqrt hn.2.1.le]]
    field_simp [hc.1.ne', hn.2.1.ne']
  have hlog := zeroDensity_log_kernel_limit (fun n => (k n : ℝ)) t
    (Eventually.of_forall fun _ => Nat.cast_nonneg _) ht hkt
  have hlog' : Tendsto (fun n => (k n : ℝ) * Real.log (q n / k n) + k n - q n)
      atTop (𝓝 (-(x ^ 2) / 2)) := by
    apply hlog.congr'
    filter_upwards [hcalc] with n hn
    rw [hn.2.2]
    dsimp only [t]
    field_simp [hn.1.ne']
    ring
  have hrad : Tendsto (fun n => Real.sqrt (2 * ((k n : ℝ) / μ n))) atTop
      (𝓝 (Real.sqrt 2)) := by
    simpa only [mul_one] using (hkr.const_mul 2).sqrt
  have hlength : Tendsto (fun n => ((ell n : ℝ) + μ n) / ((ell n : ℝ) + (k n : ℝ)))
      atTop (𝓝 1) := by
    have he : Tendsto (fun n => ((k n : ℝ) - μ n) / ((ell n : ℝ) + μ n)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      have hh := (hkr.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs
      simp only [sub_self, abs_zero] at hh
      apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hh
      filter_upwards [hpos] with n hn
      have hden : 0 < (ell n : ℝ) + μ n := add_pos_of_nonneg_of_pos (by positivity) hn.2.1
      rw [← div_self hn.2.1.ne', ← sub_div, abs_div, abs_div, abs_of_pos hden,
        abs_of_pos hn.2.1]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hn.2.1 (le_add_of_nonneg_left (by positivity))
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).add he).inv₀
      (by norm_num : 1 + 0 ≠ (0 : ℝ))
    simp only [add_zero, inv_one] at h
    apply h.congr'
    filter_upwards [hpos, hcalc] with n hn hc
    have hden : 0 < (ell n : ℝ) + μ n := add_pos_of_nonneg_of_pos (by positivity) hn.2.1
    change (1 + ((k n : ℝ) - μ n) / ((ell n : ℝ) + μ n))⁻¹ = _
    rw [← div_self hden.ne', ← add_div, inv_div]
    congr 1
    ring
  have hSt := Stirling.tendsto_stirlingSeq_sqrt_pi.comp hktop
  have hlim := (hlength.mul hlog'.rexp).div (hrad.mul hSt)
    (mul_ne_zero (by positivity) (by positivity [Real.pi_pos]))
  have htarget : 1 * Real.exp (-(x ^ 2) / 2) / (Real.sqrt 2 * Real.sqrt Real.pi) =
      normalDensity 1 x := by
    rw [normalDensity, mul_one, mul_one, one_mul, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [htarget] at hlim
  apply hlim.congr'
  filter_upwards [hpos, hcalc, hp, hell, hktop.eventually_gt_atTop 0] with n hn hc hp' he hk
  dsimp only [Pi.div_apply, Function.comp_apply]
  rw [zeroDensity_stirling_atom _ hp'.1 hp'.2 he hk]
  have hm : μ n * a n = (ell n : ℝ) * p n := by rw [hμ]; exact div_mul_cancel₀ _ hn.1.ne'
  have hsum : (ell n : ℝ) + μ n = (ell n : ℝ) / a n := by
    apply (eq_div_iff hn.1.ne').mpr
    rw [add_mul, hm, ha]
    ring
  have hr : 2 * ((k n : ℝ) / μ n) = (2 * (k n : ℝ)) / μ n := by ring
  rw [hsum, hB, hr, Real.sqrt_div (by positivity : 0 ≤ 2 * (k n : ℝ))]
  dsimp only [q]
  push_cast
  have hs : Real.sqrt (μ n) ≠ 0 := (Real.sqrt_pos.mpr hn.2.1).ne'
  have hsk : Real.sqrt (2 * (k n : ℝ)) ≠ 0 := by positivity
  have hSt0 : Stirling.stirlingSeq (k n) ≠ 0 := by
    exact (lt_of_lt_of_le (by positivity [Real.pi_pos])
      (Stirling.sqrt_pi_le_stirlingSeq hk.ne')).ne'
  field_simp [hn.1.ne', hs, hsk, hSt0, show (ell n : ℝ) + (k n : ℝ) ≠ 0 by positivity]

end BGW.Multitype.TwoType.LongCycleFactorization
