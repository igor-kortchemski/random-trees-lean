/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Multitype.TwoType.BorelZeroDensityAuxWhiteKernel
import BGW.Multitype.TwoType.BorelZeroDensityAuxBorelTanner
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Pi.Bounds

/-! Uniform tail estimates for the Borel–Tanner kernel near criticality. -/

open Filter
open scoped NNReal Topology
open BGW.Probability.BridgeConvergence BGW.Probability.WeightedBridge

namespace BGW.Multitype.TwoType.LongCycleFactorization

private theorem zeroDensity_poisson_displacement {q k R : ℝ} (hq : 0 ≤ q) (hk : 0 < k)
    (hR : 2 * (q + k) ≤ R) :
    (q - k) ^ 2 / R ≤ (Real.sqrt q - Real.sqrt k) ^ 2 := by
  have hsum : (Real.sqrt q + Real.sqrt k) ^ 2 ≤ 2 * (q + k) := by
    nlinarith [Real.sq_sqrt hq, Real.sq_sqrt hk.le, sq_nonneg (Real.sqrt q - Real.sqrt k)]
  have hr : 0 < R := (by positivity : 0 < 2 * (q + k)).trans_le hR
  apply (div_le_iff₀ hr).mpr
  calc
    _ = (Real.sqrt q - Real.sqrt k) ^ 2 * (Real.sqrt q + Real.sqrt k) ^ 2 := by
      rw [← mul_pow]
      congr 1
      nlinarith [Real.sq_sqrt hq, Real.sq_sqrt hk.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hsum.trans hR) (sq_nonneg _)

private theorem zeroDensity_white_tail_finite (p : ℝ≥0) (hp : 3 / 4 ≤ p) (hp1 : p < 1)
    {ell : ℕ} (hell : 0 < ell) (k : ℕ) :
    let a := 1 - (p : ℝ)
    let μ := (ell : ℝ) * p / a
    let B := Real.sqrt μ / a
    let x := ((k : ℝ) - μ) / B
    let u := μ / (k : ℝ)
    B * (normalizer (stepWeights (rowPMF p)) ell k : ℝ) ≤
      if k < ell then B * Real.exp (-(ell : ℝ) / 24)
      else 2 * u * Real.sqrt u * Real.exp (-x ^ 2 * u / 6) := by
  dsimp only
  let a := 1 - (p : ℝ)
  let μ := (ell : ℝ) * p / a
  let B := Real.sqrt μ / a
  let x := ((k : ℝ) - μ) / B
  let u := μ / (k : ℝ)
  let q : ℝ := (p : ℝ) * (ell + k : ℕ)
  change B * (normalizer (stepWeights (rowPMF p)) ell k : ℝ) ≤
    if k < ell then B * Real.exp (-(ell : ℝ) / 24)
    else 2 * u * Real.sqrt u * Real.exp (-x ^ 2 * u / 6)
  have hpR : (3 / 4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp1R : (p : ℝ) < 1 := by exact_mod_cast hp1
  have hp0 : 0 < p := by exact_mod_cast (show (0 : ℝ) < p by linarith)
  have ha : 0 < a := by dsimp [a]; linarith
  have hellR : (0 : ℝ) < (ell : ℝ) := by exact_mod_cast hell
  have hμ : 0 < μ := by dsimp [μ]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  by_cases hk0 : k = 0
  · subst k
    rw [ite_eq_left hell, borelZeroDensity_normalizer_real _ hp1 hell]
    rw [Nat.add_zero, div_self hellR.ne']
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB.le
    nlinarith [mul_le_mul_of_nonneg_right hpR hellR.le]
  have hk : 0 < k := Nat.pos_of_ne_zero hk0
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq_le : q ≤ (ell : ℝ) + k := by
    dsimp only [q]
    push_cast
    exact mul_le_of_le_one_left ((show 0 ≤ (ell : ℝ) + (k : ℝ) by positivity)) hp1R.le
  have hmass := mul_le_mul_of_nonneg_left (zeroDensity_stirling_atom_le _ hp0 hp1 hell hk) hB.le
  change _ ≤ B * ((ell : ℝ) / (ell + k : ℕ) *
    (Real.exp (-(Real.sqrt q - Real.sqrt (k : ℝ)) ^ 2) /
      (Real.sqrt (2 * (k : ℝ)) * Real.sqrt Real.pi))) at hmass
  have hd : 1 ≤ Real.sqrt (2 * (k : ℝ)) * Real.sqrt Real.pi := by
    have hd1 : 1 ≤ Real.sqrt (2 * (k : ℝ)) := by
      rw [← Real.sqrt_one]
      apply Real.sqrt_le_sqrt
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hd2 : 1 ≤ Real.sqrt Real.pi := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
    nlinarith [mul_le_mul hd1 hd2 (by positivity) (by positivity)]
  by_cases hke : k < ell
  · rw [ite_eq_left hke]
    have hkell : (k : ℝ) ≤ ell := by exact_mod_cast hke.le
    have hqk : (ell : ℝ) / 2 ≤ q - k := by
      dsimp only [q]
      push_cast
      have hpell := mul_le_mul_of_nonneg_right hpR hellR.le
      have hpk := mul_le_mul_of_nonneg_right hpR hkR.le
      linarith
    have hdisp := zeroDensity_poisson_displacement hq hkR
      (show 2 * (q + k) ≤ 6 * (ell : ℝ) by linarith)
    have hlarge : (ell : ℝ) / 24 ≤ (Real.sqrt q - Real.sqrt (k : ℝ)) ^ 2 := by
      apply le_trans _ hdisp
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith [sq_le_sq' (by linarith : -(q - (k : ℝ)) ≤ (ell : ℝ) / 2) hqk]
    refine hmass.trans (mul_le_mul_of_nonneg_left ?_ hB.le)
    calc
      _ ≤ 1 * (Real.exp (-(Real.sqrt q - Real.sqrt (k : ℝ)) ^ 2) / 1) := by
        gcongr
        exact (div_le_one (by positivity)).mpr (by push_cast; linarith)
      _ ≤ _ := by simp only [div_one, one_mul, Real.exp_le_exp]; linarith
  · rw [ite_eq_right hke]
    have helk : (ell : ℝ) ≤ k := by exact_mod_cast le_of_not_gt hke
    have hdisp := zeroDensity_poisson_displacement hq hkR
      (show 2 * (q + k) ≤ 6 * (k : ℝ) by linarith)
    have hgap : q - (k : ℝ) = -(x * Real.sqrt μ) := by
      have hm : μ * a = (ell : ℝ) * p := by dsimp [μ]; field_simp
      have hgap' : q - (k : ℝ) = -(a * ((k : ℝ) - μ)) := by
        dsimp only [q]
        push_cast
        rw [mul_add, mul_comm (p : ℝ) (ell : ℝ), ← hm]
        dsimp [a]
        ring
      rw [hgap']
      dsimp only [x, B]
      field_simp [(Real.sqrt_pos.mpr hμ).ne', ha.ne']
    have hlarge : x ^ 2 * u / 6 ≤ (Real.sqrt q - Real.sqrt (k : ℝ)) ^ 2 := by
      convert hdisp using 1
      rw [hgap, neg_sq, mul_pow, Real.sq_sqrt hμ.le]
      dsimp [u]
      ring
    have hden : Real.sqrt (k : ℝ) ≤ Real.sqrt (2 * (k : ℝ)) * Real.sqrt Real.pi := by
      have h1 : Real.sqrt (k : ℝ) ≤ Real.sqrt (2 * (k : ℝ)) := by
        apply Real.sqrt_le_sqrt
        linarith
      have h2 : 1 ≤ Real.sqrt Real.pi := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
      exact h1.trans (le_mul_of_one_le_right (by positivity) h2)
    have hratio : B * ((ell : ℝ) / (ell + k : ℕ)) /
        Real.sqrt (k : ℝ) ≤ 2 * u * Real.sqrt u := by
      have he : (ell : ℝ) / a ≤ 2 * μ := by
        dsimp [μ]
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ ha.le
        nlinarith [mul_le_mul_of_nonneg_left hpR hellR.le]
      calc
        _ ≤ (Real.sqrt μ / Real.sqrt (k : ℝ)) * (((ell : ℝ) / a) / (k : ℝ)) := by
          dsimp only [B]
          push_cast
          have h' : (ell : ℝ) / ((ell : ℝ) + k) ≤ (ell : ℝ) / (k : ℝ) :=
            div_le_div_of_nonneg_left hellR.le hkR (le_add_of_nonneg_left hellR.le)
          refine (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ Real.sqrt μ / a))
            (Real.sqrt_nonneg (k : ℝ))).trans (le_of_eq ?_)
          ring
        _ ≤ Real.sqrt u * (2 * μ / (k : ℝ)) := by
          rw [Real.sqrt_div hμ.le]
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he hkR.le) (by positivity)
        _ = _ := by dsimp [u]; ring
    refine hmass.trans ?_
    calc
      _ ≤ B * ((ell : ℝ) / (ell + k : ℕ)) *
          (Real.exp (-x ^ 2 * u / 6) / Real.sqrt (k : ℝ)) := by
        rw [mul_assoc]
        gcongr
        linarith [hlarge]
      _ = B * ((ell : ℝ) / (ell + k : ℕ)) / Real.sqrt (k : ℝ) *
          Real.exp (-x ^ 2 * u / 6) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hratio (by positivity)

private theorem zeroDensity_white_tail_limit (p : ℕ → ℝ≥0) (ell k : ℕ → ℕ)
    (hp : ∀ᶠ n in atTop, 3 / 4 ≤ p n ∧ p n < 1)
    (a μ B : ℕ → ℝ) (ha : ∀ n, a n = 1 - (p n : ℝ))
    (hμ : ∀ n, μ n = (ell n : ℝ) * p n / a n)
    (hB : ∀ n, B n = Real.sqrt (μ n) / a n)
    (helltop : Tendsto ell atTop atTop)
    (hT : Tendsto (fun n => a n ^ 2 * μ n) atTop atTop)
    (hx : Tendsto (fun n => |((k n : ℝ) - μ n) / B n|) atTop atTop) :
    Tendsto (fun n => B n * (normalizer (stepWeights (rowPMF (p n))) (ell n) (k n) : ℝ))
      atTop (𝓝 0) := by
  let x n := ((k n : ℝ) - μ n) / B n
  let u n := μ n / (k n : ℝ)
  have hpos : ∀ᶠ n in atTop, 0 < a n ∧ 0 < μ n ∧ 0 < B n := by
    filter_upwards [hp, helltop.eventually_gt_atTop 0] with n hn he
    have h34 : (3 / 4 : ℝ) ≤ (p n : ℝ) := by exact_mod_cast hn.1
    have hp0 : (0 : ℝ) < (p n : ℝ) := by linarith
    have hp1 : (p n : ℝ) < 1 := by exact_mod_cast hn.2
    have ha0 : 0 < a n := by rw [ha]; linarith
    have hm : 0 < μ n := by rw [hμ]; positivity
    exact ⟨ha0, hm, by rw [hB]; positivity⟩
  let T n := a n ^ 2 * μ n
  have hleft : Tendsto (fun n => (ell n : ℝ) ^ 2 * Real.exp (-(ell n : ℝ) / 24))
      atTop (𝓝 0) := by
    have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      ((tendsto_natCast_atTop_atTop.comp helltop).atTop_div_const (by norm_num : (0 : ℝ) < 24))
    have h := ht.const_mul (24 ^ 2 : ℝ)
    rw [mul_zero] at h
    apply h.congr fun n => ?_
    dsimp
    rw [neg_div]
    ring
  have hright : Tendsto (fun n => (4 * 24 ^ 2 : ℝ) / T n ^ 2) atTop (𝓝 0) := by
    simpa only [T, sq] using
      (tendsto_const_nhds (x := (4 * (24 * 24) : ℝ))).div_atTop (hT.atTop_mul_atTop₀ hT)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let b := min (1 : ℝ) (ε / 4)
  have hb : 0 < b := lt_min one_pos (by positivity)
  have hmid : Tendsto (fun n => 8 * Real.exp (-(x n ^ 2 * b / 6))) atTop (𝓝 0) := by
    have hxx : Tendsto (fun n => x n ^ 2) atTop atTop := by
      simpa only [← sq, sq_abs] using hx.atTop_mul_atTop₀ hx
    have he := tendsto_neg_atTop_atBot.comp
      ((hxx.atTop_mul_const hb).atTop_div_const (by norm_num : (0 : ℝ) < 6))
    simpa only [mul_zero, Function.comp_def] using (Real.tendsto_exp_atBot.comp he).const_mul 8
  filter_upwards [hp, hpos, helltop.eventually_gt_atTop 0, hT.eventually_ge_atTop 1,
    hleft.eventually_lt_const hε, hmid.eventually_lt_const hε, hright.eventually_lt_const hε]
    with n hn pos he hTn hl hm hr
  have hE : (0 : ℝ) < (ell n : ℝ) := by exact_mod_cast he
  obtain ⟨ha0, hμ0, hB0⟩ := pos
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hbound := zeroDensity_white_tail_finite (p n) hn.1 hn.2 he (k n)
  dsimp only at hbound
  rw [← ha n, ← hμ n, ← hB n] at hbound
  change B n * (normalizer (stepWeights (rowPMF (p n))) (ell n) (k n) : ℝ) ≤
    (if k n < ell n then B n * Real.exp (-(ell n : ℝ) / 24)
      else 2 * u n * Real.sqrt (u n) * Real.exp (-x n ^ 2 * u n / 6)) at hbound
  by_cases hke : k n < ell n
  · rw [ite_eq_left hke] at hbound
    have hEq : T n = a n * ((ell n : ℝ) * p n) := by
      dsimp only [T]
      rw [hμ]
      field_simp [ha0.ne']
    have hpa : (p n : ℝ) ≤ 1 := by exact_mod_cast hn.2.le
    have hal : 1 ≤ a n * (ell n : ℝ) := by
      change 1 ≤ T n at hTn
      rw [hEq] at hTn
      exact hTn.trans <| mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right hE.le hpa) ha0.le
    have hai : 1 / a n ≤ (ell n : ℝ) := (div_le_iff₀ ha0).mpr (by linarith [hal])
    have hμle : μ n ≤ (ell n : ℝ) ^ 2 := by
      rw [hμ, div_eq_mul_inv, sq]
      exact mul_le_mul (mul_le_of_le_one_right hE.le hpa)
        (by simpa only [one_div] using hai) (by positivity) hE.le
    have hB' : B n ≤ (ell n : ℝ) ^ 2 := by
      rw [hB, div_eq_mul_inv, sq]
      have hs := Real.sqrt_le_sqrt hμle
      rw [Real.sqrt_sq hE.le] at hs
      exact mul_le_mul hs (by simpa only [one_div] using hai) (by positivity) hE.le
    exact (hbound.trans (mul_le_mul_of_nonneg_right hB' (by positivity))).trans_lt hl
  rw [ite_eq_right hke] at hbound
  have hk : (0 : ℝ) < (k n : ℝ) := by exact_mod_cast he.trans_le (le_of_not_gt hke)
  have hu : 0 < u n := by dsimp [u]; positivity
  have hexp : Real.exp (-x n ^ 2 * u n / 6) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) hu.le) (by norm_num)
  apply hbound.trans_lt
  by_cases hub : u n < b
  · have h1 : Real.sqrt (u n) ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (hub.le.trans (min_le_left _ _))
    calc
      _ ≤ 2 * u n := by
        exact mul_le_of_le_one_right (by positivity) hexp |>.trans
          (mul_le_of_le_one_right (by positivity) h1)
      _ < 2 * b := by linarith
      _ ≤ ε := by linarith [min_le_right (1 : ℝ) (ε / 4)]
  by_cases hu2 : u n ≤ 2
  · have h1 : Real.sqrt (u n) ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (hu2.trans (by norm_num))
    apply lt_of_le_of_lt _ hm
    have exp_le : Real.exp (-x n ^ 2 * u n / 6) ≤ Real.exp (-(x n ^ 2 * b / 6)) := by
      apply Real.exp_le_exp.mpr
      have hlow := mul_le_mul_of_nonneg_left (le_of_not_gt hub) (sq_nonneg (x n))
      linarith
    exact mul_le_mul (by nlinarith [mul_le_mul hu2 h1 (by positivity) (by norm_num)])
      exp_le (by positivity) (by norm_num)
  · have u2 : 2 ≤ u n := le_of_not_ge hu2
    have hkhalf : (k n : ℝ) ≤ μ n / 2 := by
      have h := (le_div_iff₀ hk).mp u2
      linarith
    have hrad : Real.sqrt (u n) ≤ u n := by
      calc
        _ ≤ Real.sqrt ((u n) ^ 2) := Real.sqrt_le_sqrt (by
          nlinarith [mul_le_mul_of_nonneg_right u2 hu.le])
        _ = _ := Real.sqrt_sq hu.le
    have hsq : T n / 4 ≤ x n ^ 2 := by
      dsimp only [T, x]
      rw [div_pow, (hB n), div_pow, Real.sq_sqrt hμ0.le, le_div_iff₀ (by positivity)]
      field_simp
      have h : (μ n / 2) ^ 2 ≤ (μ n - (k n : ℝ)) ^ 2 :=
        sq_le_sq' (by linarith) (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg (a n))]
    let y := T n * u n / 24
    have hT0 : 0 < T n := zero_lt_one.trans_le hTn
    have hy : 0 < y := by dsimp [y]; positivity
    have hyexp : Real.exp (-y) ≤ 2 / y ^ 2 := by
      rw [Real.exp_neg, ← one_div]
      apply (div_le_div_iff₀ (Real.exp_pos _) (by positivity)).mpr
      linarith [Real.quadratic_le_exp_of_nonneg hy.le]
    have hexp' : Real.exp (-x n ^ 2 * u n / 6) ≤ Real.exp (-y) := by
      apply Real.exp_le_exp.mpr
      dsimp [y]
      linarith [mul_le_mul_of_nonneg_right hsq hu.le]
    apply lt_of_le_of_lt _ hr
    calc
      _ ≤ (2 * u n * u n) * (2 / y ^ 2) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hrad (by positivity))
          (hexp'.trans hyexp) (by positivity) (by positivity)
      _ = _ := by
        dsimp [y]
        field_simp [hT0.ne', hu.ne']
        norm_num

end BGW.Multitype.TwoType.LongCycleFactorization
