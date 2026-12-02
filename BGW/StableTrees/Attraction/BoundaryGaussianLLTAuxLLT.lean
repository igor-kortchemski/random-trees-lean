/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.Attraction.GeneratingFunctionSource
public import BGW.Probability.BridgeConvergence.LargeEndpointLLT
import all BGW.StableTrees.Attraction.BoundaryGaussianLLTAuxFourier
import all BGW.StableTrees.Attraction.BoundaryGaussianLLTAuxSeries
import all BGW.StableTrees.Attraction.BoundaryGaussianLLTAuxDensity
import all BGW.StableTrees.Attraction.BoundaryGaussianLLTAuxBounds
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The boundary Gaussian local limit theorem at a general scale

For tilts tending to the radius, a scale `B` with `B ^ 2 ~ n V` and `ε B → ∞` gives the uniform
lattice Gaussian approximation. Near the origin the third moment bound gives a Gaussian band of
width `c ε` in frequency; on `[c ε, c s₀]` the squared characteristic-function defect is compared,
by monotonicity in the tilt, with the defect of the tilt at distance `|t| / c` from the radius,
which is still in its Gaussian band; far from the origin span one gives a uniform gap.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BigOperators

namespace BGW.Probability.BridgeConvergence

open BGW.Probability.RandomWalk BGW.StableTrees.Attraction

private theorem bd_exp_neg_le {y : ℝ} (hy : 0 < y) : Real.exp (-y) ≤ 2 / y ^ 2 := by
  have h := Real.quadratic_le_exp_of_nonneg hy.le
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos y) (by positivity)]
  linarith

private theorem bd_pow_exp {φ w : ℝ} (n : ℕ) (hφ0 : 0 ≤ φ) (hφ : φ ^ 2 ≤ 1 - w) :
    φ ^ n ≤ Real.exp (-(n * w / 2)) := by
  have hsq : Real.exp (-w / 2) ^ 2 = Real.exp (-w) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h1 : φ ^ 2 ≤ Real.exp (-w / 2) ^ 2 := by
    rw [hsq]
    linarith [Real.add_one_le_exp (-w)]
  have h2 : φ ≤ Real.exp (-w / 2) :=
    (pow_le_pow_iff_left₀ hφ0 (Real.exp_pos _).le two_ne_zero).mp h1
  calc φ ^ n ≤ Real.exp (-w / 2) ^ n := pow_le_pow_left₀ hφ0 h2 n
    _ = Real.exp (-(n * w / 2)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring

private theorem bd_edge_gen (ν : PMF ℕ)
    (h1 : Integrable (fun j : ℕ => (j : ℝ) ^ 1) ν.toMeasure)
    (h2 : Integrable (fun j : ℕ => (j : ℝ) ^ 2) ν.toMeasure)
    (h3 : Integrable (fun j : ℕ => (j : ℝ) ^ 3) ν.toMeasure) {C₃ c s t : ℝ}
    (hs : 0 < s) (hc0 : 0 ≤ c) (hcC : c * C₃ = 1 / 4)
    (hκ : stepThirdCentralMoment ν ≤ C₃ * stepVariance ν / s)
    (hV0 : 0 ≤ stepVariance ν) (hVs : stepVariance ν * (c * s) ^ 2 ≤ 2) (ht : |t| ≤ c * s) :
    ‖stepCharFun ν t‖ ≤ 1 - stepVariance ν * t ^ 2 / 4 := by
  have hκ0 : 0 ≤ stepThirdCentralMoment ν := by
    unfold stepThirdCentralMoment
    exact integral_nonneg fun x => by positivity
  have ht2 : t ^ 2 ≤ (c * s) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg t) ht 2
  apply bd_edge ν h1 h2 h3
  · linarith [mul_le_mul_of_nonneg_left ht2 hV0]
  · calc |t| * stepThirdCentralMoment ν ≤ (c * s) * (C₃ * stepVariance ν / s) :=
          mul_le_mul ht hκ hκ0 (mul_nonneg hc0 hs.le)
      _ = c * C₃ * stepVariance ν * (s / s) := by ring
      _ = stepVariance ν / 4 := by rw [hcC, div_self hs.ne']; ring

private theorem bd_gauss_band (ν : PMF ℕ) (n : ℕ) {B a u : ℝ} (hB : 0 < B)
    (hedge : ∀ t : ℝ, |t| ≤ a → ‖stepCharFun ν t‖ ≤ 1 - stepVariance ν * t ^ 2 / 4)
    (hnV : B ^ 2 ≤ 2 * ((n : ℝ) * stepVariance ν)) (hu : |u| ≤ a * B) :
    ‖centeredStepCharFun ν (u / B)‖ ^ n ≤ Real.exp (-(1 / 8) * |u| ^ 2) := by
  have ht : |u / B| ≤ a := by
    rw [abs_div, abs_of_pos hB, div_le_iff₀ hB]
    exact hu
  have hφ := hedge (u / B) ht
  rw [norm_centeredStepCharFun]
  have hφ0 := norm_nonneg (stepCharFun ν (u / B))
  have hexp : ‖stepCharFun ν (u / B)‖ ≤ Real.exp (-(stepVariance ν * (u / B) ^ 2 / 4)) := by
    linarith [Real.add_one_le_exp (-(stepVariance ν * (u / B) ^ 2 / 4))]
  calc ‖stepCharFun ν (u / B)‖ ^ n ≤ Real.exp (-(stepVariance ν * (u / B) ^ 2 / 4)) ^ n :=
        pow_le_pow_left₀ hφ0 hexp n
    _ = Real.exp (n * (-(stepVariance ν * (u / B) ^ 2 / 4))) := (Real.exp_nat_mul _ n).symm
    _ ≤ Real.exp (-(1 / 8) * |u| ^ 2) := by
      apply Real.exp_le_exp.mpr
      have hB2 : 0 < B ^ 2 := by positivity
      have key : u ^ 2 * B ^ 2 ≤ u ^ 2 * (2 * ((n : ℝ) * stepVariance ν)) :=
        mul_le_mul_of_nonneg_left hnV (sq_nonneg u)
      have h4 : (1 / 8) * u ^ 2 ≤ (n : ℝ) * stepVariance ν * u ^ 2 / (4 * B ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have e : (n : ℝ) * -(stepVariance ν * (u / B) ^ 2 / 4) =
          -((n : ℝ) * stepVariance ν * u ^ 2 / (4 * B ^ 2)) := by ring
      rw [e, sq_abs]
      linarith

/-- The stable region: comparison with the tilt at distance `|t| / c` from the radius. -/
private theorem bd_stable_bound (μ : PMF ℕ) (hm1 : Summable fun k : ℕ => (k : ℝ) * (μ k).toReal)
    {b ε B u c c₇ clo Chi s₀ v₀ : ℝ} (n : ℕ)
    (hθb : Summable (fun k : ℕ => Real.exp (Real.log b * (k : ℝ)) * (μ k).toReal))
    (hbn0 : 0 < b) (hbn1 : b < 1) (hεdef : 1 - b = ε) (hεn : 0 < ε) (hBpos : 0 < B)
    (hc0 : 0 < c) (hclo : 0 < clo) (hChi : 0 < Chi) (hc₇def : c₇ = c * clo / (64 * Chi))
    (hs₀1 : s₀ ≤ 1 / 2) (hv₀ : 0 < v₀) (hU : ∀ s : ℝ, 0 < s → s < s₀ →
      1 / 2 ≤ bdZ μ 0 (1 - s) ∧ v₀ ≤ bdV μ (1 - s) ∧ clo * bdD μ s ≤ s * bdV μ (1 - s) ∧
        s * bdV μ (1 - s) ≤ Chi * bdD μ s ∧ bdV μ (1 - s) * (c * s) ^ 2 ≤ 2)
    (hedge : ∀ b' : ℝ, 1 - s₀ < b' → b' < 1 →
      ∀ hθ' : Summable (fun k : ℕ => Real.exp (Real.log b' * (k : ℝ)) * (μ k).toReal),
      ∀ t : ℝ, |t| ≤ c * (1 - b') →
        ‖stepCharFun (tiltedStepLaw μ (Real.log b') hθ') t‖ ≤ 1 - bdV μ b' * t ^ 2 / 4)
    (hεV : ε * bdV μ b ≤ Chi * bdD μ ε) (hB2nV : B ^ 2 ≤ 2 * ((n : ℝ) * bdV μ b))
    (hu1 : c * (ε * B) ≤ |u|) (hts : |u / B| < c * s₀) :
    ‖stepCharFun (tiltedStepLaw μ (Real.log b) hθb) (u / B)‖ ^ n ≤
      2 / (c₇ * (ε * B)) ^ 2 * |u| ^ (-2 : ℤ) := by
  set ν := tiltedStepLaw μ (Real.log b) hθb with hν
  have hu0 : 0 < |u| := lt_of_lt_of_le (by positivity) hu1
  have habst : |u / B| = |u| / B := by rw [abs_div, abs_of_pos hBpos]
  have hzpow : |u| ^ (-2 : ℤ) = 1 / u ^ 2 := by rw [zpow_neg, zpow_ofNat, sq_abs, one_div]
  have hφ0 := norm_nonneg (stepCharFun ν (u / B))
  have hφ1 : ‖stepCharFun ν (u / B)‖ ≤ 1 := by
    rw [← norm_centeredStepCharFun]
    exact norm_centeredStepCharFun_le _ _
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = |u / B| / c := ⟨_, rfl⟩
  have hcs : c * s = |u / B| := by rw [hsdef, mul_div_cancel₀ _ hc0.ne']
  have hsε : ε ≤ s := by
    rw [hsdef, le_div_iff₀ hc0, habst, le_div_iff₀ hBpos]
    linarith
  have hss₀ : s < s₀ := by
    rw [hsdef, div_lt_iff₀ hc0]
    linarith
  have hs0 : 0 < s := lt_of_lt_of_le hεn hsε
  have hb'1 : 1 - s < 1 := by linarith
  have hb'0 : 0 < 1 - s := by linarith
  have hθ' := bd_summable_tilt μ hb'0 hb'1
  obtain ⟨hZs, hVvs, hlos, -, -⟩ := hU s hs0 hss₀
  have hedge' := hedge (1 - s) (by linarith) hb'1 hθ' (u / B) (by rw [sub_sub_cancel, hcs])
  have hWs := bd_W_eq μ hb'0 hb'1 hθ' (u / B)
  have hWb := bd_W_eq μ hbn0 hbn1 hθb (u / B)
  have hWm := bd_W_mono μ hb'0.le (by linarith : 1 - s ≤ b) hbn1 (u / B)
  have hφs0 := norm_nonneg (stepCharFun (tiltedStepLaw μ (Real.log (1 - s)) hθ') (u / B))
  have hφs1 : ‖stepCharFun (tiltedStepLaw μ (Real.log (1 - s)) hθ') (u / B)‖ ≤ 1 := by
    rw [← norm_centeredStepCharFun]
    exact norm_centeredStepCharFun_le _ _
  have hsq_s : ‖stepCharFun (tiltedStepLaw μ (Real.log (1 - s)) hθ') (u / B)‖ ^ 2 ≤
      ‖stepCharFun (tiltedStepLaw μ (Real.log (1 - s)) hθ') (u / B)‖ := by
    rw [sq]
    exact mul_le_of_le_one_left hφs0 hφs1
  have hdef_s : bdV μ (1 - s) * (u / B) ^ 2 / 4 ≤
      1 - ‖stepCharFun (tiltedStepLaw μ (Real.log (1 - s)) hθ') (u / B)‖ ^ 2 := by
    linarith
  have hW1 : bdV μ (1 - s) * (u / B) ^ 2 / 16 ≤ bdW μ (1 - s) (u / B) := by
    rw [← hWs]
    have hZ2 : (1 / 2 : ℝ) ^ 2 ≤ bdZ μ 0 (1 - s) ^ 2 := pow_le_pow_left₀ (by norm_num) hZs 2
    have hd0 : 0 ≤ bdV μ (1 - s) * (u / B) ^ 2 / 4 :=
      div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by norm_num)
    have h := mul_le_mul hZ2 hdef_s hd0 (sq_nonneg _)
    linarith
  have hZb1 := bd_Z0_le_one μ hbn0.le hbn1
  have hZb0 := bd_Z0_pos μ hbn0 hbn1
  have hdef_b : bdV μ (1 - s) * (u / B) ^ 2 / 16 ≤ 1 - ‖stepCharFun ν (u / B)‖ ^ 2 := by
    have h1 : bdV μ (1 - s) * (u / B) ^ 2 / 16 ≤
        bdZ μ 0 b ^ 2 * (1 - ‖stepCharFun ν (u / B)‖ ^ 2) := by
      linarith
    have hsqb : ‖stepCharFun ν (u / B)‖ ^ 2 ≤ 1 := pow_le_one₀ hφ0 hφ1
    have hZ2b : bdZ μ 0 b ^ 2 ≤ 1 := pow_le_one₀ hZb0.le hZb1
    have h2 := mul_le_mul_of_nonneg_right hZ2b (sub_nonneg.mpr hsqb)
    linarith
  have hpowb := bd_pow_exp n hφ0
    (show ‖stepCharFun ν (u / B)‖ ^ 2 ≤ 1 - bdV μ (1 - s) * (u / B) ^ 2 / 16 by linarith)
  have ht2 : (u / B) ^ 2 = c ^ 2 * s ^ 2 := by
    rw [← sq_abs (u / B), ← hcs]
    ring
  have hDmono := bd_D_mono μ hm1 hεn.le hsε (by linarith)
  have hCs : clo * (ε * bdV μ b) ≤ Chi * (s * bdV μ (1 - s)) := by
    have h2 := mul_le_mul_of_nonneg_left hεV hclo.le
    have h3 := mul_le_mul_of_nonneg_left hDmono (mul_nonneg hclo.le hChi.le)
    have h4 := mul_le_mul_of_nonneg_left hlos hChi.le
    linarith
  have hnεV : ε * B * B / 2 ≤ n * (ε * bdV μ b) := by
    have h := mul_le_mul_of_nonneg_left hB2nV hεn.le
    linarith
  have hsB : s * B = |u| / c := by
    rw [hsdef, habst, show |u| / B / c * B = |u| / c * (B / B) by ring,
      div_self hBpos.ne', mul_one]
  have hkey : c₇ * (ε * B) * |u| ≤ n * (bdV μ (1 - s) * (u / B) ^ 2 / 16) / 2 := by
    have hA1 : 0 ≤ 2 * c ^ 2 * s * n := by positivity
    have step1 := mul_le_mul_of_nonneg_left hCs hA1
    have hA2 : 0 ≤ 2 * c ^ 2 * s * clo := by positivity
    have step2 := mul_le_mul_of_nonneg_left hnεV hA2
    have hu' : |u| = c * (s * B) := by rw [hsB, mul_div_cancel₀ _ hc0.ne']
    have e1 : c * clo * (ε * B) * |u| = 2 * c ^ 2 * s * clo * (ε * B * B / 2) := by
      rw [hu']
      ring
    have e2 : 64 * Chi * (c₇ * (ε * B) * |u|) = c * clo * (ε * B) * |u| := by
      rw [hc₇def, show 64 * Chi * (c * clo / (64 * Chi) * (ε * B) * |u|) =
        c * clo * (ε * B) * |u| * (Chi / Chi) by ring, div_self hChi.ne', mul_one]
    have e3 : 64 * Chi * (n * (bdV μ (1 - s) * (u / B) ^ 2 / 16) / 2) =
        2 * c ^ 2 * s * n * (Chi * (s * bdV μ (1 - s))) := by
      rw [ht2]
      ring
    have hfinal : 64 * Chi * (c₇ * (ε * B) * |u|) ≤
        64 * Chi * (n * (bdV μ (1 - s) * (u / B) ^ 2 / 16) / 2) := by
      rw [e2, e3, e1]
      linarith
    exact le_of_mul_le_mul_left hfinal (by positivity)
  have hc₇ : 0 < c₇ := by rw [hc₇def]; positivity
  have hexp_le : Real.exp (-(n * (bdV μ (1 - s) * (u / B) ^ 2 / 16) / 2)) ≤
      Real.exp (-(c₇ * (ε * B) * |u|)) := Real.exp_le_exp.mpr (by linarith)
  have hfin := bd_exp_neg_le (show 0 < c₇ * (ε * B) * |u| by positivity)
  calc ‖stepCharFun ν (u / B)‖ ^ n ≤ _ := hpowb
    _ ≤ _ := hexp_le
    _ ≤ 2 / (c₇ * (ε * B) * |u|) ^ 2 := hfin
    _ = 2 / (c₇ * (ε * B)) ^ 2 * |u| ^ (-2 : ℤ) := by
      rw [hzpow, ← sq_abs u]
      ring

/-- The tail bound on `[c ε B, π B]`. -/
private theorem bd_tail_bound (μ : PMF ℕ) (hm1 : Summable fun k : ℕ => (k : ℝ) * (μ k).toReal)
    {b ε B u c c₇ clo Chi s₀ v₀ q : ℝ} (n : ℕ)
    (hθb : Summable (fun k : ℕ => Real.exp (Real.log b * (k : ℝ)) * (μ k).toReal))
    (hbn0 : 0 < b) (hbn1 : b < 1) (hεdef : 1 - b = ε) (hεn : 0 < ε) (hBpos : 0 < B)
    (hc0 : 0 < c) (hclo : 0 < clo) (hChi : 0 < Chi) (hc₇def : c₇ = c * clo / (64 * Chi))
    (hq0 : 0 ≤ q) (hs₀1 : s₀ ≤ 1 / 2) (hv₀ : 0 < v₀) (hU : ∀ s : ℝ, 0 < s → s < s₀ →
      1 / 2 ≤ bdZ μ 0 (1 - s) ∧ v₀ ≤ bdV μ (1 - s) ∧ clo * bdD μ s ≤ s * bdV μ (1 - s) ∧
        s * bdV μ (1 - s) ≤ Chi * bdD μ s ∧ bdV μ (1 - s) * (c * s) ^ 2 ≤ 2)
    (hedge : ∀ b' : ℝ, 1 - s₀ < b' → b' < 1 →
      ∀ hθ' : Summable (fun k : ℕ => Real.exp (Real.log b' * (k : ℝ)) * (μ k).toReal),
      ∀ t : ℝ, |t| ≤ c * (1 - b') →
        ‖stepCharFun (tiltedStepLaw μ (Real.log b') hθ') t‖ ≤ 1 - bdV μ b' * t ^ 2 / 4)
    (hfar : ∀ b' : ℝ, 1 - s₀ ≤ b' → b' < 1 →
      ∀ hθ' : Summable (fun k : ℕ => Real.exp (Real.log b' * (k : ℝ)) * (μ k).toReal),
      ∀ t : ℝ, c * s₀ ≤ |t| → |t| ≤ Real.pi →
        ‖stepCharFun (tiltedStepLaw μ (Real.log b') hθ') t‖ ≤ q)
    (hb₀ : 1 - s₀ < b) (hεV : ε * bdV μ b ≤ Chi * bdD μ ε)
    (hB2nV : B ^ 2 ≤ 2 * ((n : ℝ) * bdV μ b))
    (hu1 : c * (ε * B) ≤ |u|) (hu2 : |u| ≤ B * Real.pi) :
    ‖centeredStepCharFun (tiltedStepLaw μ (Real.log b) hθb) (u / B)‖ ^ n ≤
      (2 / (c₇ * (ε * B)) ^ 2 + q ^ n * (Real.pi * B) ^ 2) * |u| ^ (-2 : ℤ) := by
  rw [norm_centeredStepCharFun]
  have hu0 : 0 < |u| := lt_of_lt_of_le (by positivity) hu1
  have habst : |u / B| = |u| / B := by rw [abs_div, abs_of_pos hBpos]
  have hzpow : |u| ^ (-2 : ℤ) = 1 / u ^ 2 := by rw [zpow_neg, zpow_ofNat, sq_abs, one_div]
  have hφ0 := norm_nonneg (stepCharFun (tiltedStepLaw μ (Real.log b) hθb) (u / B))
  have hc₇ : 0 < c₇ := by rw [hc₇def]; positivity
  have hDpos : 0 ≤ 2 / (c₇ * (ε * B)) ^ 2 * |u| ^ (-2 : ℤ) := by positivity
  have hQpos : 0 ≤ q ^ n * (Real.pi * B) ^ 2 * |u| ^ (-2 : ℤ) := by positivity
  by_cases hts : |u / B| < c * s₀
  · have h := bd_stable_bound μ hm1 n hθb hbn0 hbn1 hεdef hεn hBpos hc0 hclo hChi hc₇def hs₀1
      hv₀ hU hedge hεV hB2nV hu1 hts
    rw [add_mul]
    linarith
  · push Not at hts
    have hfarb := hfar b hb₀.le hbn1 hθb (u / B) hts
      (by rw [habst, div_le_iff₀ hBpos]; linarith)
    have h1 : ‖stepCharFun (tiltedStepLaw μ (Real.log b) hθb) (u / B)‖ ^ n ≤ q ^ n :=
      pow_le_pow_left₀ hφ0 hfarb n
    have h2 : q ^ n ≤ q ^ n * (Real.pi * B) ^ 2 * |u| ^ (-2 : ℤ) := by
      rw [hzpow]
      have hu2' : u ^ 2 ≤ (Real.pi * B) ^ 2 := by
        rw [← sq_abs u]
        exact pow_le_pow_left₀ (abs_nonneg u) (by linarith) 2
      have hu2pos : 0 < u ^ 2 := by
        rw [← sq_abs]
        positivity
      rw [mul_one_div, le_div_iff₀ hu2pos]
      exact mul_le_mul_of_nonneg_left hu2' (pow_nonneg hq0 n)
    rw [add_mul]
    linarith

private theorem bd_final_le {err A E1 E2 E3 F1 F2 F3 G1 G2 : ℝ} (hA : 0 ≤ A)
    (hrow : err ≤ (2 * Real.pi)⁻¹ * (2 * A * (E1 + E2 + E3) + 4 * Real.exp (-A) + 2 * G1))
    (h1 : E1 ≤ F1) (h2 : E2 = F2) (h3 : E3 = F3) (h4 : G1 ≤ G2) :
    err ≤ (2 * Real.pi)⁻¹ * (4 * Real.exp (-A)) +
      (2 * Real.pi)⁻¹ * (2 * A * (F1 + F2 + F3) + 2 * G2) := by
  have hpi : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ := by positivity
  have hs : 2 * A * (E1 + E2 + E3) + 4 * Real.exp (-A) + 2 * G1 ≤
      2 * A * (F1 + F2 + F3) + 4 * Real.exp (-A) + 2 * G2 := by
    have h := mul_le_mul_of_nonneg_left (show E1 + E2 + E3 ≤ F1 + F2 + F3 by linarith) hA
    linarith
  have hm := mul_le_mul_of_nonneg_left hs hpi
  have e : (2 * Real.pi)⁻¹ * (2 * A * (F1 + F2 + F3) + 4 * Real.exp (-A) + 2 * G2) =
      (2 * Real.pi)⁻¹ * (4 * Real.exp (-A)) + (2 * Real.pi)⁻¹ * (2 * A * (F1 + F2 + F3) + 2 * G2) :=
    by ring
  linarith

/-- Elementary consequences of the row hypotheses. -/
private theorem bd_row_prep {V ε B : ℝ} {n : ℕ} (hn1 : 1 ≤ n) (hεn : 0 < ε) (hV0 : 0 < V)
    (hεV1 : ε * V < 1) (hBrn1 : 1 / 2 < B ^ 2 / ((n : ℝ) * V))
    (hBrn2 : B ^ 2 / ((n : ℝ) * V) < 2) (hT2 : 2 ≤ ε * B) :
    0 < B ∧ B ^ 2 ≤ 2 * ((n : ℝ) * V) ∧ (n : ℝ) * V ≤ 2 * B ^ 2 ∧ B / ε ≤ 2 * n * n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hnV : 0 < (n : ℝ) * V := mul_pos hn0 hV0
  have hB2nV : B ^ 2 ≤ 2 * ((n : ℝ) * V) := by
    rw [div_lt_iff₀ hnV] at hBrn2
    linarith
  have hnV2B : (n : ℝ) * V ≤ 2 * B ^ 2 := by
    rw [lt_div_iff₀ hnV] at hBrn1
    linarith
  have hBpos : 0 < B := by
    by_contra hcon
    push Not at hcon
    have : ε * B ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hεn.le hcon
    linarith
  have hnε : 1 ≤ (n : ℝ) * ε := by
    have h1 := mul_le_mul_of_nonneg_left hεV1.le (mul_nonneg hn0.le hεn.le)
    have h2 := mul_le_mul_of_nonneg_left hB2nV (sq_nonneg ε)
    have h3 : (2 : ℝ) ^ 2 ≤ (ε * B) ^ 2 := pow_le_pow_left₀ (by norm_num) hT2 2
    have e1 : (ε * B) ^ 2 = ε ^ 2 * B ^ 2 := by ring
    have e2 : (n : ℝ) * ε * (ε * V) = ε ^ 2 * ((n : ℝ) * V) := by ring
    linarith
  have hVn : V ≤ n := by
    have h := mul_le_mul_of_nonneg_left hεV1.le hn0.le
    have h' := mul_le_mul_of_nonneg_left hnε hV0.le
    have e : V * ((n : ℝ) * ε) = (n : ℝ) * (ε * V) := by ring
    linarith
  have hBn : B ≤ 2 * n := by
    have h1 : B ^ 2 ≤ (2 * n) ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hVn (by positivity : (0 : ℝ) ≤ 2 * n)
      have e : (2 * (n : ℝ)) ^ 2 = 2 * n * n + 2 * n * n := by ring
      have hn2 : 0 ≤ 2 * (n : ℝ) * n := by positivity
      linarith
    exact (pow_le_pow_iff_left₀ hBpos.le (by positivity) two_ne_zero).mp h1
  have hBε : B / ε ≤ 2 * n * n := by
    rw [div_le_iff₀ hεn]
    have h := mul_le_mul_of_nonneg_left hnε (by positivity : (0 : ℝ) ≤ 2 * n)
    have e : 2 * (n : ℝ) * ((n : ℝ) * ε) = 2 * n * n * ε := by ring
    linarith
  exact ⟨hBpos, hB2nV, hnV2B, hBε⟩

/-- One row of the boundary local limit theorem. -/
private theorem bd_row_step (μ : PMF ℕ) (hm1 : Summable fun k : ℕ => (k : ℝ) * (μ k).toReal)
    {b ε B c c₇ clo Chi s₀ v₀ q C₃ A : ℝ} {xn : ℕ} (n : ℕ) (z : ℤ)
    (hθb : Summable (fun k : ℕ => Real.exp (Real.log b * (k : ℝ)) * (μ k).toReal))
    (hbn0 : 0 < b) (hbn1 : b < 1) (hεdef : 1 - b = ε) (hεn : 0 < ε) (hn1 : 1 ≤ n)
    (hc0 : 0 < c) (hc4 : c ≤ 1 / 4) (hclo : 0 < clo) (hChi : 0 < Chi)
    (hc₇def : c₇ = c * clo / (64 * Chi)) (hq0 : 0 ≤ q) (hC₃0 : 0 < C₃)
    (hs₀1 : s₀ ≤ 1 / 2) (hU : ∀ s : ℝ, 0 < s → s < s₀ →
      1 / 2 ≤ bdZ μ 0 (1 - s) ∧ v₀ ≤ bdV μ (1 - s) ∧ clo * bdD μ s ≤ s * bdV μ (1 - s) ∧
        s * bdV μ (1 - s) ≤ Chi * bdD μ s ∧ bdV μ (1 - s) * (c * s) ^ 2 ≤ 2)
    (hedge : ∀ b' : ℝ, 1 - s₀ < b' → b' < 1 →
      ∀ hθ' : Summable (fun k : ℕ => Real.exp (Real.log b' * (k : ℝ)) * (μ k).toReal),
      ∀ t : ℝ, |t| ≤ c * (1 - b') →
        ‖stepCharFun (tiltedStepLaw μ (Real.log b') hθ') t‖ ≤ 1 - bdV μ b' * t ^ 2 / 4)
    (hfar : ∀ b' : ℝ, 1 - s₀ ≤ b' → b' < 1 →
      ∀ hθ' : Summable (fun k : ℕ => Real.exp (Real.log b' * (k : ℝ)) * (μ k).toReal),
      ∀ t : ℝ, c * s₀ ≤ |t| → |t| ≤ Real.pi →
        ‖stepCharFun (tiltedStepLaw μ (Real.log b') hθ') t‖ ≤ q)
    (hb₀ : 1 - s₀ < b)
    (hthirdb : stepThirdCentralMoment (tiltedStepLaw μ (Real.log b) hθb) ≤
      C₃ * stepVariance (tiltedStepLaw μ (Real.log b) hθb) / ε)
    (hVv : v₀ ≤ bdV μ b) (hv₀ : 0 < v₀) (hεV : ε * bdV μ b ≤ Chi * bdD μ ε)
    (hεV1 : ε * bdV μ b < 1)
    (hBrn1 : 1 / 2 < B ^ 2 / ((n : ℝ) * bdV μ b)) (hBrn2 : B ^ 2 / ((n : ℝ) * bdV μ b) < 2)
    (hTn : max (A / c) 2 ≤ ε * B) (hA8 : 8 ≤ A) (hnA : 2 * A ^ 2 ≤ (n : ℝ))
    (hd2n : |(n : ℝ) * bdV μ b / B ^ 2 - 1| * A ^ 2 < 2)
    (hmn : stepMean (tiltedStepLaw μ (Real.log b) hθb) = (xn : ℝ) / (n : ℝ)) :
    |B * (sumMeasureZ (tiltedStepLaw μ (Real.log b) hθb) n {(xn : ℤ) + z}).toReal -
      normalDensity 1 ((z : ℝ) / B)| ≤ (2 * Real.pi)⁻¹ * (4 * Real.exp (-A)) +
        (2 * Real.pi)⁻¹ * (2 * A * (16 * C₃ * A ^ 3 / (ε * B) + 4 * A ^ 4 / n +
          |(n : ℝ) * bdV μ b / B ^ 2 - 1| * A ^ 2) + 2 * (2 / (c * c₇ ^ 2 * (ε * B) ^ 3) +
            2 * Real.pi ^ 2 / c * ((n : ℝ) ^ 2 * q ^ n))) := by
  set ν : PMF ℕ := tiltedStepLaw μ (Real.log b) hθb with hνdef
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hV0 : 0 < bdV μ b := by linarith
  have hTA : A / c ≤ ε * B := le_trans (le_max_left _ _) hTn
  obtain ⟨hBpos, hB2nV, hnV2B, hBε⟩ := bd_row_prep hn1 hεn hV0 hεV1 hBrn1 hBrn2
    (le_trans (le_max_right _ _) hTn)
  have hVν : stepVariance ν = bdV μ b := bd_tilt_var μ hbn0 hθb
  set σ : ℝ := Real.sqrt (stepVariance ν) with hσdef
  have hσpos : 0 < σ := Real.sqrt_pos.mpr (by rw [hVν]; exact hV0)
  have hσ2 : σ ^ 2 = bdV μ b := by rw [hσdef, Real.sq_sqrt (by rw [hVν]; exact hV0.le), hVν]
  have hnm : (n : ℝ) * stepMean ν = xn := by
    rw [hmn, mul_div_cancel₀ _ hn0.ne']
  have hden : ε * B / 2 ≤ ε * σ * Real.sqrt n := by
    have hsq : (ε * B / 2) ^ 2 ≤ (ε * σ * Real.sqrt n) ^ 2 := by
      have e1 : (ε * B / 2) ^ 2 = ε ^ 2 * B ^ 2 / 4 := by ring
      have e2 : (ε * σ * Real.sqrt n) ^ 2 = ε ^ 2 * (σ ^ 2 * Real.sqrt n ^ 2) := by ring
      rw [e1, e2, hσ2, Real.sq_sqrt hn0.le]
      have h := mul_le_mul_of_nonneg_left hB2nV (sq_nonneg ε)
      have e3 : bdV μ b * (n : ℝ) = (n : ℝ) * bdV μ b := by ring
      rw [e3]
      linarith [sq_nonneg ε, mul_nonneg (sq_nonneg ε) (mul_pos hn0 hV0).le]
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hsq
  have hL : stepThirdCentralMoment ν ≤ C₃ / (ε * σ) * σ ^ 3 := by
    rw [hVν] at hthirdb
    calc stepThirdCentralMoment ν ≤ C₃ * bdV μ b / ε := hthirdb
      _ = C₃ / (ε * σ) * σ ^ 3 := by
        rw [← hσ2, show C₃ / (ε * σ) * σ ^ 3 = C₃ * σ ^ 2 / ε * (σ / σ) by ring,
          div_self hσpos.ne', mul_one]
  have hL0 : 0 ≤ C₃ / (ε * σ) := by positivity
  have hκσ : σ * Real.sqrt n ≤ 2 * B := by
    have hsq : (σ * Real.sqrt n) ^ 2 ≤ (2 * B) ^ 2 := by
      have e1 : (σ * Real.sqrt n) ^ 2 = σ ^ 2 * Real.sqrt n ^ 2 := by ring
      rw [e1, hσ2, Real.sq_sqrt hn0.le]
      have e2 : bdV μ b * (n : ℝ) = (n : ℝ) * bdV μ b := by ring
      have e3 : (2 * B) ^ 2 = 4 * B ^ 2 := by ring
      rw [e2, e3]
      linarith [sq_nonneg B]
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hsq
  have hAX : A ≤ c * (ε * B) := by
    rw [div_le_iff₀ hc0] at hTA
    linarith
  have hXB : c * (ε * B) ≤ B * Real.pi := by
    have hεs : ε ≤ 1 / 2 := by linarith
    have h : c * ε ≤ Real.pi := by
      have : c * ε ≤ 1 / 4 * (1 / 2) := mul_le_mul hc4 hεs hεn.le (by norm_num)
      linarith [Real.two_le_pi]
    have h' := mul_le_mul_of_nonneg_right h hBpos.le
    linarith
  have hd2 : |σ ^ 2 * n / B ^ 2 - 1| * A ^ 2 ≤ 2 := by
    rw [hσ2, mul_comm (bdV μ b)]
    exact hd2n.le
  have hgauss : ∀ u : ℝ, A ≤ |u| → |u| ≤ c * (ε * B) →
      ‖centeredStepCharFun ν (u / B)‖ ^ n ≤ Real.exp (-(1 / 8) * |u| ^ 2) := by
    intro u _ hu
    refine bd_gauss_band ν n hBpos (a := c * ε) (fun t ht => ?_) (by rw [hVν]; exact hB2nV)
      (by linarith)
    rw [hVν]
    exact hedge b hb₀ hbn1 hθb t (by rw [hεdef]; exact ht)
  have hpow : ∀ u : ℝ, c * (ε * B) ≤ |u| → |u| ≤ B * Real.pi →
      ‖centeredStepCharFun ν (u / B)‖ ^ n ≤
        (2 / (c₇ * (ε * B)) ^ 2 + q ^ n * (Real.pi * B) ^ 2) * |u| ^ (-2 : ℤ) :=
    fun u hu1 hu2 => bd_tail_bound μ hm1 n hθb hbn0 hbn1 hεdef hεn hBpos hc0 hclo hChi hc₇def
      hq0 hs₀1 hv₀ hU hedge hfar hb₀ hεV hB2nV hu1 hu2
  have hrow := bd_row_error_le ν (xn := xn) z hn1 hσpos hσdef
    (bd_tilt_integrable μ hbn0 hbn1 hθb 1) (bd_tilt_integrable μ hbn0 hbn1 hθb 2)
    (bd_tilt_integrable μ hbn0 hbn1 hθb 3) hL hL0 hBpos hκσ hA8 hAX hXB (by positivity)
    hnA hd2 hnm hgauss hpow
  have hc₇ : 0 < c₇ := by rw [hc₇def]; positivity
  have hE1 : 8 * (C₃ / (ε * σ)) * A ^ 3 * (Real.sqrt (n : ℝ))⁻¹ ≤
      16 * C₃ * A ^ 3 / (ε * B) := by
    have e : 8 * (C₃ / (ε * σ)) * A ^ 3 * (Real.sqrt (n : ℝ))⁻¹ =
        8 * C₃ * A ^ 3 / (ε * σ * Real.sqrt n) := by ring
    rw [e]
    calc 8 * C₃ * A ^ 3 / (ε * σ * Real.sqrt n) ≤ 8 * C₃ * A ^ 3 / (ε * B / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = 16 * C₃ * A ^ 3 / (ε * B) := by ring
  have hE3 : |σ ^ 2 * n / B ^ 2 - 1| * A ^ 2 = |(n : ℝ) * bdV μ b / B ^ 2 - 1| * A ^ 2 := by
    rw [hσ2, mul_comm (bdV μ b)]
  have hE4 : (2 / (c₇ * (ε * B)) ^ 2 + q ^ n * (Real.pi * B) ^ 2) / (c * (ε * B)) ≤
      2 / (c * c₇ ^ 2 * (ε * B) ^ 3) + 2 * Real.pi ^ 2 / c * ((n : ℝ) ^ 2 * q ^ n) := by
    have e : (2 / (c₇ * (ε * B)) ^ 2 + q ^ n * (Real.pi * B) ^ 2) / (c * (ε * B)) =
        2 / (c * c₇ ^ 2 * (ε * B) ^ 3) + Real.pi ^ 2 / c * q ^ n * (B / ε) * (B / B) := by
      ring
    rw [e, div_self hBpos.ne', mul_one]
    have h : Real.pi ^ 2 / c * q ^ n * (B / ε) ≤ Real.pi ^ 2 / c * q ^ n * (2 * n * n) :=
      mul_le_mul_of_nonneg_left hBε (by positivity)
    have e2 : Real.pi ^ 2 / c * q ^ n * (2 * n * n) =
        2 * Real.pi ^ 2 / c * ((n : ℝ) ^ 2 * q ^ n) := by ring
    linarith
  have hE2 : 4 * A ^ 4 * ((n : ℝ))⁻¹ = 4 * A ^ 4 / n := by rw [div_eq_mul_inv]
  exact bd_final_le (by linarith : (0 : ℝ) ≤ A) hrow hE1 hE2 hE3 hE4

/-- **Uniform Gaussian local limit theorem at the boundary, for a general scale.** -/
private theorem bd_llt_core (μ : PMF ℕ) {α : ℝ} {L : ℝ → ℝ} {b : ℕ → ℝ} {x : ℕ → ℕ}
    (B : ℕ → ℝ)
    (hθ : ∀ n, Summable (fun k : ℕ => Real.exp (Real.log (b n) * (k : ℝ)) * (μ k).toReal))
    (hgf : IsGeneratingFunctionStable (stepIntegerMeasure μ) α L) (hα : 1 < α)
    (hspan : HasSpan (stepIntegerMeasure μ) 1)
    (hm1 : Summable fun k : ℕ => (k : ℝ) * (μ k).toReal)
    {j k : ℕ} (hjk : j ≠ k) (hj : μ j ≠ 0) (hk : μ k ≠ 0)
    (hε : Tendsto (fun n => 1 - b n) atTop (𝓝[>] 0))
    (hmatch : ∀ᶠ n in atTop,
      stepMean (movingStepLaw μ (fun n => Real.log (b n)) hθ n) = (x n : ℝ) / (n : ℝ))
    (hBratio : Tendsto (fun n => B n ^ 2 /
      ((n : ℝ) * stepVariance (movingStepLaw μ (fun n => Real.log (b n)) hθ n))) atTop (𝓝 1))
    (hTB : Tendsto (fun n => (1 - b n) * B n) atTop atTop) :
    UniformGaussianLLT (movingStepLaw μ (fun n => Real.log (b n)) hθ) B x := by
  intro η hη
  obtain ⟨C₃, s₃, hC₃, hs₃, hthird⟩ := bd_third_bound μ hgf hα hm1 hjk hj hk
  obtain ⟨clo, Chi, s₄, hclo, hChi, hs₄, hsV⟩ := bd_sV_bounds μ hgf hα hm1 hjk hj hk
  obtain ⟨v₀, c₂, hv₀, hc₂, hlow⟩ := bd_lower_bounds μ hm1 hjk hj hk
  have hm0 := bd_mean_nonneg μ
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = 1 / (4 * C₃) := ⟨_, rfl⟩
  have hC₃0 : 0 < C₃ := by linarith
  have hc0 : 0 < c := by rw [hcdef]; positivity
  have hcC : c * C₃ = 1 / 4 := by
    rw [hcdef, show 1 / (4 * C₃) * C₃ = 1 / 4 * (C₃ / C₃) by ring, div_self hC₃0.ne', mul_one]
  have hc4 : c ≤ 1 / 4 := by
    rw [hcdef, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  obtain ⟨s₅, hs₅, hD5⟩ := bd_exists_s0 ((bd_D_tendsto μ hm1).eventually
    (gt_mem_nhds (show (0 : ℝ) < 2 / (c ^ 2 * Chi) by positivity)))
  obtain ⟨s₀, hs₀def⟩ : ∃ s₀ : ℝ,
      s₀ = min (min s₃ s₄) (min s₅ (min (1 / 2) (1 / (2 * stepMean μ + 2)))) := ⟨_, rfl⟩
  have hs₀ : 0 < s₀ := by
    rw [hs₀def]
    exact lt_min (lt_min hs₃ hs₄) (lt_min hs₅ (lt_min (by norm_num) (by positivity)))
  have hs₀3 : s₀ ≤ s₃ := by rw [hs₀def]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hs₀4 : s₀ ≤ s₄ := by rw [hs₀def]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hs₀5 : s₀ ≤ s₅ := by rw [hs₀def]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hs₀h : s₀ ≤ 1 / 2 := by
    rw [hs₀def]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hs₀m : s₀ ≤ 1 / (2 * stepMean μ + 2) := by
    rw [hs₀def]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  -- uniform facts near the radius
  have hU : ∀ s : ℝ, 0 < s → s < s₀ →
      1 / 2 ≤ bdZ μ 0 (1 - s) ∧ v₀ ≤ bdV μ (1 - s) ∧ clo * bdD μ s ≤ s * bdV μ (1 - s) ∧
        s * bdV μ (1 - s) ≤ Chi * bdD μ s ∧ bdV μ (1 - s) * (c * s) ^ 2 ≤ 2 := by
    intro s hs0 hs
    obtain ⟨hZ, hV, -⟩ := hlow s hs0 (by linarith) (by linarith)
    obtain ⟨h1, h2⟩ := hsV s hs0 (by linarith)
    have hD := hD5 s hs0 (by linarith)
    refine ⟨hZ, hV, h1, h2, ?_⟩
    have hs1 : s ≤ 1 := by linarith
    have hD0 := bd_D_nonneg μ hs0.le hs1
    have h3 : bdV μ (1 - s) * (c * s) ^ 2 = c ^ 2 * s * (s * bdV μ (1 - s)) := by ring
    have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ c ^ 2 * s)
    have h6 : 0 ≤ c ^ 2 * (Chi * bdD μ s) := by positivity
    have h5 := mul_le_mul_of_nonneg_right hs1 h6
    have h7 : c ^ 2 * (Chi * bdD μ s) < 2 := by
      rw [lt_div_iff₀ (by positivity)] at hD
      linarith
    linarith
  have hthird' : ∀ b' : ℝ, 1 - s₀ < b' → b' < 1 →
      ∀ hθ' : Summable (fun k : ℕ => Real.exp (Real.log b' * (k : ℝ)) * (μ k).toReal),
      stepThirdCentralMoment (tiltedStepLaw μ (Real.log b') hθ') ≤
        C₃ * stepVariance (tiltedStepLaw μ (Real.log b') hθ') / (1 - b') := by
    intro b' hb1 hb2 hθ'
    have hθ'' : Summable (fun k : ℕ =>
        Real.exp (Real.log (1 - (1 - b')) * (k : ℝ)) * (μ k).toReal) := by
      rw [sub_sub_cancel]
      exact hθ'
    have h := hthird (1 - b') (by linarith) (by linarith) hθ''
    simpa only [sub_sub_cancel] using h
  have hedge : ∀ b' : ℝ, 1 - s₀ < b' → b' < 1 →
      ∀ hθ' : Summable (fun k : ℕ => Real.exp (Real.log b' * (k : ℝ)) * (μ k).toReal),
      ∀ t : ℝ, |t| ≤ c * (1 - b') →
        ‖stepCharFun (tiltedStepLaw μ (Real.log b') hθ') t‖ ≤ 1 - bdV μ b' * t ^ 2 / 4 := by
    intro b' hb1 hb2 hθ' t ht
    have hb0 : 0 < b' := by linarith
    have hV : stepVariance (tiltedStepLaw μ (Real.log b') hθ') = bdV μ b' :=
      bd_tilt_var μ hb0 hθ'
    obtain ⟨-, hVv, -, -, hVs⟩ := hU (1 - b') (by linarith) (by linarith)
    rw [sub_sub_cancel] at hVv hVs
    have h := bd_edge_gen (tiltedStepLaw μ (Real.log b') hθ')
      (bd_tilt_integrable μ hb0 hb2 hθ' 1) (bd_tilt_integrable μ hb0 hb2 hθ' 2)
      (bd_tilt_integrable μ hb0 hb2 hθ' 3) (by linarith : 0 < 1 - b') hc0.le hcC
      (hthird' b' hb1 hb2 hθ') (by rw [hV]; linarith) (by rw [hV]; exact hVs) ht
    rwa [hV] at h
  -- the far region
  have hcs₀ : c * s₀ ≤ Real.pi := by
    have h : c * s₀ ≤ 1 / 4 * (1 / 2) := mul_le_mul hc4 hs₀h hs₀.le (by norm_num)
    linarith [Real.two_le_pi]
  obtain ⟨q, hq0, hq1, hfar⟩ := bd_far_bound μ hspan (b₀ := 1 - s₀) (δ := c * s₀)
    (by linarith) (by linarith) (by positivity) hcs₀
  -- the cutoff `A`
  have hexpA : Tendsto (fun A : ℝ => (2 * Real.pi)⁻¹ * (4 * Real.exp (-A))) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.const_mul ((2 * Real.pi)⁻¹ * 4)
    simpa [mul_assoc] using h
  obtain ⟨A, hA8, hAε⟩ := ((eventually_ge_atTop (8 : ℝ)).and
    (hexpA.eventually_lt_const (by positivity : (0 : ℝ) < η / 2))).exists
  obtain ⟨c₇, hc₇def⟩ : ∃ c₇ : ℝ, c₇ = c * clo / (64 * Chi) := ⟨_, rfl⟩
  have hc₇ : 0 < c₇ := by rw [hc₇def]; positivity
  -- limits along the rows
  have hεI : ∀ᶠ n in atTop, 0 < 1 - b n ∧ 1 - b n < s₀ :=
    hε.eventually (Ioo_mem_nhdsGT hs₀)
  have hBr : Tendsto (fun n => B n ^ 2 / ((n : ℝ) * bdV μ (b n))) atTop (𝓝 1) := by
    refine hBratio.congr' ?_
    filter_upwards [hεI] with n hn
    have hb0 : 0 < b n := by linarith [hn.2]
    rw [show movingStepLaw μ (fun n => Real.log (b n)) hθ n =
      tiltedStepLaw μ (Real.log (b n)) (hθ n) from rfl, bd_tilt_var μ hb0 (hθ n)]
    rfl
  have hBr' : Tendsto (fun n : ℕ => (n : ℝ) * bdV μ (b n) / B n ^ 2) atTop (𝓝 1) := by
    have h := hBr.inv₀ one_ne_zero
    rw [inv_one] at h
    exact h.congr (fun n => inv_div _ _)
  have hDε : ∀ᶠ n in atTop, bdD μ (1 - b n) < 1 / Chi :=
    ((bd_D_tendsto μ hm1).comp hε).eventually (gt_mem_nhds (by positivity))
  have hd2ev : ∀ᶠ n : ℕ in atTop, |(n : ℝ) * bdV μ (b n) / B n ^ 2 - 1| * A ^ 2 < 2 := by
    have h := ((hBr'.sub_const 1).abs).mul_const (A ^ 2)
    rw [sub_self, abs_zero, zero_mul] at h
    exact h.eventually (gt_mem_nhds (by norm_num))
  have hF : Tendsto (fun n : ℕ => (2 * Real.pi)⁻¹ * (2 * A * (16 * C₃ * A ^ 3 /
      ((1 - b n) * B n) + 4 * A ^ 4 / n + |(n : ℝ) * bdV μ (b n) / B n ^ 2 - 1| * A ^ 2) +
        2 * (2 / (c * c₇ ^ 2 * ((1 - b n) * B n) ^ 3) +
          2 * Real.pi ^ 2 / c * ((n : ℝ) ^ 2 * q ^ n)))) atTop (𝓝 0) := by
    have t1 : Tendsto (fun n => 16 * C₃ * A ^ 3 / ((1 - b n) * B n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hTB
    have t2 : Tendsto (fun n : ℕ => 4 * A ^ 4 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have t3 : Tendsto (fun n : ℕ => |(n : ℝ) * bdV μ (b n) / B n ^ 2 - 1| * A ^ 2) atTop
        (𝓝 0) := by
      have h := ((hBr'.sub_const 1).abs).mul_const (A ^ 2)
      rwa [sub_self, abs_zero, zero_mul] at h
    have t4 : Tendsto (fun n => 2 / (c * c₇ ^ 2 * ((1 - b n) * B n) ^ 3)) atTop (𝓝 0) := by
      apply tendsto_const_nhds.div_atTop
      exact Tendsto.const_mul_atTop (by positivity)
        ((tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).comp hTB)
    have t5 : Tendsto (fun n : ℕ => 2 * Real.pi ^ 2 / c * ((n : ℝ) ^ 2 * q ^ n)) atTop (𝓝 0) := by
      have h := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 2
        (by rw [abs_of_nonneg hq0]; exact hq1)).const_mul (2 * Real.pi ^ 2 / c)
      rwa [mul_zero] at h
    have h := ((((t1.add t2).add t3).const_mul (2 * A)).add ((t4.add t5).const_mul 2)).const_mul
      (2 * Real.pi)⁻¹
    simpa using h
  filter_upwards [hεI, eventually_ge_atTop 1,
    hBr.eventually (Ioo_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1) (by norm_num : (1 : ℝ) < 2)),
    hTB.eventually_ge_atTop (max (A / c) 2), eventually_ge_atTop ⌈2 * A ^ 2⌉₊, hDε, hd2ev,
    hmatch, hF.eventually (gt_mem_nhds (half_pos hη))]
    with n hεn' hn1 hBrn hTn hnA hDn hd2n hmn hFn z
  obtain ⟨hεn, hεs⟩ := hεn'
  have hbn1 : b n < 1 := by linarith
  have hbn0 : 0 < b n := by linarith
  have hb₀ : 1 - s₀ < b n := by linarith
  obtain ⟨-, hVvn, -, hεV, -⟩ := hU (1 - b n) hεn hεs
  rw [sub_sub_cancel] at hVvn hεV
  have hκn := hthird' (b n) hb₀ hbn1 (hθ n)
  have hεV1 : (1 - b n) * bdV μ (b n) < 1 := by
    have h := mul_lt_mul_of_pos_left hDn hChi
    rw [mul_one_div_cancel hChi.ne'] at h
    linarith
  have hnA' : 2 * A ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hnA)
  have hstep := bd_row_step μ hm1 n z (hθ n) hbn0 hbn1 rfl hεn hn1 hc0 hc4 hclo hChi hc₇def hq0
    hC₃0 hs₀h hU hedge hfar hb₀ hκn hVvn hv₀ hεV hεV1 hBrn.1 hBrn.2 hTn hA8 hnA' hd2n hmn
  show |B n * (sumMeasureZ (tiltedStepLaw μ (Real.log (b n)) (hθ n)) n {(x n : ℤ) + z}).toReal -
    normalDensity 1 ((z : ℝ) / B n)| < η
  linarith

end BGW.Probability.BridgeConvergence
