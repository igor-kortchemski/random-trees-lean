/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.Attraction.BoundaryGaussianLLTAuxBounds
public import BGW.ContinuumTrees.BridgeConvergence.TriangularMoments
import all BGW.StableTrees.Attraction.BoundaryGaussianLLTAuxBounds

/-!
# Higher moment bounds at the critical Gaussian boundary

The fourth damped moment is compared with the third moment at half the damping. Together with
the third-central-moment estimate and regular variation, this gives the uniform bound used in
both the Lyapunov estimate and the weak law for raw squares.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BigOperators

namespace BGW.Probability.BridgeConvergence

open BGW.Probability.RandomWalk BGW.StableTrees.Attraction

namespace CriticalGaussianBoundary

variable (μ : PMF ℕ) {α : ℝ} {L : ℝ → ℝ}

/-- The fourth damped moment is damped again by half of the distance to the radius. -/
private theorem bd_Z4_le {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    bdZ μ 4 (1 - ε) ≤ 2 / ε * bdZ μ 3 (1 - ε / 2) := by
  unfold bdZ
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun k => ?_) (bd_summable_poly μ 4 (by linarith) (by linarith))
    ((bd_summable_poly μ 3 (by linarith) (by linarith)).mul_left _)
  have hd := bd_damp k h0 h1.le
  have hc : 0 ≤ (k : ℝ) ^ 3 * (μ k).toReal := by
    have := bd_a_nonneg μ k
    positivity
  calc
    (k : ℝ) ^ 4 * (μ k).toReal * (1 - ε) ^ k =
        ((k : ℝ) ^ 3 * (μ k).toReal) * ((k : ℝ) * (1 - ε) ^ k) := by ring
    _ ≤ ((k : ℝ) ^ 3 * (μ k).toReal) * (2 / ε * (1 - ε / 2) ^ k) :=
      mul_le_mul_of_nonneg_left hd hc
    _ = 2 / ε * ((k : ℝ) ^ 3 * (μ k).toReal * (1 - ε / 2) ^ k) := by ring

private theorem bd_summable_weights (ν : PMF ℕ) :
    Summable (fun k : ℕ => (ν k).toReal) :=
  ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)

private theorem bd_summable_centered_cube (ν : PMF ℕ)
    (h3 : Summable (fun k : ℕ => (k : ℝ) ^ 3 * (ν k).toReal)) :
    Summable (fun k : ℕ => |(k : ℝ) - stepMean ν| ^ 3 * (ν k).toReal) := by
  apply Summable.of_nonneg_of_le (fun k => by positivity)
    _ ((h3.mul_left 4).add ((bd_summable_weights ν).mul_left (4 * stepMean ν ^ 3)))
  intro k
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hm : 0 ≤ stepMean ν := stepMean_nonneg ν
  have habs : |(k : ℝ) - stepMean ν| ≤ k + stepMean ν := by
    rw [abs_le]
    constructor <;> linarith
  have hpow := pow_le_pow_left₀ (abs_nonneg _) habs 3
  have hc : |(k : ℝ) - stepMean ν| ^ 3 ≤ 4 * ((k : ℝ) ^ 3 + stepMean ν ^ 3) := by
    have hm' := hm
    nlinarith [sq_nonneg ((k : ℝ) - stepMean ν),
      mul_nonneg (add_nonneg hk hm) (sq_nonneg ((k : ℝ) - stepMean ν))]
  convert mul_le_mul_of_nonneg_right hc (ENNReal.toReal_nonneg : 0 ≤ (ν k).toReal) using 1
  ring

private theorem bd_integrable_centered_cube {ν : PMF ℕ}
    (h3 : Summable (fun k : ℕ => (k : ℝ) ^ 3 * (ν k).toReal)) :
    Integrable (fun k : ℕ => |(k : ℝ) - stepMean ν| ^ 3) ν.toMeasure := by
  rw [integrable_pmf_iff]
  apply (bd_summable_centered_cube ν h3).congr
  intro k
  rw [Real.norm_of_nonneg (by positivity)]
  ring

private theorem bd_third_central_eq_tsum (ν : PMF ℕ)
    (h3 : Summable (fun k : ℕ => (k : ℝ) ^ 3 * (ν k).toReal)) :
    stepThirdCentralMoment ν =
      ∑' k : ℕ, |(k : ℝ) - stepMean ν| ^ 3 * (ν k).toReal := by
  unfold stepThirdCentralMoment stepRealMeasure
  rw [integral_map (measurable_of_countable _).aemeasurable (by fun_prop),
    PMF.integral_eq_tsum _ _ (bd_integrable_centered_cube h3)]
  exact tsum_congr fun k => by rw [smul_eq_mul, mul_comm]

private theorem bd_cube_le_centered_add (k : ℕ) (m : ℝ) (_hm : 0 ≤ m) :
    (k : ℝ) ^ 3 ≤ |(k : ℝ) - m| ^ 3 + 3 * m * (k : ℝ) ^ 2 := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  by_cases hkm : m ≤ k
  · rw [abs_of_nonneg (by linarith : 0 ≤ (k : ℝ) - m)]
    have he : (k : ℝ) ^ 3 = ((k : ℝ) - m) ^ 3 + 3 * m * (k : ℝ) ^ 2 -
        m ^ 2 * (3 * k - m) := by ring
    have hp : 0 ≤ m ^ 2 * (3 * (k : ℝ) - m) :=
      mul_nonneg (sq_nonneg m) (by linarith)
    linarith
  · have hklt : (k : ℝ) < m := lt_of_not_ge hkm
    have hp : (k : ℝ) ^ 3 ≤ 3 * m * (k : ℝ) ^ 2 := by
      have hq : 0 ≤ (k : ℝ) ^ 2 * (3 * m - k) :=
        mul_nonneg (sq_nonneg _) (by linarith)
      nlinarith
    linarith [pow_nonneg (abs_nonneg ((k : ℝ) - m)) 3]

private theorem bd_raw_three_le (ν : PMF ℕ)
    (h2 : Summable (fun k : ℕ => (k : ℝ) ^ 2 * (ν k).toReal))
    (h3 : Summable (fun k : ℕ => (k : ℝ) ^ 3 * (ν k).toReal)) :
    stepRawMoment ν 3 ≤ stepThirdCentralMoment ν + 3 * stepMean ν * stepRawMoment ν 2 := by
  rw [bd_third_central_eq_tsum ν h3]
  unfold stepRawMoment
  rw [← tsum_mul_left, ← Summable.tsum_add (bd_summable_centered_cube ν h3) (h2.mul_left _)]
  refine Summable.tsum_le_tsum (fun k => ?_) h3
    ((bd_summable_centered_cube ν h3).add (h2.mul_left _))
  have hc := bd_cube_le_centered_add k (stepMean ν) (stepMean_nonneg ν)
  convert mul_le_mul_of_nonneg_right hc (ENNReal.toReal_nonneg : 0 ≤ (ν k).toReal) using 1
  ring

private theorem bd_Q_half_le (hgf : IsGeneratingFunctionStable (stepIntegerMeasure μ) α L)
    (hα : 1 < α) (hm1 : Summable fun k : ℕ => (k : ℝ) * (μ k).toReal) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ ε : ℝ, 0 < ε → ε < s₀ → bdQ μ (ε / 2) ≤ 8 * bdQ μ ε := by
  have hρ := bd_PQ μ hgf hα hm1
  have hρ2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (α - 1) * bdD μ ε / (ε * bdQ μ ε) < 2 :=
    hρ.eventually (gt_mem_nhds (by norm_num))
  have hhalf : Tendsto (fun ε : ℝ => (1 / 2 : ℝ) * ε) (𝓝[>] 0) (𝓝[>] 0) :=
    bd_cmul_tendsto (by norm_num)
  have hρh : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      1 / 2 < (α - 1) * bdD μ (1 / 2 * ε) / (1 / 2 * ε * bdQ μ (1 / 2 * ε)) :=
    hhalf.eventually (hρ.eventually (lt_mem_nhds (by norm_num)))
  have hQ := bd_Q_pos μ hgf hα hm1
  have hQh := hhalf.eventually hQ
  obtain ⟨s₀, hs₀, hall⟩ := bd_exists_s0
    (hρ2.and (hρh.and (hQ.and (hQh.and (bd_small_eventually μ)))))
  refine ⟨s₀, hs₀, fun ε hε0 hεs => ?_⟩
  obtain ⟨h2, hh, hQ, hQh, hsmall⟩ := hall ε hε0 hεs
  have hε2 : 0 < ε / 2 := by positivity
  have he : (1 / 2 : ℝ) * ε = ε / 2 := by ring
  rw [he] at hh hQh
  have hεQ : 0 < ε * bdQ μ ε := mul_pos hε0 hQ
  have hεQ2 : 0 < ε / 2 * bdQ μ (ε / 2) := mul_pos hε2 hQh
  have ha := (div_lt_iff₀ hεQ).mp h2
  have hb := (lt_div_iff₀ hεQ2).mp hh
  have hε1 : ε ≤ 1 := (lt_min_iff.mp hsmall).1.le.trans (by norm_num)
  have hDm := bd_D_mono μ hm1 hε2.le (by linarith : ε / 2 ≤ ε) hε1
  have hDm' := mul_le_mul_of_nonneg_left hDm (by linarith : (0 : ℝ) ≤ α - 1)
  have key : ε * bdQ μ (ε / 2) < ε * (8 * bdQ μ ε) := by linarith
  exact (lt_of_mul_lt_mul_left key hε0.le).le

/-- A uniform comparison of the variance at half damping with the original variance. -/
private theorem bd_variance_half_le (hgf : IsGeneratingFunctionStable (stepIntegerMeasure μ) α L)
    (hα : 1 < α) (hm1 : Summable fun k : ℕ => (k : ℝ) * (μ k).toReal)
    {j k : ℕ} (hjk : j ≠ k) (hj : μ j ≠ 0) (hk : μ k ≠ 0) :
    ∃ C s₀ : ℝ, 0 < C ∧ 0 < s₀ ∧ ∀ ε : ℝ, 0 < ε → ε < s₀ →
      bdV μ (1 - ε / 2) ≤ C * bdV μ (1 - ε) := by
  obtain ⟨v₀, c₂, hv₀, hc₂, hlow⟩ := bd_lower_bounds μ hm1 hjk hj hk
  obtain ⟨s₁, hs₁, hQ8⟩ := bd_Q_half_le μ hgf hα hm1
  have hm0 := bd_mean_nonneg μ
  refine ⟨16 / c₂ + 2 * stepMean μ / v₀ + 1, min s₁ (min (1 / 2)
    (1 / (2 * stepMean μ + 2))), by positivity, lt_min hs₁ (lt_min (by norm_num) (by positivity)),
    fun ε hε0 hεs => ?_⟩
  have hεsmall : ε < min (1 / 2) (1 / (2 * stepMean μ + 2)) :=
    hεs.trans_le (min_le_right _ _)
  obtain ⟨hZ, hV, hVQ⟩ := hlow ε hε0 (lt_min_iff.mp hεsmall).1.le
    (lt_min_iff.mp hεsmall).2.le
  obtain ⟨hZh, hVh, -⟩ := hlow (ε / 2) (by positivity)
    (by have h := (lt_min_iff.mp hεsmall).1; linarith)
    (by have h := (lt_min_iff.mp hεsmall).2; have hm := bd_mean_nonneg μ; linarith)
  have hε1 : ε < 1 := by have h := (lt_min_iff.mp hεsmall).1; linarith
  have hQhalf := hQ8 ε hε0 (hεs.trans_le (min_le_left _ _))
  have hm0 := bd_mean_nonneg μ
  have hZ1le := bd_Z1_le μ hm1 (by linarith : (0 : ℝ) ≤ 1 - ε / 2) (by linarith)
  have hraw : bdV μ (1 - ε / 2) ≤ bdZ μ 2 (1 - ε / 2) / bdZ μ 0 (1 - ε / 2) := by
    unfold bdV
    linarith [sq_nonneg (bdZ μ 1 (1 - ε / 2) / bdZ μ 0 (1 - ε / 2))]
  have hZ2 : bdZ μ 2 (1 - ε / 2) ≤ bdQ μ (ε / 2) + stepMean μ := by
    rw [bd_Z2_eq μ (by positivity) (by linarith)]
    have hq := bd_Q_nonneg μ (by linarith : ε / 2 ≤ 1)
    have hsq : (1 - ε / 2) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    linarith [mul_le_mul_of_nonneg_right hsq hq]
  have hZ2' : bdZ μ 2 (1 - ε / 2) / bdZ μ 0 (1 - ε / 2) ≤
      2 * (bdQ μ (ε / 2) + stepMean μ) := by
    have hz : 0 < bdZ μ 0 (1 - ε / 2) := by linarith
    rw [div_le_iff₀ hz]
    have hq : 0 ≤ bdQ μ (ε / 2) := bd_Q_nonneg μ (by linarith)
    have ha : 0 ≤ bdQ μ (ε / 2) + stepMean μ := by linarith
    have hf : 0 ≤ (bdQ μ (ε / 2) + stepMean μ) * (2 * bdZ μ 0 (1 - ε / 2) - 1) :=
      mul_nonneg ha (by linarith)
    nlinarith [hZ2]
  have hQv : bdQ μ ε ≤ bdV μ (1 - ε) / c₂ := by
    rw [le_div_iff₀ hc₂]
    nlinarith [hVQ]
  have hmv : stepMean μ ≤ stepMean μ / v₀ * bdV μ (1 - ε) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hv₀]
    exact mul_le_mul_of_nonneg_left hV hm0
  calc
    bdV μ (1 - ε / 2) ≤ 2 * (bdQ μ (ε / 2) + stepMean μ) := hraw.trans hZ2'
    _ ≤ 2 * (8 * (bdV μ (1 - ε) / c₂) + stepMean μ / v₀ * bdV μ (1 - ε)) := by linarith
    _ ≤ (16 / c₂ + 2 * stepMean μ / v₀ + 1) * bdV μ (1 - ε) := by
      have hv : 0 ≤ bdV μ (1 - ε) := by linarith
      ring_nf
      linarith

/-- The fourth raw moment at `1 - ε` is `O(V / ε²)`. -/
private theorem bd_fourth_bound (hgf : IsGeneratingFunctionStable (stepIntegerMeasure μ) α L)
    (hα : 1 < α) (hm1 : Summable fun k : ℕ => (k : ℝ) * (μ k).toReal)
    {j k : ℕ} (hjk : j ≠ k) (hj : μ j ≠ 0) (hk : μ k ≠ 0) :
    ∃ C s₀ : ℝ, 0 < C ∧ 0 < s₀ ∧ ∀ ε : ℝ, 0 < ε → ε < s₀ →
      ∀ hθ : Summable (fun k : ℕ => Real.exp (Real.log (1 - ε) * (k : ℝ)) * (μ k).toReal),
      stepRawMoment (tiltedStepLaw μ (Real.log (1 - ε)) hθ) 4 ≤
        C * stepVariance (tiltedStepLaw μ (Real.log (1 - ε)) hθ) / ε ^ 2 := by
  obtain ⟨C₃, s₃, hC₃, hs₃, hthird⟩ := bd_third_bound μ hgf hα hm1 hjk hj hk
  obtain ⟨C, sC, hC, hsC, hvar⟩ := bd_variance_half_le μ hgf hα hm1 hjk hj hk
  obtain ⟨v₀, c₂, hv₀, hc₂, hlow⟩ := bd_lower_bounds μ hm1 hjk hj hk
  have hm0 := bd_mean_nonneg μ
  let K := 4 * (2 * C₃ * C + 6 * stepMean μ * C + 24 * stepMean μ ^ 3 / v₀ + 1)
  refine ⟨K, min s₃ (min sC (min (1 / 2) (1 / (2 * stepMean μ + 2)))), by
      dsimp [K]; positivity,
    lt_min hs₃ (lt_min hsC (lt_min (by norm_num) (by positivity))), fun ε hε0 hεs hθ => ?_⟩
  have hs3 : ε < s₃ := hεs.trans_le (min_le_left _ _)
  have hsC' : ε < sC := hεs.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hεsmall : ε < min (1 / 2) (1 / (2 * stepMean μ + 2)) :=
    hεs.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hε1 : ε < 1 := by have h := (lt_min_iff.mp hεsmall).1; linarith
  obtain ⟨hZ, hV, -⟩ := hlow ε hε0 (lt_min_iff.mp hεsmall).1.le
    (lt_min_iff.mp hεsmall).2.le
  obtain ⟨hZh, hVh, -⟩ := hlow (ε / 2) (by positivity)
    (by have h := (lt_min_iff.mp hεsmall).1; linarith)
    (by have h := (lt_min_iff.mp hεsmall).2; have hm := bd_mean_nonneg μ; linarith)
  have hhθ : Summable (fun k : ℕ =>
      Real.exp (Real.log (1 - ε / 2) * (k : ℝ)) * (μ k).toReal) :=
    bd_summable_tilt μ (by linarith : 0 < 1 - ε / 2) (by linarith)
  let ν := tiltedStepLaw μ (Real.log (1 - ε)) hθ
  let νh := tiltedStepLaw μ (Real.log (1 - ε / 2)) hhθ
  have hthird' : stepThirdCentralMoment νh ≤ C₃ * stepVariance νh / (ε / 2) :=
    hthird (ε / 2) (half_pos hε0) (by linarith) hhθ
  have hvar' : stepVariance νh ≤ C * stepVariance ν := by
    have hv : stepVariance ν = bdV μ (1 - ε) := bd_tilt_var μ (by linarith) hθ
    have hvh : stepVariance νh = bdV μ (1 - ε / 2) := bd_tilt_var μ (by linarith) hhθ
    rw [hv, hvh]
    exact hvar ε hε0 hsC'
  have hMh : stepMean νh ≤ 2 * stepMean μ := by
    have hmean : stepMean νh = bdZ μ 1 (1 - ε / 2) / bdZ μ 0 (1 - ε / 2) :=
      bd_tilt_mean μ (by linarith) hhθ
    rw [hmean, div_le_iff₀ (by linarith : 0 < bdZ μ 0 (1 - ε / 2))]
    have hle := bd_Z1_le μ hm1 (by linarith : (0 : ℝ) ≤ 1 - ε / 2) (by linarith)
    have hprod : 0 ≤ stepMean μ * (2 * bdZ μ 0 (1 - ε / 2) - 1) :=
      mul_nonneg hm0 (by linarith)
    nlinarith
  have hm0 := bd_mean_nonneg μ
  have hM0 : 0 ≤ stepMean νh := stepMean_nonneg νh
  have hraw2 : stepRawMoment νh 2 = stepVariance νh + stepMean νh ^ 2 := by
    have h2 := bd_tilt_rawMoment μ (by linarith) hhθ 2
    have hv := bd_tilt_var μ (by linarith) hhθ
    have hm := bd_tilt_mean μ (by linarith) hhθ
    change stepRawMoment (tiltedStepLaw μ (Real.log (1 - ε / 2)) hhθ) 2 = _
    rw [h2, hv, hm]
    ring
  have h2sum : Summable (fun k : ℕ => (k : ℝ) ^ 2 * (νh k).toReal) := by
    have hi := bd_tilt_integrable μ (by linarith : 0 < 1 - ε / 2) (by linarith) hhθ 2
    rw [integrable_pmf_iff] at hi
    apply hi.congr
    intro k
    rw [Real.norm_of_nonneg (by positivity)]
    ring
  have h3sum : Summable (fun k : ℕ => (k : ℝ) ^ 3 * (νh k).toReal) := by
    have hi := bd_tilt_integrable μ (by linarith : 0 < 1 - ε / 2) (by linarith) hhθ 3
    rw [integrable_pmf_iff] at hi
    apply hi.congr
    intro k
    rw [Real.norm_of_nonneg (by positivity)]
    ring
  have hraw3 := bd_raw_three_le νh h2sum h3sum
  have hVbase : v₀ ≤ stepVariance ν := by
    have hv : stepVariance ν = bdV μ (1 - ε) := bd_tilt_var μ (by linarith) hθ
    rw [hv]
    exact hV
  have hV0 : 0 < stepVariance ν := hv₀.trans_le hVbase
  have hVh0 : 0 ≤ stepVariance νh := by
    have hvh : stepVariance νh = bdV μ (1 - ε / 2) := bd_tilt_var μ (by linarith) hhθ
    rw [hvh]
    exact hv₀.le.trans hVh
  have hM3 : stepMean νh ^ 2 ≤ (2 * stepMean μ) ^ 2 / v₀ * stepVariance ν := by
    have hs : stepMean νh ^ 2 ≤ (2 * stepMean μ) ^ 2 := pow_le_pow_left₀ hM0 hMh 2
    apply hs.trans
    rw [div_mul_eq_mul_div, le_div_iff₀ hv₀, show (2 * stepMean μ) ^ 2 * v₀ =
      v₀ * (2 * stepMean μ) ^ 2 by ring]
    simpa [mul_comm] using
      mul_le_mul_of_nonneg_left hVbase (sq_nonneg (2 * stepMean μ))
  have hraw3' : ε * stepRawMoment νh 3 ≤
      (2 * C₃ * C + 6 * stepMean μ * C + 24 * stepMean μ ^ 3 / v₀) * stepVariance ν := by
    have ht : ε * stepThirdCentralMoment νh ≤ 2 * C₃ * C * stepVariance ν := by
      calc
        ε * stepThirdCentralMoment νh ≤ ε * (C₃ * stepVariance νh / (ε / 2)) :=
          mul_le_mul_of_nonneg_left hthird' hε0.le
        _ = 2 * C₃ * stepVariance νh := by field_simp
        _ ≤ 2 * C₃ * (C * stepVariance ν) :=
          mul_le_mul_of_nonneg_left hvar' (by positivity)
        _ = 2 * C₃ * C * stepVariance ν := by ring
    have hsmall : ε * (3 * stepMean νh * stepRawMoment νh 2) ≤
        3 * (2 * stepMean μ) * (C * stepVariance ν +
          (2 * stepMean μ) ^ 2 / v₀ * stepVariance ν) := by
      rw [hraw2]
      have hnon : 0 ≤ 3 * stepMean νh * (stepVariance νh + stepMean νh ^ 2) := by
        positivity
      apply (mul_le_of_le_one_left hnon hε1.le).trans
      have hmean : 3 * stepMean νh ≤ 3 * (2 * stepMean μ) := by linarith
      have hVsum : 0 ≤ C * stepVariance ν + (2 * stepMean μ) ^ 2 / v₀ * stepVariance ν := by
        positivity
      calc
        3 * stepMean νh * (stepVariance νh + stepMean νh ^ 2) ≤
            3 * stepMean νh * (C * stepVariance ν +
              (2 * stepMean μ) ^ 2 / v₀ * stepVariance ν) :=
          mul_le_mul_of_nonneg_left (add_le_add hvar' hM3) (by positivity)
        _ ≤ 3 * (2 * stepMean μ) * (C * stepVariance ν +
              (2 * stepMean μ) ^ 2 / v₀ * stepVariance ν) :=
          mul_le_mul_of_nonneg_right hmean hVsum
    calc
      ε * stepRawMoment νh 3 ≤
          ε * (stepThirdCentralMoment νh + 3 * stepMean νh * stepRawMoment νh 2) :=
        mul_le_mul_of_nonneg_left hraw3 hε0.le
      _ = ε * stepThirdCentralMoment νh + ε * (3 * stepMean νh * stepRawMoment νh 2) := by
        ring
      _ ≤ 2 * C₃ * C * stepVariance ν +
          3 * (2 * stepMean μ) * (C * stepVariance ν +
            (2 * stepMean μ) ^ 2 / v₀ * stepVariance ν) := add_le_add ht hsmall
      _ = (2 * C₃ * C + 6 * stepMean μ * C + 24 * stepMean μ ^ 3 / v₀) *
          stepVariance ν := by ring
  have hraw3_half : stepRawMoment νh 3 ≤
      (2 * C₃ * C + 6 * stepMean μ * C + 24 * stepMean μ ^ 3 / v₀ + 1) *
        stepVariance ν / ε := by
    rw [le_div_iff₀ hε0]
    calc
      stepRawMoment νh 3 * ε = ε * stepRawMoment νh 3 := by ring
      _ ≤ (2 * C₃ * C + 6 * stepMean μ * C + 24 * stepMean μ ^ 3 / v₀) *
          stepVariance ν := hraw3'
      _ ≤ (2 * C₃ * C + 6 * stepMean μ * C + 24 * stepMean μ ^ 3 / v₀ + 1) *
          stepVariance ν := by nlinarith [hV0.le]
  have hZ3 : bdZ μ 3 (1 - ε / 2) ≤ stepRawMoment νh 3 := by
    change bdZ μ 3 (1 - ε / 2) ≤
      stepRawMoment (tiltedStepLaw μ (Real.log (1 - ε / 2)) hhθ) 3
    rw [bd_tilt_rawMoment μ (by linarith) hhθ 3]
    have hz : 0 < bdZ μ 0 (1 - ε / 2) := by linarith
    have hz1 : bdZ μ 0 (1 - ε / 2) ≤ 1 := bd_Z0_le_one μ (by linarith) (by linarith)
    have hn : 0 ≤ bdZ μ 3 (1 - ε / 2) := tsum_nonneg fun i => by
      have ha := bd_a_nonneg μ i
      have hb : (0 : ℝ) ≤ 1 - ε / 2 := by linarith
      positivity
    exact (le_div_iff₀ hz).mpr (by nlinarith)
  have hraw4 : stepRawMoment ν 4 ≤ 4 / ε * stepRawMoment νh 3 := by
    have hraweq := bd_tilt_rawMoment μ (by linarith) hθ 4
    change stepRawMoment (tiltedStepLaw μ (Real.log (1 - ε)) hθ) 4 ≤ _
    rw [hraweq, div_le_iff₀ (by linarith : 0 < bdZ μ 0 (1 - ε))]
    apply (bd_Z4_le μ hε0 hε1).trans
    have h1 : 2 / ε * bdZ μ 3 (1 - ε / 2) ≤ 2 / ε * stepRawMoment νh 3 :=
      mul_le_mul_of_nonneg_left hZ3 (by positivity)
    apply h1.trans
    have hn : 0 ≤ stepRawMoment νh 3 := by
      unfold stepRawMoment
      exact tsum_nonneg fun i => by positivity
    have hscale : 1 ≤ 2 * bdZ μ 0 (1 - ε) := by linarith
    have hnon : 0 ≤ 2 / ε * stepRawMoment νh 3 := by positivity
    calc
      2 / ε * stepRawMoment νh 3 = (2 / ε * stepRawMoment νh 3) * 1 := by ring
      _ ≤ (2 / ε * stepRawMoment νh 3) * (2 * bdZ μ 0 (1 - ε)) :=
        mul_le_mul_of_nonneg_left (by linarith) hnon
      _ = 4 / ε * stepRawMoment νh 3 * bdZ μ 0 (1 - ε) := by ring
  change stepRawMoment ν 4 ≤ K * stepVariance ν / ε ^ 2
  rw [le_div_iff₀ (sq_pos_of_pos hε0)]
  calc
    stepRawMoment ν 4 * ε ^ 2 = ε ^ 2 * stepRawMoment ν 4 := by ring
    _ ≤ ε ^ 2 * (4 / ε * stepRawMoment νh 3) :=
      mul_le_mul_of_nonneg_left hraw4 (sq_nonneg ε)
    _ = 4 * ε * stepRawMoment νh 3 := by field_simp
    _ ≤ 4 * ε * ((2 * C₃ * C + 6 * stepMean μ * C + 24 * stepMean μ ^ 3 / v₀ + 1) *
        stepVariance ν / ε) :=
      mul_le_mul_of_nonneg_left hraw3_half (by positivity)
    _ = K * stepVariance ν := by
      dsimp [K]
      field_simp

end CriticalGaussianBoundary
end BGW.Probability.BridgeConvergence
