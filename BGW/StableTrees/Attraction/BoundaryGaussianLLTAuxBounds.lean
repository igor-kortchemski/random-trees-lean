/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.Attraction.GeneratingFunctionSource
public import BGW.Probability.BridgeConvergence.TriangularGaussianLLTAuxEstimates
import all BGW.StableTrees.Attraction.BoundaryGaussianLLTAuxSeries
import all BGW.StableTrees.Attraction.BoundaryGaussianLLTAuxDensity

/-!
# Uniform bounds for tilts near the radius

Near the radius, the third absolute central moment of the tilt at `1 - ε` is at most a constant
times `V / ε`, the quantity `s V (1 - s)` is comparable with the derivative defect `D s`, the mean
gap `m - M (1 - s)` is at most a constant times `D s`, and `D s` is bounded by the slow factor.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BigOperators

namespace BGW.Probability.BridgeConvergence

open BGW.Probability.RandomWalk BGW.StableTrees.Attraction

section Bounds

variable (μ : PMF ℕ) {α : ℝ} {L : ℝ → ℝ}

private theorem bd_small_eventually :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < min (1 / 2) (1 / (2 * stepMean μ + 2)) := by
  have hm0 := bd_mean_nonneg μ
  filter_upwards [Ioo_mem_nhdsGT (lt_min (by norm_num : (0 : ℝ) < 1 / 2)
    (by positivity : (0 : ℝ) < 1 / (2 * stepMean μ + 2)))] with ε hε using hε.2

private theorem bd_third_arith {ε κ m3 m2 M V Z2h Qh Q m v₀ c₂ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hκ : κ ≤ m3 + 3 * M * m2 + 3 * M ^ 2 * M + M ^ 3)
    (hm2 : m2 = V + M ^ 2) (hM0 : 0 ≤ M) (hM2 : M ≤ 2 * m) (hm0 : 0 ≤ m)
    (hVv : v₀ ≤ V) (hv₀ : 0 < v₀) (hc₂ : 0 < c₂) (hVQ : c₂ * Q ≤ V)
    (hm3 : ε * m3 ≤ 4 * Z2h) (hZ2h : Z2h ≤ Qh + m) (hQ8 : Qh ≤ 8 * Q) :
    κ ≤ (4 * (8 / c₂ + m / v₀) + 6 * m + 56 * (m ^ 3 / v₀) + 1) * V / ε := by
  have hV0 : 0 ≤ V := by linarith
  have hmV : m ≤ m / v₀ * V := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hv₀]
    exact mul_le_mul_of_nonneg_left hVv hm0
  have h8 : 8 * Q ≤ 8 / c₂ * V := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc₂]
    linarith
  have hA : ε * m3 ≤ 4 * (8 / c₂ * V) + 4 * (m / v₀ * V) := by linarith
  have hX0 : 0 ≤ 3 * M * (V + M ^ 2) + 3 * M ^ 2 * M + M ^ 3 := by positivity
  have hXle := mul_le_of_le_one_left hX0 hε1
  have hM3 : M ^ 3 ≤ (2 * m) ^ 3 := pow_le_pow_left₀ hM0 hM2 3
  have hMV : M * V ≤ 2 * m * V := mul_le_mul_of_nonneg_right hM2 hV0
  have hm3V : m ^ 3 ≤ m ^ 3 / v₀ * V := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hv₀]
    exact mul_le_mul_of_nonneg_left hVv (pow_nonneg hm0 3)
  have hB : ε * (3 * M * m2 + 3 * M ^ 2 * M + M ^ 3) ≤ 6 * (m * V) + 56 * (m ^ 3 / v₀ * V) := by
    rw [hm2]
    linarith
  rw [le_div_iff₀ hε0]
  have hfin := mul_le_mul_of_nonneg_left hκ hε0.le
  have e : (4 * (8 / c₂ + m / v₀) + 6 * m + 56 * (m ^ 3 / v₀) + 1) * V =
      4 * (8 / c₂ * V) + 4 * (m / v₀ * V) + 6 * (m * V) + 56 * (m ^ 3 / v₀ * V) + V := by ring
  rw [e]
  linarith

/-- The third absolute central moment of the tilt at `1 - ε` is `O(V / ε)`. -/
private theorem bd_third_bound (hgf : IsGeneratingFunctionStable (stepIntegerMeasure μ) α L)
    (hα : 1 < α) (hm1 : Summable fun k : ℕ => (k : ℝ) * (μ k).toReal)
    {j k : ℕ} (hjk : j ≠ k) (hj : μ j ≠ 0) (hk : μ k ≠ 0) :
    ∃ C₃ s₀ : ℝ, 1 ≤ C₃ ∧ 0 < s₀ ∧ ∀ ε : ℝ, 0 < ε → ε < s₀ →
      ∀ hθ : Summable (fun k : ℕ => Real.exp (Real.log (1 - ε) * (k : ℝ)) * (μ k).toReal),
      stepThirdCentralMoment (tiltedStepLaw μ (Real.log (1 - ε)) hθ) ≤
        C₃ * stepVariance (tiltedStepLaw μ (Real.log (1 - ε)) hθ) / ε := by
  obtain ⟨v₀, c₂, hv₀, hc₂, hlow⟩ := bd_lower_bounds μ hm1 hjk hj hk
  have hm0 := bd_mean_nonneg μ
  have hρ := bd_PQ μ hgf hα hm1
  have hρ2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (α - 1) * bdD μ ε / (ε * bdQ μ ε) < 2 :=
    hρ.eventually (gt_mem_nhds (by norm_num))
  have hhalf : Tendsto (fun ε : ℝ => (1 / 2 : ℝ) * ε) (𝓝[>] 0) (𝓝[>] 0) :=
    bd_cmul_tendsto (by norm_num)
  have hρh : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      1 / 2 < (α - 1) * bdD μ (1 / 2 * ε) / (1 / 2 * ε * bdQ μ (1 / 2 * ε)) :=
    hhalf.eventually (hρ.eventually (lt_mem_nhds (by norm_num)))
  have hQ2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < bdQ μ (1 / 2 * ε) :=
    hhalf.eventually (bd_Q_pos μ hgf hα hm1)
  obtain ⟨s₀, hs₀, hall⟩ := bd_exists_s0 (hρ2.and (hρh.and ((bd_Q_pos μ hgf hα hm1).and
    (hQ2.and (bd_small_eventually μ)))))
  refine ⟨4 * (8 / c₂ + stepMean μ / v₀) + 6 * stepMean μ + 56 * (stepMean μ ^ 3 / v₀) + 1, s₀,
    ?_, hs₀, fun ε hε0 hεs hθ => ?_⟩
  · have : 0 ≤ 4 * (8 / c₂ + stepMean μ / v₀) + 6 * stepMean μ + 56 * (stepMean μ ^ 3 / v₀) :=
      by positivity
    linarith
  obtain ⟨h2, hh, hQ, hQh, hε⟩ := hall ε hε0 hεs
  have hε2 : ε ≤ 1 / 2 := hε.le.trans (min_le_left _ _)
  have hεm : ε ≤ 1 / (2 * stepMean μ + 2) := hε.le.trans (min_le_right _ _)
  obtain ⟨hZhalf, hVv, hVQ⟩ := hlow ε hε0 hε2 hεm
  have hb0 : 0 < 1 - ε := by linarith
  have hb1 : 1 - ε < 1 := by linarith
  have hε1 : ε < 1 := by linarith
  set ν := tiltedStepLaw μ (Real.log (1 - ε)) hθ with hν
  have h1 : Integrable (fun j : ℕ => (j : ℝ) ^ 1) ν.toMeasure := bd_tilt_integrable μ hb0 hb1 hθ 1
  have h2' : Integrable (fun j : ℕ => (j : ℝ) ^ 2) ν.toMeasure :=
    bd_tilt_integrable μ hb0 hb1 hθ 2
  have h3 : Integrable (fun j : ℕ => (j : ℝ) ^ 3) ν.toMeasure := bd_tilt_integrable μ hb0 hb1 hθ 3
  have hκ : stepThirdCentralMoment ν ≤ stepRawMoment ν 3 + 3 * stepMean ν * stepRawMoment ν 2 +
      3 * stepMean ν ^ 2 * stepMean ν + stepMean ν ^ 3 := by
    have h := stepThirdCentralMoment_le ν h1 h2' h3
    rwa [stepRawMoment_one] at h
  have hZ0pos : 0 < bdZ μ 0 (1 - ε) := by linarith
  have hZ1nn := bd_Z1_nonneg μ hb0.le
  have hZ1le := bd_Z1_le μ hm1 hb0.le hb1
  have hMeq : stepMean ν = bdZ μ 1 (1 - ε) / bdZ μ 0 (1 - ε) := bd_tilt_mean μ hb0 hθ
  have hVeq : stepVariance ν = bdV μ (1 - ε) := bd_tilt_var μ hb0 hθ
  have hm2 : stepRawMoment ν 2 = stepVariance ν + stepMean ν ^ 2 := by
    rw [bd_tilt_rawMoment μ hb0 hθ 2, hVeq, hMeq]
    unfold bdV
    ring
  have hM0 : 0 ≤ stepMean ν := by
    rw [hMeq]
    exact div_nonneg hZ1nn hZ0pos.le
  have hM2 : stepMean ν ≤ 2 * stepMean μ := by
    rw [hMeq, div_le_iff₀ hZ0pos]
    linarith [mul_le_mul_of_nonneg_left hZhalf hm0]
  have hVv' : v₀ ≤ stepVariance ν := by rw [hVeq]; exact hVv
  have hVQ' : c₂ * bdQ μ ε ≤ stepVariance ν := by rw [hVeq]; exact hVQ
  have hZ3nn : 0 ≤ bdZ μ 3 (1 - ε) :=
    tsum_nonneg fun i => by have := bd_a_nonneg μ i; positivity
  have hm3 : stepRawMoment ν 3 ≤ 2 * bdZ μ 3 (1 - ε) := by
    rw [bd_tilt_rawMoment μ hb0 hθ 3, div_le_iff₀ hZ0pos]
    linarith [mul_le_mul_of_nonneg_left hZhalf hZ3nn]
  have hZ3 := bd_Z3_le μ hε0 hε1
  have hε2' : 0 < ε / 2 := by positivity
  have hZ2h : bdZ μ 2 (1 - ε / 2) ≤ bdQ μ (ε / 2) + stepMean μ := by
    rw [bd_Z2_eq μ hε2' (by linarith)]
    have hq := bd_Q_nonneg μ (by linarith : ε / 2 ≤ 1)
    have h1' := bd_Z1_le μ hm1 (by linarith : (0 : ℝ) ≤ 1 - ε / 2) (by linarith)
    have hsq : (1 - ε / 2) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    linarith [mul_le_mul_of_nonneg_right hsq hq]
  have e2 : (1 / 2 : ℝ) * ε = ε / 2 := by ring
  rw [e2] at hh hQh
  have hQ8 : bdQ μ (ε / 2) ≤ 8 * bdQ μ ε := by
    have hεQ : 0 < ε * bdQ μ ε := mul_pos hε0 hQ
    have hεQ2 : 0 < ε / 2 * bdQ μ (ε / 2) := mul_pos hε2' hQh
    have ha := (div_lt_iff₀ hεQ).mp h2
    have hb := (lt_div_iff₀ hεQ2).mp hh
    have hDm := bd_D_mono μ hm1 hε2'.le (by linarith : ε / 2 ≤ ε) (by linarith)
    have hDm' := mul_le_mul_of_nonneg_left hDm (by linarith : (0 : ℝ) ≤ α - 1)
    have key : ε * bdQ μ (ε / 2) < ε * (8 * bdQ μ ε) := by linarith
    exact (lt_of_mul_lt_mul_left key hε0.le).le
  have hm3' : ε * stepRawMoment ν 3 ≤ 4 * bdZ μ 2 (1 - ε / 2) := by
    have hε3 : ε * stepRawMoment ν 3 ≤ ε * (2 * (2 / ε * bdZ μ 2 (1 - ε / 2))) :=
      mul_le_mul_of_nonneg_left (hm3.trans (by linarith)) hε0.le
    have he : ε * (2 * (2 / ε * bdZ μ 2 (1 - ε / 2))) = 4 * bdZ μ 2 (1 - ε / 2) := by
      rw [show ε * (2 * (2 / ε * bdZ μ 2 (1 - ε / 2))) =
        4 * bdZ μ 2 (1 - ε / 2) * (ε / ε) by ring, div_self hε0.ne', mul_one]
    linarith
  exact bd_third_arith hε0 hε1.le hκ hm2 hM0 hM2 hm0 hVv' hv₀ hc₂ hVQ' hm3' hZ2h hQ8

/-- Two-sided comparison of `s V (1 - s)` with the derivative defect. -/
private theorem bd_sV_bounds (hgf : IsGeneratingFunctionStable (stepIntegerMeasure μ) α L)
    (hα : 1 < α) (hm1 : Summable fun k : ℕ => (k : ℝ) * (μ k).toReal)
    {j k : ℕ} (hjk : j ≠ k) (hj : μ j ≠ 0) (hk : μ k ≠ 0) :
    ∃ c C s₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s < s₀ →
      c * bdD μ s ≤ s * bdV μ (1 - s) ∧ s * bdV μ (1 - s) ≤ C * bdD μ s := by
  obtain ⟨v₀, c₂, hv₀, hc₂, hlow⟩ := bd_lower_bounds μ hm1 hjk hj hk
  have hm0 := bd_mean_nonneg μ
  have hρ2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (α - 1) * bdD μ ε / (ε * bdQ μ ε) < 2 :=
    (bd_PQ μ hgf hα hm1).eventually (gt_mem_nhds (by norm_num))
  obtain ⟨s₁, hQs₁, hs₁⟩ := ((bd_Q_pos μ hgf hα hm1).and
    (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))).exists
  obtain ⟨s₂, hs₂, hall⟩ := bd_exists_s0 (hρ2.and ((bd_Q_pos μ hgf hα hm1).and
    (bd_small_eventually μ)))
  have hα1 := sub_pos.mpr hα
  refine ⟨c₂ * (α - 1) / 2, 2 + 2 * (stepMean μ / bdQ μ s₁), min s₁ s₂, by positivity,
    by positivity, lt_min hs₁.1 hs₂, fun s hs0 hs => ?_⟩
  have hss₁ : s < s₁ := hs.trans_le (min_le_left _ _)
  have hss₂ : s < s₂ := hs.trans_le (min_le_right _ _)
  obtain ⟨h2, hQ, hsm⟩ := hall s hs0 hss₂
  have hs2 : s ≤ 1 / 2 := hsm.le.trans (min_le_left _ _)
  have hsm' : s ≤ 1 / (2 * stepMean μ + 2) := hsm.le.trans (min_le_right _ _)
  obtain ⟨hZhalf, hVv, hVQ⟩ := hlow s hs0 hs2 hsm'
  constructor
  · have h2' := (div_lt_iff₀ (mul_pos hs0 hQ)).mp h2
    have h3 := mul_le_mul_of_nonneg_left hVQ hs0.le
    linarith [mul_lt_mul_of_pos_left h2' hc₂]
  · have hVle : bdV μ (1 - s) ≤ 2 * (bdQ μ s + stepMean μ) := by
      unfold bdV
      have hZ0pos : 0 < bdZ μ 0 (1 - s) := by linarith
      have hZ2 := bd_Z2_eq μ hs0 (by linarith)
      have hb0 : (0 : ℝ) ≤ 1 - s := by linarith
      have hZ2nn : 0 ≤ bdZ μ 2 (1 - s) :=
        tsum_nonneg fun i => by have := bd_a_nonneg μ i; positivity
      have hq := bd_Q_nonneg μ (by linarith : s ≤ 1)
      have hZ1le := bd_Z1_le μ hm1 hb0 (by linarith)
      have h1 : bdZ μ 2 (1 - s) / bdZ μ 0 (1 - s) ≤ 2 * bdZ μ 2 (1 - s) := by
        rw [div_le_iff₀ hZ0pos]
        linarith [mul_le_mul_of_nonneg_left hZhalf hZ2nn]
      have h2 : bdZ μ 2 (1 - s) ≤ bdQ μ s + stepMean μ := by
        rw [hZ2]
        have hsq : (1 - s) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        linarith [mul_le_mul_of_nonneg_right hsq hq]
      linarith [sq_nonneg (bdZ μ 1 (1 - s) / bdZ μ 0 (1 - s))]
    have hsQ := bd_Q_le μ hm1 hs0 (by linarith)
    have hQanti := bd_Q_anti μ hs0 hss₁.le (by linarith [hs₁.2])
    have hsD : s * bdQ μ s₁ ≤ bdD μ s :=
      le_trans (mul_le_mul_of_nonneg_left hQanti hs0.le) hsQ
    have hsm2 : s * stepMean μ ≤ stepMean μ / bdQ μ s₁ * bdD μ s := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hQs₁]
      linarith [mul_le_mul_of_nonneg_left hsD hm0]
    linarith [mul_le_mul_of_nonneg_left hVle hs0.le]

/-- The mean gap is at most a constant times the derivative defect. -/
private theorem bd_gap_upper (hgf : IsGeneratingFunctionStable (stepIntegerMeasure μ) α L)
    (hα : 1 < α) (hm1 : Summable fun k : ℕ => (k : ℝ) * (μ k).toReal)
    {j k : ℕ} (hjk : j ≠ k) (hj : μ j ≠ 0) (hk : μ k ≠ 0) :
    ∃ C s₀ : ℝ, 0 < C ∧ 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s < s₀ →
      stepMean μ - bdM μ (1 - s) ≤ C * bdD μ s := by
  obtain ⟨v₀, c₂, hv₀, hc₂, hlow⟩ := bd_lower_bounds μ hm1 hjk hj hk
  have hm0 := bd_mean_nonneg μ
  obtain ⟨s₁, hQs₁, hs₁⟩ := ((bd_Q_pos μ hgf hα hm1).and
    (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))).exists
  obtain ⟨C, hC⟩ : ∃ C : ℝ,
      C = 2 * (1 + |stepMean μ - stepMean μ ^ 2| / bdQ μ s₁ + stepMean μ) := ⟨_, rfl⟩
  have hCpos : 0 < C := by rw [hC]; positivity
  refine ⟨C, min s₁ (1 / (2 * stepMean μ + 2)), hCpos, lt_min hs₁.1 (by positivity),
    fun s hs0 hs => ?_⟩
  have hss₁ : s < s₁ := hs.trans_le (min_le_left _ _)
  have hs2 : s ≤ 1 / 2 := by linarith [hs₁.2]
  have hsm : s ≤ 1 / (2 * stepMean μ + 2) := hs.le.trans (min_le_right _ _)
  obtain ⟨hZhalf, -, -⟩ := hlow s hs0 hs2 hsm
  have hZ0pos : 0 < bdZ μ 0 (1 - s) := by linarith
  have hD0 := bd_D_nonneg μ hs0.le (by linarith : s ≤ 1)
  have hR := bd_R_le μ hm1 hs0.le (by linarith)
  have hsQ := bd_Q_le μ hm1 hs0 (by linarith)
  have hQanti := bd_Q_anti μ hs0 hss₁.le (by linarith [hs₁.2])
  have hsD : s * bdQ μ s₁ ≤ bdD μ s :=
    le_trans (mul_le_mul_of_nonneg_left hQanti hs0.le) hsQ
  have hs_le : s ≤ bdD μ s / bdQ μ s₁ := by
    rw [le_div_iff₀ hQs₁]
    linarith
  have hmz : stepMean μ * bdZ μ 0 (1 - s) - bdZ μ 1 (1 - s) =
      (1 - s) * bdD μ s + s * (stepMean μ - stepMean μ ^ 2) + stepMean μ * bdR μ s := by
    rw [bd_Z0_eq μ hm1 hs0.le (by linarith), bd_Z1_eq μ hm1 hs0.le (by linarith)]
    ring
  have hgap : stepMean μ - bdM μ (1 - s) =
      (stepMean μ * bdZ μ 0 (1 - s) - bdZ μ 1 (1 - s)) / bdZ μ 0 (1 - s) := by
    unfold bdM
    field_simp
  have h1 : (1 - s) * bdD μ s ≤ bdD μ s := mul_le_of_le_one_left hD0 (by linarith)
  have h2 : s * (stepMean μ - stepMean μ ^ 2) ≤
      |stepMean μ - stepMean μ ^ 2| / bdQ μ s₁ * bdD μ s := by
    calc s * (stepMean μ - stepMean μ ^ 2) ≤ s * |stepMean μ - stepMean μ ^ 2| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hs0.le
      _ ≤ bdD μ s / bdQ μ s₁ * |stepMean μ - stepMean μ ^ 2| :=
          mul_le_mul_of_nonneg_right hs_le (abs_nonneg _)
      _ = _ := by ring
  have h3 : stepMean μ * bdR μ s ≤ stepMean μ * bdD μ s := by
    apply mul_le_mul_of_nonneg_left _ hm0
    linarith [mul_le_mul_of_nonneg_right (show s ≤ 1 by linarith) hD0]
  have hnum : stepMean μ * bdZ μ 0 (1 - s) - bdZ μ 1 (1 - s) ≤ C / 2 * bdD μ s := by
    rw [hmz, hC]
    linarith
  rw [hgap, div_le_iff₀ hZ0pos]
  have hCD : 0 ≤ C * bdD μ s := mul_nonneg hCpos.le hD0
  linarith [mul_le_mul_of_nonneg_left hZhalf hCD]

/-- The derivative defect is bounded by the slow factor. -/
private theorem bd_D_le_L (hgf : IsGeneratingFunctionStable (stepIntegerMeasure μ) α L)
    (hα : 1 < α) (hm1 : Summable fun k : ℕ => (k : ℝ) * (μ k).toReal) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), bdD μ s ≤ 2 * α * (s ^ (α - 1) * L (1 / s)) := by
  filter_upwards [(bd_A1 μ hgf hm1).eventually (gt_mem_nhds (by linarith : α < 2 * α)),
    bd_R_pos μ hgf hm1, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with s hf hR hs
  rw [div_lt_iff₀ hR, bd_R_eq_L μ hgf hm1 hs.1 hs.2] at hf
  have hsα : s ^ α = s * s ^ (α - 1) := by
    rw [Real.rpow_sub_one hs.1.ne', mul_div_cancel₀ _ hs.1.ne']
  rw [hsα] at hf
  have h : s * bdD μ s < s * (2 * α * (s ^ (α - 1) * L (1 / s))) := by linarith
  exact (lt_of_mul_lt_mul_left h hs.1.le).le

end Bounds

end BGW.Probability.BridgeConvergence
