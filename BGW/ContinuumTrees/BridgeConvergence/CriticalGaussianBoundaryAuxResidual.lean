/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.Attraction.BoundaryGaussianLLTAuxLLT
public import BGW.StableTrees.Attraction.BoundaryGaussianLLTAuxRegime
public import BGW.ContinuumTrees.BridgeConvergence.BulkGaussianAuxDensity
import all BGW.StableTrees.Attraction.BoundaryGaussianLLTAuxLLT
import all BGW.StableTrees.Attraction.BoundaryGaussianLLTAuxRegime

/-!
# Residual boundary local limit theorem

The boundary Fourier estimates are transported from full rows to residual rows. Rescaling by
`√(k/n)` identifies the Gaussian density of a residual block whose length is asymptotic to `c n`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators Asymptotics

namespace BGW.Probability.BridgeConvergence

open BGW.Probability.RandomWalk BGW.StableTrees.Attraction

namespace CriticalGaussianBoundary

/-- One-row lattice estimate centered at the actual row mean rather than at an integer endpoint. -/
private theorem bd_center_row_error_le (ν : PMF ℕ) {n : ℕ} (zend : ℤ)
    {σ B L A X D : ℝ}
    (hn1 : 1 ≤ n) (hσ : 0 < σ) (hσdef : σ = Real.sqrt (stepVariance ν))
    (h1 : Integrable (fun j : ℕ => (j : ℝ) ^ 1) ν.toMeasure)
    (h2 : Integrable (fun j : ℕ => (j : ℝ) ^ 2) ν.toMeasure)
    (h3 : Integrable (fun j : ℕ => (j : ℝ) ^ 3) ν.toMeasure)
    (hL : stepThirdCentralMoment ν ≤ L * σ ^ 3) (hL0 : 0 ≤ L)
    (hB : 0 < B) (hκ : σ * Real.sqrt n ≤ 2 * B)
    (hA8 : 8 ≤ A) (hAX : A ≤ X) (hXB : X ≤ B * Real.pi) (hD : 0 ≤ D)
    (hnA : 2 * A ^ 2 ≤ (n : ℝ)) (hd2 : |σ ^ 2 * n / B ^ 2 - 1| * A ^ 2 ≤ 2)
    (hgauss : ∀ u : ℝ, A ≤ |u| → |u| ≤ X →
      ‖centeredStepCharFun ν (u / B)‖ ^ n ≤ Real.exp (-(1 / 8) * |u| ^ 2))
    (hpow : ∀ u : ℝ, X ≤ |u| → |u| ≤ B * Real.pi →
      ‖centeredStepCharFun ν (u / B)‖ ^ n ≤ D * |u| ^ (-2 : ℤ)) :
    |B * (sumMeasureZ ν n {zend}).toReal -
      normalDensity 1 (((zend : ℝ) - (n : ℝ) * stepMean ν) / B)| ≤
      (2 * Real.pi)⁻¹ * (2 * A * (8 * L * A ^ 3 * (Real.sqrt (n : ℝ))⁻¹ +
        4 * A ^ 4 * ((n : ℝ))⁻¹ + |σ ^ 2 * n / B ^ 2 - 1| * A ^ 2) +
          4 * Real.exp (-A) + 2 * (D / X)) := by
  have hv0 : 0 < stepVariance ν := by
    rw [hσdef] at hσ
    exact Real.sqrt_pos.mp hσ
  have hv : stepVariance ν = σ ^ 2 := by
    rw [hσdef]
    exact (Real.sq_sqrt hv0.le).symm
  have hs := bd_scaled_atom ν hB n zend
  have hs' : ((B * (sumMeasureZ ν n {zend}).toReal : ℝ) : ℂ) =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ u in -(B * Real.pi)..(B * Real.pi),
        Complex.exp (-((((zend : ℝ) - (n : ℝ) * stepMean ν) / B : ℝ) : ℂ) * u * Complex.I) *
          centeredStepCharFun ν (u / B) ^ n := by
    rw [hs]
    congr 2
    funext t
    congr 1
    push_cast
    ring_nf
  exact bd_pieces ν zend (((zend : ℝ) - (n : ℝ) * stepMean ν) / B) B A X _ D
    hA8 hAX hXB hD (fun u hu => bd_central_row_bound ν hn1 hσ hB hv h1 h2 h3 hL hL0 hκ
      (by linarith only [hA8]) hu hnA hd2) hgauss hpow hs'

/-- One row of the boundary local limit theorem. -/
private theorem bd_residual_row_step (μ : PMF ℕ)
    (hm1 : Summable fun k : ℕ => (k : ℝ) * (μ k).toReal)
    {b ε B c c₇ clo Chi s₀ v₀ q C₃ A : ℝ} (n : ℕ) (zend : ℤ)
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
    (hd2n : |(n : ℝ) * bdV μ b / B ^ 2 - 1| * A ^ 2 < 2) :
    |B * (sumMeasureZ (tiltedStepLaw μ (Real.log b) hθb) n {zend}).toReal -
      normalDensity 1 (((zend : ℝ) - (n : ℝ) *
        stepMean (tiltedStepLaw μ (Real.log b) hθb)) / B)| ≤
      (2 * Real.pi)⁻¹ * (4 * Real.exp (-A)) +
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
  have hrow := bd_center_row_error_le ν zend hn1 hσpos hσdef
    (bd_tilt_integrable μ hbn0 hbn1 hθb 1) (bd_tilt_integrable μ hbn0 hbn1 hθb 2)
    (bd_tilt_integrable μ hbn0 hbn1 hθb 3) hL hL0 hBpos hκσ hA8 hAX hXB (by positivity)
    hnA hd2 hgauss hpow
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


/-- Uniform residual Gaussian LLT at a scale satisfying `B² / (k V) → 1`. -/
private theorem bd_residual_llt_core (μ : PMF ℕ) {α : ℝ} {L : ℝ → ℝ} {b : ℕ → ℝ}
    {k : ℕ → ℕ} (B : ℕ → ℝ)
    (hθ : ∀ n, Summable (fun j : ℕ => Real.exp (Real.log (b n) * (j : ℝ)) * (μ j).toReal))
    (hgf : IsGeneratingFunctionStable (stepIntegerMeasure μ) α L) (hα : 1 < α)
    (hspan : HasSpan (stepIntegerMeasure μ) 1)
    (hm1 : Summable fun j : ℕ => (j : ℝ) * (μ j).toReal)
    {j l : ℕ} (hjk : j ≠ l) (hj : μ j ≠ 0) (hkatom : μ l ≠ 0)
    (hε : Tendsto (fun n => 1 - b n) atTop (𝓝[>] 0))
    (hk : Tendsto k atTop atTop)
    (hBratio : Tendsto (fun n => B n ^ 2 /
      ((k n : ℝ) * stepVariance (movingStepLaw μ (fun n => Real.log (b n)) hθ n)))
      atTop (𝓝 1))
    (hTB : Tendsto (fun n => (1 - b n) * B n) atTop atTop) :
    ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ zend : ℤ,
      |B n * (sumMeasureZ (movingStepLaw μ (fun n => Real.log (b n)) hθ n)
        (k n) {zend}).toReal -
        normalDensity 1 (((zend : ℝ) - (k n : ℝ) *
          stepMean (movingStepLaw μ (fun n => Real.log (b n)) hθ n)) / B n)| < η := by

  intro η hη
  obtain ⟨C₃, s₃, hC₃, hs₃, hthird⟩ := bd_third_bound μ hgf hα hm1 hjk hj hkatom
  obtain ⟨clo, Chi, s₄, hclo, hChi, hs₄, hsV⟩ := bd_sV_bounds μ hgf hα hm1 hjk hj hkatom
  obtain ⟨v₀, c₂, hv₀, hc₂, hlow⟩ := bd_lower_bounds μ hm1 hjk hj hkatom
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
  have hBr : Tendsto (fun n => B n ^ 2 / ((k n : ℝ) * bdV μ (b n))) atTop (𝓝 1) := by
    refine hBratio.congr' ?_
    filter_upwards [hεI] with n hn
    have hb0 : 0 < b n := by linarith [hn.2]
    rw [show movingStepLaw μ (fun n => Real.log (b n)) hθ n =
      tiltedStepLaw μ (Real.log (b n)) (hθ n) from rfl, bd_tilt_var μ hb0 (hθ n)]
    rfl
  have hBr' : Tendsto (fun n : ℕ => (k n : ℝ) * bdV μ (b n) / B n ^ 2) atTop (𝓝 1) := by
    have h := hBr.inv₀ one_ne_zero
    rw [inv_one] at h
    exact h.congr (fun n => inv_div _ _)
  have hDε : ∀ᶠ n in atTop, bdD μ (1 - b n) < 1 / Chi :=
    ((bd_D_tendsto μ hm1).comp hε).eventually (gt_mem_nhds (by positivity))
  have hd2ev : ∀ᶠ n : ℕ in atTop, |(k n : ℝ) * bdV μ (b n) / B n ^ 2 - 1| * A ^ 2 < 2 := by
    have h := ((hBr'.sub_const 1).abs).mul_const (A ^ 2)
    rw [sub_self, abs_zero, zero_mul] at h
    exact h.eventually (gt_mem_nhds (by norm_num))
  have hF : Tendsto (fun n : ℕ => (2 * Real.pi)⁻¹ * (2 * A * (16 * C₃ * A ^ 3 /
      ((1 - b n) * B n) + 4 * A ^ 4 / (k n : ℝ) + |(k n : ℝ) * bdV μ (b n) / B n ^ 2 - 1| * A ^ 2) +
        2 * (2 / (c * c₇ ^ 2 * ((1 - b n) * B n) ^ 3) +
          2 * Real.pi ^ 2 / c * ((k n : ℝ) ^ 2 * q ^ k n)))) atTop (𝓝 0) := by
    have t1 : Tendsto (fun n => 16 * C₃ * A ^ 3 / ((1 - b n) * B n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hTB
    have t2 : Tendsto (fun n : ℕ => 4 * A ^ 4 / (k n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hk)
    have t3 : Tendsto (fun n : ℕ => |(k n : ℝ) * bdV μ (b n) / B n ^ 2 - 1| * A ^ 2) atTop
        (𝓝 0) := by
      have h := ((hBr'.sub_const 1).abs).mul_const (A ^ 2)
      rwa [sub_self, abs_zero, zero_mul] at h
    have t4 : Tendsto (fun n => 2 / (c * c₇ ^ 2 * ((1 - b n) * B n) ^ 3)) atTop (𝓝 0) := by
      apply tendsto_const_nhds.div_atTop
      exact Tendsto.const_mul_atTop (by positivity)
        ((tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).comp hTB)
    have t5 : Tendsto (fun n : ℕ =>
        2 * Real.pi ^ 2 / c * ((k n : ℝ) ^ 2 * q ^ k n)) atTop (𝓝 0) := by
      have h := ((tendsto_pow_const_mul_const_pow_of_abs_lt_one 2
        (by rw [abs_of_nonneg hq0]; exact hq1)).comp hk).const_mul (2 * Real.pi ^ 2 / c)
      rwa [mul_zero] at h
    have h := ((((t1.add t2).add t3).const_mul (2 * A)).add ((t4.add t5).const_mul 2)).const_mul
      (2 * Real.pi)⁻¹
    simpa using h
  filter_upwards [hεI, hk.eventually_ge_atTop 1,
    hBr.eventually (Ioo_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1) (by norm_num : (1 : ℝ) < 2)),
    hTB.eventually_ge_atTop (max (A / c) 2), hk.eventually_ge_atTop ⌈2 * A ^ 2⌉₊, hDε, hd2ev,
    hF.eventually (gt_mem_nhds (half_pos hη))]
    with n hεn' hn1 hBrn hTn hnA hDn hd2n hFn zend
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
  have hnA' : 2 * A ^ 2 ≤ (k n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hnA)
  have hstep := bd_residual_row_step μ hm1 (k n) zend (hθ n) hbn0 hbn1 rfl hεn hn1
    hc0 hc4 hclo hChi hc₇def hq0 hC₃0 hs₀h hU hedge hfar hb₀ hκn hVvn hv₀ hεV hεV1
    hBrn.1 hBrn.2 hTn hA8 hnA' hd2n
  show |B n * (sumMeasureZ (tiltedStepLaw μ (Real.log (b n)) (hθ n)) (k n) {zend}).toReal -
    normalDensity 1 (((zend : ℝ) - (k n : ℝ) *
      stepMean (tiltedStepLaw μ (Real.log (b n)) (hθ n))) / B n)| < η
  linarith

private theorem floor_mul_le_self {a : ℝ≥0} (ha : (a : ℝ) ≤ 1) (n : ℕ) :
    ⌊(a : ℝ) * n⌋₊ ≤ n := by
  apply Nat.floor_le_of_le
  nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n, a.coe_nonneg]

/-- The proportion of remaining steps converges to `1-a`. -/
private theorem bd_tendsto_remaining_div {a : ℝ≥0} (ha : a ∈ Ioo (0 : ℝ≥0) 1) :
    Tendsto (fun n : ℕ => ((n - ⌊(a : ℝ) * n⌋₊ : ℕ) : ℝ) / n) atTop (𝓝 (1 - (a : ℝ))) := by
  have ha0 : 0 < (a : ℝ) := by exact_mod_cast ha.1
  have ha1 : (a : ℝ) ≤ 1 := by exact_mod_cast ha.2.le
  have hfloor :
      Tendsto (fun n : ℕ => (⌊(a : ℝ) * n⌋₊ : ℝ) / n) atTop (𝓝 (a : ℝ)) := by
    have ht := (tendsto_nat_floor_div_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop ha0)).mul_const (a : ℝ)
    rw [one_mul] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (n : ℝ) ≠ 0 := by positivity
    dsimp only [Function.comp_apply]
    field_simp [ha0.ne']
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub hfloor
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnR : (n : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_sub (floor_mul_le_self ha1 n)]
  field_simp


/-- Residual atom convergence and a uniform residual-atom bound. -/
private theorem bd_residual_tendsto_and_bound_of_scale
    (μ : PMF ℕ) {α : ℝ} {L : ℝ → ℝ} {b : ℕ → ℝ} {k : ℕ → ℕ} (B : ℕ → ℝ)
    (hθ : ∀ n, Summable (fun j : ℕ => Real.exp (Real.log (b n) * (j : ℝ)) * (μ j).toReal))
    (hgf : IsGeneratingFunctionStable (stepIntegerMeasure μ) α L) (hα : 1 < α)
    (hspan : HasSpan (stepIntegerMeasure μ) 1)
    (hm1 : Summable fun j : ℕ => (j : ℝ) * (μ j).toReal)
    {j l : ℕ} (hjk : j ≠ l) (hj : μ j ≠ 0) (hkatom : μ l ≠ 0)
    (hε : Tendsto (fun n => 1 - b n) atTop (𝓝[>] 0))
    (hB : ∀ᶠ n in atTop, 0 < B n)
    (hscale : Tendsto (fun n : ℕ => B n ^ 2 /
      ((n : ℝ) * stepVariance (movingStepLaw μ (fun n => Real.log (b n)) hθ n)))
      atTop (𝓝 1))
    (hTB : Tendsto (fun n => (1 - b n) * B n) atTop atTop)
    {c w : ℝ} (hc : 0 < c)
    (hkdiv : Tendsto (fun n : ℕ => (k n : ℝ) / n) atTop (𝓝 c))
    {z : ℕ → ℤ}
    (hz : Tendsto (fun n => ((z n : ℝ) - (k n : ℝ) *
      stepMean (movingStepLaw μ (fun n => Real.log (b n)) hθ n)) / B n)
      atTop (𝓝 w)) :
    (Tendsto (fun n => B n * (sumMeasureZ (movingStepLaw μ
      (fun n => Real.log (b n)) hθ n) (k n) {z n}).toReal) atTop
      (𝓝 (normalDensity c w))) ∧
      ∃ M : ℝ, ∀ᶠ n in atTop, ∀ zend : ℤ,
        B n * (sumMeasureZ (movingStepLaw μ (fun n => Real.log (b n)) hθ n)
          (k n) {zend}).toReal ≤ M := by
  let ν := movingStepLaw μ (fun n => Real.log (b n)) hθ
  let C : ℕ → ℝ := fun n => B n * Real.sqrt ((k n : ℝ) / n)
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hsr : Tendsto (fun n : ℕ => Real.sqrt ((k n : ℝ) / n)) atTop (𝓝 (Real.sqrt c)) :=
    hkdiv.sqrt
  have hkTopR : Tendsto (fun n : ℕ => (k n : ℝ)) atTop atTop := by
    have hden : Tendsto (fun n : ℕ => (c / 2) * (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hc)
    apply tendsto_atTop_mono' _ ?_ hden
    filter_upwards [hkdiv.eventually_const_lt (half_lt_self hc), eventually_ge_atTop 1]
      with n hn hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hmul := (lt_div_iff₀ hn0).mp hn
    simpa only [mul_comm] using hmul.le
  have hkTop : Tendsto k atTop atTop := tendsto_natCast_atTop_iff.mp hkTopR
  have hkNat : ∀ᶠ n in atTop, 1 ≤ k n := hkTop.eventually_ge_atTop 1
  have hCratio : Tendsto (fun n => C n ^ 2 / ((k n : ℝ) * stepVariance (ν n)))
      atTop (𝓝 1) := by
    apply hscale.congr'
    filter_upwards [hkNat, eventually_ge_atTop 1] with n hkn hn1
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hk0 : (k n : ℝ) ≠ 0 := by positivity
    dsimp [C, ν]
    rw [mul_pow, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    field_simp [hk0, hn0]
  have hTC : Tendsto (fun n => (1 - b n) * C n) atTop atTop := by
    have h := hTB.atTop_mul_pos hsc hsr
    apply h.congr'
    filter_upwards with n
    dsimp [C]
    ring
  have hcore := bd_residual_llt_core μ C hθ hgf hα hspan hm1 hjk hj hkatom hε
    hkTop hCratio hTC
  have hden : Tendsto (fun n => C n / B n) atTop (𝓝 (Real.sqrt c)) := by
    apply hsr.congr'
    filter_upwards [hB] with n hn
    dsimp [C]
    field_simp [hn.ne']
  have hcenter : Tendsto (fun n => ((z n : ℝ) - (k n : ℝ) * stepMean (ν n)) / C n)
      atTop (𝓝 (w / Real.sqrt c)) := by
    apply (hz.div hsr hsc.ne').congr'
    filter_upwards [hB, hkNat, eventually_ge_atTop 1] with n hBn hkn hn1
    have hs0 : Real.sqrt ((k n : ℝ) / n) ≠ 0 := by positivity
    dsimp [C, ν]
    field_simp [hBn.ne', hs0]
  have hgauss : Tendsto (fun n => normalDensity 1
      (((z n : ℝ) - (k n : ℝ) * stepMean (ν n)) / C n)) atTop
      (𝓝 (normalDensity 1 (w / Real.sqrt c))) :=
    tendsto_normalDensity one_pos tendsto_const_nhds hcenter
  have hlim : Tendsto (fun n => C n * (sumMeasureZ (ν n) (k n) {z n}).toReal) atTop
      (𝓝 (normalDensity 1 (w / Real.sqrt c))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hcore (ε / 2) (half_pos hε),
      (Metric.tendsto_nhds.mp hgauss (ε / 2) (half_pos hε))] with n hn hgn
    calc
      dist (C n * (sumMeasureZ (ν n) (k n) {z n}).toReal)
          (normalDensity 1 (w / Real.sqrt c)) ≤
        dist (C n * (sumMeasureZ (ν n) (k n) {z n}).toReal)
          (normalDensity 1 (((z n : ℝ) - (k n : ℝ) * stepMean (ν n)) / C n)) +
        dist (normalDensity 1 (((z n : ℝ) - (k n : ℝ) * stepMean (ν n)) / C n))
          (normalDensity 1 (w / Real.sqrt c)) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (by simpa only [Real.dist_eq] using hn (z n)) hgn
      _ = ε := by ring
  have hout : Tendsto (fun n => B n * (sumMeasureZ (ν n) (k n) {z n}).toReal) atTop
      (𝓝 (normalDensity c w)) := by
    have h := hlim.div hden hsc.ne'
    have hnormal : normalDensity c w = normalDensity 1 (w / Real.sqrt c) / Real.sqrt c := by
      have hd := normalDensity_mul_sq hsc 1 (w / Real.sqrt c)
      have hw : Real.sqrt c * (w / Real.sqrt c) = w := by field_simp
      rw [Real.sq_sqrt hc.le, hw] at hd
      simpa using hd
    rw [hnormal]
    apply h.congr'
    filter_upwards [hB, hkNat, eventually_ge_atTop 1] with n hBn hkn hn1
    have hs0 : Real.sqrt ((k n : ℝ) / n) ≠ 0 := by positivity
    dsimp [C]
    field_simp [hBn.ne', hs0]
  refine ⟨hout, ?_⟩
  let A : ℝ := 1 + 1 / Real.sqrt (2 * Real.pi)
  refine ⟨2 * A / Real.sqrt c, ?_⟩
  filter_upwards [hcore 1 one_pos, hden.eventually_const_lt (half_lt_self hsc),
    hB, hkNat, eventually_ge_atTop 1] with n hn hdn hBn hkn hn1
  have hs0 : 0 < Real.sqrt ((k n : ℝ) / n) := by positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hCB : C n / B n = Real.sqrt ((k n : ℝ) / n) := by
    dsimp [C]
    field_simp [hBn.ne']
  rw [hCB] at hdn
  have hnum (zend : ℤ) : C n * (sumMeasureZ (ν n) (k n) {zend}).toReal ≤ A := by
    have he := (abs_lt.mp (hn zend)).2
    have hmax := normalDensity_le (v := (1 : ℝ)) (by norm_num)
      (((zend : ℝ) - (k n : ℝ) * stepMean (ν n)) / C n)
    rw [mul_one] at hmax
    dsimp [A]
    linarith
  intro zend
  have heq : B n = C n / Real.sqrt ((k n : ℝ) / n) := by
    apply (eq_div_iff hs0.ne').mpr
    rfl
  rw [heq]
  calc
    C n / Real.sqrt ((k n : ℝ) / n) * (sumMeasureZ (ν n) (k n) {zend}).toReal =
        (C n * (sumMeasureZ (ν n) (k n) {zend}).toReal) /
          Real.sqrt ((k n : ℝ) / n) := by ring
    _ ≤ A / Real.sqrt ((k n : ℝ) / n) :=
      div_le_div_of_nonneg_right (hnum zend) hs0.le
    _ ≤ A / (Real.sqrt c / 2) := by
      apply div_le_div_of_nonneg_left hA (by positivity) hdn.le
    _ = 2 * A / Real.sqrt c := by ring

/-- Concrete residual local-limit convergence and bound in the boundary regime. -/
private theorem bd_residual_tendsto_and_bound (μ : PMF ℕ) (α : ℝ) (L : ℝ → ℝ)
    (b lam : ℕ → ℝ) (x : ℕ → ℕ) {k : ℕ → ℕ}
    (hθ : ∀ n, Summable (fun j : ℕ => Real.exp (Real.log (b n) * (j : ℝ)) * (μ j).toReal))
    (hgf : IsGeneratingFunctionStable (stepIntegerMeasure μ) α L) (hα : 1 < α)
    (hspan : HasSpan (stepIntegerMeasure μ) 1)
    (hlr : Tendsto (fun n => lam n / norming (stepIntegerMeasure μ) α n) atTop atBot)
    (hln : Tendsto (fun n => lam n / (n : ℝ)) atTop (𝓝 0))
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < 1)
    (hmatch : ∀ᶠ n in atTop,
      stepMean (movingStepLaw μ (fun n => Real.log (b n)) hθ n) = (x n : ℝ) / (n : ℝ))
    (hx : ∀ᶠ n in atTop,
      (x n : ℝ) = (n : ℝ) * mean (stepIntegerMeasure μ) + lam n)
    {c w : ℝ} (hc : 0 < c)
    (hkdiv : Tendsto (fun n : ℕ => (k n : ℝ) / n) atTop (𝓝 c))
    {z : ℕ → ℤ}
    (hz : Tendsto (fun n => ((z n : ℝ) - (k n : ℝ) *
      stepMean (movingStepLaw μ (fun n => Real.log (b n)) hθ n)) /
      Real.sqrt ((α - 1) * |lam n| / (1 - b n))) atTop (𝓝 w)) :
    let B := fun n => Real.sqrt ((α - 1) * |lam n| / (1 - b n))
    (Tendsto (fun n => B n * (sumMeasureZ (movingStepLaw μ
      (fun n => Real.log (b n)) hθ n) (k n) {z n}).toReal) atTop
      (𝓝 (normalDensity c w))) ∧
      ∃ M : ℝ, ∀ᶠ n in atTop, ∀ zend : ℤ,
        B n * (sumMeasureZ (movingStepLaw μ (fun n => Real.log (b n)) hθ n)
          (k n) {zend}).toReal ≤ M := by
  let ν := movingStepLaw μ (fun n => Real.log (b n)) hθ
  let B := fun n => Real.sqrt ((α - 1) * |lam n| / (1 - b n))
  let _ : IsProbabilityMeasure (stepIntegerMeasure μ) := bd_isProb μ
  have hm1 := bd_summable_mom1 μ (hgf.integrable (bd_hnat μ) hα)
  obtain ⟨j, l, hjk, hj, hlatom⟩ := bd_two_atoms μ hθ hlr hb hm1 hmatch hx
  have hε := bd_eps_tendsto μ hgf hα hm1 hjk hj hlatom hθ hb hln hmatch hx
  have hequiv := bd_scale_equiv μ hgf hα hm1 hjk hj hlatom hθ hb hε hmatch hx
  obtain ⟨-, hT⟩ := bd_T_tendsto μ hgf hα hm1 hjk hj hlatom hθ hb hlr hmatch hx
  change Tendsto (fun n => (1 - b n) * B n) atTop atTop at hT
  obtain ⟨v₀, hv₀, hfacts⟩ := bd_row_facts μ hm1 hjk hj hlatom hε
  have hVpos : ∀ᶠ n in atTop, 0 < stepVariance (ν n) := by
    filter_upwards [hfacts, hb] with n hn hbn
    have hV : stepVariance (ν n) = bdV μ (b n) := bd_tilt_var μ hbn.1 (hθ n)
    rw [hV]
    exact hv₀.trans_le hn.2.2.2
  have hnonzero : ∀ᶠ n : ℕ in atTop, (n : ℝ) * stepVariance (ν n) ≠ 0 := by
    filter_upwards [hVpos, eventually_ge_atTop 1] with n hn hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    exact (mul_pos hn0 hn).ne'
  have hscale : Tendsto (fun n => B n ^ 2 / ((n : ℝ) * stepVariance (ν n)))
      atTop (𝓝 1) := (Asymptotics.isEquivalent_iff_tendsto_one hnonzero).mp hequiv
  have hBtop : Tendsto B atTop atTop := by
    apply tendsto_atTop_mono' _ ?_ hT
    filter_upwards [hfacts, hT.eventually_ge_atTop 0] with n hn hTn
    have hε0 : 0 < 1 - b n := hn.1
    have hε1 : 1 - b n ≤ 1 := by linarith [hn.2.1]
    have hB0 : 0 ≤ B n := by
      by_contra h0
      have : (1 - b n) * B n < 0 := mul_neg_of_pos_of_neg hε0 (lt_of_not_ge h0)
      linarith
    calc
      (1 - b n) * B n ≤ 1 * B n := mul_le_mul_of_nonneg_right hε1 hB0
      _ = B n := one_mul _
  have hB : ∀ᶠ n in atTop, 0 < B n := hBtop.eventually_gt_atTop 0
  exact bd_residual_tendsto_and_bound_of_scale μ B hθ hgf hα hspan hm1 hjk hj hlatom hε
    hB hscale hT hc hkdiv hz

end CriticalGaussianBoundary
end BGW.Probability.BridgeConvergence
