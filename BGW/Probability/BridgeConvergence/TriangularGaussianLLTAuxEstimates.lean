/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.BridgeConvergence.TriangularGaussianLLTAuxTilted

import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Uniform moment and characteristic-function estimates for tilts

Integrable raw moments, central-moment formulas, and their specialization to moving tilted laws.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace BGW.Probability.BridgeConvergence

local instance (ν : PMF ℕ) : IsProbabilityMeasure (stepRealMeasure ν) := by
  unfold stepRealMeasure
  infer_instance

/-- The first raw moment is the step mean. -/
theorem stepRawMoment_one (ν : PMF ℕ) : stepRawMoment ν 1 = stepMean ν := by
  simp [stepRawMoment, stepMean]

/-- The second raw moment is the second step moment. -/
theorem stepRawMoment_two (ν : PMF ℕ) : stepRawMoment ν 2 = stepSecondMoment ν := by
  rfl

/-- Integrability of a polynomial on the real pushforward is integrability on the PMF. -/
theorem integrable_stepReal_pow (ν : PMF ℕ) (p : ℕ)
    (h : Integrable (fun j : ℕ => (j : ℝ) ^ p) ν.toMeasure) :
    Integrable (fun x : ℝ => x ^ p) (stepRealMeasure ν) := by
  rw [stepRealMeasure, integrable_map_measure (by fun_prop) (by fun_prop)]
  exact h

/-- Raw moments are the polynomial integrals on the real pushforward. -/
theorem integral_stepReal_pow (ν : PMF ℕ) (p : ℕ)
    (h : Integrable (fun j : ℕ => (j : ℝ) ^ p) ν.toMeasure) :
    (∫ x : ℝ, x ^ p ∂stepRealMeasure ν) = stepRawMoment ν p := by
  rw [stepRealMeasure, integral_map (measurable_of_countable _).aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop))]
  rw [PMF.integral_eq_tsum ν _ h]
  simp [stepRawMoment, mul_comm]

/-- Polynomial moments are integrable for tilts in a fixed exponential neighborhood. -/
theorem integrable_tilted_pow (μ : PMF ℕ) (hμ0 : μ 0 ≠ 0)
    {η : ℝ} (hη : 0 < η)
    (hμ : ∀ θ ∈ Set.Icc (-η) η,
      Summable (fun k : ℕ => Real.exp (θ * (k : ℝ)) * (μ k).toReal))
    {θ : ℝ} (hθmem : θ ∈ Set.Icc (-(η / 2)) (η / 2))
    (hθ : Summable (fun k : ℕ => Real.exp (θ * (k : ℝ)) * (μ k).toReal)) (p : ℕ) :
    Integrable (fun j : ℕ => (j : ℝ) ^ p) (tiltedStepLaw μ θ hθ).toMeasure := by
  rw [integrable_pmf_iff]
  have hc : 0 < η / 2 := half_pos hη
  have hsum := summable_polynomial_exp μ hη (hμ η ⟨by linarith, le_rfl⟩) p
  apply Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) hsum
  have hpow := polynomial_mul_exp_le p hc j
  have hθle : θ * (j : ℝ) ≤ (η / 2) * (j : ℝ) :=
    mul_le_mul_of_nonneg_right hθmem.2 (Nat.cast_nonneg j)
  have hηarg : (η / 2) * (j : ℝ) + θ * (j : ℝ) ≤ η * (j : ℝ) := by
    nlinarith
  have hZ := apply_zero_toReal_le_tiltMass μ θ hθ
  have hm0 : 0 < (μ 0).toReal := ENNReal.toReal_pos hμ0 (PMF.apply_ne_top μ 0)
  have hZpos := tiltMass_pos μ hμ0 θ hθ
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (j : ℝ) ^ p),
    tiltedStepLaw_apply_toReal μ θ hθ]
  have hN : (j : ℝ) ^ p * (Real.exp (θ * (j : ℝ)) * (μ j).toReal) ≤
      polynomialExpFactor p (η / 2) * Real.exp (η * (j : ℝ)) * (μ j).toReal := by
    calc
      _ ≤ (polynomialExpFactor p (η / 2) * Real.exp ((η / 2) * (j : ℝ))) *
          Real.exp (θ * (j : ℝ)) * (μ j).toReal := by
        have hm : 0 ≤ (μ j).toReal := ENNReal.toReal_nonneg
        have he : 0 < Real.exp (θ * (j : ℝ)) := Real.exp_pos _
        rw [mul_assoc]
        gcongr
      _ = polynomialExpFactor p (η / 2) *
          Real.exp ((η / 2) * (j : ℝ) + θ * (j : ℝ)) * (μ j).toReal := by
        rw [Real.exp_add]
        ring
      _ ≤ _ := by
        gcongr
        unfold polynomialExpFactor
        positivity
  calc
    Real.exp (θ * (j : ℝ)) * (μ j).toReal / tiltMass μ θ * (j : ℝ) ^ p =
        ((j : ℝ) ^ p * (Real.exp (θ * (j : ℝ)) * (μ j).toReal)) / tiltMass μ θ := by
      ring
    _ ≤ (polynomialExpFactor p (η / 2) * Real.exp (η * (j : ℝ)) * (μ j).toReal) /
        tiltMass μ θ := div_le_div_of_nonneg_right hN hZpos.le
    _ ≤ _ := div_le_div_of_nonneg_left (by
      unfold polynomialExpFactor
      positivity) hm0 hZ

/-- The centered third absolute moment is bounded by a polynomial in the first three raw moments. -/
theorem stepThirdCentralMoment_le (ν : PMF ℕ)
    (h1 : Integrable (fun j : ℕ => (j : ℝ) ^ 1) ν.toMeasure)
    (h2 : Integrable (fun j : ℕ => (j : ℝ) ^ 2) ν.toMeasure)
    (h3 : Integrable (fun j : ℕ => (j : ℝ) ^ 3) ν.toMeasure) :
    stepThirdCentralMoment ν ≤ stepRawMoment ν 3 +
      3 * stepMean ν * stepRawMoment ν 2 + 3 * stepMean ν ^ 2 * stepRawMoment ν 1 +
        stepMean ν ^ 3 := by
  have hm0 : 0 ≤ stepMean ν := by
    rw [stepMean]
    exact tsum_nonneg (fun j => by positivity)
  have hnonneg : ∀ᵐ x ∂stepRealMeasure ν, 0 ≤ x := by
    rw [stepRealMeasure, ae_map_iff (measurable_of_countable _).aemeasurable measurableSet_Ici]
    exact Filter.Eventually.of_forall (fun j => Nat.cast_nonneg j)
  have hi1 := integrable_stepReal_pow ν 1 h1
  have hi2 := integrable_stepReal_pow ν 2 h2
  have hi3 := integrable_stepReal_pow ν 3 h3
  have hai (p : ℕ) (hp : Integrable (fun x : ℝ => x ^ p) (stepRealMeasure ν)) :
      Integrable (fun x : ℝ => |x| ^ p) (stepRealMeasure ν) := by
    simpa only [abs_pow] using hp.abs
  have hint (p : ℕ) (hp : Integrable (fun j : ℕ => (j : ℝ) ^ p) ν.toMeasure) :
      (∫ x : ℝ, |x| ^ p ∂stepRealMeasure ν) = stepRawMoment ν p := by
    calc
      _ = ∫ x : ℝ, x ^ p ∂stepRealMeasure ν := by
        apply integral_congr_ae
        filter_upwards [hnonneg] with x hx
        rw [abs_of_nonneg hx]
      _ = _ := integral_stepReal_pow ν p hp
  have hc : Integrable (fun _ : ℝ => stepMean ν ^ 3) (stepRealMeasure ν) := integrable_const _
  have hA : Integrable (fun x : ℝ => |x| ^ 3 + 3 * stepMean ν * |x| ^ 2)
      (stepRealMeasure ν) := (hai 3 hi3).add ((hai 2 hi2).const_mul _)
  have hC : Integrable (fun x : ℝ => 3 * stepMean ν ^ 2 * |x|)
      (stepRealMeasure ν) := by
    convert (hai 1 hi1).const_mul (3 * stepMean ν ^ 2) using 1
    ext x
    simp
  have hB : Integrable (fun x : ℝ => 3 * stepMean ν ^ 2 * |x| + stepMean ν ^ 3)
      (stepRealMeasure ν) := hC.add hc
  have hsum : Integrable (fun x : ℝ => |x| ^ 3 + 3 * stepMean ν * |x| ^ 2 +
      3 * stepMean ν ^ 2 * |x| + stepMean ν ^ 3) (stepRealMeasure ν) := by
    apply Integrable.congr (hA.add hB)
    filter_upwards with x
    change (|x| ^ 3 + 3 * stepMean ν * |x| ^ 2) +
      (3 * stepMean ν ^ 2 * |x| + stepMean ν ^ 3) = _
    ring
  have hpoint (x : ℝ) : |x - stepMean ν| ^ 3 ≤ |x| ^ 3 +
      3 * stepMean ν * |x| ^ 2 + 3 * stepMean ν ^ 2 * |x| + stepMean ν ^ 3 := by
    calc
      _ ≤ (|x| + |stepMean ν|) ^ 3 := by
        gcongr
        exact abs_sub x (stepMean ν)
      _ = _ := by
        rw [abs_of_nonneg hm0]
        ring
  have hb : Integrable (fun x : ℝ => |x - stepMean ν| ^ 3) (stepRealMeasure ν) := by
    apply Integrable.mono hsum (by fun_prop)
    filter_upwards with x
    rw [Real.norm_of_nonneg (by positivity)]
    simpa only [Pi.add_apply] using (hpoint x).trans (Real.le_norm_self _)
  unfold stepThirdCentralMoment
  calc
    _ ≤ ∫ x : ℝ, (|x| ^ 3 + 3 * stepMean ν * |x| ^ 2 + 3 * stepMean ν ^ 2 * |x| +
        stepMean ν ^ 3) ∂stepRealMeasure ν := integral_mono hb hsum hpoint
    _ = (∫ x : ℝ, |x| ^ 3 + 3 * stepMean ν * |x| ^ 2 ∂stepRealMeasure ν) +
        ∫ x : ℝ, 3 * stepMean ν ^ 2 * |x| + stepMean ν ^ 3 ∂stepRealMeasure ν :=
      by simpa only [add_assoc] using integral_add hA hB
    _ = ((∫ x : ℝ, |x| ^ 3 ∂stepRealMeasure ν) +
        3 * stepMean ν * ∫ x : ℝ, |x| ^ 2 ∂stepRealMeasure ν) +
        (3 * stepMean ν ^ 2 * ∫ x : ℝ, |x| ∂stepRealMeasure ν + stepMean ν ^ 3) := by
      rw [integral_add (f := fun x : ℝ => |x| ^ 3)
        (g := fun x : ℝ => 3 * stepMean ν * |x| ^ 2) (hai 3 hi3)
        ((hai 2 hi2).const_mul _),
        integral_add (f := fun x : ℝ => 3 * stepMean ν ^ 2 * |x|)
        (g := fun _ : ℝ => stepMean ν ^ 3) hC hc]
      simp only [integral_const_mul, integral_const, probReal_univ, one_smul]
    _ = _ := by
      rw [show (∫ x : ℝ, |x| ∂stepRealMeasure ν) = stepRawMoment ν 1 by
        simpa using hint 1 h1, hint 2 h2, hint 3 h3]
      simp [stepRawMoment_one]
      ring

/-- Integrability of the third absolute central moment follows from three raw moments. -/
theorem integrable_central_third (ν : PMF ℕ)
    (h1 : Integrable (fun j : ℕ => (j : ℝ) ^ 1) ν.toMeasure)
    (h2 : Integrable (fun j : ℕ => (j : ℝ) ^ 2) ν.toMeasure)
    (h3 : Integrable (fun j : ℕ => (j : ℝ) ^ 3) ν.toMeasure) :
    Integrable (fun x : ℝ => |x - stepMean ν| ^ 3) (stepRealMeasure ν) := by
  have hi1 := (integrable_stepReal_pow ν 1 h1).abs
  have hi2 := (integrable_stepReal_pow ν 2 h2).abs
  have hi3 := (integrable_stepReal_pow ν 3 h3).abs
  simp only [abs_pow] at hi1 hi2 hi3
  have hc : Integrable (fun _ : ℝ => |stepMean ν| ^ 3) (stepRealMeasure ν) := integrable_const _
  have hA : Integrable (fun x : ℝ => |x| ^ 3 + 3 * |stepMean ν| * |x| ^ 2)
      (stepRealMeasure ν) := hi3.add (hi2.const_mul _)
  have hB : Integrable (fun x : ℝ => 3 * |stepMean ν| ^ 2 * |x| + |stepMean ν| ^ 3)
      (stepRealMeasure ν) := by
    convert (hi1.const_mul (3 * |stepMean ν| ^ 2)).add hc using 1
    ext x
    simp
  have hsum : Integrable (fun x : ℝ => |x| ^ 3 + 3 * |stepMean ν| * |x| ^ 2 +
      3 * |stepMean ν| ^ 2 * |x| + |stepMean ν| ^ 3) (stepRealMeasure ν) := by
    apply Integrable.congr (hA.add hB)
    filter_upwards with x
    change (|x| ^ 3 + 3 * |stepMean ν| * |x| ^ 2) +
      (3 * |stepMean ν| ^ 2 * |x| + |stepMean ν| ^ 3) = _
    ring
  apply Integrable.mono hsum (by fun_prop)
  filter_upwards with x
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (|x| + |stepMean ν|) ^ 3 := by
      gcongr
      exact abs_sub x _
    _ = _ := by ring
    _ ≤ ‖_‖ := Real.le_norm_self _

/-- The central variance agrees with the raw-moment formula on the integrable domain. -/
theorem stepCentralVariance_eq (ν : PMF ℕ)
    (h1 : Integrable (fun j : ℕ => (j : ℝ) ^ 1) ν.toMeasure)
    (h2 : Integrable (fun j : ℕ => (j : ℝ) ^ 2) ν.toMeasure) :
    stepCentralVariance ν = stepRawMoment ν 2 - stepMean ν ^ 2 := by
  have hi1 := integrable_stepReal_pow ν 1 h1
  have hi1' : Integrable (fun x : ℝ => x) (stepRealMeasure ν) := by simpa using hi1
  have hi2 := integrable_stepReal_pow ν 2 h2
  have hm : (∫ x : ℝ, x ∂stepRealMeasure ν) = stepMean ν := by
    simpa only [pow_one, stepRawMoment_one] using integral_stepReal_pow ν 1 h1
  have hc : Integrable (fun _ : ℝ => stepMean ν ^ 2) (stepRealMeasure ν) := integrable_const _
  unfold stepCentralVariance
  calc
    _ = ∫ x : ℝ, (x ^ 2 - 2 * stepMean ν * x + stepMean ν ^ 2)
        ∂stepRealMeasure ν := by
      apply integral_congr_ae
      filter_upwards with x
      ring
    _ = (∫ x : ℝ, x ^ 2 ∂stepRealMeasure ν) -
        2 * stepMean ν * ∫ x : ℝ, x ∂stepRealMeasure ν + stepMean ν ^ 2 := by
      rw [integral_add (f := fun x : ℝ => x ^ 2 - 2 * stepMean ν * x)
        (g := fun _ : ℝ => stepMean ν ^ 2) (hi2.sub (hi1'.const_mul _)) hc,
        integral_sub (f := fun x : ℝ => x ^ 2) (g := fun x : ℝ => 2 * stepMean ν * x)
        hi2 (hi1'.const_mul _), integral_const_mul]
      simp only [integral_const, probReal_univ, one_smul]
    _ = _ := by rw [integral_stepReal_pow ν 2 h2, hm]; ring

/-- Mean convergence for a vanishing sequence of exponential tilts. -/
theorem tendsto_stepMean_tilted (μ : PMF ℕ)
    {η : ℝ} (hη : 0 < η)
    (hμ : ∀ θ ∈ Set.Icc (-η) η,
      Summable (fun k : ℕ => Real.exp (θ * (k : ℝ)) * (μ k).toReal))
    (θ : ℕ → ℝ) (hθ : Tendsto θ atTop (𝓝 0))
    (hθsum : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal)) :
    Tendsto (fun n => stepMean (tiltedStepLaw μ (θ n) (hθsum n))) atTop
      (𝓝 (stepMean μ)) := by
  simpa only [← stepRawMoment_one] using
    tendsto_stepRawMoment_tilted μ hη hμ θ hθ hθsum 1

/-- Variance convergence for a vanishing sequence of exponential tilts. -/
theorem tendsto_stepCentralVariance_tilted (μ : PMF ℕ) (hμ0 : μ 0 ≠ 0)
    {η : ℝ} (hη : 0 < η)
    (hμ : ∀ θ ∈ Set.Icc (-η) η,
      Summable (fun k : ℕ => Real.exp (θ * (k : ℝ)) * (μ k).toReal))
    (θ : ℕ → ℝ) (hθ : Tendsto θ atTop (𝓝 0))
    (hθsum : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal)) :
    Tendsto (fun n => stepCentralVariance (tiltedStepLaw μ (θ n) (hθsum n))) atTop
      (𝓝 (stepVariance μ)) := by
  have hev : ∀ᶠ n in atTop, θ n ∈ Set.Icc (-(η / 2)) (η / 2) := by
    have hopen : Set.Ioo (-(η / 2)) (η / 2) ∈ 𝓝 (0 : ℝ) :=
      isOpen_Ioo.mem_nhds (by simp [half_pos hη])
    exact hθ.eventually hopen |>.mono (fun n hn => ⟨hn.1.le, hn.2.le⟩)
  have hconv : Tendsto (fun n => stepRawMoment (tiltedStepLaw μ (θ n) (hθsum n)) 2 -
      stepMean (tiltedStepLaw μ (θ n) (hθsum n)) ^ 2) atTop
      (𝓝 (stepRawMoment μ 2 - stepMean μ ^ 2)) := by
    apply Tendsto.sub (tendsto_stepRawMoment_tilted μ hη hμ θ hθ hθsum 2)
    exact (tendsto_stepMean_tilted μ hη hμ θ hθ hθsum).pow 2
  apply hconv.congr'
  · filter_upwards [hev] with n hn
    exact (stepCentralVariance_eq _
      (by simpa using integrable_tilted_pow μ hμ0 hη hμ hn (hθsum n) 1)
      (integrable_tilted_pow μ hμ0 hη hμ hn (hθsum n) 2)).symm

/-- A uniform eventual bound for the centered third moments of a vanishing tilt sequence. -/
theorem eventually_thirdCentralMoment_lt (μ : PMF ℕ) (hμ0 : μ 0 ≠ 0)
    {η : ℝ} (hη : 0 < η)
    (hμ : ∀ θ ∈ Set.Icc (-η) η,
      Summable (fun k : ℕ => Real.exp (θ * (k : ℝ)) * (μ k).toReal))
    (θ : ℕ → ℝ) (hθ : Tendsto θ atTop (𝓝 0))
    (hθsum : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal)) :
    ∀ᶠ n in atTop, stepThirdCentralMoment (tiltedStepLaw μ (θ n) (hθsum n)) <
      stepRawMoment μ 3 + 3 * stepMean μ * stepRawMoment μ 2 +
        3 * stepMean μ ^ 2 * stepRawMoment μ 1 + stepMean μ ^ 3 + 1 := by
  have hev : ∀ᶠ n in atTop, θ n ∈ Set.Icc (-(η / 2)) (η / 2) := by
    have hopen : Set.Ioo (-(η / 2)) (η / 2) ∈ 𝓝 (0 : ℝ) :=
      isOpen_Ioo.mem_nhds (by simp [half_pos hη])
    exact hθ.eventually hopen |>.mono (fun n hn => ⟨hn.1.le, hn.2.le⟩)
  have hlim : Tendsto (fun n => stepRawMoment (tiltedStepLaw μ (θ n) (hθsum n)) 3 +
      3 * stepMean (tiltedStepLaw μ (θ n) (hθsum n)) *
        stepRawMoment (tiltedStepLaw μ (θ n) (hθsum n)) 2 +
      3 * stepMean (tiltedStepLaw μ (θ n) (hθsum n)) ^ 2 *
        stepRawMoment (tiltedStepLaw μ (θ n) (hθsum n)) 1 +
      stepMean (tiltedStepLaw μ (θ n) (hθsum n)) ^ 3) atTop
      (𝓝 (stepRawMoment μ 3 + 3 * stepMean μ * stepRawMoment μ 2 +
        3 * stepMean μ ^ 2 * stepRawMoment μ 1 + stepMean μ ^ 3)) := by
    have h1 := tendsto_stepRawMoment_tilted μ hη hμ θ hθ hθsum 1
    have h2 := tendsto_stepRawMoment_tilted μ hη hμ θ hθ hθsum 2
    have h3 := tendsto_stepRawMoment_tilted μ hη hμ θ hθ hθsum 3
    have hm := tendsto_stepMean_tilted μ hη hμ θ hθ hθsum
    simpa only [mul_assoc] using
      ((h3.add ((hm.mul h2).const_mul 3)).add (((hm.pow 2).mul h1).const_mul 3)).add
        (hm.pow 3)
  filter_upwards [hev, hlim.eventually (gt_mem_nhds (lt_add_one _))] with n hn hlimn
  apply (stepThirdCentralMoment_le _ ?_ ?_ ?_).trans_lt hlimn
  · exact integrable_tilted_pow μ hμ0 hη hμ hn (hθsum n) 1
  · exact integrable_tilted_pow μ hμ0 hη hμ hn (hθsum n) 2
  · exact integrable_tilted_pow μ hμ0 hη hμ hn (hθsum n) 3

/-- The centered characteristic-function estimate for tilts in the uniform neighborhood. -/
theorem norm_centeredStepCharFun_tilted_sub (μ : PMF ℕ) (hμ0 : μ 0 ≠ 0)
    {η : ℝ} (hη : 0 < η)
    (hμ : ∀ θ ∈ Set.Icc (-η) η,
      Summable (fun k : ℕ => Real.exp (θ * (k : ℝ)) * (μ k).toReal))
    {θ : ℝ} (hθmem : θ ∈ Set.Icc (-(η / 2)) (η / 2))
    (hθ : Summable (fun k : ℕ => Real.exp (θ * (k : ℝ)) * (μ k).toReal)) (t : ℝ) :
    ‖centeredStepCharFun (tiltedStepLaw μ θ hθ) t -
      (1 - stepCentralVariance (tiltedStepLaw μ θ hθ) * t ^ 2 / 2)‖ ≤
      |t| ^ 3 * stepThirdCentralMoment (tiltedStepLaw μ θ hθ) := by
  have h1 := integrable_tilted_pow μ hμ0 hη hμ hθmem hθ 1
  have h2 := integrable_tilted_pow μ hμ0 hη hμ hθmem hθ 2
  have h3 := integrable_tilted_pow μ hμ0 hη hμ hθmem hθ 3
  have hi1 := integrable_stepReal_pow _ 1 h1
  have hi2 := integrable_stepReal_pow _ 2 h2
  apply norm_centeredStepCharFun_sub
  · simpa using hi1
  · simpa only [pow_one, stepRawMoment_one] using integral_stepReal_pow _ 1 h1
  · convert hi1.sub (integrable_const (stepMean (tiltedStepLaw μ θ hθ))) using 1
    ext x
    simp
  · convert (hi2.sub (hi1.const_mul (2 * stepMean (tiltedStepLaw μ θ hθ)))).add
      (integrable_const (stepMean (tiltedStepLaw μ θ hθ) ^ 2)) using 1
    ext x
    simp
    ring
  · exact integrable_central_third _ h1 h2 h3

end BGW.Probability.BridgeConvergence
