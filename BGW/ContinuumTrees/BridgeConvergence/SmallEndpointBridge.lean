/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.BridgeConvergence.SmallEndpointLLT
public import BGW.ContinuumTrees.BridgeConvergence.BulkGaussianAuxTerminal
import all BGW.ContinuumTrees.BridgeConvergence.BulkGaussianAuxDensity
import all BGW.ContinuumTrees.BridgeConvergence.BulkGaussianAuxTerminal
import all BGW.ContinuumTrees.BridgeConvergence.TriangularAssembly
import all BGW.ContinuumTrees.BridgeConvergence.TriangularDonsker
import all BGW.ContinuumTrees.BridgeConvergence.TriangularMoments
import BGW.Probability.RandomWalk.FourierInversion
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# Brownian bridges at small endpoints

For natural-valued steps with positive atoms at zero and one, tilted rows whose means are
`x n / n` give residual Gaussian local limits, convergence to standard Brownian motion, and
convergence of the weighted bridges to the standard Brownian bridge. The common scale is
`√(x n)`, even when the retained step count `k n` is not the full count `n`.

The base weights are normalized as `μ : PMF ℕ`, and the final theorem takes the eventual exact mean
match `stepMean (ν n) = x n / n` as a supplied hypothesis rather than constructing a tilt.

The residual local limit is uniform over absolute integer endpoints. The walk limit uses the
centered characteristic-function approximation and uniform second-moment tightness, not a
uniform third-moment bound on unit-variance rows. The bridge limit combines strict prefix
density ratios with terminal-window control from reversal. It is the small-endpoint path clause
of Theorem 3.2(ii) in [KortchemskiMarzouk2021]; quadratic variation is outside this module.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace BGW.Probability.BridgeConvergence

open BGW.Skorokhod BGW.Probability.RealWalk BGW.StableTrees BGW.ContinuumTrees.BrownianD

local instance (ν : PMF ℕ) : IsProbabilityMeasure (stepRealMeasure ν) := by
  unfold stepRealMeasure
  infer_instance

private noncomputable def smallScale (x : ℕ → ℕ) (n : ℕ) : ℝ := Real.sqrt (x n : ℝ)

private theorem smallScale_top {x : ℕ → ℕ} (hx : Tendsto x atTop atTop) :
    Tendsto (smallScale x) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hx)

private theorem smallScale_pos {x : ℕ → ℕ} (hx : Tendsto x atTop atTop) :
    ∀ᶠ n in atTop, 0 < smallScale x n :=
  ((smallScale_top hx).eventually_ge_atTop 1).mono fun _ hn => zero_lt_one.trans_le hn

private theorem small_mean {ν : ℕ → PMF ℕ} {x : ℕ → ℕ}
    (hxn : Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hmatch : ∀ᶠ n in atTop, stepMean (ν n) = (x n : ℝ) / (n : ℝ)) :
    Tendsto (fun n => stepMean (ν n)) atTop (𝓝 0) :=
  hxn.congr' (hmatch.mono fun _ hn => hn.symm)

private theorem small_mean_pos {ν : ℕ → PMF ℕ} {x : ℕ → ℕ} (hx : Tendsto x atTop atTop)
    (hmatch : ∀ᶠ n in atTop, stepMean (ν n) = (x n : ℝ) / (n : ℝ)) :
    ∀ᶠ n in atTop, 0 < stepMean (ν n) := by
  filter_upwards [hx.eventually_ge_atTop 1, eventually_ge_atTop 1, hmatch] with n hxn hn hm
  rw [hm]
  exact div_pos (by exact_mod_cast hxn) (by exact_mod_cast hn)

private theorem integrable_negTilt_pow (μ : PMF ℕ) {θ : ℝ} (hneg : θ < 0)
    (hθ : Summable (fun j : ℕ => Real.exp (θ * (j : ℝ)) * (μ j).toReal)) (p : ℕ) :
    Integrable (fun j : ℕ => (j : ℝ) ^ p) (tiltedStepLaw μ θ hθ).toMeasure := by
  have hsum : Summable (fun j : ℕ => (μ j).toReal) := by
    apply ENNReal.summable_toReal
    rw [μ.tsum_coe]
    simp
  rw [integrable_pmf_iff]
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun j => ?_)
    ((hsum.mul_left (polynomialExpFactor p (-θ))).div_const (tiltMass μ θ))
  rw [Real.norm_of_nonneg (by positivity), tiltedStepLaw_apply_toReal]
  calc
    (Real.exp (θ * (j : ℝ)) * (μ j).toReal / tiltMass μ θ) * (j : ℝ) ^ p =
        (j : ℝ) ^ p * (Real.exp (θ * (j : ℝ)) * (μ j).toReal / tiltMass μ θ) := mul_comm _ _
    _ ≤
        (polynomialExpFactor p (-θ) * Real.exp (-θ * (j : ℝ))) *
          (Real.exp (θ * (j : ℝ)) * (μ j).toReal / tiltMass μ θ) :=
      mul_le_mul_of_nonneg_right (polynomial_mul_exp_le p (neg_pos.mpr hneg) j)
        (div_nonneg (by positivity) (tiltMass_eq_toReal μ θ ▸ ENNReal.toReal_nonneg))
    _ = polynomialExpFactor p (-θ) * (μ j).toReal / tiltMass μ θ := by
      rw [← mul_div_assoc]
      congr 1
      rw [← mul_assoc, mul_assoc (polynomialExpFactor p (-θ)), ← Real.exp_add,
        neg_mul, neg_add_cancel, Real.exp_zero, mul_one]

private theorem small_taylor (ν : PMF ℕ)
    (h1 : Integrable (fun j : ℕ => (j : ℝ) ^ 1) ν.toMeasure)
    (h2 : Integrable (fun j : ℕ => (j : ℝ) ^ 2) ν.toMeasure)
    (h3 : Integrable (fun j : ℕ => (j : ℝ) ^ 3) ν.toMeasure) (t : ℝ) :
    ‖centeredStepCharFun ν t - (1 - stepVariance ν * t ^ 2 / 2 : ℝ)‖ ≤
      |t| ^ 3 * stepThirdCentralMoment ν := by
  have hi1 := integrable_stepReal_pow ν 1 h1
  have hi2 := integrable_stepReal_pow ν 2 h2
  have hc1 : Integrable (fun y : ℝ => y - stepMean ν) (stepRealMeasure ν) := by
    convert hi1.sub (integrable_const (stepMean ν)) using 1
    ext y
    simp
  have hc2 : Integrable (fun y : ℝ => (y - stepMean ν) ^ 2) (stepRealMeasure ν) := by
    convert (hi2.sub (hi1.const_mul (2 * stepMean ν))).add
      (integrable_const (stepMean ν ^ 2)) using 1
    ext y
    simp
    ring
  have ht := norm_centeredStepCharFun_sub ν (by simpa using hi1)
    (by simpa only [pow_one, stepRawMoment_one] using integral_stepReal_pow ν 1 h1)
    hc1 hc2 (integrable_central_third ν h1 h2 h3) t
  rw [stepCentralVariance_eq ν h1 h2, stepRawMoment_two, ← stepVariance] at ht
  push_cast
  exact ht

private theorem small_third_le (ν : PMF ℕ)
    (h1 : Integrable (fun j : ℕ => (j : ℝ) ^ 1) ν.toMeasure)
    (h2 : Integrable (fun j : ℕ => (j : ℝ) ^ 2) ν.toMeasure)
    (h3 : Integrable (fun j : ℕ => (j : ℝ) ^ 3) ν.toMeasure)
    (hm : 0 < stepMean ν) (hm' : stepMean ν < 1 / 2)
    (hr2 : stepRawMoment ν 2 / stepMean ν < 2)
    (hr3 : stepRawMoment ν 3 / stepMean ν < 2) :
    stepThirdCentralMoment ν ≤ 9 * stepMean ν := by
  let m := stepMean ν
  have hm2 : m ^ 2 ≤ m / 2 := by nlinarith [mul_nonneg hm.le (sub_nonneg.mpr hm'.le)]
  have hm3 : m ^ 3 ≤ m ^ 2 / 2 := by
    nlinarith [mul_nonneg (sq_nonneg m) (sub_nonneg.mpr hm'.le)]
  have h2m := (div_lt_iff₀ hm).mp hr2
  have h3m := (div_lt_iff₀ hm).mp hr3
  apply (stepThirdCentralMoment_le ν h1 h2 h3).trans
  rw [stepRawMoment_one]
  change stepRawMoment ν 3 + 3 * m * stepRawMoment ν 2 + 3 * m ^ 2 * m + m ^ 3 ≤ 9 * m
  nlinarith [mul_le_mul_of_nonneg_left h2m.le hm.le]

private theorem small_centered_power (μ : PMF ℕ) (hμ0 : μ 0 ≠ 0) (hμ1 : μ 1 ≠ 0)
    (θ : ℕ → ℝ)
    (hθ : ∀ n, Summable (fun j : ℕ => Real.exp (θ n * (j : ℝ)) * (μ j).toReal))
    (x : ℕ → ℕ) (hx : Tendsto x atTop atTop)
    (hxn : Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hmatch : ∀ᶠ n in atTop,
      stepMean (movingStepLaw μ θ hθ n) = (x n : ℝ) / (n : ℝ))
    (k : ℕ → ℕ) {c : ℝ} (hk : Tendsto (fun n => (k n : ℝ) / (n : ℝ)) atTop (𝓝 c))
    (t : ℝ) :
    Tendsto (fun n => centeredStepCharFun (movingStepLaw μ θ hθ n) (t / smallScale x n) ^ k n)
      atTop (𝓝 (Complex.exp ((-c * t ^ 2 / 2 : ℝ) : ℂ))) := by
  let ν := movingStepLaw μ θ hθ
  let v : ℕ → ℝ := fun n => stepVariance (ν n)
  let d : ℕ → ℝ := fun n => v n / stepMean (ν n)
  let u : ℕ → ℝ := fun n => t / smallScale x n
  have hm := small_mean hxn hmatch
  have hmp := small_mean_pos hx hmatch
  have hbot := tendsto_atBot_of_tendsto_stepMean_zero μ hμ0 hμ1 θ hθ hm hmp
  have hd : Tendsto d atTop (𝓝 1) :=
    tendsto_stepVariance_div_mean_tilted μ hμ0 hμ1 θ hθ hm hmp
  have hraw := tendsto_stepRawMoment_div_mean_tilted μ hμ0 hμ1 θ hθ hm hmp
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hsinv := tendsto_inv_atTop_zero.comp (smallScale_top hx)
  have hq : Tendsto (fun n => d n * t ^ 2 / 2 / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [← div_eq_mul_inv, mul_zero] using ((hd.mul_const (t ^ 2)).div_const 2).mul hinv
  have hqeq : ∀ᶠ n in atTop, v n * u n ^ 2 / 2 = d n * t ^ 2 / 2 / (n : ℝ) := by
    filter_upwards [hmatch, smallScale_pos hx, eventually_ge_atTop 1] with n hmn hsn hn
    have hs2 : smallScale x n ^ 2 = (x n : ℝ) := Real.sq_sqrt (by positivity)
    dsimp only [d, u]
    rw [show stepMean (ν n) = _ from hmn, div_pow, ← hs2]
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hn)
    field_simp [hn0, hsn.ne']
  have hgauss : Tendsto (fun n => (Complex.exp (-v n * (u n : ℂ) ^ 2 / 2)) ^ k n)
      atTop (𝓝 (Complex.exp ((-c * t ^ 2 / 2 : ℝ) : ℂ))) := by
    have hlim : Tendsto (fun n => -((k n : ℝ) / n * d n) * t ^ 2 / 2) atTop
        (𝓝 (-c * t ^ 2 / 2)) := by
      simpa only [mul_one] using (((hk.mul hd).neg.mul_const (t ^ 2)).div_const 2)
    refine (Complex.continuous_exp.continuousAt.tendsto.comp
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hlim)).congr' ?_
    filter_upwards [hqeq] with n hn
    simp only [Function.comp_apply]
    rw [← Complex.exp_nat_mul]
    apply congrArg Complex.exp
    have hcn : (k n : ℝ) * (v n * u n ^ 2 / 2) = (k n : ℝ) / n * d n * t ^ 2 / 2 := by
      rw [hn]
      ring
    push_cast
    have hcast := congrArg (fun y : ℝ => (y : ℂ)) hcn
    push_cast at hcast
    linear_combination hcast
  refine (tendsto_iff_norm_sub_tendsto_zero.mpr ?_).congr (fun _ => rfl)
  apply squeeze_zero_norm' (a := fun n => (k n : ℝ) / n *
    (9 * |t| ^ 3 * (smallScale x n)⁻¹ + (d n * t ^ 2 / 2) ^ 2 * (n : ℝ)⁻¹) +
    ‖(Complex.exp (-v n * (u n : ℂ) ^ 2 / 2)) ^ k n -
      Complex.exp ((-c * t ^ 2 / 2 : ℝ) : ℂ)‖)
  · filter_upwards [hmp, hmatch, smallScale_pos hx, eventually_ge_atTop 1,
      hbot.eventually_lt_atBot 0, hm.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      (hraw 2 (by omega)).eventually (Iio_mem_nhds one_lt_two),
      (hraw 3 (by omega)).eventually (Iio_mem_nhds one_lt_two),
      hqeq, hq.eventually (Iio_mem_nhds zero_lt_one)] with n hmn hmatchn hs hn hneg hml h2 h3
      hqe hql
    have hi (p : ℕ) : Integrable (fun j : ℕ => (j : ℝ) ^ p) (ν n).toMeasure :=
      integrable_negTilt_pow μ hneg (hθ n) p
    have hV : 0 ≤ v n := by
      change 0 ≤ stepVariance (ν n)
      rw [stepVariance, ← stepRawMoment_two, ← stepCentralVariance_eq _ (hi 1) (hi 2)]
      exact integral_nonneg fun _ => sq_nonneg _
    have hthird := small_third_le (ν n) (hi 1) (hi 2) (hi 3) hmn hml h2 h3
    have hp := norm_centered_pow_sub_gaussian_pow (centeredStepCharFun (ν n) (u n)) (u n)
      (v n) (v n) (stepThirdCentralMoment (ν n)) (k n) (norm_centeredStepCharFun_le _ _)
      hV hV (hqe ▸ hql.le) (by simp) (small_taylor _ (hi 1) (hi 2) (hi 3) _)
    rw [sub_self, abs_zero, zero_mul, add_zero] at hp
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    refine (norm_sub_le_norm_sub_add_norm_sub _ ((Complex.exp (-v n * (u n : ℂ) ^ 2 / 2)) ^ k n)
      _).trans (add_le_add_left (hp.trans ?_) _)
    have hs2 : smallScale x n ^ 2 = (x n : ℝ) := Real.sq_sqrt (by positivity)
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hn)
    calc
      _ ≤ (k n : ℝ) * (9 * stepMean (ν n) * |u n| ^ 3 + (v n * u n ^ 2 / 2) ^ 2) := by
        gcongr
      _ = _ := by
        rw [hqe, show stepMean (ν n) = _ from hmatchn, ← hs2]
        dsimp only [u]
        rw [abs_div, abs_of_pos hs]
        field_simp [hs.ne', hn0]
  · have hmain := hk.mul (((hsinv.const_mul (9 * |t| ^ 3)).add
        (((hd.mul_const (t ^ 2)).div_const 2).pow 2 |>.mul hinv)))
    simpa only [Function.comp_apply, mul_zero, zero_add, add_zero] using
      hmain.add (tendsto_iff_norm_sub_tendsto_zero.mp hgauss)

/-- Signed residual Gaussian local-limit error at the integer endpoint `z`.

At zero scale the value is `-normalDensity c 0`; at zero count the walk atom is the Dirac atom at
zero. The density is totalized to zero for `c ≤ 0`, and `stepMean` is totalized to zero when the
first-moment series is nonsummable. -/
noncomputable def smallEndpointResidualLLTError (ν : ℕ → PMF ℕ) (x k : ℕ → ℕ)
    (c : ℝ) (n : ℕ) (z : ℤ) : ℝ :=
  Real.sqrt (x n : ℝ) * (sumMeasureZ (ν n) (k n) {z}).toReal -
    normalDensity c (((z : ℝ) - (k n : ℝ) * stepMean (ν n)) / Real.sqrt (x n : ℝ))

/-- Eventual Gaussian local-limit control at residual scale, uniform over all integer endpoints. -/
def UniformSmallEndpointResidualGaussianLLT (ν : ℕ → PMF ℕ) (x k : ℕ → ℕ)
    (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z : ℤ,
    |smallEndpointResidualLLTError ν x k c n z| < ε

private theorem norm_fourier_phase (y t : ℝ) :
    ‖Complex.exp (-y * t * Complex.I)‖ = 1 := by
  rw [Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

private theorem continuous_centered (ν : PMF ℕ) : Continuous (centeredStepCharFun ν) := by
  have : IsProbabilityMeasure (stepIntegerMeasure ν) := by
    unfold stepIntegerMeasure
    infer_instance
  simp only [funext (centeredStepCharFun_eq ν), stepCharFun,
    BGW.Probability.RandomWalk.integerCharFun]
  exact (by fun_prop : Continuous (fun t : ℝ =>
    Complex.exp (-t * stepMean ν * Complex.I))).mul continuous_charFun

/-- Uniform residual Gaussian local limits for tilted rows with small endpoints. -/
theorem smallEndpointResidualGaussianLLT (μ : PMF ℕ) (hμ0 : μ 0 ≠ 0) (hμ1 : μ 1 ≠ 0)
    (θ : ℕ → ℝ)
    (hθ : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal))
    (x : ℕ → ℕ) (hx : Tendsto x atTop atTop)
    (hxn : Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hmatch : ∀ᶠ n in atTop,
      stepMean (movingStepLaw μ θ hθ n) = (x n : ℝ) / (n : ℝ))
    (k : ℕ → ℕ) {c : ℝ} (hc : 0 < c)
    (hk : Tendsto (fun n => (k n : ℝ) / (n : ℝ)) atTop (𝓝 c)) :
    UniformSmallEndpointResidualGaussianLLT (movingStepLaw μ θ hθ) x k c := by
  classical
  let ν := movingStepLaw μ θ hθ
  let L : ℕ → ℝ := fun n => smallScale x n * Real.pi
  let s : ℕ → Set ℝ := fun n => Ioc (-L n) (L n)
  let ψ : ℕ → ℝ → ℂ := fun n t => centeredStepCharFun (ν n) (t / smallScale x n) ^ k n
  let F : ℕ → ℝ → ℂ := fun n => (s n).indicator (ψ n)
  let G : ℝ → ℂ := fun t => Complex.exp ((-c * t ^ 2 / 2 : ℝ) : ℂ)
  have hFc (n : ℕ) : Measurable (F n) :=
    (((continuous_centered (ν n)).comp (continuous_id.div_const _)).pow _).measurable.indicator
      measurableSet_Ioc
  have hGc : Continuous G := by dsimp [G]; fun_prop
  have hGnorm (t : ℝ) : ‖G t‖ = Real.exp (-(c / 2) * t ^ 2) := by
    dsimp [G]
    rw [Complex.norm_exp, Complex.ofReal_re]
    congr 1
    ring
  have hGi : Integrable G := by
    apply (integrable_exp_neg_mul_sq (half_pos hc)).mono' hGc.aestronglyMeasurable
    exact ae_of_all _ fun t => (hGnorm t).le
  obtain ⟨b, hb, hbpow⟩ := eventually_stepCharFun_pow_le_exp μ hμ0 hμ1 θ hθ x hx hxn hmatch
  have hFbound : ∀ᶠ n in atTop, ∀ t : ℝ,
      ‖F n t‖ ≤ Real.exp (-(b * (c / 2)) * t ^ 2) := by
    filter_upwards [hbpow, smallScale_pos hx, eventually_ge_atTop 1,
      hk.eventually (Ioi_mem_nhds (half_lt_self hc))] with n hpow hs hn hkn t
    by_cases ht : t ∈ s n
    · rw [show F n t = ψ n t from indicator_of_mem ht _]
      have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
      have hu : t / smallScale x n ∈ Icc (-Real.pi) Real.pi :=
        ⟨(le_div_iff₀ hs).mpr (by have ht' := ht.1; dsimp [L] at ht'; linarith [ht'.le]),
          (div_le_iff₀ hs).mpr (by simpa [L, mul_comm] using ht.2)⟩
      have hsq : smallScale x n ^ 2 = (x n : ℝ) := Real.sq_sqrt (by positivity)
      have hroot : ‖stepCharFun (ν n) (t / smallScale x n)‖ ≤
          Real.exp (-b * t ^ 2 / (n : ℝ)) := by
        apply (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le
          (Nat.ne_zero_of_lt hn)).mp
        rw [← Real.exp_nat_mul, show (n : ℝ) * (-b * t ^ 2 / (n : ℝ)) =
          -b * (x n : ℝ) * (t / smallScale x n) ^ 2 by
            rw [div_pow, ← hsq]; field_simp [hnR.ne', hs.ne']]
        exact hpow _ hu
      dsimp only [ψ]
      rw [norm_pow, centeredStepCharFun_eq, norm_mul, norm_fourier_phase, one_mul]
      refine (pow_le_pow_left₀ (norm_nonneg _) hroot _).trans ?_
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      have hkn' : c / 2 ≤ (k n : ℝ) / n := hkn.le
      calc
        (k n : ℝ) * (-b * t ^ 2 / (n : ℝ)) = -((k n : ℝ) / n) * (b * t ^ 2) := by ring
        _ ≤ -(b * (c / 2)) * t ^ 2 := by
          nlinarith [mul_le_mul_of_nonneg_right hkn' (mul_nonneg hb.le (sq_nonneg t))]
    · simp [F, ht, (Real.exp_pos _).le]
  have hFt (t : ℝ) : Tendsto (fun n => F n t) atTop (𝓝 (G t)) := by
    refine (small_centered_power μ hμ0 hμ1 θ hθ x hx hxn hmatch k hk t).congr' ?_
    have hL : Tendsto L atTop atTop := (smallScale_top hx).atTop_mul_const Real.pi_pos
    filter_upwards [hL.eventually_gt_atTop |t|] with n hn
    exact (indicator_of_mem (show t ∈ s n from
      ⟨by linarith [neg_abs_le t], (le_abs_self t).trans hn.le⟩) (ψ n)).symm
  have hnorm : Tendsto (fun n => ∫ t : ℝ, ‖F n t - G t‖) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      (tendsto_integral_filter_of_dominated_convergence (μ := volume)
        (F := fun n t => ‖F n t - G t‖) (f := fun _ => (0 : ℝ))
        (fun t => Real.exp (-(b * (c / 2)) * t ^ 2) + Real.exp (-(c / 2) * t ^ 2))
        (Eventually.of_forall fun n => ((hFc n).sub hGc.measurable).norm.aestronglyMeasurable)
        (hFbound.mono fun n hn => ae_of_all _ fun t => by
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          exact (norm_sub_le _ _).trans (add_le_add (hn t) (hGnorm t).le))
        ((integrable_exp_neg_mul_sq (mul_pos hb (half_pos hc))).add
          (integrable_exp_neg_mul_sq (half_pos hc)))
        (ae_of_all _ fun t => tendsto_iff_norm_sub_tendsto_zero.mp (hFt t)))
  intro ε hε
  have he : 0 < ε * (2 * Real.pi) := by positivity
  filter_upwards [hnorm.eventually (Iio_mem_nhds he), hFbound, hx.eventually_ge_atTop 1]
    with n hn hFn hxn' z
  let y := ((z : ℝ) - (k n : ℝ) * stepMean (ν n)) / smallScale x n
  let P : ℝ → ℂ := fun t => Complex.exp (-y * t * Complex.I)
  have hP : Continuous P := by dsimp [P]; fun_prop
  have hPn (t : ℝ) : ‖P t‖ = 1 := norm_fourier_phase y t
  have hf : Integrable (fun t => P t * F n t) := by
    apply (integrable_exp_neg_mul_sq (mul_pos hb (half_pos hc))).mono'
      (hP.measurable.mul (hFc n)).aestronglyMeasurable
    exact ae_of_all _ fun t => by
      change ‖P t * F n t‖ ≤ _
      rw [norm_mul, hPn, one_mul]
      exact hFn t
  have hg : Integrable (fun t => P t * G t) := by
    apply hGi.norm.mono' (hP.measurable.mul hGc.measurable).aestronglyMeasurable
    exact ae_of_all _ fun t => by
      change ‖P t * G t‖ ≤ ‖G t‖
      rw [norm_mul, hPn, one_mul]
  have hdiff : Integrable (fun t => ‖F n t - G t‖) := by
    apply ((integrable_exp_neg_mul_sq (mul_pos hb (half_pos hc))).add hGi.norm).mono'
      (((hFc n).sub hGc.measurable).norm.aestronglyMeasurable)
    exact ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans (add_le_add (hFn t) le_rfl)
  have hAtom : smallScale x n * (sumMeasureZ (ν n) (k n) {z}).toReal =
      (2 * Real.pi)⁻¹ * (∫ t, P t * F n t).re := by
    have h := congrArg Complex.re (scaled_sumMeasureZ_atom (ν n)
      (Nat.zero_lt_of_lt hxn') (k n) z)
    have hL : -(Real.sqrt (x n : ℝ) * Real.pi) ≤ Real.sqrt (x n : ℝ) * Real.pi := by
      exact neg_nonpos_of_nonneg (by positivity) |>.trans (by positivity)
    rw [intervalIntegral.integral_of_le hL] at h
    have heq : (fun t => P t * F n t) = (s n).indicator (fun t => P t * ψ n t) := by
      funext t
      by_cases ht : t ∈ s n <;> simp [F, ht]
    rw [heq, integral_indicator measurableSet_Ioc]
    simp only [← Complex.ofReal_inv, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      zero_mul, sub_zero] at h
    refine h.trans ?_
    congr 2
    apply integral_congr_ae
    filter_upwards with t
    dsimp [P, y, ψ, smallScale]
    push_cast
    rfl
  have hGauss : normalDensity c y = (2 * Real.pi)⁻¹ * (∫ t, P t * G t).re := by
    rw [normalDensity_eq_integral hc]
    congr 2
    apply integral_congr_ae
    filter_upwards with t
    dsimp [P, G]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hbound : ‖(∫ t, P t * F n t) - ∫ t, P t * G t‖ ≤ ∫ t, ‖F n t - G t‖ := by
    rw [← integral_sub hf hg]
    exact norm_integral_le_of_norm_le hdiff (ae_of_all _ fun t => by
      rw [← mul_sub, norm_mul, hPn, one_mul])
  change |smallScale x n * (sumMeasureZ (ν n) (k n) {z}).toReal - normalDensity c y| < ε
  rw [hAtom, hGauss, ← mul_sub, abs_mul, abs_of_pos (by positivity), ← Complex.sub_re]
  calc
    _ ≤ (2 * Real.pi)⁻¹ * (∫ t, ‖F n t - G t‖) := by
      gcongr
      exact (Complex.abs_re_le_norm _).trans hbound
    _ < ε := by simpa only [← div_eq_inv_mul] using
      (div_lt_iff₀ (show 0 < 2 * Real.pi by positivity)).mpr hn

private theorem small_atom_tendsto {ν : ℕ → PMF ℕ} {x k : ℕ → ℕ} {c w : ℝ}
    (hc : 0 < c) (hLLT : UniformSmallEndpointResidualGaussianLLT ν x k c)
    {z : ℕ → ℤ}
    (hz : Tendsto (fun n => ((z n : ℝ) - (k n : ℝ) * stepMean (ν n)) / smallScale x n)
      atTop (𝓝 w)) :
    Tendsto (fun n => smallScale x n * (sumMeasureZ (ν n) (k n) {z n}).toReal)
      atTop (𝓝 (normalDensity c w)) := by
  have herr : Tendsto (fun n => smallEndpointResidualLLTError ν x k c n (z n)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    exact (hLLT ε hε).mono fun n hn => by simpa only [Real.dist_eq, sub_zero] using hn (z n)
  simpa only [smallEndpointResidualLLTError, smallScale, sub_add_cancel, zero_add] using
    herr.add (tendsto_normalDensity hc tendsto_const_nhds hz)

private theorem small_endpoint_center {ν : ℕ → PMF ℕ} {x : ℕ → ℕ}
    (hmatch : ∀ᶠ n in atTop, stepMean (ν n) = (x n : ℝ) / (n : ℝ)) :
    Tendsto (fun n => ((x n : ℝ) - (n : ℝ) * stepMean (ν n)) / smallScale x n)
      atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hmatch, eventually_ge_atTop 1] with n hmn hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hn)
  rw [hmn, mul_div_cancel₀ _ hn0, sub_self, zero_div]

private theorem small_full_atom (μ : PMF ℕ) (hμ0 : μ 0 ≠ 0) (hμ1 : μ 1 ≠ 0)
    (θ : ℕ → ℝ)
    (hθ : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal))
    (x : ℕ → ℕ) (hx : Tendsto x atTop atTop)
    (hxn : Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hmatch : ∀ᶠ n in atTop,
      stepMean (movingStepLaw μ θ hθ n) = (x n : ℝ) / (n : ℝ)) :
    Tendsto (fun n => smallScale x n *
      (sumMeasureZ (movingStepLaw μ θ hθ n) n {(x n : ℤ)}).toReal)
      atTop (𝓝 (normalDensity 1 0)) := by
  have hk : Tendsto (fun n : ℕ => (n : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (div_self (by exact_mod_cast (Nat.ne_zero_of_lt hn) : (n : ℝ) ≠ 0)).symm
  exact small_atom_tendsto one_pos
    (smallEndpointResidualGaussianLLT μ hμ0 hμ1 θ hθ x hx hxn hmatch id one_pos hk)
    (by simpa only [Int.cast_natCast, id_eq] using small_endpoint_center hmatch)

/-- Convergence of small-endpoint moving prefix densities on each strict prefix. -/
theorem smallEndpointMovingPrefixDensity_tendsto (μ : PMF ℕ)
    (hμ0 : μ 0 ≠ 0) (hμ1 : μ 1 ≠ 0) (θ : ℕ → ℝ)
    (hθ : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal))
    (x : ℕ → ℕ) (hx : Tendsto x atTop atTop)
    (hxn : Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hmatch : ∀ᶠ n in atTop,
      stepMean (movingStepLaw μ θ hθ n) = (x n : ℝ) / (n : ℝ))
    {a : ℝ≥0} (ha : a ∈ Ioo (0 : ℝ≥0) 1)
    {y : ℕ → D (a : ℝ) ℝ} {z : D (a : ℝ) ℝ} (hy : Tendsto y atTop (𝓝 z)) :
    Tendsto
      (fun n => movingPrefixDensity (movingStepLaw μ θ hθ) x
        (fun n => Real.sqrt (x n : ℝ)) n a (y n))
      atTop (𝓝 (gaussianPrefixDensity 1 0 a z)) := by
  have hmean : Tendsto (fun n => stepMean (movingStepLaw μ θ hθ n) / smallScale x n)
      atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero] using
      (small_mean hxn hmatch).mul (tendsto_inv_atTop_zero.comp (smallScale_top hx))
  have ht := tendsto_movingPrefixDensity_of_scaledLLT (σ := 1) (lambda := 0) one_pos
    (smallScale x) (smallScale_top hx) hmean (small_endpoint_center hmatch)
    (small_full_atom μ hμ0 hμ1 θ hθ x hx hxn hmatch)
    (normalDensity_pos one_pos 0).ne'
    (fun {k zs c w} hc hk hz => by
      simpa only [one_pow, one_mul] using small_atom_tendsto hc
        (smallEndpointResidualGaussianLLT μ hμ0 hμ1 θ hθ x hx hxn hmatch k hc hk) (z := zs) hz)
    ha hy
  simpa only [smallScale, gaussianPrefixDensity, one_pow, one_mul, zero_div] using ht

/-- Eventual uniform bounds for small-endpoint moving prefix densities on each strict prefix. -/
theorem smallEndpointMovingPrefixDensity_bounded (μ : PMF ℕ)
    (hμ0 : μ 0 ≠ 0) (hμ1 : μ 1 ≠ 0) (θ : ℕ → ℝ)
    (hθ : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal))
    (x : ℕ → ℕ) (hx : Tendsto x atTop atTop)
    (hxn : Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hmatch : ∀ᶠ n in atTop,
      stepMean (movingStepLaw μ θ hθ n) = (x n : ℝ) / (n : ℝ))
    {a : ℝ≥0} (ha : a ∈ Ioo (0 : ℝ≥0) 1) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ y : D (a : ℝ) ℝ,
      0 ≤ movingPrefixDensity (movingStepLaw μ θ hθ) x
          (fun n => Real.sqrt (x n : ℝ)) n a y ∧
        movingPrefixDensity (movingStepLaw μ θ hθ) x
          (fun n => Real.sqrt (x n : ℝ)) n a y ≤ C := by
  have hc : 0 < 1 - (a : ℝ) := sub_pos.mpr (by exact_mod_cast ha.2)
  let k : ℕ → ℕ := fun n => n - ⌊(a : ℝ) * n⌋₊
  have hLLT := smallEndpointResidualGaussianLLT μ hμ0 hμ1 θ hθ x hx hxn hmatch k hc
    (tendsto_remaining_div ha)
  refine exists_movingPrefixDensity_bound_of_scaledLLT (smallScale x) (smallScale x)
    (smallScale_pos hx) (normalDensity_pos one_pos 0)
    (small_full_atom μ hμ0 hμ1 θ hθ x hx hxn hmatch)
    ⟨1 / Real.sqrt (2 * Real.pi * (1 - (a : ℝ))) + 1, ?_⟩
  filter_upwards [hLLT 1 one_pos] with n hn z
  have herror := (abs_lt.mp (hn z)).2
  unfold smallEndpointResidualLLTError at herror
  change smallScale x n * (sumMeasureZ (movingStepLaw μ θ hθ n) (k n) {z}).toReal ≤ _
  unfold smallScale at *
  linarith [normalDensity_le hc.le
    (((z : ℝ) - (k n : ℝ) * stepMean (movingStepLaw μ θ hθ n)) / Real.sqrt (x n : ℝ))]

private noncomputable def smallRowFactor (x : ℕ → ℕ) (n : ℕ) : ℝ :=
  Real.sqrt (n : ℝ) / smallScale x n

private theorem exists_small_scaled_rows (μ : PMF ℕ) (hμ0 : μ 0 ≠ 0) (hμ1 : μ 1 ≠ 0)
    (θ : ℕ → ℝ)
    (hθ : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal))
    (x : ℕ → ℕ) (hx : Tendsto x atTop atTop)
    (hxn : Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hmatch : ∀ᶠ n in atTop,
      stepMean (movingStepLaw μ θ hθ n) = (x n : ℝ) / (n : ℝ)) :
    ∃ ρ : ℕ → ProbabilityMeasure ℝ, TriangularSecondMomentBound ρ 2 ∧
      ∀ᶠ n in atTop, ρ n = (centeredRealLaw (movingStepLaw μ θ hθ n)).map
          (fun y => smallRowFactor x n * y) := by
  let ν := movingStepLaw μ θ hθ
  have hmean := small_mean hxn hmatch
  have hmpos := small_mean_pos hx hmatch
  have hbot := tendsto_atBot_of_tendsto_stepMean_zero μ hμ0 hμ1 θ hθ hmean hmpos
  have hneg := hbot.eventually_lt_atBot 0
  have hv := tendsto_stepVariance_div_mean_tilted μ hμ0 hμ1 θ hθ hmean hmpos
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hneg.and (hmatch.and (hv.eventually (Iio_mem_nhds one_lt_two))))
  let ρ : ℕ → ProbabilityMeasure ℝ := fun n => if N ≤ n then
    (centeredRealLaw (ν n)).map (fun y => smallRowFactor x n * y)
    else ⟨Measure.dirac 0, inferInstance⟩
  refine ⟨ρ, ?_, (eventually_ge_atTop N).mono fun n hn => ite_eq_left hn⟩
  intro n
  by_cases hn : N ≤ n
  · have ⟨hnθ, hnm, hnv⟩ := hN n hn
    have h3 : Summable (fun k : ℕ => (k : ℝ) ^ 3 * (ν n k).toReal) := by
      have hs := (integrable_pmf_iff (ν n) _).mp (integrable_negTilt_pow μ hnθ (hθ n) 3)
      simpa [Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _), mul_comm] using hs
    have hF : Measurable (fun y : ℝ => smallRowFactor x n * y) := by fun_prop
    have hρn : ρ n = (centeredRealLaw (ν n)).map (fun y => smallRowFactor x n * y) :=
      ite_eq_left hn
    rw [hρn, ProbabilityMeasure.toMeasure_map]
    refine ⟨(memLp_map_measure_iff aestronglyMeasurable_id hF.aemeasurable).mpr ?_, ?_, ?_⟩
    · exact ((memLp_centeredRealLaw (ν n) h3).mono_exponent (by norm_num)).const_mul _
    · rw [integral_map hF.aemeasurable (f := fun y : ℝ => y) (by fun_prop)]
      rw [integral_const_mul, integral_centeredRealLaw_id (ν n) h3, mul_zero]
    · rw [integral_map hF.aemeasurable (by fun_prop)]
      simp only [mul_pow, integral_const_mul, integral_centeredRealLaw_sq (ν n) h3]
      change smallRowFactor x n ^ 2 * stepVariance (ν n) ≤ 2
      have hfactor : smallRowFactor x n ^ 2 = (stepMean (ν n))⁻¹ := by
        rw [smallRowFactor, div_pow, smallScale, Real.sq_sqrt (Nat.cast_nonneg _),
          Real.sq_sqrt (Nat.cast_nonneg _), hnm, inv_div]
      rw [hfactor, ← div_eq_inv_mul]
      exact hnv.le
  · have hρn : ρ n = (⟨Measure.dirac 0, inferInstance⟩ : ProbabilityMeasure ℝ) :=
      ite_eq_right hn
    rw [hρn]
    change MemLp id 2 (Measure.dirac (0 : ℝ)) ∧
      (∫ y : ℝ, y ∂Measure.dirac 0) = 0 ∧ (∫ y : ℝ, y ^ 2 ∂Measure.dirac 0) ≤ 2
    exact ⟨memLp_dirac (by simp : ‖id (0 : ℝ)‖ₑ < ∞), by simp, by simp⟩

private theorem charFun_centered_real (ν : PMF ℕ) (t : ℝ) :
    charFun (centeredRealLaw ν : Measure ℝ) t = centeredStepCharFun ν t := by
  rw [charFun_apply_real, centeredStepCharFun]
  change (∫ y, Complex.exp (t * y * Complex.I)
    ∂(ν.toMeasure.map (fun j : ℕ => (j : ℝ) - stepMean ν))) = _
  rw [stepRealMeasure, integral_map (measurable_of_countable _).aemeasurable (by fun_prop),
    integral_map (measurable_of_countable _).aemeasurable (by fun_prop)]
  push_cast
  rfl

private noncomputable def smallStepNorm (n : ℕ) : ℝ := (Real.sqrt 2)⁻¹ * Real.sqrt (n : ℝ)

private theorem small_increment_tendsto (μ : PMF ℕ) (hμ0 : μ 0 ≠ 0) (hμ1 : μ 1 ≠ 0)
    (θ : ℕ → ℝ)
    (hθ : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal))
    (x : ℕ → ℕ) (hx : Tendsto x atTop atTop)
    (hxn : Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hmatch : ∀ᶠ n in atTop,
      stepMean (movingStepLaw μ θ hθ n) = (x n : ℝ) / (n : ℝ))
    {ρ : ℕ → ProbabilityMeasure ℝ}
    (hρ : ∀ᶠ n in atTop, ρ n = (centeredRealLaw (movingStepLaw μ θ hθ n)).map
      (fun y => smallRowFactor x n * y))
    {k : ℕ} (t : Fin (k + 1) → Set.Icc (0 : ℝ) 1) (ht : StrictMono t) :
    Tendsto (fun n => (stepPathLaw (ρ n) 1 smallStepNorm n).map (incrementsMap t)) atTop
      (𝓝 (incrementVectorLaw 2 (fun i => (t i : ℝ)))) := by
  let K : Fin k → ℕ → ℕ := fun i n =>
    ⌊(n : ℝ) * t i.succ⌋₊ - ⌊(n : ℝ) * t i.castSucc⌋₊
  let Q : ℕ → Fin k → ProbabilityMeasure ℝ := fun n i =>
    (sumLaw (ρ n) (K i n)).map (fun y => y / smallStepNorm n)
  have hblock : Tendsto Q atTop
      (𝓝 fun i => stableLawAt 2 ((t i.succ : ℝ) - t i.castSucc)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have hst : (t i.castSucc : ℝ) < t i.succ := ht Fin.castSucc_lt_succ
    rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
    intro u
    have hl := small_centered_power μ hμ0 hμ1 θ hθ x hx hxn hmatch (K i)
      (tendsto_floor_sub_div (t i.castSucc).property.1 hst.le) (Real.sqrt 2 * u)
    have hlim : charFun (stableLawAt 2 ((t i.succ : ℝ) - t i.castSucc) : Measure ℝ) u =
        Complex.exp
          ((-((t i.succ : ℝ) - t i.castSucc) * (Real.sqrt 2 * u) ^ 2 / 2 : ℝ) : ℂ) := by
      rw [stableLawAt_two_eq (sub_pos.mpr hst), charFun_gaussianReal]
      apply congrArg Complex.exp
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      simp only [NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_toNNReal _ (sub_pos.mpr hst).le]
      push_cast
      ring
    rw [hlim]
    refine hl.congr' ?_
    filter_upwards [hρ, eventually_ge_atTop 1] with n hnρ hn
    dsimp only [Q]
    rw [ProbabilityMeasure.toMeasure_map, charFun_map_div, charFun_sumLaw, hnρ,
      ProbabilityMeasure.toMeasure_map, charFun_map_mul, charFun_centered_real]
    have hsn : Real.sqrt (n : ℝ) ≠ 0 := by positivity
    have harg : smallRowFactor x n * (u / smallStepNorm n) =
        Real.sqrt 2 * u / smallScale x n := by
      unfold smallRowFactor smallStepNorm
      by_cases hx0 : smallScale x n = 0
      · simp [hx0]
      · field_simp [hx0, hsn, show Real.sqrt 2 ≠ 0 by positivity]
    rw [harg]
  have hp := ProbabilityMeasure.continuous_pi.continuousAt.tendsto.comp hblock
  refine hp.congr fun n => ?_
  apply ProbabilityMeasure.toMeasure_injective
  exact (map_stepPathLaw_incrementsMap (ρ n) 1 smallStepNorm n t ht.monotone).symm

private theorem small_drift_uniform {ν : ℕ → PMF ℕ} {x : ℕ → ℕ}
    (hx : Tendsto x atTop atTop)
    (hxn : Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hmatch : ∀ᶠ n in atTop, stepMean (ν n) = (x n : ℝ) / (n : ℝ)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ t : Set.Icc (0 : ℝ) 1,
      |movingDrift (x n) (smallScale x n) n (stepMean (ν n)) t| ≤ ε := by
  intro ε hε
  have hm : Tendsto (fun n => stepMean (ν n) / smallScale x n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero] using
      (small_mean hxn hmatch).mul (tendsto_inv_atTop_zero.comp (smallScale_top hx))
  filter_upwards [hm.eventually (Iio_mem_nhds hε), hmatch, smallScale_pos hx,
    eventually_ge_atTop 1] with n hn hmn hsn hn1 t
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hn1)
  have heq : (n : ℝ) * stepMean (ν n) = (x n : ℝ) := by rw [hmn, mul_div_cancel₀ _ hn0]
  let u := (n : ℝ) * (t : ℝ)
  have hf₁ : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) t.2.1)
  have hf₂ : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
  have hf : |(⌊u⌋₊ : ℝ) - u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  change |partialSum (fun _ => stepMean (ν n)) ⌊u⌋₊ / smallScale x n -
    (x n : ℝ) / smallScale x n * (t : ℝ)| ≤ ε
  rw [partialSum_const, ← heq, show (⌊u⌋₊ : ℝ) * stepMean (ν n) / smallScale x n -
    ((n : ℝ) * stepMean (ν n)) / smallScale x n * (t : ℝ) =
      ((⌊u⌋₊ : ℝ) - u) * (stepMean (ν n) / smallScale x n) by dsimp [u]; ring]
  rw [abs_mul, abs_of_nonneg (div_nonneg (stepMean_nonneg _) hsn.le)]
  exact (mul_le_of_le_one_left (div_nonneg (stepMean_nonneg _) hsn.le) hf).trans hn.le

private theorem small_walkLaw_eq_map (ν : ℕ → PMF ℕ) (x : ℕ → ℕ)
    {ρ : ProbabilityMeasure ℝ} {n : ℕ} (hn : 1 ≤ n) (hs : 0 < smallScale x n)
    (hρ : ρ = (centeredRealLaw (ν n)).map (fun y => smallRowFactor x n * y)) :
    movingWalkLaw ν x (smallScale x) n = (stepPathLaw ρ 1 smallStepNorm n).map
      (shiftScale (Real.sqrt 2)⁻¹
        (movingDrift (x n) (smallScale x n) n (stepMean (ν n)))) := by
  let ctr : (ℕ → ℕ) → ℕ → ℝ := fun ω i =>
    smallRowFactor x n * ((ω i : ℝ) - stepMean (ν n))
  have hctr : Measurable ctr := Measurable.of_eval fun i =>
    (measurable_of_countable
      (fun j : ℕ => smallRowFactor x n * ((j : ℝ) - stepMean (ν n)))).comp
      (measurable_pi_apply i)
  have hmap : Measure.map ctr (natIidLaw (ν n) : Measure (ℕ → ℕ)) =
      (iidLaw ρ : Measure (ℕ → ℝ)) := by
    have hrow : (ρ : Measure ℝ) = (ν n).toMeasure.map
        (fun j : ℕ => smallRowFactor x n * ((j : ℝ) - stepMean (ν n))) := by
      rw [hρ, ProbabilityMeasure.toMeasure_map]
      change Measure.map (fun y : ℝ => smallRowFactor x n * y)
        ((ν n).toMeasure.map (fun j : ℕ => (j : ℝ) - stepMean (ν n))) = _
      rw [Measure.map_map (by fun_prop) (measurable_of_countable _)]
      rfl
    change Measure.map ctr _ = Measure.infinitePi (fun _ : ℕ => (ρ : Measure ℝ))
    simp only [hrow]
    exact Measure.infinitePi_map_pi (μ := fun _ : ℕ => (ν n).toMeasure)
      (f := fun _ (j : ℕ) => smallRowFactor x n * ((j : ℝ) - stepMean (ν n)))
      (fun _ => measurable_of_countable _)
  have hfun : movingWalkPath (x n) (smallScale x n) n =
      shiftScale (Real.sqrt 2)⁻¹ (movingDrift (x n) (smallScale x n) n (stepMean (ν n))) ∘
        realStepPath 1 n (smallStepNorm n) ∘ ctr := by
    funext ω
    ext t
    rw [Function.comp_apply, Function.comp_apply, shiftScale_apply]
    let K := ⌊(n : ℝ) * t⌋₊
    change partialSum (fun i => (ω i : ℝ)) K / smallScale x n -
        (x n : ℝ) / smallScale x n * (t : ℝ) =
      (Real.sqrt 2)⁻¹ * (partialSum (ctr ω) K / smallStepNorm n) +
        (partialSum (fun _ => stepMean (ν n)) K / smallScale x n -
          (x n : ℝ) / smallScale x n * (t : ℝ))
    have hK : partialSum (ctr ω) K = smallRowFactor x n *
        partialSum (fun i => (ω i : ℝ) - stepMean (ν n)) K := by
      simp only [ctr, partialSum, Finset.mul_sum]
    rw [hK, partialSum_sub_const, partialSum_const]
    unfold smallRowFactor smallStepNorm
    have hsn : Real.sqrt (n : ℝ) ≠ 0 := by positivity
    field_simp [hs.ne', hsn, show Real.sqrt 2 ≠ 0 by positivity]
    ring
  apply ProbabilityMeasure.toMeasure_injective
  simp only [movingWalkLaw, ProbabilityMeasure.toMeasure_map]
  rw [hfun, coe_stepPathLaw, ← hmap,
    Measure.map_map (measurable_realStepPath 1 n _) hctr,
    Measure.map_map (measurable_shiftScale _ _) ((measurable_realStepPath 1 n _).comp hctr)]

private theorem driftPath_zero_eq : driftPath 0 = id := by
  funext f
  ext t
  simp [driftPath_apply]

/-- Convergence of small-endpoint moving walks to standard Brownian motion. -/
theorem smallEndpointWalkLaw_tendsto (μ : PMF ℕ) (hμ0 : μ 0 ≠ 0) (hμ1 : μ 1 ≠ 0)
    (θ : ℕ → ℝ)
    (hθ : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal))
    (x : ℕ → ℕ) (hx : Tendsto x atTop atTop)
    (hxn : Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hmatch : ∀ᶠ n in atTop,
      stepMean (movingStepLaw μ θ hθ n) = (x n : ℝ) / (n : ℝ)) :
    Tendsto
      (fun n => movingWalkLaw (movingStepLaw μ θ hθ) x
        (fun n => Real.sqrt (x n : ℝ)) n)
      atTop (𝓝 (BGW.ContinuumTrees.BrownianD.wienerD 1 1)) := by
  obtain ⟨ρ, h₂, hρ⟩ := exists_small_scaled_rows μ hμ0 hμ1 θ hθ x hx hxn hmatch
  let Q : ℕ → ProbabilityMeasure (D 1 ℝ) := fun n => stepPathLaw (ρ n) 1 smallStepNorm n
  have htight : IsTightMeasureSet {((P : ProbabilityMeasure (D 1 ℝ)) : Measure (D 1 ℝ)) |
      P ∈ Set.range Q} := by
    convert isTightMeasureSet_triangularStepPathLaw (by norm_num : (0 : ℝ) ≤ 2)
      (by positivity : 0 < (Real.sqrt 2)⁻¹) h₂ using 1
    ext P
    simp [Q]
    rfl
  have hD : Tendsto Q atTop (𝓝 (wienerD (NNReal.sqrt 2) 1)) := by
    rw [← stableProcessLaw_two zero_lt_one]
    apply Filter.tendsto_of_subseq_tendsto
    intro q hq
    obtain ⟨P, _, r, hr, hlim⟩ := (isCompact_closure_of_isTightMeasureSet htight).tendsto_subseq
      (fun n => subset_closure (Set.mem_range_self (q n)))
    have hqr : Tendsto (q ∘ r) atTop atTop := hq.comp hr.tendsto_atTop
    have hstable : IsStableLevyLaw 2 1 P := by
      refine ⟨fun _ => ae_start_of_tendsto (ρ := ρ) (q := q ∘ r) hlim, ?_⟩
      intro k t ht _
      exact congrArg ProbabilityMeasure.toMeasure (map_increments_of_tendsto' (Q := Q)
        (fun v hv => small_increment_tendsto μ hμ0 hμ1 θ hθ x hx hxn hmatch hρ v hv)
        hqr hlim t ht)
    exact ⟨r, ((eq_stableProcessLaw_iff (by norm_num) zero_lt_one).mpr hstable) ▸ hlim⟩
  have hdrift : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t,
      |movingDrift (x n) (smallScale x n) n (stepMean (movingStepLaw μ θ hθ n)) t -
        linearPath (-0) t| ≤ ε := by
    have hz (t : Set.Icc (0 : ℝ) 1) : linearPath (-0) t = (0 : ℝ) := by
      change (-0 : ℝ) * (t : ℝ) = 0
      simp
    simpa only [hz, sub_zero] using small_drift_uniform hx hxn hmatch
  have ht := tendsto_map_shiftScale hD (ae_mem_range_ofContinuous_wienerD _ 1)
    (Real.sqrt 2)⁻¹ hdrift
  have hid : (wienerD 1 1).map id = wienerD 1 1 := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_id]
  rw [map_shiftScale_wienerD_sqrt_two 0, driftPath_zero_eq, hid] at ht
  refine ht.congr' ?_
  filter_upwards [hρ, eventually_ge_atTop 1, smallScale_pos hx] with n hnρ hn hs
  exact (small_walkLaw_eq_map _ x hn hs hnρ).symm

private theorem small_initial_window (μ : PMF ℕ) (hμ0 : μ 0 ≠ 0) (hμ1 : μ 1 ≠ 0)
    (θ : ℕ → ℝ)
    (hθ : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal))
    (x : ℕ → ℕ) (hx : Tendsto x atTop atTop)
    (hxn : Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hmatch : ∀ᶠ n in atTop,
      stepMean (movingStepLaw μ θ hθ n) = (x n : ℝ) / (n : ℝ))
    {r q : ℝ} (hr : 0 < r) (hq : 0 < q) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧ ∀ᶠ n in atTop,
      (movingWalkLaw (movingStepLaw μ θ hθ) x (smallScale x) n : Measure (D 1 ℝ))
        (initialExceed c r) ≤ ENNReal.ofReal q := by
  obtain ⟨ρ, h₂, hρ⟩ := exists_small_scaled_rows μ hμ0 hμ1 θ hθ x hx hxn hmatch
  obtain ⟨α, hα, N, hN⟩ := small_block_max (by norm_num : (0 : ℝ) ≤ 2)
    one_pos h₂ (half_pos hr) hq
  let c := min α (1 / 2)
  have hc : 0 < c := lt_min hα (by norm_num)
  have hc2 : c ≤ 1 / 2 := min_le_right _ _
  refine ⟨c, hc, hc2, ?_⟩
  filter_upwards [hρ, smallScale_pos hx, eventually_ge_atTop 1, eventually_ge_atTop N,
    small_drift_uniform hx hxn hmatch (r / 2) (half_pos hr)] with n hnρ hsn hn hnN hd
  let g := movingDrift (x n) (smallScale x n) n (stepMean (movingStepLaw μ θ hθ n))
  have hns : 0 < Real.sqrt (n : ℝ) := by positivity
  have hE := measurableSet_initialExceed (T := 1) (r := r) hc.le (by linarith)
  rw [small_walkLaw_eq_map _ x hn hsn hnρ, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (measurable_shiftScale _ _) hE, coe_stepPathLaw,
    Measure.map_apply (measurable_realStepPath _ _ _) ((measurable_shiftScale _ _) hE)]
  have hsub : realStepPath 1 n (smallStepNorm n) ⁻¹'
      (shiftScale (Real.sqrt 2)⁻¹ g ⁻¹' initialExceed c r) ⊆
        maxExceed ⌊c * n⌋₊ (r / 2 * Real.sqrt (n : ℝ)) := by
    rintro ω ⟨t, ht, hval⟩
    let K := ⌊(n : ℝ) * (t : ℝ)⌋₊
    refine ⟨K, Nat.floor_mono ?_, ?_⟩
    · simpa only [mul_comm c (n : ℝ)] using mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n)
    · rw [shiftScale_apply] at hval
      change r < |(Real.sqrt 2)⁻¹ * (partialSum ω K / smallStepNorm n) + g t| at hval
      have he : (Real.sqrt 2)⁻¹ * (partialSum ω K / smallStepNorm n) =
          partialSum ω K / Real.sqrt (n : ℝ) := by
        unfold smallStepNorm
        field_simp [hns.ne', show Real.sqrt 2 ≠ 0 by positivity]
      rw [he] at hval
      have ha := abs_add_le (partialSum ω K / Real.sqrt (n : ℝ)) (g t)
      rw [abs_div, abs_of_pos hns] at ha
      apply (lt_div_iff₀ hns).mp
      linarith [hd t]
  have hfloor : (⌊c * n⌋₊ : ℝ) ≤ α * n + 2 := by
    have hf := Nat.floor_le (mul_nonneg hc.le (Nat.cast_nonneg n))
    have hca : c ≤ α := min_le_left _ _
    linarith [mul_le_mul_of_nonneg_right hca (Nat.cast_nonneg (α := ℝ) n)]
  refine (measure_mono hsub).trans ?_
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  apply ENNReal.ofReal_le_ofReal
  change maxTail (ρ n) ⌊c * n⌋₊ (r / 2 * Real.sqrt (n : ℝ)) ≤ q
  simpa only [one_mul] using hN n hnN ⌊c * n⌋₊ hfloor

/-- Terminal-window control for weighted moving bridges with small endpoints. -/
theorem smallEndpointMovingBridge_terminalWindow (μ : PMF ℕ)
    (hμ0 : μ 0 ≠ 0) (hμ1 : μ 1 ≠ 0) (θ : ℕ → ℝ)
    (hθ : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal))
    (x : ℕ → ℕ) (hx : Tendsto x atTop atTop)
    (hxn : Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hmatch : ∀ᶠ n in atTop,
      stepMean (movingStepLaw μ θ hθ n) = (x n : ℝ) / (n : ℝ))
    (hpos : ∀ n, 0 < WeightedBridge.normalizer (stepWeights μ) n (x n))
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ᶠ n in atTop,
      (movingBridgeLaw μ x (fun n => Real.sqrt (x n : ℝ)) n (hpos n) :
        Measure (D 1 ℝ)) (windowExceed (1 - δ) ε) < ENNReal.ofReal η := by
  have hdrift : Tendsto (fun n : ℕ => (x n : ℝ) / (n * smallScale x n)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_inv_rev, Function.comp_apply, mul_zero, mul_assoc,
      mul_comm, mul_left_comm] using
      hxn.mul (tendsto_inv_atTop_zero.comp (smallScale_top hx))
  have ha : (1 / 2 : ℝ≥0) ∈ Ioo (0 : ℝ≥0) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨C, hC⟩ :=
    smallEndpointMovingPrefixDensity_bounded μ hμ0 hμ1 θ hθ x hx hxn hmatch ha
  apply movingBridge_terminalWindow_of_initial_bound μ θ x hθ (smallScale x) (smallScale_pos hx)
    hdrift _ hpos ha ⟨C, hC.mono fun _ hn f => (hn f).2⟩ hε hη
  intro r q hr hq
  obtain ⟨c, hc, -, hU⟩ := small_initial_window μ hμ0 hμ1 θ hθ x hx hxn hmatch hr hq
  exact ⟨c, hc, hU⟩

/-- Convergence of small-endpoint weighted moving bridges to the standard Brownian bridge. -/
theorem smallEndpointMovingBridge_tendsto (μ : PMF ℕ)
    (hμ0 : μ 0 ≠ 0) (hμ1 : μ 1 ≠ 0) (θ : ℕ → ℝ)
    (hθ : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal))
    (x : ℕ → ℕ) (hx : Tendsto x atTop atTop)
    (hxn : Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hmatch : ∀ᶠ n in atTop,
      stepMean (movingStepLaw μ θ hθ n) = (x n : ℝ) / (n : ℝ))
    (hpos : ∀ n, 0 < WeightedBridge.normalizer (stepWeights μ) n (x n)) :
    Tendsto (fun n => movingBridgeLaw μ x (fun n => Real.sqrt (x n : ℝ)) n (hpos n)) atTop
      (𝓝 (BGW.ContinuumTrees.BrownianD.bridgeD 1)) := by
  have hid : (wienerD 1 1).map (driftPath 0) = wienerD 1 1 := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [driftPath_zero_eq, ProbabilityMeasure.toMeasure_map, Measure.map_id]
  apply tendsto_of_prefixLaw_tendsto
  · intro a ha
    have hac := driftWiener_ae_continuousAt 0 a ha.2.le
    rw [hid] at hac
    have hden := driftWiener_prefix_withDensity (σ := 1) (lambda := 0) ha
    rw [zero_div, hid] at hden
    exact tendsto_prefixLaw_of_withDensity
      (fun n => movingWalkLaw (movingStepLaw μ θ hθ) x (smallScale x) n)
      (fun n => movingBridgeLaw μ x (smallScale x) n (hpos n))
      (wienerD 1 1) (bridgeD 1) ha
      (fun n => movingPrefixDensity (movingStepLaw μ θ hθ) x (smallScale x) n a)
      (gaussianPrefixDensity 1 0 a)
      (smallEndpointWalkLaw_tendsto μ hμ0 hμ1 θ hθ x hx hxn hmatch) hac
      ((smallScale_pos hx).mono fun n hn =>
        movingBridgeLaw_prefix_withDensity_of_ne_zero μ θ x hθ (smallScale x) ha n (hpos n)
          hn.ne')
      hden (fun n => measurable_movingPrefixDensity _ x _ n a)
      (measurable_gaussianPrefixDensity 1 0 a)
      (fun hy => smallEndpointMovingPrefixDensity_tendsto μ hμ0 hμ1 θ hθ x hx hxn hmatch ha hy)
      (smallEndpointMovingPrefixDensity_bounded μ hμ0 hμ1 θ hθ x hx hxn hmatch ha)
  · intro ε η hε hη
    exact smallEndpointMovingBridge_terminalWindow μ hμ0 hμ1 θ hθ x hx hxn hmatch hpos hε hη
  · intro ε η hε hη
    exact brownianBridge_terminalWindow hε hη

end BGW.Probability.BridgeConvergence
