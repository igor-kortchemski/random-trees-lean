/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.BridgeConvergence.TriangularGaussianLLTAuxAssembly

/-!
# Auxiliary central-band estimate for small endpoints

Polynomial integrability of a negative tilt and the fixed-band Gaussian power approximation under
raw-moment and variance asymptotics.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace BGW.Probability.BridgeConvergence

local instance (ν : PMF ℕ) : IsProbabilityMeasure (stepRealMeasure ν) := by
  unfold stepRealMeasure
  infer_instance


private theorem summable_pmf_toReal_aux (μ : PMF ℕ) :
    Summable (fun j : ℕ => (μ j).toReal) := by
  apply ENNReal.summable_toReal
  rw [μ.tsum_coe]
  simp

private theorem summable_polynomial_tilt_of_neg (μ : PMF ℕ) {θ : ℝ} (hθ : θ < 0) (p : ℕ) :
    Summable (fun j : ℕ => (j : ℝ) ^ p * Real.exp (θ * (j : ℝ)) * (μ j).toReal) := by
  have hc : 0 < -θ / 2 := by linarith
  have hhalf : Summable (fun j : ℕ =>
      Real.exp ((θ / 2) * (j : ℝ)) * (μ j).toReal) := by
    apply Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
      (summable_pmf_toReal_aux μ)
    have he : Real.exp ((θ / 2) * (j : ℝ)) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg j)
    simpa using mul_le_mul_of_nonneg_right he ENNReal.toReal_nonneg
  apply Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
    (hhalf.mul_left (polynomialExpFactor p (-θ / 2)))
  have hp := polynomial_mul_exp_le p hc j
  calc
    (j : ℝ) ^ p * Real.exp (θ * (j : ℝ)) * (μ j).toReal ≤
        (polynomialExpFactor p (-θ / 2) * Real.exp ((-θ / 2) * (j : ℝ))) *
          Real.exp (θ * (j : ℝ)) * (μ j).toReal := by gcongr
    _ = polynomialExpFactor p (-θ / 2) *
        (Real.exp ((θ / 2) * (j : ℝ)) * (μ j).toReal) := by
      calc
        _ = polynomialExpFactor p (-θ / 2) *
            (Real.exp ((-θ / 2) * (j : ℝ)) * Real.exp (θ * (j : ℝ))) *
              (μ j).toReal := by ring
        _ = _ := by
          rw [← Real.exp_add, show -θ / 2 * (j : ℝ) + θ * (j : ℝ) =
            θ / 2 * (j : ℝ) by ring]
          ring

private theorem integrable_tilted_pow_of_neg (μ : PMF ℕ) {θ : ℝ}
    (hθneg : θ < 0)
    (hθ : Summable (fun k : ℕ => Real.exp (θ * (k : ℝ)) * (μ k).toReal)) (p : ℕ) :
    Integrable (fun j : ℕ => (j : ℝ) ^ p) (tiltedStepLaw μ θ hθ).toMeasure := by
  rw [integrable_pmf_iff]
  have hsum := summable_polynomial_tilt_of_neg μ hθneg p
  have hsum0 := hsum.div_const (tiltMass μ θ)
  apply Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) hsum0
  rw [Real.norm_of_nonneg (by positivity), tiltedStepLaw_apply_toReal]
  apply Eq.le
  ring

private theorem norm_centeredStepCharFun_total (μ : PMF ℕ) {θ : ℝ}
    (hθneg : θ < 0)
    (hθ : Summable (fun k : ℕ => Real.exp (θ * (k : ℝ)) * (μ k).toReal)) (t : ℝ) :
    ‖centeredStepCharFun (tiltedStepLaw μ θ hθ) t -
      (1 - stepVariance (tiltedStepLaw μ θ hθ) * t ^ 2 / 2 : ℝ)‖ ≤
    |t| ^ 3 * stepThirdCentralMoment (tiltedStepLaw μ θ hθ) := by
  have h1 := integrable_tilted_pow_of_neg μ hθneg hθ 1
  have h2 := integrable_tilted_pow_of_neg μ hθneg hθ 2
  have h3 := integrable_tilted_pow_of_neg μ hθneg hθ 3
  have hi1 := integrable_stepReal_pow _ 1 h1
  have hi2 := integrable_stepReal_pow _ 2 h2
  have hc1 : Integrable (fun x : ℝ => x - stepMean (tiltedStepLaw μ θ hθ))
      (stepRealMeasure (tiltedStepLaw μ θ hθ)) := by
    convert hi1.sub (integrable_const (stepMean (tiltedStepLaw μ θ hθ))) using 1
    ext x
    simp
  have hc2 : Integrable (fun x : ℝ => (x - stepMean (tiltedStepLaw μ θ hθ)) ^ 2)
      (stepRealMeasure (tiltedStepLaw μ θ hθ)) := by
    convert (hi2.sub (hi1.const_mul (2 * stepMean (tiltedStepLaw μ θ hθ)))).add
      (integrable_const (stepMean (tiltedStepLaw μ θ hθ) ^ 2)) using 1
    ext x
    simp
    ring
  have ht := norm_centeredStepCharFun_sub (tiltedStepLaw μ θ hθ)
    (by simpa using hi1)
    (by simpa only [pow_one, stepRawMoment_one] using integral_stepReal_pow _ 1 h1)
    hc1 hc2 (integrable_central_third _ h1 h2 h3) t
  rw [stepCentralVariance_eq _ h1 h2] at ht
  unfold stepVariance
  rw [← stepRawMoment_two, ← stepRawMoment_one]
  push_cast
  rw [stepRawMoment_one]
  push_cast at ht ⊢
  exact ht

private theorem scaled_difference_arithmetic (n x m v t B s u : ℝ)
    (hn : 0 < n) (hm : 0 < m) (hmx : n * m = x) (hs2 : s ^ 2 = x)
    (hu : u = t / s) (htB : |t| ≤ B) :
    n * (|v - m| * u ^ 2) ≤ B ^ 2 * |v / m - 1| := by
  have hab : |v - m| = m * |v / m - 1| := by
    have heq : v / m - 1 = (v - m) / m := by field_simp
    rw [heq, abs_div, abs_of_pos hm]
    calc
      |v - m| = m * |v - m| / m := (mul_div_cancel_left₀ |v - m| hm.ne').symm
      _ = m * (|v - m| / m) := by rw [mul_div_assoc]
  have ht2 : t ^ 2 ≤ B ^ 2 := by
    have hsq := pow_le_pow_left₀ (abs_nonneg t) htB 2
    simpa only [sq_abs] using hsq
  have hu2 : u ^ 2 = t ^ 2 / x := by rw [hu, div_pow, hs2]
  calc
    n * (|v - m| * u ^ 2) = |v / m - 1| * t ^ 2 := by
      rw [hab, hu2]
      calc
        n * (m * |v / m - 1| * (t ^ 2 / x)) =
            n * m * |v / m - 1| * t ^ 2 / x := by ring
        _ = |v / m - 1| * t ^ 2 := by
          rw [← hmx]
          field_simp [mul_ne_zero hn.ne' hm.ne']
    _ ≤ B ^ 2 * |v / m - 1| := by
      calc
        |v / m - 1| * t ^ 2 ≤ |v / m - 1| * B ^ 2 :=
          mul_le_mul_of_nonneg_left ht2 (abs_nonneg _)
        _ = B ^ 2 * |v / m - 1| := mul_comm _ _

/-- Fixed-band Gaussian approximation for centered powers, given the small-endpoint moment
asymptotics. Degenerate row indices are excluded by the eventual hypotheses. -/
private theorem eventually_smallEndpoint_centered_pow_sub_aux (μ : PMF ℕ)
    (θ : ℕ → ℝ)
    (hθ : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal))
    (hθbot : Tendsto θ atTop atBot) (x : ℕ → ℕ) (hx : Tendsto x atTop atTop)
    (hmatch : ∀ᶠ n in atTop,
      stepMean (movingStepLaw μ θ hθ n) = (x n : ℝ) / (n : ℝ))
    (hmean : Tendsto (fun n => stepMean (movingStepLaw μ θ hθ n)) atTop (𝓝 0))
    (hmeanpos : ∀ᶠ n in atTop, 0 < stepMean (movingStepLaw μ θ hθ n))
    (hvar : Tendsto (fun n => stepVariance (movingStepLaw μ θ hθ n) /
      stepMean (movingStepLaw μ θ hθ n)) atTop (𝓝 1))
    (hraw : ∀ p : ℕ, 1 ≤ p → Tendsto (fun n =>
      stepRawMoment (movingStepLaw μ θ hθ n) p /
        stepMean (movingStepLaw μ θ hθ n)) atTop (𝓝 1))
    (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ Set.Icc (-A) A,
      ‖centeredStepCharFun (movingStepLaw μ θ hθ n) (t / Real.sqrt (x n : ℝ)) ^ n -
        (Real.exp (-t ^ 2 / 2) : ℂ)‖ < ε := by
  let B := |A|
  have hr2 : ∀ᶠ n in atTop, stepVariance (movingStepLaw μ θ hθ n) /
      stepMean (movingStepLaw μ θ hθ n) < 2 :=
    hvar.eventually (Iio_mem_nhds one_lt_two)
  have hr1 := (hraw 1 le_rfl).eventually (Iio_mem_nhds one_lt_two)
  have hr2' := (hraw 2 (by omega)).eventually (Iio_mem_nhds one_lt_two)
  let hr3 := (hraw 3 (by omega)).eventually (Iio_mem_nhds one_lt_two)
  have hvr0 := hvar.eventually (Ioi_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))
  have hml := hmean.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hdiff : Tendsto (fun n =>
      |stepVariance (movingStepLaw μ θ hθ n) / stepMean (movingStepLaw μ θ hθ n) - 1|)
      atTop (𝓝 0) := by simpa using (hvar.sub_const 1).norm
  have hxc : Tendsto (fun n => (x n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hx
  have hsTop : Tendsto (fun n => Real.sqrt (x n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hxc
  have hsInv : Tendsto (fun n => (Real.sqrt (x n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hsTop
  have hnInv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have he1 : Tendsto (fun n => (9 * B ^ 3) * (Real.sqrt (x n : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using hsInv.const_mul (9 * B ^ 3)
  have he2 : Tendsto (fun n : ℕ => B ^ 4 * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using hnInv.const_mul (B ^ 4)
  have he3 : Tendsto (fun n => B ^ 2 *
      |stepVariance (movingStepLaw μ θ hθ n) / stepMean (movingStepLaw μ θ hθ n) - 1|)
      atTop (𝓝 0) := by simpa using hdiff.const_mul (B ^ 2)
  filter_upwards [hθbot.eventually_le_atBot (-1), hr2, hvr0, hr1, hr2', hr3, hml, hmeanpos, hmatch,
    he1.eventually (Iio_mem_nhds (by positivity : 0 < ε / 3)),
    he2.eventually (Iio_mem_nhds (by positivity : 0 < ε / 3)),
    he3.eventually (Iio_mem_nhds (by positivity : 0 < ε / 3)),
    hsTop.eventually (eventually_ge_atTop (2 * B + 1)), eventually_ge_atTop 1] with n hneg hr2n
    hvrl hr1n hr2n' hr3n hmln hmn hmatchn he1n he2n he3n hsn hn1 t ht
  let ν := movingStepLaw μ θ hθ n
  let m := stepMean ν
  let v := stepVariance ν
  let s := Real.sqrt (x n : ℝ)
  let u := t / s
  have hnR : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hn1
  have hxR : 0 < (x n : ℝ) := by
    have hm := hmn
    rw [hmatchn] at hm
    have hm' : 0 < (x n : ℝ) / (n : ℝ) := hm
    rcases div_pos_iff.mp hm' with h | h
    · exact h.1
    · linarith [(Nat.cast_nonneg (x n) : (0 : ℝ) ≤ x n)]
  have hs : 0 < s := Real.sqrt_pos.mpr hxR
  have hs2 : s ^ 2 = (x n : ℝ) := Real.sq_sqrt hxR.le
  have hmn' : 0 < m := hmn
  have hm0 : m ≠ 0 := hmn'.ne'
  have htB : |t| ≤ B := abs_le.mpr ⟨ht.1.trans' (neg_le_neg (le_abs_self A)),
    ht.2.trans (le_abs_self A)⟩
  have hu : |u| ≤ B / s := by
    dsimp [u]
    rw [abs_div, abs_of_pos hs]
    exact div_le_div_of_nonneg_right htB hs.le
  have hvlow : m / 2 < v := by
    have hv0 := (lt_div_iff₀ hmn').mp hvrl
    calc
      m / 2 = 1 / 2 * m := by ring
      _ < v := hv0
  have hvhigh : v < 2 * m := by
    have hv2 := (div_lt_iff₀ hmn').mp hr2n
    exact hv2
  have hvr : 0 < v := by linarith
  have hvu : v * u ^ 2 / 2 ≤ 1 := by
    have huB : u ^ 2 ≤ (B / s) ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg u) hu 2
      simpa only [sq_abs] using h
    have huq : u ^ 2 ≤ 1 / 4 := by
      apply huB.trans
      have hBs : B / s ≤ 1 / 2 := by
        rw [div_le_iff₀ hs]
        dsimp [B] at hsn ⊢
        nlinarith [abs_nonneg A]
      nlinarith [mul_nonneg (sub_nonneg.mpr hBs)
        (by positivity : 0 ≤ (1 / 2 : ℝ) + B / s)]
    have hmul : v * u ^ 2 ≤ (2 * m) * (1 / 4) :=
      mul_le_mul hvhigh.le huq (sq_nonneg u) (by positivity)
    linarith
  have hd : |v - m| * u ^ 2 / 2 ≤ 1 := by
    have habs : |v - m| < 1 := by
      rw [abs_lt]
      constructor <;> linarith
    have hu2 : u ^ 2 ≤ 1 / 4 := by
      have huB : u ^ 2 ≤ (B / s) ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg u) hu 2
        simpa only [sq_abs] using h
      apply huB.trans
      have hBs : B / s ≤ 1 / 2 := by
        rw [div_le_iff₀ hs]
        dsimp [B] at hsn ⊢
        nlinarith [abs_nonneg A]
      nlinarith [mul_nonneg (sub_nonneg.mpr hBs)
        (by positivity : 0 ≤ (1 / 2 : ℝ) + B / s)]
    have hmul : |v - m| * u ^ 2 ≤ 1 * (1 / 4) :=
      mul_le_mul habs.le hu2 (sq_nonneg u) (by positivity)
    linarith
  have hM : stepThirdCentralMoment ν ≤ 9 * m := by
    have hi1 := integrable_tilted_pow_of_neg μ (by linarith : θ n < 0) (hθ n) 1
    have hi2 := integrable_tilted_pow_of_neg μ (by linarith : θ n < 0) (hθ n) 2
    have hi3 := integrable_tilted_pow_of_neg μ (by linarith : θ n < 0) (hθ n) 3
    have h1m : stepRawMoment ν 1 < 2 * m := (div_lt_iff₀ hmn').mp hr1n
    have h2m : stepRawMoment ν 2 < 2 * m := (div_lt_iff₀ hmn').mp hr2n'
    have h3m : stepRawMoment ν 3 < 2 * m := (div_lt_iff₀ hmn').mp hr3n
    have hm2 : m ^ 2 < m / 2 := by
      have hp := mul_pos hmn' (sub_pos.mpr hmln)
      nlinarith
    have hm3 : m ^ 3 < m ^ 2 / 2 := by
      have hp := mul_pos (sq_pos_of_pos hmn') (sub_pos.mpr hmln)
      nlinarith
    apply (stepThirdCentralMoment_le ν hi1 hi2 hi3).trans
    have h2mul := mul_lt_mul_of_pos_left h2m hmn'
    have h1mul := mul_lt_mul_of_pos_left h1m (sq_pos_of_pos hmn')
    nlinarith only [h3m, h2mul, h1mul, hm2, hm3]
  have hTay : ‖centeredStepCharFun ν u - (1 - v * u ^ 2 / 2 : ℝ)‖ ≤
      |u| ^ 3 * (9 * m) :=
    (norm_centeredStepCharFun_total μ (by linarith : θ n < 0) (hθ n) u).trans
      (mul_le_mul_of_nonneg_left hM (pow_nonneg (abs_nonneg u) _))
  have hpow := norm_centered_pow_sub_gaussian_pow (centeredStepCharFun ν u) u v m (9 * m) n
    (norm_centeredStepCharFun_le ν u) hvr.le hmn'.le hvu hd hTay
  have hgauss : (Complex.exp (-m * u ^ 2 / 2)) ^ n = Complex.exp (-t ^ 2 / 2) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    have hm' : m = (x n : ℝ) / (n : ℝ) := hmatchn
    have hmx : (n : ℝ) * m = (x n : ℝ) := by
      rw [hm']
      field_simp
    have hmxc : (n : ℂ) * (m : ℂ) = (x n : ℂ) := by exact_mod_cast hmx
    dsimp [u]
    push_cast
    have hs2c : (s : ℂ) ^ 2 = (x n : ℂ) := by exact_mod_cast hs2
    have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hnR.ne'
    have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    field_simp [hnc, hsc]
    rw [hs2c]
    linear_combination (-(t : ℂ) ^ 2) * hmxc
  have hT1 : (n : ℝ) * (9 * m * |u| ^ 3) ≤ 9 * B ^ 3 * s⁻¹ := by
    calc
      (n : ℝ) * (9 * m * |u| ^ 3) ≤ (n : ℝ) * (9 * m * (B / s) ^ 3) := by
        gcongr
      _ = 9 * B ^ 3 * s⁻¹ := by
        have hm' : m = (x n : ℝ) / (n : ℝ) := hmatchn
        rw [hm']
        field_simp [hnR.ne', hs.ne']
        rw [hs2]
        ring
  have hT2 : (n : ℝ) * (v * u ^ 2 / 2) ^ 2 ≤ B ^ 4 * (n : ℝ)⁻¹ := by
    have hu2 : u ^ 2 ≤ (B / s) ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg u) hu 2
      simpa only [sq_abs] using h
    calc
      (n : ℝ) * (v * u ^ 2 / 2) ^ 2 ≤
          (n : ℝ) * ((2 * m) * ((B / s) ^ 2) / 2) ^ 2 := by gcongr
      _ = B ^ 4 * (n : ℝ)⁻¹ := by
        have hm' : m = (x n : ℝ) / (n : ℝ) := hmatchn
        rw [hm']
        field_simp [hnR.ne', hs.ne']
        calc
          (x n : ℝ) ^ 2 * B ^ 4 = B ^ 4 * (x n : ℝ) ^ 2 := by ring
          _ = B ^ 4 * s ^ 4 := by
            rw [show s ^ 4 = (x n : ℝ) ^ 2 by
              calc
                s ^ 4 = (s ^ 2) ^ 2 := by ring
                _ = (x n : ℝ) ^ 2 := by rw [hs2]]
  have hT3 : (n : ℝ) * (|v - m| * u ^ 2) ≤ B ^ 2 * |v / m - 1| := by
    apply scaled_difference_arithmetic (n : ℝ) (x n : ℝ) m v t B s u hnR hmn' ?_ hs2 rfl htB
    rw [show m = (x n : ℝ) / (n : ℝ) from hmatchn]
    field_simp
  rw [Complex.ofReal_exp]
  push_cast
  rw [← hgauss]
  apply hpow.trans_lt
  have hsplit : (n : ℝ) * (9 * m * |u| ^ 3 + (v * u ^ 2 / 2) ^ 2 + |v - m| * u ^ 2) =
      (n : ℝ) * (9 * m * |u| ^ 3) + (n : ℝ) * (v * u ^ 2 / 2) ^ 2 +
        (n : ℝ) * (|v - m| * u ^ 2) := by ring
  rw [hsplit]
  change _ + _ + _ < ε
  have hsum : (n : ℝ) * (9 * m * |u| ^ 3) + (n : ℝ) * (v * u ^ 2 / 2) ^ 2 +
      (n : ℝ) * (|v - m| * u ^ 2) ≤
      9 * B ^ 3 * s⁻¹ + B ^ 4 * (n : ℝ)⁻¹ + B ^ 2 * |v / m - 1| :=
    add_le_add (add_le_add hT1 hT2) hT3
  change 9 * B ^ 3 * (Real.sqrt (x n : ℝ))⁻¹ < ε / 3 at he1n
  change B ^ 4 * (n : ℝ)⁻¹ < ε / 3 at he2n
  change B ^ 2 * |stepVariance (movingStepLaw μ θ hθ n) /
    stepMean (movingStepLaw μ θ hθ n) - 1| < ε / 3 at he3n
  change B ^ 2 * |v / m - 1| < ε / 3 at he3n
  linarith

end BGW.Probability.BridgeConvergence
