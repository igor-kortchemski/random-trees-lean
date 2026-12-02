/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Analysis.Complex.AlgebraicSingularity
public import BGW.Probability.BridgeConvergence.TriangularGaussianLLTAuxAssembly

import all BGW.Probability.BridgeConvergence.LargeEndpointLLTAux
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Fourier estimates for large-endpoint local limits

Tilted laws below the radius have characteristic functions given by normalized PGF values on a
circle. The algebraic singularity controls these ratios on a central band and on compact
annuli, and analyticity on a compact part of the dent controls fixed arcs away from zero. A
real-scale Fourier inversion formula and an integrable power tail give the lattice Gaussian
approximation.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Asymptotics Topology ENNReal NNReal BigOperators

namespace BGW.Probability.BridgeConvergence

open BGW.Analysis.Complex

private theorem exp_log_mul_natCast {b : ℝ} (hb : 0 < b) (j : ℕ) :
    Real.exp (Real.log b * (j : ℝ)) = b ^ j := by
  rw [mul_comm, Real.exp_nat_mul, Real.exp_log hb]

private theorem tiltMass_eq_tsum_natPower (μ : PMF ℕ) {b : ℝ} (hb : 0 < b) :
    tiltMass μ (Real.log b) = ∑' j : ℕ, (μ j).toReal * b ^ j := by
  unfold tiltMass
  apply tsum_congr
  intro j
  rw [exp_log_mul_natCast hb]
  ring

private theorem stepMean_tilt_eq_natPower (μ : PMF ℕ) {b : ℝ} (hb : 0 < b)
    (hθ : Summable (fun k : ℕ => Real.exp (Real.log b * (k : ℝ)) * (μ k).toReal)) :
    stepMean (tiltedStepLaw μ (Real.log b) hθ) =
      (∑' j : ℕ, (j : ℝ) * (μ j).toReal * b ^ j) /
        (∑' j : ℕ, (μ j).toReal * b ^ j) := by
  rw [← stepRawMoment_one, stepRawMoment_tiltedStepLaw, tiltMass_eq_tsum_natPower μ hb]
  congr 2
  funext j
  rw [exp_log_mul_natCast hb]
  ring

private theorem summable_firstMoment_natPower (μ : PMF ℕ) (G : ℂ → ℂ) {ρ : ℝ}
    (hρ : 0 < ρ) (hF : ∀ w : ℂ, ‖w‖ < ρ →
      HasSum (fun j : ℕ => ((μ j).toReal : ℂ) * w ^ j) (G w))
    {b : ℝ} (hb : 0 < b) (hbρ : b < ρ) :
    Summable (fun j : ℕ => (j : ℝ) * (μ j).toReal * b ^ j) := by
  have h := hasSum_descFactorial_real_of_hasSum_ball
    (fun j => (μ j).toReal) G hρ hF hb hbρ 1
  have hs := h.summable
  simpa using hs

private theorem exists_stepMean_bound_of_lt_radius (μ : PMF ℕ) (G : ℂ → ℂ) {ρ q : ℝ}
    (hρ : 0 < ρ) (hq : 0 ≤ q) (hqρ : q < ρ)
    (hF : ∀ w : ℂ, ‖w‖ < ρ →
      HasSum (fun j : ℕ => ((μ j).toReal : ℂ) * w ^ j) (G w)) :
    ∃ M : ℝ, ∀ b : ℝ, 0 < b → b ≤ q →
      ∀ hθ : Summable (fun k : ℕ => Real.exp (Real.log b * (k : ℝ)) * (μ k).toReal),
        stepMean (tiltedStepLaw μ (Real.log b) hθ) ≤ M := by
  let r : ℝ := (q + ρ) / 2
  have hqr : q < r := by dsimp [r]; linarith
  have hrρ : r < ρ := by dsimp [r]; linarith
  have hr : 0 < r := hq.trans_lt hqr
  have hex : ∃ k, μ k ≠ 0 := by
    by_contra h
    push Not at h
    have hm := μ.tsum_coe
    simp [h] at hm
  let k₀ : ℕ := Nat.find hex
  have hk₀ : μ k₀ ≠ 0 := Nat.find_spec hex
  have hm : ∀ j < k₀, μ j = 0 := fun j hj => not_not.mp (Nat.find_min hex hj)
  have hk₀r : 0 < (μ k₀).toReal := ENNReal.toReal_pos hk₀ (PMF.apply_ne_top μ k₀)
  let M : ℝ := ∑' j : ℕ, (j : ℝ) * (μ j).toReal * r ^ j / (r ^ k₀ * (μ k₀).toReal)
  have hNr : Summable (fun j : ℕ => (j : ℝ) * (μ j).toReal * r ^ j) :=
    summable_firstMoment_natPower μ G hρ hF hr hrρ
  have hM : Summable (fun j : ℕ =>
      (j : ℝ) * (μ j).toReal * r ^ j / (r ^ k₀ * (μ k₀).toReal)) := hNr.div_const _
  refine ⟨M, fun b hb hbq hθ => ?_⟩
  let Z : ℝ := ∑' j : ℕ, (μ j).toReal * b ^ j
  let N : ℝ := ∑' j : ℕ, (j : ℝ) * (μ j).toReal * b ^ j
  have hNb : Summable (fun j : ℕ => (j : ℝ) * (μ j).toReal * b ^ j) :=
    summable_firstMoment_natPower μ G hρ hF hb (hbq.trans_lt hqρ)
  have hbρ : b < ρ := hbq.trans_lt hqρ
  have hsC : Summable (fun j : ℕ => ((μ j).toReal : ℂ) * (b : ℂ) ^ j) :=
    (hF (b : ℂ) (by simpa [Complex.norm_real, Real.norm_of_nonneg hb.le] using hbρ)).summable
  have hsR : Summable (fun j : ℕ => (μ j).toReal * b ^ j) :=
    Complex.summable_ofReal.mp (by simpa only [Complex.ofReal_mul, Complex.ofReal_pow] using hsC)
  have hlower : b ^ k₀ * (μ k₀).toReal ≤ Z := by
    have hle := hsR.le_tsum k₀
      (fun j _ => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hb.le j))
    simpa [Z, mul_comm] using hle
  have hZ : 0 < Z := (mul_pos (pow_pos hb k₀) hk₀r).trans_le hlower
  rw [stepMean_tilt_eq_natPower μ hb hθ]
  change N / Z ≤ M
  rw [show N / Z = ∑' j : ℕ, ((j : ℝ) * (μ j).toReal * b ^ j) / Z by
    exact tsum_div_const.symm]
  calc
    (∑' j : ℕ, ((j : ℝ) * (μ j).toReal * b ^ j) / Z) ≤
        ∑' j : ℕ, (j : ℝ) * (μ j).toReal * r ^ j / (r ^ k₀ * (μ k₀).toReal) := by
      apply (hNb.div_const Z).tsum_le_tsum _ hM
      intro j
      by_cases hjk : j < k₀
      · rw [hm j hjk]
        simp only [ENNReal.toReal_zero, mul_zero, zero_mul, zero_div, le_refl]
      · have hkj : k₀ ≤ j := Nat.le_of_not_gt hjk
        calc
          ((j : ℝ) * (μ j).toReal * b ^ j) / Z ≤
              ((j : ℝ) * (μ j).toReal * b ^ j) / (b ^ k₀ * (μ k₀).toReal) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hlower
          _ = (j : ℝ) * (μ j).toReal * b ^ (j - k₀) / (μ k₀).toReal := by
            have hbj : b ^ j = b ^ (j - k₀) * b ^ k₀ := by
              rw [← pow_add]
              congr 1
              omega
            rw [hbj]
            field_simp [hk₀r.ne', pow_ne_zero k₀ hb.ne']
          _ ≤ (j : ℝ) * (μ j).toReal * r ^ (j - k₀) / (μ k₀).toReal := by
            gcongr
            exact hbq.trans hqr.le
          _ = (j : ℝ) * (μ j).toReal * r ^ j / (r ^ k₀ * (μ k₀).toReal) := by
            have hrj : r ^ j = r ^ (j - k₀) * r ^ k₀ := by
              rw [← pow_add]
              congr 1
              omega
            rw [hrj]
            field_simp [hk₀r.ne', pow_ne_zero k₀ hr.ne']
    _ = M := rfl

private theorem tendsto_tilt_toRadius_of_tendsto_mean_atTop (μ : PMF ℕ) (G : ℂ → ℂ)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hF : ∀ w : ℂ, ‖w‖ < ρ →
      HasSum (fun j : ℕ => ((μ j).toReal : ℂ) * w ^ j) (G w))
    (b : ℕ → ℝ)
    (hθ : ∀ n, Summable (fun k : ℕ =>
      Real.exp (Real.log (b n) * (k : ℝ)) * (μ k).toReal))
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < ρ)
    (hm : Tendsto (fun n => stepMean (movingStepLaw μ (fun n => Real.log (b n)) hθ n))
      atTop atTop) : Tendsto b atTop (𝓝[Set.Iio ρ] ρ) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, hb.mp (Eventually.of_forall fun n hn => hn.2)⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  let q : ℝ := max 0 (ρ - ε / 2)
  have hqρ : q < ρ := max_lt hρ (by linarith)
  obtain ⟨M, hM⟩ := exists_stepMean_bound_of_lt_radius μ G hρ (le_max_left _ _) hqρ hF
  filter_upwards [hb, hm.eventually (eventually_gt_atTop M)] with n hn hmn
  have hqb : q < b n := by
    by_contra hnot
    have hbq : b n ≤ q := le_of_not_gt hnot
    exact (not_lt_of_ge (hM (b n) hn.1 hbq (hθ n))) hmn
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hn.2, hqb, le_max_right 0 (ρ - ε / 2)], by linarith [hn.2]⟩

private noncomputable abbrev tiltRow (μ : PMF ℕ) (b : ℕ → ℝ)
    (hθ : ∀ n, Summable (fun k : ℕ => Real.exp (Real.log (b n) * (k : ℝ)) * (μ k).toReal))
    (n : ℕ) : PMF ℕ :=
  tiltedStepLaw μ (Real.log (b n)) (hθ n)

private noncomputable abbrev tiltSigma (μ : PMF ℕ) (b : ℕ → ℝ)
    (hθ : ∀ n, Summable (fun k : ℕ => Real.exp (Real.log (b n) * (k : ℝ)) * (μ k).toReal))
    (n : ℕ) : ℝ :=
  Real.sqrt (stepVariance (tiltRow μ b hθ n))

private theorem ofReal_eq_tiltMass (μ : PMF ℕ) (G : ℂ → ℂ) {ρ b : ℝ}
    (hF : ∀ w : ℂ, ‖w‖ < ρ → HasSum (fun j : ℕ => ((μ j).toReal : ℂ) * w ^ j) (G w))
    (hb : 0 < b) (hbρ : b < ρ) :
    G (b : ℂ) = (tiltMass μ (Real.log b) : ℂ) := by
  have hw : ‖(b : ℂ)‖ < ρ := by rwa [Complex.norm_real, Real.norm_of_nonneg hb.le]
  rw [tiltMass_eq_tsum_natPower μ hb, Complex.ofReal_tsum, ← (hF _ hw).tsum_eq]
  apply tsum_congr
  intro j
  push_cast
  ring

private theorem stepCharFun_tilt_eq (μ : PMF ℕ) (G : ℂ → ℂ) {ρ b : ℝ}
    (hF : ∀ w : ℂ, ‖w‖ < ρ → HasSum (fun j : ℕ => ((μ j).toReal : ℂ) * w ^ j) (G w))
    (hb : 0 < b) (hbρ : b < ρ)
    (hθ : Summable (fun k : ℕ => Real.exp (Real.log b * (k : ℝ)) * (μ k).toReal)) (t : ℝ) :
    stepCharFun (tiltedStepLaw μ (Real.log b) hθ) t =
      G ((b : ℂ) * Complex.exp (t * Complex.I)) / G (b : ℂ) := by
  have hw : ‖(b : ℂ) * Complex.exp (t * Complex.I)‖ < ρ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hb.le]
    exact hbρ
  rw [stepCharFun_apply_tsum, ofReal_eq_tiltMass μ G hF hb hbρ, ← (hF _ hw).tsum_eq,
    div_eq_mul_inv, ← tsum_mul_right]
  apply tsum_congr
  intro j
  rw [tiltedStepLaw_apply_toReal, exp_log_mul_natCast hb, mul_pow, ← Complex.exp_nat_mul]
  have he : (j : ℂ) * ((t : ℂ) * Complex.I) = (t : ℂ) * ((j : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [he]
  push_cast
  ring

private theorem exists_singular_bounds (G : ℂ → ℂ) {ρ c α ε : ℝ} (hc : 0 < c)
    (hG : AlgebraicSingularityAtRadius G ρ c α) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, 0 < z.re → ‖z‖ < r →
      (1 - ε) * (c * ‖z‖ ^ (-α)) ≤ ‖G ((ρ : ℂ) - z)‖ ∧
        ‖G ((ρ : ℂ) - z)‖ ≤ (1 + ε) * (c * ‖z‖ ^ (-α)) := by
  have h := Asymptotics.isLittleO_iff.mp hG.isLittleO hε
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  refine ⟨r, hr, fun z hz hzr => ?_⟩
  have hz' := @hball z (by rwa [dist_zero_right]) hz
  have hnorm : ‖(c : ℂ) * z ^ (-(α : ℂ))‖ = c * ‖z‖ ^ (-α) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le,
      show -(α : ℂ) = ((-α : ℝ) : ℂ) by push_cast; ring, Complex.norm_cpow_real]
  simp only [Pi.sub_apply] at hz'
  rw [hnorm] at hz'
  have h1 := norm_sub_norm_le (G ((ρ : ℂ) - z)) ((c : ℂ) * z ^ (-(α : ℂ)))
  have h2 := norm_sub_norm_le ((c : ℂ) * z ^ (-(α : ℂ))) (G ((ρ : ℂ) - z))
  rw [norm_sub_rev] at h2
  rw [hnorm] at h1 h2
  constructor <;> nlinarith

private theorem norm_sq_radius_sub_exp (ρ b t : ℝ) :
    ‖(ρ : ℂ) - (b : ℂ) * Complex.exp (t * Complex.I)‖ ^ 2 =
      (ρ - b) ^ 2 + 2 * ρ * b * (1 - Real.cos t) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero, zero_sub]
  linear_combination (b ^ 2) * Real.sin_sq_add_cos_sq t

private theorem two_mul_sq_div_pi_sq_le (ρ b t : ℝ) (hρ : 0 < ρ) (hb : ρ / 2 ≤ b)
    (ht : |t| ≤ Real.pi) :
    2 * ρ ^ 2 * t ^ 2 / Real.pi ^ 2 ≤ 2 * ρ * b * (1 - Real.cos t) := by
  have hcos : 2 / Real.pi ^ 2 * t ^ 2 ≤ 1 - Real.cos t := by
    linarith [Real.cos_le_one_sub_mul_cos_sq ht]
  have hρb : ρ * ρ ≤ 2 * ρ * b := by nlinarith
  calc
    2 * ρ ^ 2 * t ^ 2 / Real.pi ^ 2 = ρ * ρ * (2 / Real.pi ^ 2 * t ^ 2) := by ring
    _ ≤ 2 * ρ * b * (2 / Real.pi ^ 2 * t ^ 2) :=
      mul_le_mul_of_nonneg_right hρb (by positivity)
    _ ≤ 2 * ρ * b * (1 - Real.cos t) :=
      mul_le_mul_of_nonneg_left hcos (by nlinarith)

private theorem norm_stepCharFun_tilt_le (μ : PMF ℕ) (G : ℂ → ℂ) {ρ c α ε r b t : ℝ}
    (hc : 0 < c) (hα : 0 < α) (hε : 0 < ε) (hε1 : ε < 1) (hr0 : 0 < r)
    (hF : ∀ w : ℂ, ‖w‖ < ρ → HasSum (fun j : ℕ => ((μ j).toReal : ℂ) * w ^ j) (G w))
    (hr : ∀ z : ℂ, 0 < z.re → ‖z‖ < r →
      (1 - ε) * (c * ‖z‖ ^ (-α)) ≤ ‖G ((ρ : ℂ) - z)‖ ∧
        ‖G ((ρ : ℂ) - z)‖ ≤ (1 + ε) * (c * ‖z‖ ^ (-α)))
    (hb : ρ / 2 ≤ b) (hbρ : b < ρ)
    (hθ : Summable (fun k : ℕ => Real.exp (Real.log b * (k : ℝ)) * (μ k).toReal))
    (ht : |t| ≤ Real.pi) (hsmall : (ρ - b) ^ 2 + ρ ^ 2 * t ^ 2 < r ^ 2) :
    ‖stepCharFun (tiltedStepLaw μ (Real.log b) hθ) t‖ ≤
      (1 + ε) / (1 - ε) *
        (1 + 2 * ρ ^ 2 * t ^ 2 / (Real.pi ^ 2 * (ρ - b) ^ 2)) ^ (-α / 2) := by
  have hρ : 0 < ρ := by linarith
  have hb0 : 0 < b := by linarith
  have hδ : 0 < ρ - b := by linarith
  have h1ε : 0 < 1 - ε := by linarith
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = (ρ : ℂ) - (b : ℂ) * Complex.exp (t * Complex.I) := ⟨_, rfl⟩
  have hzre : 0 < z.re := by
    rw [hz]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero]
    nlinarith [Real.cos_le_one t]
  have hzsq : ‖z‖ ^ 2 = (ρ - b) ^ 2 + 2 * ρ * b * (1 - Real.cos t) := by
    rw [hz]
    exact norm_sq_radius_sub_exp ρ b t
  have hcos1 : 1 - Real.cos t ≤ t ^ 2 / 2 := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := t)]
  have hzr : ‖z‖ < r := by
    have hlt : ‖z‖ ^ 2 < r ^ 2 := by
      rw [hzsq]
      have hρbt : 2 * ρ * b * (1 - Real.cos t) ≤ ρ ^ 2 * t ^ 2 := by
        have h2 : 2 * ρ * b * (1 - Real.cos t) ≤ 2 * ρ * b * (t ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left hcos1 (by positivity)
        have h3 : 2 * ρ * b * (t ^ 2 / 2) ≤ ρ ^ 2 * t ^ 2 := by
          have : ρ * b ≤ ρ * ρ := mul_le_mul_of_nonneg_left hbρ.le hρ.le
          nlinarith [sq_nonneg t]
        linarith
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 hr0.le hlt
  have hz0r : ρ - b < r := by
    have hlt : (ρ - b) ^ 2 < r ^ 2 := by nlinarith [mul_nonneg (sq_nonneg ρ) (sq_nonneg t)]
    exact lt_of_pow_lt_pow_left₀ 2 hr0.le hlt
  have hz0norm : ‖((ρ - b : ℝ) : ℂ)‖ = ρ - b := by
    rw [Complex.norm_real, Real.norm_of_nonneg hδ.le]
  obtain ⟨hlow0, -⟩ := hr ((ρ - b : ℝ) : ℂ) (by simpa using hδ) (by rw [hz0norm]; exact hz0r)
  obtain ⟨-, hupz⟩ := hr z hzre hzr
  have hGb : G ((ρ : ℂ) - ((ρ - b : ℝ) : ℂ)) = G (b : ℂ) := by
    congr 1
    push_cast
    ring
  have hGw : G ((ρ : ℂ) - z) = G ((b : ℂ) * Complex.exp (t * Complex.I)) := by
    rw [hz, sub_sub_cancel]
  rw [hGb, hz0norm] at hlow0
  rw [hGw] at hupz
  rw [stepCharFun_tilt_eq μ G hF hb0 hbρ hθ t, norm_div]
  have hpos0 : 0 < (1 - ε) * (c * (ρ - b) ^ (-α)) :=
    mul_pos h1ε (mul_pos hc (Real.rpow_pos_of_pos hδ _))
  have hGbpos : 0 < ‖G (b : ℂ)‖ := hpos0.trans_le hlow0
  rw [div_le_iff₀ hGbpos]
  set X : ℝ := 1 + 2 * ρ ^ 2 * t ^ 2 / (Real.pi ^ 2 * (ρ - b) ^ 2) with hXdef
  have hX : 0 < X := by positivity
  have hD2 : 0 < (ρ - b) ^ 2 := pow_pos hδ 2
  have hQ : X ≤ ‖z‖ ^ 2 / (ρ - b) ^ 2 := by
    rw [hXdef, hzsq, add_div, div_self hD2.ne', ← div_div]
    exact (add_le_add_iff_left 1).mpr (div_le_div_of_nonneg_right
      (two_mul_sq_div_pi_sq_le ρ b t hρ hb ht) hD2.le)
  have hsplit : ‖z‖ ^ 2 = (ρ - b) ^ 2 * (‖z‖ ^ 2 / (ρ - b) ^ 2) := by
    field_simp
  have hzpow : ‖z‖ ^ (-α) = (ρ - b) ^ (-α) * (‖z‖ ^ 2 / (ρ - b) ^ 2) ^ (-α / 2) := by
    have e1 : ‖z‖ ^ (-α) = (‖z‖ ^ 2) ^ (-α / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      congr 1
      push_cast
      ring
    have e2 : (ρ - b) ^ (-α) = ((ρ - b) ^ 2) ^ (-α / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
      congr 1
      push_cast
      ring
    rw [e1, e2, ← Real.mul_rpow (by positivity) (by positivity), ← hsplit]
  have hpowle : (‖z‖ ^ 2 / (ρ - b) ^ 2) ^ (-α / 2) ≤ X ^ (-α / 2) :=
    Real.rpow_le_rpow_of_nonpos hX hQ (by linarith)
  calc
    ‖G ((b : ℂ) * Complex.exp (t * Complex.I))‖ ≤ (1 + ε) * (c * ‖z‖ ^ (-α)) := hupz
    _ = (1 + ε) * (c * ((ρ - b) ^ (-α) * (‖z‖ ^ 2 / (ρ - b) ^ 2) ^ (-α / 2))) := by
      rw [hzpow]
    _ ≤ (1 + ε) * (c * ((ρ - b) ^ (-α) * X ^ (-α / 2))) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      apply mul_le_mul_of_nonneg_left _ hc.le
      exact mul_le_mul_of_nonneg_left hpowle (Real.rpow_nonneg hδ.le _)
    _ = (1 + ε) / (1 - ε) * X ^ (-α / 2) * ((1 - ε) * (c * (ρ - b) ^ (-α))) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff h1ε.ne']
      ring
    _ ≤ (1 + ε) / (1 - ε) * X ^ (-α / 2) * ‖G (b : ℂ)‖ := by
      apply mul_le_mul_of_nonneg_left hlow0
      exact mul_nonneg (div_nonneg (by linarith) h1ε.le) (Real.rpow_nonneg hX.le _)

private theorem tendsto_delta_nhdsGT {b : ℕ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < ρ) (hlim : Tendsto b atTop (𝓝 ρ)) :
    Tendsto (fun n => 1 - b n / ρ) atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hlim.div_const ρ)
    simpa [div_self hρ.ne'] using h
  · filter_upwards [hb] with n hn
    have : b n / ρ < 1 := (div_lt_one hρ).mpr hn.2
    exact Set.mem_Ioi.mpr (by linarith)

private theorem tendsto_sigma_mul_delta {σ δ : ℕ → ℝ} {α : ℝ}
    (hσ : σ ~[atTop] (fun n => Real.sqrt α / δ n)) (hδ : ∀ᶠ n in atTop, δ n ≠ 0) :
    Tendsto (fun n => σ n * δ n) atTop (𝓝 (Real.sqrt α)) := by
  have h := hσ.mul (Asymptotics.IsEquivalent.refl (u := δ) (l := atTop))
  have h' : (σ * δ) ~[atTop] (fun _ => Real.sqrt α) := by
    apply h.congr_right
    filter_upwards [hδ] with n hn
    simp only [Pi.mul_apply]
    field_simp
  exact h'.tendsto_const

private theorem tendsto_sigma_atTop {σ δ : ℕ → ℝ} {α : ℝ} (hα : 0 < α)
    (hσ : σ ~[atTop] (fun n => Real.sqrt α / δ n)) (hδ : Tendsto δ atTop (𝓝[>] 0)) :
    Tendsto σ atTop atTop := by
  apply hσ.symm.tendsto_atTop
  have h := (tendsto_inv_nhdsGT_zero.comp hδ).const_mul_atTop (Real.sqrt_pos.mpr hα)
  simpa [div_eq_mul_inv, Function.comp_def] using h

private theorem eventually_kernel (μ : PMF ℕ) (G : ℂ → ℂ) {ρ c α : ℝ} {b : ℕ → ℝ}
    (hc : 0 < c) (hα : 0 < α) (hρ : 0 < ρ)
    (hθ : ∀ n, Summable (fun k : ℕ => Real.exp (Real.log (b n) * (k : ℝ)) * (μ k).toReal))
    (hG : AlgebraicSingularityAtRadius G ρ c α)
    (hF : ∀ w : ℂ, ‖w‖ < ρ → HasSum (fun j : ℕ => ((μ j).toReal : ℂ) * w ^ j) (G w))
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < ρ) (hlim : Tendsto b atTop (𝓝 ρ))
    (hσδ : Tendsto (fun n => tiltSigma μ b hθ n * (1 - b n / ρ)) atTop (𝓝 (Real.sqrt α)))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in atTop, 0 < tiltSigma μ b hθ n ∧
      ∀ s : ℝ, |s| ≤ η * tiltSigma μ b hθ n →
        ‖stepCharFun (tiltRow μ b hθ n) (s / tiltSigma μ b hθ n)‖ ≤
          (1 + ε) / (1 - ε) * (1 + s ^ 2 / (2 * Real.pi ^ 2 * α)) ^ (-α / 2) := by
  obtain ⟨r, hr0, hr⟩ := exists_singular_bounds G hc hG hε
  refine ⟨min (r / (2 * ρ)) 1, lt_min (by positivity) one_pos, ?_⟩
  have hsa : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  filter_upwards [hb, hlim.eventually_const_lt (by linarith : ρ / 2 < ρ),
    hlim.eventually_const_lt (by linarith : ρ - r / 2 < ρ),
    hσδ.eventually_lt_const (by linarith : Real.sqrt α < 2 * Real.sqrt α),
    hσδ.eventually_const_lt (by linarith : Real.sqrt α / 2 < Real.sqrt α)]
    with n hbn hhalf hnear hup hlow
  set σ := tiltSigma μ b hθ n with hσdef
  set δ := 1 - b n / ρ with hδdef
  have hδ : 0 < δ := by
    have : b n / ρ < 1 := (div_lt_one hρ).mpr hbn.2
    rw [hδdef]
    linarith
  have hσ : 0 < σ := by
    by_contra h
    have h' := not_lt.mp h
    nlinarith
  refine ⟨hσ, fun s hs => ?_⟩
  have ht : |s / σ| ≤ min (r / (2 * ρ)) 1 := by
    rw [abs_div, abs_of_pos hσ, div_le_iff₀ hσ]
    exact hs
  have htr : |s / σ| ≤ r / (2 * ρ) := ht.trans (min_le_left _ _)
  have htpi : |s / σ| ≤ Real.pi :=
    (ht.trans (min_le_right _ _)).trans (by linarith [Real.two_le_pi])
  have hsmall : (ρ - b n) ^ 2 + ρ ^ 2 * (s / σ) ^ 2 < r ^ 2 := by
    have h1 : ρ - b n < r / 2 := by linarith
    have h2 : ρ * |s / σ| ≤ r / 2 := by
      calc
        ρ * |s / σ| ≤ ρ * (r / (2 * ρ)) := mul_le_mul_of_nonneg_left htr hρ.le
        _ = r / 2 := by field_simp
    have h3 : 0 < ρ - b n := by linarith [hbn.2]
    have h4 : ρ ^ 2 * (s / σ) ^ 2 = (ρ * |s / σ|) ^ 2 := by rw [mul_pow, sq_abs]
    rw [h4]
    have h5 : 0 ≤ ρ * |s / σ| := by positivity
    nlinarith [mul_lt_mul'' h1 h1 h3.le h3.le, mul_le_mul h2 h2 h5 (by linarith)]
  have hmain := norm_stepCharFun_tilt_le μ G hc hα hε hε1 hr0 hF hr hhalf.le hbn.2 (hθ n)
    htpi hsmall
  refine hmain.trans ?_
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (by linarith) (by linarith))
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
  apply (add_le_add_iff_left 1).mpr
  have hρb : ρ - b n = ρ * δ := by
    rw [hδdef]
    field_simp
  have heq : 2 * ρ ^ 2 * (s / σ) ^ 2 / (Real.pi ^ 2 * (ρ - b n) ^ 2) =
      2 * s ^ 2 / (Real.pi ^ 2 * (σ * δ) ^ 2) := by
    rw [hρb]
    field_simp
  rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]
  have hsd : (σ * δ) ^ 2 ≤ 4 * α := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ σ * δ) hup.le 2
    have h2 : (2 * Real.sqrt α) ^ 2 = 4 * α := by
      rw [mul_pow, Real.sq_sqrt hα.le]
      norm_num
    rw [h2] at h
    exact h
  nlinarith [mul_le_mul_of_nonneg_left hsd (by positivity : 0 ≤ s ^ 2 * Real.pi ^ 2)]

private theorem eventually_far (μ : PMF ℕ) (G : ℂ → ℂ) {ρ c α : ℝ} {b : ℕ → ℝ}
    (hc : 0 < c) (hα : 0 < α)
    (hθ : ∀ n, Summable (fun k : ℕ => Real.exp (Real.log (b n) * (k : ℝ)) * (μ k).toReal))
    (hΔ : DeltaAnalyticAtRadius G ρ) (hG : AlgebraicSingularityAtRadius G ρ c α)
    (hF : ∀ w : ℂ, ‖w‖ < ρ → HasSum (fun j : ℕ => ((μ j).toReal : ℂ) * w ^ j) (G w))
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < ρ) (hlim : Tendsto b atTop (𝓝 ρ))
    (hσδ : Tendsto (fun n => tiltSigma μ b hθ n * (1 - b n / ρ)) atTop (𝓝 (Real.sqrt α)))
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ s : ℝ, η * tiltSigma μ b hθ n ≤ |s| →
      |s| ≤ Real.pi * tiltSigma μ b hθ n →
      ‖stepCharFun (tiltRow μ b hθ n) (s / tiltSigma μ b hθ n)‖ ≤
        C * tiltSigma μ b hθ n ^ (-α) := by
  obtain ⟨hρ, R, φ, hρR, -, hφ, hAn⟩ := hΔ
  obtain ⟨d, hd_def⟩ : ∃ d : ℝ, d = ρ * η / Real.pi := ⟨_, rfl⟩
  have hd : 0 < d := by rw [hd_def]; positivity
  obtain ⟨K, hK_def⟩ : ∃ K : Set ℂ, K = {w : ℂ | ‖w‖ ≤ ρ ∧ d ≤ ‖w - (ρ : ℂ)‖} :=
    ⟨_, rfl⟩
  have hKc : IsCompact K := by
    rw [hK_def]
    apply (isCompact_closedBall (0 : ℂ) ρ).of_isClosed_subset
    · exact (isClosed_le continuous_norm continuous_const).inter
        (isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const)))
    · intro w hw
      simpa [Metric.mem_closedBall, dist_zero_right] using hw.1
  have hcont : ContinuousOn G K := by
    intro w hw
    rw [hK_def] at hw
    have hne : w - (ρ : ℂ) ≠ 0 := by
      intro h
      have h2 := hw.2
      rw [h, norm_zero] at h2
      linarith
    have hre : (w - (ρ : ℂ)).re ≤ 0 := by
      simp only [Complex.sub_re, Complex.ofReal_re]
      linarith [Complex.re_le_norm w, hw.1]
    have hnot : ¬ |Complex.arg (w - (ρ : ℂ))| < Real.pi / 2 := by
      rw [Complex.abs_arg_lt_pi_div_two_iff]
      rintro (h | h)
      · linarith
      · exact hne h
    have hU : ‖w‖ < R ∧ w ≠ (ρ : ℂ) ∧ φ < |Complex.arg (w - (ρ : ℂ))| :=
      ⟨hw.1.trans_lt hρR, sub_ne_zero.mp hne, by linarith [not_lt.mp hnot]⟩
    exact (hAn w hU).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn hcont
  obtain ⟨r, hr0, hr⟩ := exists_singular_bounds G hc hG (by norm_num : (0 : ℝ) < 1 / 2)
  have hsa : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hM' : 0 < max M 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨2 * max M 1 / c * (2 * ρ * Real.sqrt α) ^ α, by positivity, ?_⟩
  filter_upwards [hb, hlim.eventually_const_lt (by linarith : ρ / 2 < ρ),
    hlim.eventually_const_lt (by linarith : ρ - r < ρ),
    hσδ.eventually_lt_const (by linarith : Real.sqrt α < 2 * Real.sqrt α),
    hσδ.eventually_const_lt (by linarith : Real.sqrt α / 2 < Real.sqrt α)]
    with n hbn hhalf hnear hup hlow s hs1 hs2
  set σ := tiltSigma μ b hθ n with hσdef
  have hδ0 : 0 < 1 - b n / ρ := by
    have : b n / ρ < 1 := (div_lt_one hρ).mpr hbn.2
    linarith
  have hσ : 0 < σ := by
    by_contra h
    have h' := not_lt.mp h
    nlinarith
  have hδ : 0 < ρ - b n := by linarith [hbn.2]
  have hb0 : 0 < b n := hbn.1
  have ht1 : η ≤ |s / σ| := by
    rw [abs_div, abs_of_pos hσ, le_div_iff₀ hσ]
    exact hs1
  have ht2 : |s / σ| ≤ Real.pi := by
    rw [abs_div, abs_of_pos hσ, div_le_iff₀ hσ]
    linarith
  have hwK : (b n : ℂ) * Complex.exp ((s / σ : ℝ) * Complex.I) ∈ K := by
    rw [hK_def]
    refine ⟨?_, ?_⟩
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hb0.le]
      exact hbn.2.le
    · have hsq := norm_sq_radius_sub_exp ρ (b n) (s / σ)
      have hlow2 := two_mul_sq_div_pi_sq_le ρ (b n) (s / σ) hρ hhalf.le ht2
      have hη2 : η ^ 2 ≤ (s / σ) ^ 2 := by
        have h := pow_le_pow_left₀ hη.le ht1 2
        rwa [sq_abs] at h
      have hd2 : d ^ 2 ≤ ‖(b n : ℂ) * Complex.exp ((s / σ : ℝ) * Complex.I) - (ρ : ℂ)‖ ^ 2 := by
        rw [norm_sub_rev, hsq]
        have hdd : d ^ 2 = ρ ^ 2 * η ^ 2 / Real.pi ^ 2 := by
          rw [hd_def]
          ring
        rw [hdd]
        have h6 : ρ ^ 2 * η ^ 2 / Real.pi ^ 2 ≤ 2 * ρ ^ 2 * (s / σ) ^ 2 / Real.pi ^ 2 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          nlinarith [sq_nonneg ρ]
        nlinarith [sq_nonneg (ρ - b n)]
      exact (pow_le_pow_iff_left₀ hd.le (norm_nonneg _) two_ne_zero).mp hd2
  have hz0norm : ‖((ρ - b n : ℝ) : ℂ)‖ = ρ - b n := by
    rw [Complex.norm_real, Real.norm_of_nonneg hδ.le]
  obtain ⟨hlow0, -⟩ := hr ((ρ - b n : ℝ) : ℂ) (by simpa using hδ)
    (by rw [hz0norm]; linarith)
  have hGb : G ((ρ : ℂ) - ((ρ - b n : ℝ) : ℂ)) = G (b n : ℂ) := by
    congr 1
    push_cast
    ring
  rw [hGb, hz0norm] at hlow0
  rw [show tiltRow μ b hθ n = tiltedStepLaw μ (Real.log (b n)) (hθ n) from rfl,
    stepCharFun_tilt_eq μ G hF hb0 hbn.2 (hθ n), norm_div]
  have hPpos : 0 < (ρ - b n) ^ α := Real.rpow_pos_of_pos hδ α
  have hpos0 : 0 < (1 - 1 / 2) * (c * (ρ - b n) ^ (-α)) :=
    mul_pos (by norm_num) (mul_pos hc (Real.rpow_pos_of_pos hδ _))
  have hGbpos : 0 < ‖G (b n : ℂ)‖ := hpos0.trans_le hlow0
  rw [div_le_iff₀ hGbpos]
  have hρb_le : ρ - b n ≤ 2 * ρ * Real.sqrt α / σ := by
    rw [le_div_iff₀ hσ]
    have hdiv : ρ * (b n / ρ) = b n := by field_simp
    have e : (ρ - b n) * σ = ρ * (σ * (1 - b n / ρ)) := by
      linear_combination σ * hdiv
    rw [e]
    nlinarith
  have hpow_le : (ρ - b n) ^ α ≤ (2 * ρ * Real.sqrt α) ^ α * σ ^ (-α) := by
    calc
      (ρ - b n) ^ α ≤ (2 * ρ * Real.sqrt α / σ) ^ α := Real.rpow_le_rpow hδ.le hρb_le hα.le
      _ = _ := by
        rw [Real.div_rpow (by positivity) hσ.le, Real.rpow_neg hσ.le, div_eq_mul_inv]
  have hGw : ‖G ((b n : ℂ) * Complex.exp ((s / σ : ℝ) * Complex.I))‖ ≤ max M 1 :=
    (hM _ hwK).trans (le_max_left _ _)
  calc
    ‖G ((b n : ℂ) * Complex.exp ((s / σ : ℝ) * Complex.I))‖ ≤ max M 1 := hGw
    _ = 2 * max M 1 / c * (ρ - b n) ^ α * ((1 - 1 / 2) * (c * (ρ - b n) ^ (-α))) := by
      rw [Real.rpow_neg hδ.le]
      field_simp
      norm_num
    _ ≤ 2 * max M 1 / c * ((2 * ρ * Real.sqrt α) ^ α * σ ^ (-α)) * ‖G (b n : ℂ)‖ := by
      apply mul_le_mul _ hlow0 hpos0.le (by positivity)
      exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
    _ = 2 * max M 1 / c * (2 * ρ * Real.sqrt α) ^ α * σ ^ (-α) * ‖G (b n : ℂ)‖ := by
      ring

private theorem eventually_powerTail (μ : PMF ℕ) (G : ℂ → ℂ) {ρ c α : ℝ} {b : ℕ → ℝ}
    (hc : 0 < c) (hα : 0 < α)
    (hθ : ∀ n, Summable (fun k : ℕ => Real.exp (Real.log (b n) * (k : ℝ)) * (μ k).toReal))
    (hΔ : DeltaAnalyticAtRadius G ρ) (hG : AlgebraicSingularityAtRadius G ρ c α)
    (hF : ∀ w : ℂ, ‖w‖ < ρ → HasSum (fun j : ℕ => ((μ j).toReal : ℂ) * w ^ j) (G w))
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < ρ) (hlim : Tendsto b atTop (𝓝 ρ))
    (hσδ : Tendsto (fun n => tiltSigma μ b hθ n * (1 - b n / ρ)) atTop (𝓝 (Real.sqrt α))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ s : ℝ, 1 ≤ |s| →
      |s| ≤ Real.pi * tiltSigma μ b hθ n →
      ‖stepCharFun (tiltRow μ b hθ n) (s / tiltSigma μ b hθ n)‖ ≤ C * |s| ^ (-α) := by
  obtain ⟨η, hη, hker⟩ := eventually_kernel μ G hc hα hΔ.1 hθ hG hF hb hlim hσδ
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨Cf, hCf, hfar⟩ := eventually_far μ G hc hα hθ hΔ hG hF hb hlim hσδ hη
  have hK : 0 < 2 * Real.pi ^ 2 * α := by positivity
  refine ⟨(1 + 1 / 2) / (1 - 1 / 2) * (2 * Real.pi ^ 2 * α) ^ (α / 2) +
    Cf * Real.pi ^ α, by positivity, ?_⟩
  filter_upwards [hker, hfar] with n hkn hfn s hs1 hs2
  obtain ⟨hσ, hk⟩ := hkn
  have hs0 : 0 < |s| := by linarith
  have hsα : 0 ≤ |s| ^ (-α) := Real.rpow_nonneg (abs_nonneg s) _
  have hA : 0 ≤ (1 + 1 / 2) / (1 - 1 / 2) * (2 * Real.pi ^ 2 * α) ^ (α / 2) := by
    positivity
  have hB : 0 ≤ Cf * Real.pi ^ α := by positivity
  rcases le_or_gt |s| (η * tiltSigma μ b hθ n) with hle | hgt
  · have h1 := hk s hle
    have hsK : 0 < s ^ 2 / (2 * Real.pi ^ 2 * α) := by
      have : 0 < s ^ 2 := by
        rw [← sq_abs]
        positivity
      positivity
    have e1 : (s ^ 2) ^ (-α / 2) = |s| ^ (-α) := by
      rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg s)]
      congr 1
      push_cast
      ring
    have e2 : (2 * Real.pi ^ 2 * α) ^ (-α / 2) = ((2 * Real.pi ^ 2 * α) ^ (α / 2))⁻¹ := by
      rw [← Real.rpow_neg hK.le]
      congr 1
      ring
    have h2 : (1 + s ^ 2 / (2 * Real.pi ^ 2 * α)) ^ (-α / 2) ≤
        (2 * Real.pi ^ 2 * α) ^ (α / 2) * |s| ^ (-α) := by
      calc
        (1 + s ^ 2 / (2 * Real.pi ^ 2 * α)) ^ (-α / 2) ≤
            (s ^ 2 / (2 * Real.pi ^ 2 * α)) ^ (-α / 2) :=
          Real.rpow_le_rpow_of_nonpos hsK (by linarith) (by linarith)
        _ = (2 * Real.pi ^ 2 * α) ^ (α / 2) * |s| ^ (-α) := by
          rw [Real.div_rpow (sq_nonneg s) hK.le, e1, e2, div_inv_eq_mul, mul_comm]
    calc
      _ ≤ (1 + 1 / 2) / (1 - 1 / 2) * (1 + s ^ 2 / (2 * Real.pi ^ 2 * α)) ^ (-α / 2) := h1
      _ ≤ (1 + 1 / 2) / (1 - 1 / 2) * ((2 * Real.pi ^ 2 * α) ^ (α / 2) * |s| ^ (-α)) :=
        mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ ≤ _ := by nlinarith
  · have h1 := hfn s hgt.le hs2
    have hsπ : |s| / Real.pi ≤ tiltSigma μ b hθ n := by
      rw [div_le_iff₀ Real.pi_pos]
      linarith
    have h2 : tiltSigma μ b hθ n ^ (-α) ≤ Real.pi ^ α * |s| ^ (-α) := by
      calc
        tiltSigma μ b hθ n ^ (-α) ≤ (|s| / Real.pi) ^ (-α) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hsπ (by linarith)
        _ = Real.pi ^ α * |s| ^ (-α) := by
          rw [Real.div_rpow (abs_nonneg s) Real.pi_pos.le, Real.rpow_neg Real.pi_pos.le,
            div_inv_eq_mul, mul_comm]
    calc
      _ ≤ Cf * tiltSigma μ b hθ n ^ (-α) := h1
      _ ≤ Cf * (Real.pi ^ α * |s| ^ (-α)) := mul_le_mul_of_nonneg_left h2 hCf.le
      _ ≤ _ := by nlinarith

private theorem eventually_annulus (μ : PMF ℕ) (G : ℂ → ℂ) {ρ c α : ℝ} {b : ℕ → ℝ}
    (hc : 0 < c) (hα : 0 < α) (hρ : 0 < ρ)
    (hθ : ∀ n, Summable (fun k : ℕ => Real.exp (Real.log (b n) * (k : ℝ)) * (μ k).toReal))
    (hG : AlgebraicSingularityAtRadius G ρ c α)
    (hF : ∀ w : ℂ, ‖w‖ < ρ → HasSum (fun j : ℕ => ((μ j).toReal : ℂ) * w ^ j) (G w))
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < ρ) (hlim : Tendsto b atTop (𝓝 ρ))
    (hσδ : Tendsto (fun n => tiltSigma μ b hθ n * (1 - b n / ρ)) atTop (𝓝 (Real.sqrt α)))
    (hσtop : Tendsto (tiltSigma μ b hθ) atTop atTop) {a A : ℝ} (ha : 0 < a) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ᶠ n in atTop, ∀ s : ℝ, a ≤ |s| → |s| ≤ A →
      ‖stepCharFun (tiltRow μ b hθ n) (s / tiltSigma μ b hθ n)‖ ≤ q := by
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (1 + a ^ 2 / (2 * Real.pi ^ 2 * α)) ^ (-α / 2) := ⟨_, rfl⟩
  have hκ1 : κ < 1 := by
    rw [hκ]
    apply Real.rpow_lt_one_of_one_lt_of_neg _ (by linarith)
    have : 0 < a ^ 2 / (2 * Real.pi ^ 2 * α) := by positivity
    linarith
  have hκ0 : 0 ≤ κ := by
    rw [hκ]
    exact Real.rpow_nonneg (by positivity) _
  have hε : 0 < (1 - κ) / 4 := by linarith
  have hε1 : (1 - κ) / 4 < 1 := by linarith
  obtain ⟨η, hη, hker⟩ := eventually_kernel μ G hc hα hρ hθ hG hF hb hlim hσδ hε hε1
  refine ⟨(1 + (1 - κ) / 4) / (1 - (1 - κ) / 4) * κ,
    mul_nonneg (div_nonneg (by linarith) (by linarith)) hκ0, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_lt_one (by linarith)]
    nlinarith [mul_pos (sub_pos.mpr hκ1) (by linarith : (0 : ℝ) < 3 - κ)]
  · filter_upwards [hker, hσtop.eventually_ge_atTop (A / η)] with n hkn hσn s hs1 hs2
    obtain ⟨hσ, hk⟩ := hkn
    have hsle : |s| ≤ η * tiltSigma μ b hθ n := by
      calc
        |s| ≤ A := hs2
        _ = η * (A / η) := by field_simp
        _ ≤ η * tiltSigma μ b hθ n := mul_le_mul_of_nonneg_left hσn hη.le
    refine (hk s hsle).trans ?_
    apply mul_le_mul_of_nonneg_left _ (div_nonneg (by linarith) (by linarith))
    rw [hκ]
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
    have has : a ^ 2 ≤ s ^ 2 := by
      have h := pow_le_pow_left₀ ha.le hs1 2
      rwa [sq_abs] at h
    gcongr

private theorem integrable_tilt_pow (μ : PMF ℕ) (G : ℂ → ℂ) {ρ b : ℝ}
    (hF : ∀ w : ℂ, ‖w‖ < ρ → HasSum (fun j : ℕ => ((μ j).toReal : ℂ) * w ^ j) (G w))
    (hb : 0 < b) (hbρ : b < ρ)
    (hθ : Summable (fun k : ℕ => Real.exp (Real.log b * (k : ℝ)) * (μ k).toReal)) (p : ℕ) :
    Integrable (fun j : ℕ => (j : ℝ) ^ p) (tiltedStepLaw μ (Real.log b) hθ).toMeasure := by
  rw [integrable_pmf_iff]
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (b + ρ) / 2 := ⟨_, rfl⟩
  have hbr : b < r := by rw [hr]; linarith
  have hrρ : r < ρ := by rw [hr]; linarith
  have hr0 : 0 < r := hb.trans hbr
  have hγ : 0 < Real.log (r / b) := Real.log_pos ((one_lt_div hb).mpr hbr)
  have hsr : Summable (fun j : ℕ => (μ j).toReal * r ^ j) := by
    have hsC := (hF (r : ℂ) (by rwa [Complex.norm_real, Real.norm_of_nonneg hr0.le])).summable
    exact Complex.summable_ofReal.mp
      (by simpa only [Complex.ofReal_mul, Complex.ofReal_pow] using hsC)
  have hZ : 0 ≤ tiltMass μ (Real.log b) :=
    tsum_nonneg (fun j => mul_nonneg (Real.exp_nonneg _) ENNReal.toReal_nonneg)
  apply Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
    ((hsr.mul_left (polynomialExpFactor p (Real.log (r / b)))).div_const
      (tiltMass μ (Real.log b)))
  rw [tiltedStepLaw_apply_toReal, exp_log_mul_natCast hb,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (j : ℝ) ^ p), div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hZ
  have hpoly := polynomial_mul_exp_le p hγ j
  have hexp : Real.exp (Real.log (r / b) * (j : ℝ)) = (r / b) ^ j := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log (div_pos hr0 hb)]
  rw [hexp] at hpoly
  calc
    b ^ j * (μ j).toReal * (j : ℝ) ^ p ≤
        b ^ j * (μ j).toReal * (polynomialExpFactor p (Real.log (r / b)) * (r / b) ^ j) := by
      gcongr
    _ = polynomialExpFactor p (Real.log (r / b)) * ((μ j).toReal * r ^ j) := by
      rw [div_pow]
      field_simp

private theorem exists_third_bound (μ : PMF ℕ) (G : ℂ → ℂ) {ρ α ℓ : ℝ} {b : ℕ → ℝ}
    (hθ : ∀ n, Summable (fun k : ℕ => Real.exp (Real.log (b n) * (k : ℝ)) * (μ k).toReal))
    (hF : ∀ w : ℂ, ‖w‖ < ρ → HasSum (fun j : ℕ => ((μ j).toReal : ℂ) * w ^ j) (G w))
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < ρ)
    (hσpos : ∀ᶠ n in atTop, 0 < tiltSigma μ b hθ n)
    (hm1 : Tendsto (fun n => stepMean (tiltRow μ b hθ n) / tiltSigma μ b hθ n) atTop
      (𝓝 (Real.sqrt α)))
    (hm2 : Tendsto (fun n => stepRawMoment (tiltRow μ b hθ n) 2 /
      stepVariance (tiltRow μ b hθ n)) atTop (𝓝 (α + 1)))
    (hm3 : Tendsto (fun n => stepRawMoment (tiltRow μ b hθ n) 3 /
      tiltSigma μ b hθ n ^ 3) atTop (𝓝 ℓ)) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ n in atTop,
      stepThirdCentralMoment (tiltRow μ b hθ n) ≤ L * tiltSigma μ b hθ n ^ 3 := by
  have hT := (hm3.add ((hm1.const_mul 3).mul hm2)).add ((hm1.pow 3).const_mul 4)
  refine ⟨max (ℓ + 3 * Real.sqrt α * (α + 1) + 4 * Real.sqrt α ^ 3 + 1) 1,
    lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  filter_upwards [hb, hσpos, hT.eventually_lt_const (lt_add_one _)] with n hbn hσ hTn
  set ν := tiltRow μ b hθ n with hνdef
  set σ := tiltSigma μ b hθ n with hσdef
  have hv0 : 0 < stepVariance ν := by
    have : 0 < Real.sqrt (stepVariance ν) := hσ
    exact Real.sqrt_pos.mp this
  have hv : stepVariance ν = σ ^ 2 := by
    rw [hσdef]
    exact (Real.sq_sqrt hv0.le).symm
  have h1 := integrable_tilt_pow μ G hF hbn.1 hbn.2 (hθ n) 1
  have h2 := integrable_tilt_pow μ G hF hbn.1 hbn.2 (hθ n) 2
  have h3 := integrable_tilt_pow μ G hF hbn.1 hbn.2 (hθ n) 3
  have hthird := stepThirdCentralMoment_le ν h1 h2 h3
  rw [stepRawMoment_one] at hthird
  have key : stepRawMoment ν 3 + 3 * stepMean ν * stepRawMoment ν 2 +
      3 * stepMean ν ^ 2 * stepMean ν + stepMean ν ^ 3 =
      σ ^ 3 * (stepRawMoment ν 3 / σ ^ 3 +
        3 * (stepMean ν / σ) * (stepRawMoment ν 2 / stepVariance ν) +
          4 * (stepMean ν / σ) ^ 3) := by
    rw [hv]
    field_simp
    ring
  rw [key] at hthird
  have hTle := hTn.le.trans (le_max_left _ (1 : ℝ))
  exact hthird.trans ((mul_le_mul_of_nonneg_left hTle (by positivity)).trans_eq (mul_comm _ _))


private theorem tilt_limits_of (μ : PMF ℕ) (G : ℂ → ℂ) {ρ α : ℝ} {b : ℕ → ℝ} {x : ℕ → ℕ}
    (hρ : 0 < ρ)
    (hθ : ∀ n, Summable (fun k : ℕ => Real.exp (Real.log (b n) * (k : ℝ)) * (μ k).toReal))
    (hF : ∀ w : ℂ, ‖w‖ < ρ → HasSum (fun j : ℕ => ((μ j).toReal : ℂ) * w ^ j) (G w))
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < ρ)
    (hmatch : ∀ᶠ n in atTop, stepMean (tiltRow μ b hθ n) = (x n : ℝ) / (n : ℝ))
    (hx : Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop atTop)
    (hσ : (tiltSigma μ b hθ) ~[atTop] (fun n => Real.sqrt α / (1 - b n / ρ))) :
    Tendsto b atTop (𝓝 ρ) ∧
      Tendsto (fun n => tiltSigma μ b hθ n * (1 - b n / ρ)) atTop (𝓝 (Real.sqrt α)) := by
  have hm : Tendsto (fun n => stepMean (tiltRow μ b hθ n)) atTop atTop :=
    hx.congr' (hmatch.mono fun n hn => hn.symm)
  have hlim : Tendsto b atTop (𝓝 ρ) :=
    (tendsto_tilt_toRadius_of_tendsto_mean_atTop μ G hρ hF b hθ hb hm).mono_right
      nhdsWithin_le_nhds
  have hδne : ∀ᶠ n in atTop, (1 - b n / ρ) ≠ 0 :=
    ((tendsto_delta_nhdsGT hρ hb hlim).eventually self_mem_nhdsWithin).mono
      fun n hn => ne_of_gt hn
  exact ⟨hlim, tendsto_sigma_mul_delta hσ hδne⟩

private theorem uniform_llt_of (μ : PMF ℕ) (G : ℂ → ℂ) (ρ c α : ℝ) (b : ℕ → ℝ)
    (hc : 0 < c) (hα : 0 < α)
    (hθ : ∀ n, Summable (fun k : ℕ => Real.exp (Real.log (b n) * (k : ℝ)) * (μ k).toReal))
    (x : ℕ → ℕ)
    (hΔ : DeltaAnalyticAtRadius G ρ) (hG : AlgebraicSingularityAtRadius G ρ c α)
    (hF : ∀ w : ℂ, ‖w‖ < ρ → HasSum (fun j : ℕ => ((μ j).toReal : ℂ) * w ^ j) (G w))
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < ρ)
    (hmatch : ∀ᶠ n in atTop, stepMean (tiltRow μ b hθ n) = (x n : ℝ) / (n : ℝ))
    (hx : Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop atTop)
    (hδ : (fun n => 1 - b n / ρ) ~[atTop] (fun n => α * (n : ℝ) / (x n : ℝ)))
    (hσ : (tiltSigma μ b hθ) ~[atTop] (fun n => Real.sqrt α / (1 - b n / ρ)))
    {ℓ : ℝ}
    (hm2 : Tendsto (fun n => stepRawMoment (tiltRow μ b hθ n) 2 /
      stepVariance (tiltRow μ b hθ n)) atTop (𝓝 (α + 1)))
    (hm3 : Tendsto (fun n => stepRawMoment (tiltRow μ b hθ n) 3 /
      tiltSigma μ b hθ n ^ 3) atTop (𝓝 ℓ))
    (B : ℕ → ℝ) (hB : B ~[atTop] (fun n => tiltSigma μ b hθ n * Real.sqrt (n : ℝ))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z : ℤ,
      |B n * (sumMeasureZ (tiltRow μ b hθ n) n {(x n : ℤ) + z}).toReal -
        normalDensity 1 ((z : ℝ) / B n)| < ε := by
  intro ε hε
  have hρ : 0 < ρ := hΔ.1
  have hm : Tendsto (fun n => stepMean (tiltRow μ b hθ n)) atTop atTop :=
    hx.congr' (hmatch.mono fun n hn => hn.symm)
  have hlim : Tendsto b atTop (𝓝 ρ) :=
    (tendsto_tilt_toRadius_of_tendsto_mean_atTop μ G hρ hF b hθ hb hm).mono_right
      nhdsWithin_le_nhds
  have hδ0 := tendsto_delta_nhdsGT hρ hb hlim
  have hδne : ∀ᶠ n in atTop, (1 - b n / ρ) ≠ 0 :=
    (hδ0.eventually self_mem_nhdsWithin).mono fun n hn => ne_of_gt hn
  have hσδ := tendsto_sigma_mul_delta hσ hδne
  have hσtop := tendsto_sigma_atTop hα hσ hδ0
  have hσpos : ∀ᶠ n in atTop, 0 < tiltSigma μ b hθ n := hσtop.eventually_gt_atTop 0
  have hmδ : Tendsto (fun n => stepMean (tiltRow μ b hθ n) * (1 - b n / ρ)) atTop (𝓝 α) := by
    have h := (Asymptotics.IsEquivalent.refl (u := fun n => (x n : ℝ) / (n : ℝ))
      (l := atTop)).mul hδ
    have h' : ((fun n => (x n : ℝ) / (n : ℝ)) * fun n => 1 - b n / ρ) ~[atTop]
        (fun _ => α) := by
      apply h.congr_right
      filter_upwards [hx.eventually_gt_atTop 0] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by
        intro h0
        rw [h0, div_zero] at hn
        exact lt_irrefl _ hn
      have hx0 : (x n : ℝ) ≠ 0 := by
        intro h0
        rw [h0, zero_div] at hn
        exact lt_irrefl _ hn
      simp only [Pi.mul_apply]
      field_simp
    apply h'.tendsto_const.congr'
    filter_upwards [hmatch] with n hn
    simp only [Pi.mul_apply, hn]
  have hm1 : Tendsto (fun n => stepMean (tiltRow μ b hθ n) / tiltSigma μ b hθ n) atTop
      (𝓝 (Real.sqrt α)) := by
    have h := hmδ.div hσδ (Real.sqrt_pos.mpr hα).ne'
    rw [Real.div_sqrt] at h
    apply h.congr'
    filter_upwards [hδne] with n hn
    exact mul_div_mul_right _ _ hn
  obtain ⟨L, hL0, hL⟩ := exists_third_bound μ G hθ hF hb hσpos hm1 hm2 hm3
  obtain ⟨Cp, hCp, hpt⟩ := eventually_powerTail μ G hc hα hθ hΔ hG hF hb hlim hσδ
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = min 1 (1 / (4 * L)) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha_def]; exact lt_min one_pos (by positivity)
  have ha1 : a ≤ 1 := by rw [ha_def]; exact min_le_left _ _
  have haL : L * a ≤ 1 / 4 := by
    calc
      L * a ≤ L * (1 / (4 * L)) := by
        rw [ha_def]
        exact mul_le_mul_of_nonneg_left (min_le_right _ _) hL0.le
      _ = 1 / 4 := by field_simp
  obtain ⟨A', hA'_def⟩ : ∃ A' : ℝ, A' = max 1 ((2 * Cp) ^ α⁻¹) := ⟨_, rfl⟩
  have hA'1 : 1 ≤ A' := by rw [hA'_def]; exact le_max_left _ _
  have hA'0 : 0 < A' := by linarith
  have hCA : Cp * A' ^ (-α) ≤ 1 / 2 := by
    have h1 : 2 * Cp ≤ A' ^ α := by
      calc
        2 * Cp = ((2 * Cp) ^ α⁻¹) ^ α := (Real.rpow_inv_rpow (by positivity) hα.ne').symm
        _ ≤ A' ^ α := by
          apply Real.rpow_le_rpow (by positivity) _ hα.le
          rw [hA'_def]
          exact le_max_right _ _
    rw [Real.rpow_neg hA'0.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hA'0 α)]
    linarith
  obtain ⟨q0, hq00, hq01, hann⟩ := eventually_annulus μ G hc hα hρ hθ hG hF hb hlim hσδ hσtop
    (a := a) (A := A') ha0
  have hexpA : Tendsto (fun A : ℝ => (2 * Real.pi)⁻¹ * (4 * Real.exp (-A))) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.const_mul ((2 * Real.pi)⁻¹ * 4)
    simpa [mul_assoc] using h
  obtain ⟨A, hA8, hAε⟩ := ((eventually_ge_atTop (8 : ℝ)).and
    (hexpA.eventually_lt_const (by positivity : (0 : ℝ) < ε / 4))).exists
  have hσs : ∀ᶠ n in atTop, tiltSigma μ b hθ n * Real.sqrt (n : ℝ) ≠ 0 := by
    filter_upwards [hσpos, eventually_ge_atTop 1] with n hn hn1
    have : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn1)
    positivity
  have hr : Tendsto (fun n => B n / (tiltSigma μ b hθ n * Real.sqrt (n : ℝ))) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hσs).mp hB
  have hκ2 : Tendsto (fun n => tiltSigma μ b hθ n ^ 2 * (n : ℝ) / B n ^ 2) atTop (𝓝 1) := by
    have h := (hr.pow 2).inv₀ (by norm_num)
    simp only [one_pow, inv_one] at h
    apply h.congr'
    filter_upwards with n
    rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), inv_div]
  have hsqrtInv : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hnInv : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h3 : Tendsto (fun n => |tiltSigma μ b hθ n ^ 2 * n / B n ^ 2 - 1| * A ^ 2) atTop
      (𝓝 0) := by
    simpa using ((hκ2.sub_const 1).abs).mul_const (A ^ 2)
  have hE : Tendsto (fun n : ℕ => (2 * Real.pi)⁻¹ * (2 * A * (8 * L * A ^ 3 *
      (Real.sqrt (n : ℝ))⁻¹ + 4 * A ^ 4 * ((n : ℝ))⁻¹ +
        |tiltSigma μ b hθ n ^ 2 * n / B n ^ 2 - 1| * A ^ 2))) atTop (𝓝 0) := by
    have h := (((hsqrtInv.const_mul (8 * L * A ^ 3)).add (hnInv.const_mul (4 * A ^ 4))).add
      h3).const_mul (2 * A) |>.const_mul (2 * Real.pi)⁻¹
    simpa using h
  have hQ : Tendsto (fun n : ℕ => (2 * Real.pi)⁻¹ * (4 * A') * (Real.sqrt n * q0 ^ n)) atTop
      (𝓝 0) := by
    simpa using (tendsto_sqrt_mul_pow hq00 hq01).const_mul ((2 * Real.pi)⁻¹ * (4 * A'))
  have hH : Tendsto (fun n : ℕ => (2 * Real.pi)⁻¹ * (4 * A') * (Real.sqrt n * (1 / 2) ^ n))
      atTop (𝓝 0) := by
    simpa using (tendsto_sqrt_mul_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul ((2 * Real.pi)⁻¹ * (4 * A'))
  have hpos4 : (0 : ℝ) < ε / 4 := by positivity
  filter_upwards [hb, hmatch, hσpos, hL, hpt, hann, eventually_ge_atTop 1,
    hr.eventually (Ioo_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1) (by norm_num : (1 : ℝ) < 2)),
    hκ2.eventually_const_lt (by norm_num : (1 : ℝ) / 2 < 1),
    h3.eventually_lt_const (by norm_num : (0 : ℝ) < 2),
    hE.eventually_lt_const hpos4, hQ.eventually_lt_const hpos4,
    hH.eventually_lt_const hpos4, hσtop.eventually_ge_atTop (A' / Real.pi),
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (2 * A / a),
    eventually_ge_atTop ⌈2 * A ^ 2 + 2 / α⌉₊]
    with n hbn hmn hσn hLn hptn hannn hn1 hrn hκn hd2n hEn hQn hHn hσA hsqA hnbig z
  have hnm : (n : ℝ) * stepMean (tiltRow μ b hθ n) = x n := by
    rw [hmn]
    have hN : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp
  exact row_error_lt (tiltRow μ b hθ n) z hα hn1 hσn rfl
    (integrable_tilt_pow μ G hF hbn.1 hbn.2 (hθ n) 1)
    (integrable_tilt_pow μ G hF hbn.1 hbn.2 (hθ n) 2)
    (integrable_tilt_pow μ G hF hbn.1 hbn.2 (hθ n) 3) hLn hL0 ha0 ha1 haL hA'1 hCA hq00 hA8
    hannn hptn hnm hrn hκn hd2n hEn hQn hHn hAε hσA hsqA hnbig

end BGW.Probability.BridgeConvergence
