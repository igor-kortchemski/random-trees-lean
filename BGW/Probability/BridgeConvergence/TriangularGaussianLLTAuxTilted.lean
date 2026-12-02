/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.BridgeConvergence.TriangularGaussianLLTAuxMoments

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Probability.Moments.IntegrableExpMul
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Moments of exponentially tilted step laws

Real normalizer and raw-moment formulas, with exponential domination for polynomial moments.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace BGW.Probability.BridgeConvergence

/-- Raw moment of a natural-valued step law, as a real series. -/
noncomputable def stepRawMoment (ν : PMF ℕ) (p : ℕ) : ℝ :=
  ∑' j : ℕ, (j : ℝ) ^ p * (ν j).toReal

/-- Real exponential-tilt normalizer. -/
noncomputable def tiltMass (μ : PMF ℕ) (θ : ℝ) : ℝ :=
  ∑' j : ℕ, Real.exp (θ * (j : ℝ)) * (μ j).toReal

/-- The real normalizer is the real value of the extended-nonnegative total mass. -/
theorem tiltMass_eq_toReal (μ : PMF ℕ) (θ : ℝ) :
    tiltMass μ θ = (WeightedBridge.stepTotalMass (exponentialWeights μ θ)).toReal := by
  rw [WeightedBridge.stepTotalMass, ENNReal.tsum_toReal_eq]
  · apply tsum_congr
    intro j
    simp [exponentialWeights, WeightedBridge.tilt, stepWeights]
    rw [mul_comm θ, Real.exp_nat_mul]
    norm_cast
  · intro j
    simp only [exponentialWeights, WeightedBridge.tilt, one_mul]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top

/-- Real point-mass formula for an exponentially tilted step law. -/
theorem tiltedStepLaw_apply_toReal (μ : PMF ℕ) (θ : ℝ)
    (hθ : Summable (fun k : ℕ => Real.exp (θ * (k : ℝ)) * (μ k).toReal)) (j : ℕ) :
    (tiltedStepLaw μ θ hθ j).toReal =
      Real.exp (θ * (j : ℝ)) * (μ j).toReal / tiltMass μ θ := by
  rw [tiltedStepLaw, WeightedBridge.normalizedStepLaw_apply, ENNReal.toReal_div,
    tiltMass_eq_toReal]
  congr 1
  simp [exponentialWeights, WeightedBridge.tilt, stepWeights]
  rw [mul_comm θ, Real.exp_nat_mul]
  norm_cast

/-- The raw moments of a tilt are normalized unnormalized exponential moments. -/
theorem stepRawMoment_tiltedStepLaw (μ : PMF ℕ) (θ : ℝ)
    (hθ : Summable (fun k : ℕ => Real.exp (θ * (k : ℝ)) * (μ k).toReal)) (p : ℕ) :
    stepRawMoment (tiltedStepLaw μ θ hθ) p =
      (∑' j : ℕ, (j : ℝ) ^ p * Real.exp (θ * (j : ℝ)) * (μ j).toReal) / tiltMass μ θ := by
  rw [stepRawMoment]
  simp_rw [tiltedStepLaw_apply_toReal μ θ hθ, ← mul_div_assoc]
  rw [tsum_div_const]
  apply congrArg (fun x : ℝ => x / tiltMass μ θ)
  apply tsum_congr
  intro j
  ring

/-- The normalizer is at least the mass at zero. -/
theorem apply_zero_toReal_le_tiltMass (μ : PMF ℕ) (θ : ℝ)
    (hθ : Summable (fun k : ℕ => Real.exp (θ * (k : ℝ)) * (μ k).toReal)) :
    (μ 0).toReal ≤ tiltMass μ θ := by
  have hterm : Real.exp (θ * (0 : ℕ)) * (μ 0).toReal ≤ tiltMass μ θ := by
    exact hθ.le_tsum 0 (fun j _ => mul_nonneg (Real.exp_nonneg _) ENNReal.toReal_nonneg)
  simpa [tiltMass] using hterm

/-- Positivity at zero gives a positive normalizer for every summable tilt. -/
theorem tiltMass_pos (μ : PMF ℕ) (hμ0 : μ 0 ≠ 0) (θ : ℝ)
    (hθ : Summable (fun k : ℕ => Real.exp (θ * (k : ℝ)) * (μ k).toReal)) :
    0 < tiltMass μ θ := by
  have hm : 0 < (μ 0).toReal := ENNReal.toReal_pos hμ0 (PMF.apply_ne_top μ 0)
  exact hm.trans_le (apply_zero_toReal_le_tiltMass μ θ hθ)

/-- Integrable functions on a PMF are exactly functions with summable mass-weighted norms. -/
theorem integrable_pmf_iff (μ : PMF ℕ) (f : ℕ → ℝ) :
    Integrable f μ.toMeasure ↔ Summable (fun j => (μ j).toReal * ‖f j‖) := by
  rw [← Measure.sum_smul_dirac μ.toMeasure]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact integrable_sum_dirac_iff (x := fun j : ℕ => j) (c := fun j => μ j) (f := f)
    (fun j => PMF.apply_ne_top μ j)

/-- Polynomial-exponential domination constant, with `c>0` and natural exponent `p`. -/
noncomputable def polynomialExpFactor (p : ℕ) (c : ℝ) : ℝ :=
  ((p : ℝ) / c) ^ (p : ℝ)

/-- A polynomial times an exponential tilt is bounded by a fixed exponential series. -/
theorem polynomial_mul_exp_le (p : ℕ) {c : ℝ} (hc : 0 < c) (j : ℕ) :
    (j : ℝ) ^ p ≤ polynomialExpFactor p c * Real.exp (c * (j : ℝ)) := by
  have h := ProbabilityTheory.rpow_abs_le_mul_exp_abs (j : ℝ)
    (t := c) (p := (p : ℝ)) (by positivity) hc.ne'
  simpa [polynomialExpFactor, abs_of_nonneg (Nat.cast_nonneg j : 0 ≤ (j : ℝ)),
    Real.rpow_natCast, abs_of_pos hc] using h

/-- Summability of the exponential bound for every polynomial degree. -/
theorem summable_polynomial_exp (μ : PMF ℕ) {η : ℝ} (_hη : 0 < η)
    (h : Summable (fun j : ℕ => Real.exp (η * (j : ℝ)) * (μ j).toReal))
    (p : ℕ) :
    Summable (fun j : ℕ => polynomialExpFactor p (η / 2) *
      Real.exp (η * (j : ℝ)) * (μ j).toReal / (μ 0).toReal) :=
  by simpa only [mul_assoc] using
    (h.mul_left (polynomialExpFactor p (η / 2))).div_const ((μ 0).toReal)

/-- Dominated convergence of unnormalized exponential moments along a vanishing tilt sequence. -/
theorem tendsto_unnormalizedMoment (μ : PMF ℕ)
    {η : ℝ} (hη : 0 < η)
    (hμ : ∀ θ ∈ Set.Icc (-η) η,
      Summable (fun k : ℕ => Real.exp (θ * (k : ℝ)) * (μ k).toReal))
    (θ : ℕ → ℝ) (hθ : Tendsto θ atTop (𝓝 0)) (p : ℕ) :
    Tendsto (fun n => ∑' j : ℕ,
      (j : ℝ) ^ p * Real.exp (θ n * (j : ℝ)) * (μ j).toReal) atTop
      (𝓝 (stepRawMoment μ p)) := by
  have hc : 0 < η / 2 := half_pos hη
  have hηmem : η ∈ Set.Icc (-η) η := ⟨by linarith, le_rfl⟩
  have hsum : Summable (fun j : ℕ => polynomialExpFactor p (η / 2) *
      Real.exp (η * (j : ℝ)) * (μ j).toReal) := by
    simpa only [mul_assoc] using (hμ η hηmem).mul_left (polynomialExpFactor p (η / 2))
  have hev : ∀ᶠ n in atTop, θ n ∈ Set.Icc (-(η / 2)) (η / 2) := by
    have hopen : Set.Ioo (-(η / 2)) (η / 2) ∈ 𝓝 (0 : ℝ) :=
      isOpen_Ioo.mem_nhds (by simp [hc])
    exact hθ.eventually hopen |>.mono (fun n hn => ⟨hn.1.le, hn.2.le⟩)
  apply tendsto_tsum_of_dominated_convergence hsum
  · intro j
    have he := (hθ.mul_const (j : ℝ)).rexp
    simpa [stepRawMoment] using
      (tendsto_const_nhds.mul he).mul_const ((μ j).toReal)
  · filter_upwards [hev] with n hn j
    have hpow := polynomial_mul_exp_le p hc j
    have hexp : Real.exp (θ n * (j : ℝ)) ≤ Real.exp ((η / 2) * (j : ℝ)) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right hn.2 (Nat.cast_nonneg j)
    have hθle : θ n * (j : ℝ) ≤ (η / 2) * (j : ℝ) :=
      mul_le_mul_of_nonneg_right hn.2 (Nat.cast_nonneg j)
    have hηarg : (η / 2) * (j : ℝ) + θ n * (j : ℝ) ≤ η * (j : ℝ) := by
      nlinarith
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ (j : ℝ) ^ p *
      Real.exp (θ n * (j : ℝ)) * (μ j).toReal)]
    calc
      (j : ℝ) ^ p * Real.exp (θ n * (j : ℝ)) * (μ j).toReal ≤
          (polynomialExpFactor p (η / 2) * Real.exp ((η / 2) * (j : ℝ))) *
            Real.exp (θ n * (j : ℝ)) * (μ j).toReal := by gcongr
      _ ≤ polynomialExpFactor p (η / 2) * Real.exp (η * (j : ℝ)) *
            (μ j).toReal := by
        have he : polynomialExpFactor p (η / 2) * Real.exp ((η / 2) * (j : ℝ)) *
            Real.exp (θ n * (j : ℝ)) * (μ j).toReal =
            polynomialExpFactor p (η / 2) *
              Real.exp ((η / 2) * (j : ℝ) + θ n * (j : ℝ)) * (μ j).toReal := by
          rw [Real.exp_add]
          ring
        rw [he]
        gcongr
        unfold polynomialExpFactor
        positivity

/-- Vanishing tilts have normalizers tending to one. -/
theorem tendsto_tiltMass (μ : PMF ℕ)
    {η : ℝ} (hη : 0 < η)
    (hμ : ∀ θ ∈ Set.Icc (-η) η,
      Summable (fun k : ℕ => Real.exp (θ * (k : ℝ)) * (μ k).toReal))
    (θ : ℕ → ℝ) (hθ : Tendsto θ atTop (𝓝 0)) :
    Tendsto (fun n => tiltMass μ (θ n)) atTop (𝓝 1) := by
  have h := tendsto_unnormalizedMoment μ hη hμ θ hθ 0
  have hmass : (∑' j : ℕ, (μ j).toReal) = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun j => PMF.apply_ne_top μ j), μ.tsum_coe]
    simp
  simpa [tiltMass, stepRawMoment, hmass] using h

/-- Raw moments of tilted laws converge to the corresponding base moments. -/
theorem tendsto_stepRawMoment_tilted (μ : PMF ℕ)
    {η : ℝ} (hη : 0 < η)
    (hμ : ∀ θ ∈ Set.Icc (-η) η,
      Summable (fun k : ℕ => Real.exp (θ * (k : ℝ)) * (μ k).toReal))
    (θ : ℕ → ℝ) (hθ : Tendsto θ atTop (𝓝 0))
    (hθsum : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal))
    (p : ℕ) :
    Tendsto (fun n => stepRawMoment (tiltedStepLaw μ (θ n) (hθsum n)) p) atTop
      (𝓝 (stepRawMoment μ p)) := by
  simp_rw [stepRawMoment_tiltedStepLaw μ _ _]
  have hp := tendsto_unnormalizedMoment μ hη hμ θ hθ p
  have h0 := tendsto_tiltMass μ hη hμ θ hθ
  change Tendsto ((fun n => ∑' j : ℕ,
    (j : ℝ) ^ p * Real.exp (θ n * (j : ℝ)) * (μ j).toReal) /
    (fun n => tiltMass μ (θ n))) atTop (𝓝 (stepRawMoment μ p))
  simpa only [div_one] using hp.div h0 one_ne_zero

end BGW.Probability.BridgeConvergence
