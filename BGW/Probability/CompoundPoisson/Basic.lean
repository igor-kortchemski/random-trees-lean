/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.RealWalk
public import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Compound Poisson laws

Convolution powers and the series representation of compound Poisson laws.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal MeasureTheory

namespace BGW.Probability

/-- The `k`-fold additive convolution power, with `ν^{*0} = δ₀`. -/
noncomputable def convPow (ν : Measure ℝ) (k : ℕ) : Measure ℝ :=
  (fun μ : Measure ℝ => μ ∗ ν)^[k] (Measure.dirac 0)

/-- The empty convolution power is the Dirac mass at zero. -/
theorem convPow_zero (ν : Measure ℝ) : convPow ν 0 = Measure.dirac 0 := by
  rfl

/-- Convolution powers satisfy the same right-recursion as `RealWalk.sumLaw`. -/
theorem convPow_succ (ν : Measure ℝ) (k : ℕ) : convPow ν (k + 1) = convPow ν k ∗ ν := by
  simp [convPow, Function.iterate_succ_apply']

/-- The compound-Poisson law with finite jump measure `ν`, implemented as the
Poisson(ν.mass) mixture of `RealWalk.sumLaw ν.normalize k`. Probability-ness is carried
by the output type, including intensity zero; the arbitrary zero-mass normalization is
then unobservable because only the zero-count law survives. -/
noncomputable def compoundPoisson (ν : FiniteMeasure ℝ) : ProbabilityMeasure ℝ :=
  ⟨(poissonMeasure ν.mass).bind (fun k => (RealWalk.sumLaw ν.normalize k : Measure ℝ)),
    isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable
      (Filter.Eventually.of_forall fun _ => inferInstance)⟩

/-- Evaluation exposes the Poisson series in ENNReal-valued measure form.
At zero intensity only `k = 0` survives, independently of `ν.normalize`'s fallback. -/
theorem compoundPoisson_apply (ν : FiniteMeasure ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    (compoundPoisson ν : Measure ℝ) A =
      ∑' k : ℕ, ENNReal.ofReal
          (Real.exp (-(ν.mass : ℝ)) * (ν.mass : ℝ) ^ k / (k.factorial : ℝ)) *
        (RealWalk.sumLaw ν.normalize k : Measure ℝ) A := by
  change (poissonMeasure ν.mass).bind
    (fun k => (RealWalk.sumLaw ν.normalize k : Measure ℝ)) A = _
  rw [Measure.bind_apply hA Measurable.of_discrete.aemeasurable]
  simp [poissonMeasure, lintegral_sum_measure]

private theorem mass_pow_smul_sumLaw (ν : FiniteMeasure ℝ) (hν : ν ≠ 0) (k : ℕ) :
    (ν.mass : ℝ≥0∞) ^ k • (RealWalk.sumLaw ν.normalize k : Measure ℝ) =
      convPow (ν : Measure ℝ) k := by
  induction k with
  | zero => simp [RealWalk.sumLaw_zero, convPow_zero]
  | succ k ih =>
      rw [RealWalk.sumLaw_succ, FiniteMeasure.toMeasure_normalize_eq_of_nonzero ν hν,
        ← Measure.coe_nnreal_smul, pow_succ, mul_smul, Measure.conv_smul_right,
        smul_smul, smul_smul, convPow_succ, ← ih]
      rw [ENNReal.coe_inv ((FiniteMeasure.mass_nonzero_iff ν).mpr hν)]
      have hm : (ν.mass : ℝ≥0∞) ≠ 0 :=
        ENNReal.coe_ne_zero.mpr ((FiniteMeasure.mass_nonzero_iff ν).mpr hν)
      have hc : (ν.mass : ℝ≥0∞) ^ k * ν.mass * (ν.mass : ℝ≥0∞)⁻¹ =
          (ν.mass : ℝ≥0∞) ^ k := by
        rw [mul_assoc, ENNReal.mul_inv_cancel hm ENNReal.coe_ne_top, mul_one]
      rw [hc, Measure.conv_smul_left]

private theorem convPow_eq_zero_of_eq_zero (ν : FiniteMeasure ℝ) (hν : ν = 0) {k : ℕ}
    (hk : k ≠ 0) : convPow (ν : Measure ℝ) k = 0 := by
  cases k with
  | zero => exact (hk rfl).elim
  | succ k => simp [hν, convPow_succ]

/-- Zero intensity gives exactly the zero-count law `δ₀`. -/
theorem compoundPoisson_zero :
    compoundPoisson 0 = (⟨Measure.dirac 0, inferInstance⟩ : ProbabilityMeasure ℝ) := by
  apply ProbabilityMeasure.toMeasure_injective
  ext A hA
  rw [compoundPoisson_apply _ hA]
  rw [tsum_eq_single 0]
  · simp [RealWalk.sumLaw_zero, hA]
  · intro k hk
    simp [hk]

/-- Jumps concentrated at zero contribute no displacement, for every
nonnegative intensity `c`, including `c = 0`. -/
theorem compoundPoisson_smul_dirac_zero (c : ℝ≥0) :
    compoundPoisson (⟨c • Measure.dirac 0, inferInstance⟩ : FiniteMeasure ℝ) =
      (⟨Measure.dirac 0, inferInstance⟩ : ProbabilityMeasure ℝ) := by
  let μ : FiniteMeasure ℝ := ⟨c • Measure.dirac 0, inferInstance⟩
  change compoundPoisson μ = _
  by_cases hc : c = 0
  · have hμ : μ = 0 := by
      apply FiniteMeasure.toMeasure_injective
      simp [μ, hc]
    rw [hμ]
    exact compoundPoisson_zero
  apply ProbabilityMeasure.toMeasure_injective
  change (poissonMeasure μ.mass).bind _ = _
  have hμ : μ ≠ 0 := by
    intro h
    have h' := congrArg FiniteMeasure.toMeasure h
    simp [μ, hc] at h'
  have hnorm : (μ.normalize : Measure ℝ) = Measure.dirac 0 := by
    rw [FiniteMeasure.toMeasure_normalize_eq_of_nonzero μ hμ]
    have hmass : μ.mass = c := by simp [μ, FiniteMeasure.mass]
    rw [hmass]
    change (c⁻¹ : ℝ≥0) • (c • Measure.dirac 0) = Measure.dirac 0
    rw [smul_smul]
    simp [hc]
  have hsum : ∀ k, (RealWalk.sumLaw μ.normalize k : Measure ℝ) = Measure.dirac 0 := by
    intro k
    induction k with
    | zero => exact RealWalk.sumLaw_zero _
    | succ k ih => rw [RealWalk.sumLaw_succ, ih, hnorm]; simp
  simp_rw [hsum]
  simp

/-- The normalized Poisson mixture equals the textbook series
`e^{-λ} ∑ ν^{*k}/k!`, with `λ = (ν.mass : ℝ)`. This remains true at zero intensity and
for jumps at zero. -/
theorem coe_compoundPoisson_eq_sum_convPow (ν : FiniteMeasure ℝ) :
    (compoundPoisson ν : Measure ℝ) =
      Measure.sum (fun k : ℕ =>
        ENNReal.ofReal (Real.exp (-(ν.mass : ℝ)) / (k.factorial : ℝ)) •
          convPow (ν : Measure ℝ) k) := by
  ext A hA
  rw [compoundPoisson_apply ν hA, Measure.sum_apply _ hA]
  congr 1
  funext k
  change _ = ENNReal.ofReal (Real.exp (-(ν.mass : ℝ)) / (k.factorial : ℝ)) *
    (convPow (ν : Measure ℝ) k) A
  by_cases hν : ν = 0
  · subst ν
    by_cases hk : k = 0
    · subst k
      simp [RealWalk.sumLaw_zero, convPow_zero]
    · rw [convPow_eq_zero_of_eq_zero 0 rfl hk]
      simp [hk]
  · have hmass := mass_pow_smul_sumLaw ν hν k
    rw [← hmass, Measure.smul_apply]
    simp only [smul_eq_mul, ← mul_assoc]
    congr 1
    rw [show Real.exp (-(ν.mass : ℝ)) * (ν.mass : ℝ) ^ k / (k.factorial : ℝ) =
      (Real.exp (-(ν.mass : ℝ)) / (k.factorial : ℝ)) * (ν.mass : ℝ) ^ k by ring]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]
    simp

end BGW.Probability
