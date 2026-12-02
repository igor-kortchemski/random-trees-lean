/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.BridgeConvergence.Basic
public import BGW.Probability.WeightedBridge.Conditioning
public import BGW.Probability.RandomWalk.Basic
import BGW.Probability.Rounding
public import BGW.Skorokhod.ExitPartition
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import BGW.Probability.BridgeConvergence.TiltedA2Aux
import BGW.Skorokhod.MeasurableMaps
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Tilts, moments, and moving-bridge algebra

Gaussian and discrete endpoint densities, exponential tilts of natural-valued step laws, and the
identification of moving weighted bridges with conditioned independent increments.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace BGW.Probability.BridgeConvergence

open BGW.Skorokhod
open BGW.Probability.WeightedBridge

/-- Density of a centered real Gaussian with variance `v`; the totalized value at `v=0` is unused.
-/
noncomputable def normalDensity (v x : ℝ) : ℝ :=
  Real.exp (-x ^ 2 / (2 * v)) / Real.sqrt (2 * Real.pi * v)

/-- For `σ>0` and `0<a<1`, the prefix RN ratio for `t ↦ σ W_t − lambda*t`,
conditioned to end at zero. -/
noncomputable def gaussianPrefixDensity (σ lambda : ℝ) (a : ℝ≥0)
    (x : D (a : ℝ) ℝ) : ℝ :=
  normalDensity (σ ^ 2 * (1 - (a : ℝ))) (lambda * (1 - (a : ℝ)) - endValue a x) /
    normalDensity (σ ^ 2) lambda

/-- The limiting Gaussian prefix density is measurable. -/
theorem measurable_gaussianPrefixDensity (σ lambda : ℝ) (a : ℝ≥0) :
    Measurable (gaussianPrefixDensity σ lambda a) := by
  have hend : Measurable (endValue a) := measurable_eval _
  unfold gaussianPrefixDensity normalDensity
  apply Measurable.div
  · apply Measurable.div
    · exact Real.measurable_exp.comp
        (((measurable_const.sub hend).pow_const 2).neg.div_const _)
    · exact measurable_const.sqrt
  · exact measurable_const

/-- The sum of `n` iid natural-valued steps with law `ν`; internal finite-product compatibility
helper, subordinate to the integer convolution-power definition below. -/
noncomputable def sumMeasure (ν : PMF ℕ) (n : ℕ) : Measure ℕ :=
  Measure.map (fun x : Fin n → ℕ => ∑ i, x i) (Measure.pi fun _ : Fin n => ν.toMeasure)

/-- The law of `n` integer-pushed iid natural steps, defined by the existing random-walk convolution
power. `RandomWalk.map_sum_pi_eq_intWalk` gives the finite-product characterization. -/
noncomputable def sumMeasureZ (ν : PMF ℕ) (n : ℕ) : Measure ℤ :=
  BGW.Probability.RandomWalk.intWalk
    (Measure.map (fun k : ℕ => (k : ℤ)) ν.toMeasure) n

/-- Square-root Gaussian norming for variance `σ²`; in particular `bulkNorm σ n = σ√n`
for `σ>0`. -/
noncomputable def bulkNorm (σ : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt ((n : ℝ) * σ ^ 2)

/-- Natural-valued step weights taken from a PMF. -/
noncomputable def stepWeights (μ : PMF ℕ) : ℕ → ℝ≥0 :=
  fun k => (μ k).toNNReal

/-- First moment of a natural-valued step law as a real series. Its value is meaningful when
`Summable (fun k : ℕ => (k : ℝ) * (μ k).toReal)`; otherwise the real `tsum` is totalized
to zero.
-/
noncomputable def stepMean (μ : PMF ℕ) : ℝ :=
  ∑' k : ℕ, (k : ℝ) * (μ k).toReal

private theorem integrable_pmf_of_summable {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Countable α] (μ : PMF α) (f : α → ℝ)
    (h : Summable (fun k => (μ k).toReal * ‖f k‖)) : Integrable f μ.toMeasure := by
  have hi := integrable_sum_dirac (x := fun k : α => k) (c := fun k => μ k)
    (fun k => PMF.apply_ne_top μ k) h
  rw [← Measure.sum_smul_dirac μ.toMeasure]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact hi

/-- Identify the totalized first-moment series with the random-walk mean on its intended summable
first-moment domain. -/
theorem stepMean_eq_randomWalkMean_of_summable (μ : PMF ℕ)
    (hμ : Summable (fun k : ℕ => (k : ℝ) * (μ k).toReal)) :
    stepMean μ = BGW.Probability.RandomWalk.mean
      (Measure.map (fun k : ℕ => (k : ℤ)) μ.toMeasure) := by
  have hint : Integrable (fun k : ℕ => (k : ℝ)) μ.toMeasure := by
    apply integrable_pmf_of_summable
    simpa [mul_comm] using hμ
  rw [BGW.Probability.RandomWalk.mean,
    integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
  simp only [Int.cast_natCast]
  rw [μ.integral_eq_tsum _ hint]
  simp only [smul_eq_mul, stepMean]
  apply tsum_congr
  intro k
  rw [mul_comm]

/-- Second moment as a real series. Outside summability of
`fun k : ℕ => (k : ℝ)^2 * (μ k).toReal`, this totalizes to zero. -/
noncomputable def stepSecondMoment (μ : PMF ℕ) : ℝ :=
  ∑' k : ℕ, (k : ℝ) ^ 2 * (μ k).toReal

/-- Variance from the first two totalized moments. This is the probabilistic variance on the
finite-second-moment domain; outside it the displayed difference may be negative. -/
noncomputable def stepVariance (μ : PMF ℕ) : ℝ :=
  stepSecondMoment μ - stepMean μ ^ 2

/-- A symmetric neighborhood on which all real exponential moments converge absolutely. It implies
finite first and second moments and hence protects the totalized moment formulas. -/
def HasExponentialMomentNeighborhood (μ : PMF ℕ) (η : ℝ) : Prop :=
  0 < η ∧ ∀ θ ∈ Set.Icc (-η) η,
    Summable (fun k : ℕ => Real.exp (θ * (k : ℝ)) * (μ k).toReal)

private theorem summable_first_and_second_moments (μ : PMF ℕ) {η : ℝ} (hη : 0 < η)
    (h : Summable (fun k : ℕ => Real.exp (η * (k : ℝ)) * (μ k).toReal)) :
    Summable (fun k : ℕ => (k : ℝ) * (μ k).toReal) ∧
      Summable (fun k : ℕ => (k : ℝ) ^ 2 * (μ k).toReal) := by
  have hη0 : 0 ≤ η⁻¹ := inv_nonneg.mpr hη.le
  have hmass (k : ℕ) : 0 ≤ (μ k).toReal := ENNReal.toReal_nonneg
  have hfirst : Summable (fun k : ℕ => (k : ℝ) * (μ k).toReal) := by
    apply Summable.of_nonneg_of_le (fun k => mul_nonneg (Nat.cast_nonneg k) (hmass k))
      (fun k => ?_) (by simpa [mul_assoc] using h.mul_left η⁻¹)
    have hk : η * (k : ℝ) ≤ Real.exp (η * (k : ℝ)) := by
      linarith [Real.add_one_le_exp (η * (k : ℝ))]
    calc
      (k : ℝ) * (μ k).toReal = η⁻¹ * (η * (k : ℝ)) * (μ k).toReal := by
        field_simp
      _ ≤ η⁻¹ * Real.exp (η * (k : ℝ)) * (μ k).toReal := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk hη0) (hmass k)
      _ = η⁻¹ * (Real.exp (η * (k : ℝ)) * (μ k).toReal) := by ring
  have hsecond : Summable (fun k : ℕ => (k : ℝ) ^ 2 * (μ k).toReal) := by
    apply Summable.of_nonneg_of_le (fun k => mul_nonneg (sq_nonneg _) (hmass k))
      (fun k => ?_) (by simpa [mul_assoc] using h.mul_left (2 * η⁻¹ ^ 2))
    have hk := Real.quadratic_le_exp_of_nonneg
      (mul_nonneg hη.le (Nat.cast_nonneg k : 0 ≤ (k : ℝ)))
    have hk2 : (η * (k : ℝ)) ^ 2 ≤ 2 * Real.exp (η * (k : ℝ)) := by
      nlinarith
    calc
      (k : ℝ) ^ 2 * (μ k).toReal =
          η⁻¹ ^ 2 * (η * (k : ℝ)) ^ 2 * (μ k).toReal := by
        field_simp
      _ ≤ η⁻¹ ^ 2 * (2 * Real.exp (η * (k : ℝ))) * (μ k).toReal := by
        have hs : 0 ≤ η⁻¹ ^ 2 := sq_nonneg _
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk2 hs) (hmass k)
      _ = (2 * η⁻¹ ^ 2) * (Real.exp (η * (k : ℝ)) * (μ k).toReal) := by ring
  exact ⟨hfirst, hsecond⟩

/-- The exponential-moment neighborhood identifies `stepMean` with `RandomWalk.mean` on the
integer-pushed law. -/
theorem stepMean_eq_randomWalkMean (μ : PMF ℕ)
    (hμexp : ∃ η : ℝ, HasExponentialMomentNeighborhood μ η) :
    stepMean μ = BGW.Probability.RandomWalk.mean
      (Measure.map (fun k : ℕ => (k : ℤ)) μ.toMeasure) := by
  obtain ⟨η, hη, hμ⟩ := hμexp
  exact stepMean_eq_randomWalkMean_of_summable μ
    (summable_first_and_second_moments μ hη (hμ η ⟨by linarith, le_rfl⟩)).1

private theorem integral_centered_natCast_sq (μ : PMF ℕ) (c : ℝ)
    (hint1 : Integrable (fun k : ℕ => (k : ℝ)) μ.toMeasure)
    (hint2 : Integrable (fun k : ℕ => (k : ℝ) ^ 2) μ.toMeasure) :
    (∫ k : ℕ, ((k : ℝ) - c) ^ 2 ∂μ.toMeasure) =
      stepSecondMoment μ - 2 * c * stepMean μ + c ^ 2 := by
  have hi1 : (∫ k : ℕ, (k : ℝ) ∂μ.toMeasure) = stepMean μ := by
    rw [μ.integral_eq_tsum _ hint1]
    unfold stepMean
    apply tsum_congr
    intro k
    simp only [smul_eq_mul]
    rw [mul_comm]
  have hi2 : (∫ k : ℕ, (k : ℝ) ^ 2 ∂μ.toMeasure) = stepSecondMoment μ := by
    rw [μ.integral_eq_tsum _ hint2]
    unfold stepSecondMoment
    apply tsum_congr
    intro k
    simp only [smul_eq_mul]
    rw [mul_comm]
  have hlin : Integrable (fun k : ℕ => 2 * c * (k : ℝ)) μ.toMeasure := by
    simpa only [smul_eq_mul] using hint1.const_mul (2 * c)
  have hsub : Integrable (fun k : ℕ => (k : ℝ) ^ 2 - 2 * c * (k : ℝ)) μ.toMeasure :=
    hint2.sub hlin
  have hconst : Integrable (fun _ : ℕ => c ^ 2) μ.toMeasure := integrable_const _
  rw [show (fun k : ℕ => ((k : ℝ) - c) ^ 2) =
      (fun k : ℕ => ((k : ℝ) ^ 2 - 2 * c * (k : ℝ)) + c ^ 2) by
    funext k
    ring]
  calc
    (∫ k : ℕ, ((k : ℝ) ^ 2 - 2 * c * (k : ℝ)) + c ^ 2 ∂μ.toMeasure) =
        (∫ k : ℕ, (k : ℝ) ^ 2 - 2 * c * (k : ℝ) ∂μ.toMeasure) +
          ∫ _ : ℕ, c ^ 2 ∂μ.toMeasure :=
      integral_add hsub hconst
    _ = ((∫ k : ℕ, (k : ℝ) ^ 2 ∂μ.toMeasure) -
          ∫ k : ℕ, 2 * c * (k : ℝ) ∂μ.toMeasure) + ∫ _ : ℕ, c ^ 2 ∂μ.toMeasure := by
      rw [integral_sub hint2 hlin]
    _ = stepSecondMoment μ - 2 * c * stepMean μ + c ^ 2 := by
      rw [integral_const_mul, integral_const, hi1, hi2]
      simp [measureReal_def]

/-- The exponential-moment neighborhood identifies `stepVariance` with `RandomWalk.variance` on the
integer-pushed law. -/
theorem stepVariance_eq_randomWalkVariance (μ : PMF ℕ)
    (hμexp : ∃ η : ℝ, HasExponentialMomentNeighborhood μ η) :
    stepVariance μ = BGW.Probability.RandomWalk.variance
      (Measure.map (fun k : ℕ => (k : ℤ)) μ.toMeasure) := by
  obtain ⟨η, hη, hμ⟩ := hμexp
  have hs := summable_first_and_second_moments μ hη (hμ η ⟨by linarith, le_rfl⟩)
  have hint1 : Integrable (fun k : ℕ => (k : ℝ)) μ.toMeasure := by
    apply integrable_pmf_of_summable
    simpa [mul_comm] using hs.1
  have hint2 : Integrable (fun k : ℕ => (k : ℝ) ^ 2) μ.toMeasure := by
    apply integrable_pmf_of_summable
    simpa [mul_comm] using hs.2
  have hm := stepMean_eq_randomWalkMean μ ⟨η, hη, hμ⟩
  rw [BGW.Probability.RandomWalk.variance, ← hm,
    integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
  simp only [Int.cast_natCast]
  rw [integral_centered_natCast_sq μ (stepMean μ) hint1 hint2]
  unfold stepVariance
  ring

/-- Unnormalized exponential tilt of fixed natural-valued weights. -/
noncomputable def exponentialWeights (μ : PMF ℕ) (θ : ℝ) : ℕ → ℝ≥0 :=
  WeightedBridge.tilt (stepWeights μ) 1 ⟨Real.exp θ, Real.exp_nonneg θ⟩

/-- Under absolute convergence the tilted weights have nonzero total mass. -/
theorem exponentialWeights_totalMass_ne_zero (μ : PMF ℕ) (θ : ℝ)
    (hθ : Summable (fun k : ℕ => Real.exp (θ * (k : ℝ)) * (μ k).toReal)) :
    WeightedBridge.stepTotalMass (exponentialWeights μ θ) ≠ 0 := by
  have _hθ := hθ
  obtain ⟨k, hk⟩ : ∃ k, μ k ≠ 0 := by
    by_contra h
    push Not at h
    have hone := μ.tsum_coe
    simp [h] at hone
  intro hzero
  rw [WeightedBridge.stepTotalMass, ENNReal.tsum_eq_zero] at hzero
  have hk0 := hzero k
  simp [exponentialWeights, WeightedBridge.tilt, stepWeights] at hk0
  rcases hk0 with hpow | hmass
  · have hexp : (⟨Real.exp θ, Real.exp_nonneg θ⟩ : ℝ≥0) ≠ 0 := by
      intro h
      have hreal : Real.exp θ = 0 := congrArg Subtype.val h
      exact Real.exp_ne_zero θ hreal
    exact (pow_ne_zero k hexp) hpow
  · rcases (ENNReal.toNNReal_eq_zero_iff (μ k)).mp hmass with h | h
    · exact hk h
    · exact (PMF.apply_ne_top μ k h).elim

/-- Under absolute convergence the tilted weights have finite total mass. -/
theorem exponentialWeights_totalMass_ne_top (μ : PMF ℕ) (θ : ℝ)
    (hθ : Summable (fun k : ℕ => Real.exp (θ * (k : ℝ)) * (μ k).toReal)) :
    WeightedBridge.stepTotalMass (exponentialWeights μ θ) ≠ ⊤ := by
  apply ENNReal.tsum_coe_ne_top_iff_summable.mpr
  apply NNReal.summable_coe.mp
  apply hθ.congr
  intro k
  simp only [exponentialWeights, WeightedBridge.tilt, one_mul, NNReal.coe_mul]
  rw [mul_comm θ, Real.exp_nat_mul]
  rfl

/-- Normalized exponentially tilted step law. -/
noncomputable def tiltedStepLaw (μ : PMF ℕ) (θ : ℝ)
    (hθ : Summable (fun k : ℕ => Real.exp (θ * (k : ℝ)) * (μ k).toReal)) : PMF ℕ :=
  WeightedBridge.normalizedStepLaw (exponentialWeights μ θ)
    (exponentialWeights_totalMass_ne_zero μ θ hθ)
    (exponentialWeights_totalMass_ne_top μ θ hθ)

/-- The row of tilted iid step laws used by the triangular array. -/
noncomputable def movingStepLaw (μ : PMF ℕ) (θ : ℕ → ℝ)
    (hθ : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal)) :
    ℕ → PMF ℕ :=
  fun n => tiltedStepLaw μ (θ n) (hθ n)

/-- Zero tilt returns the original law. -/
theorem tiltedStepLaw_zero (μ : PMF ℕ)
    (h0 : Summable (fun k : ℕ => Real.exp (0 * (k : ℝ)) * (μ k).toReal)) :
    tiltedStepLaw μ 0 h0 = μ := by
  have hwNN (j : ℕ) : exponentialWeights μ 0 j = (μ j).toNNReal := by
    unfold exponentialWeights WeightedBridge.tilt
    have hexp : (⟨Real.exp 0, Real.exp_nonneg 0⟩ : ℝ≥0) = 1 := by
      ext
      simp
    rw [hexp]
    simp [stepWeights]
    calc
      (1 : ℝ≥0) ^ j * (μ j).toNNReal = 1 * (μ j).toNNReal := by rw [one_pow]
      _ = (μ j).toNNReal := one_mul _
  have hw (j : ℕ) : (exponentialWeights μ 0 j : ℝ≥0∞) = μ j := by
    rw [hwNN, ENNReal.coe_toNNReal (PMF.apply_ne_top μ j)]
  have hmass : WeightedBridge.stepTotalMass (exponentialWeights μ 0) = 1 := by
    rw [WeightedBridge.stepTotalMass]
    simp_rw [hw]
    exact μ.tsum_coe
  apply PMF.ext
  intro k
  rw [tiltedStepLaw, WeightedBridge.normalizedStepLaw_apply, hmass, div_one, hw]

/-- Extend a finite natural-valued increment vector by zero. -/
def extendIncrements {n : ℕ} (x : Fin n → ℕ) : ℕ → ℕ :=
  fun i => if hi : i < n then x ⟨i, hi⟩ else 0

/-- The continuous linear path `t ↦ c t` on the unit interval. -/
noncomputable def linearPath (c : ℝ) : D 1 ℝ :=
  BGW.Skorokhod.ofContinuous
    ⟨fun t => c * (t : ℝ), by fun_prop⟩

/-- Subtract a continuous linear drift from a càdlàg path. -/
noncomputable def driftPath (c : ℝ) (x : D 1 ℝ) : D 1 ℝ :=
  ⟨fun t => x t - linearPath c t, (BGW.Skorokhod.isCadlag x).sub
    (BGW.Skorokhod.isCadlag (linearPath c))⟩

/-- The moving endpoint-centered cadlag path `(S_{⌊nt⌋}-m t)/B`. This shared adapter
signature does not contribute to the FCLT proof estimate. -/
noncomputable def movingWalkPath (m : ℕ) (B : ℝ) (n : ℕ) (ω : ℕ → ℕ) : D 1 ℝ :=
  driftPath ((m : ℝ) / B)
    (BGW.Skorokhod.realStepPath 1 n B (fun i => (ω i : ℝ)))

/-- Unconditioned law of the moving endpoint-centered path in row `n`. -/
noncomputable def movingWalkLaw (ν : ℕ → PMF ℕ) (m : ℕ → ℕ) (B : ℕ → ℝ)
    (n : ℕ) :
    ProbabilityMeasure (D 1 ℝ) :=
  (natIidLaw (ν n)).map (movingWalkPath (m n) (B n) n)

/-- Actual rescaled A2 weighted-bridge law on `D 1 ℝ`. It depends only on `(μ,m,B,n,hpos)`,
not on any tilt sequence `θ`. -/
noncomputable def movingBridgeLaw (μ : PMF ℕ) (m : ℕ → ℕ) (B : ℕ → ℝ)
    (n : ℕ) (hpos : 0 < WeightedBridge.normalizer (stepWeights μ) n (m n)) :
    ProbabilityMeasure (D 1 ℝ) :=
  let _ : MeasurableSpace (WeightedBridge.Bridge n (m n)) := ⊤
  ⟨(WeightedBridge.law (stepWeights μ) n (m n) hpos).toMeasure.map
    (fun p => movingWalkPath (m n) (B n) n (extendIncrements p.val)), inferInstance⟩

/-- The discrete RN ratio on a strict prefix. The residual integer endpoint includes both the
continuous path term and the deterministic endpoint-induced drift `m_n a`. -/
noncomputable def movingPrefixDensity (ν : ℕ → PMF ℕ) (m : ℕ → ℕ) (B : ℕ → ℝ)
    (n : ℕ) (a : ℝ≥0) (x : D (a : ℝ) ℝ) : ℝ :=
  (sumMeasureZ (ν n) (n - ⌊(a : ℝ) * n⌋₊)
    {(m n : ℤ) - round (endValue a x * B n + (m n : ℝ) * (a : ℝ))}).toReal /
    (sumMeasureZ (ν n) n {(m n : ℤ)}).toReal

/-- The residual/full endpoint ratio is measurable on every prefix path space. -/
theorem measurable_movingPrefixDensity (ν : ℕ → PMF ℕ) (m : ℕ → ℕ) (B : ℕ → ℝ)
    (n : ℕ) (a : ℝ≥0) : Measurable (movingPrefixDensity ν m B n a) := by
  apply Measurable.div
  · apply (measurable_of_countable
      (fun z : ℤ => (sumMeasureZ (ν n) (n - ⌊(a : ℝ) * n⌋₊) {z}).toReal)).comp
    apply measurable_const.sub
    apply BGW.Probability.measurable_round.comp
    exact ((measurable_eval (E := ℝ) _).mul_const _).add_const _
  · exact measurable_const

/-- A2 identifies the θ-independent rescaled bridge with the actual tilted iid law conditioned on
its sum. -/
theorem movingBridgeLaw_eq_conditionedIid (μ : PMF ℕ) (θ : ℕ → ℝ) (m : ℕ → ℕ)
    (B : ℕ → ℝ)
    (hθsum : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal))
    (n : ℕ) (hpos : 0 < WeightedBridge.normalizer (stepWeights μ) n (m n)) :
    (movingBridgeLaw μ m B n hpos : Measure (D 1 ℝ)) =
      Measure.map (fun p : Fin n → ℕ => movingWalkPath (m n) (B n) n (extendIncrements p))
        (WeightedBridge.conditionedIidMeasure (exponentialWeights μ (θ n))
          (exponentialWeights_totalMass_ne_zero μ (θ n) (hθsum n))
          (exponentialWeights_totalMass_ne_top μ (θ n) (hθsum n)) n (m n)) := by
  let _ : MeasurableSpace (WeightedBridge.Bridge n (m n)) := ⊤
  let f : (Fin n → ℕ) → D 1 ℝ :=
    fun p => movingWalkPath (m n) (B n) n (extendIncrements p)
  change (WeightedBridge.law (stepWeights μ) n (m n) hpos).toMeasure.map
    (fun p => f p.val) = Measure.map f _
  calc
    (WeightedBridge.law (stepWeights μ) n (m n) hpos).toMeasure.map
        (fun p => f p.val) =
        (((WeightedBridge.law (stepWeights μ) n (m n) hpos).map
          (fun p : WeightedBridge.Bridge n (m n) => p.val)).toMeasure).map f := by
      rw [← PMF.toMeasure_map _ _ (measurable_of_countable _),
        Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
      rfl
    _ = Measure.map f _ := by
      rw [WeightedBridge.map_val_law_toMeasure_eq_conditionedIidMeasure_tilt
        (stepWeights μ) (by simp) (Real.exp_pos (θ n))
        (exponentialWeights_totalMass_ne_zero μ (θ n) (hθsum n))
        (exponentialWeights_totalMass_ne_top μ (θ n) (hθsum n)) n (m n) hpos]
      rfl


private noncomputable def a2SplitJoin {k r n : ℕ} (hkr : k + r = n)
    (u : Fin k → ℕ) (v : Fin r → ℕ) : Fin n → ℕ :=
  fun i => Fin.append u v (Fin.cast hkr.symm i)

private def a2SplitLeft {k r n : ℕ} (hkr : k + r = n) (p : Fin n → ℕ) : Fin k → ℕ :=
  fun i => p (Fin.cast hkr (Fin.castAdd r i))

private def a2SplitRight {k r n : ℕ} (hkr : k + r = n) (p : Fin n → ℕ) : Fin r → ℕ :=
  fun j => p (Fin.cast hkr (Fin.natAdd k j))

private theorem a2SplitJoin_split {k r n : ℕ} (hkr : k + r = n) (p : Fin n → ℕ) :
    a2SplitJoin hkr (a2SplitLeft hkr p) (a2SplitRight hkr p) = p := by
  funext i
  let j : Fin (k + r) := Fin.cast hkr.symm i
  have hi : i = Fin.cast hkr j := by simp [j]
  rw [hi]
  induction j using Fin.addCases with
  | left l => simp [a2SplitJoin, a2SplitLeft]
  | right l => simp [a2SplitJoin, a2SplitRight]

private theorem sum_a2SplitJoin {k r n : ℕ} (hkr : k + r = n)
    (u : Fin k → ℕ) (v : Fin r → ℕ) :
    (∑ i, a2SplitJoin hkr u v i) = (∑ i, u i) + ∑ j, v j := by
  change (∑ i : Fin n, Fin.append u v (Fin.cast hkr.symm i)) = _
  calc
    (∑ i : Fin n, Fin.append u v (Fin.cast hkr.symm i)) =
        ∑ j : Fin (k + r), Fin.append u v j :=
      Fintype.sum_equiv (finCongr hkr.symm) _ _ (fun _ => rfl)
    _ = (∑ i, u i) + ∑ j, v j := by simp [Fin.sum_univ_add]

private noncomputable def a2SplitEquiv {k r n : ℕ} (hkr : k + r = n) :
    (Fin n → ℕ) ≃ᵐ (Fin k → ℕ) × (Fin r → ℕ) where
  toFun p := (a2SplitLeft hkr p, a2SplitRight hkr p)
  invFun z := a2SplitJoin hkr z.1 z.2
  left_inv := a2SplitJoin_split hkr
  right_inv z := by
    apply Prod.ext <;> funext i <;>
      simp [a2SplitLeft, a2SplitRight, a2SplitJoin]
  measurable_toFun := measurable_of_countable _
  measurable_invFun := measurable_of_countable _

private theorem a2SplitEquiv_apply {k r n : ℕ} (hkr : k + r = n) (p : Fin n → ℕ) :
    a2SplitEquiv hkr p = (a2SplitLeft hkr p, a2SplitRight hkr p) := rfl

private theorem map_a2SplitEquiv {k r n : ℕ} (hkr : k + r = n) (ν : PMF ℕ) :
    Measure.map (a2SplitEquiv hkr) (Measure.pi fun _ : Fin n => ν.toMeasure) =
      (Measure.pi fun _ : Fin k => ν.toMeasure).prod
        (Measure.pi fun _ : Fin r => ν.toMeasure) := by
  apply Measure.ext_of_singleton
  intro z
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton z)]
  have hpre : a2SplitEquiv hkr ⁻¹' {z} = {a2SplitJoin hkr z.1 z.2} := by
    ext p
    change a2SplitEquiv hkr p = z ↔ p = a2SplitJoin hkr z.1 z.2
    constructor
    · intro h
      rw [← h]
      exact (a2SplitJoin_split hkr p).symm
    · intro h
      rw [h]
      exact (a2SplitEquiv hkr).apply_symm_apply z
  rw [hpre]
  have hz : ({z} : Set ((Fin k → ℕ) × (Fin r → ℕ))) = {z.1} ×ˢ {z.2} := by
    ext p
    simp
  rw [hz, Measure.prod_prod, Measure.pi_singleton, Measure.pi_singleton]
  calc
    (∏ i : Fin n, ν.toMeasure {Fin.append z.1 z.2 (Fin.cast hkr.symm i)}) =
        ∏ j : Fin (k + r), ν.toMeasure {Fin.append z.1 z.2 j} :=
      Fintype.prod_equiv (finCongr hkr.symm) _ _ (fun _ => rfl)
    _ = _ := by simp [Fin.prod_univ_add]

private theorem sumMeasureZ_eq_map_sum (ν : PMF ℕ) (n : ℕ) :
    sumMeasureZ ν n = Measure.map (fun x : Fin n → ℕ => ∑ i, (x i : ℤ))
      (Measure.pi fun _ : Fin n => ν.toMeasure) := by
  have hpi : Measure.map (fun (x : Fin n → ℕ) (i : Fin n) => (x i : ℤ))
      (Measure.pi fun _ : Fin n => ν.toMeasure) =
      Measure.pi (fun _ : Fin n => Measure.map (fun k : ℕ => (k : ℤ)) ν.toMeasure) :=
    (measurePreserving_pi (fun _ : Fin n => ν.toMeasure)
      (fun _ : Fin n => Measure.map (fun k : ℕ => (k : ℤ)) ν.toMeasure)
      (fun _ => ⟨measurable_of_countable _, rfl⟩)).map_eq
  rw [sumMeasureZ, ← BGW.Probability.RandomWalk.map_sum_pi_eq_intWalk, ← hpi,
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  rfl

private theorem natIidLaw_map_prefix (ν : PMF ℕ) (n : ℕ) :
    Measure.map (fun (ω : ℕ → ℕ) (i : Fin n) => ω (i : ℕ))
      (natIidLaw ν : Measure (ℕ → ℕ)) =
      Measure.pi (fun _ : Fin n => ν.toMeasure) := by
  change Measure.map (fun (ω : ℕ → ℕ) (i : Fin n) => ω (i : ℕ))
    (Measure.infinitePi (fun _ : ℕ => ν.toMeasure)) = _
  rw [Measure.map_infinitePi_infinitePi_of_inj (f := fun i : Fin n => (i : ℕ))
    Fin.val_injective, Measure.infinitePi_eq_pi]

private noncomputable def a2PrefixPath (m : ℕ) (B : ℝ) (n : ℕ) {a : ℝ≥0} (ha : a ≤ 1)
    (p : Fin n → ℕ) : D (a : ℝ) ℝ :=
  BGW.Skorokhod.restrict (E := ℝ) (show (a : ℝ) ≤ 1 by exact_mod_cast ha)
    (movingWalkPath m B n (extendIncrements p))

private noncomputable def a2PrefixFromLeft {k r n : ℕ} (hkr : k + r = n)
    (m : ℕ) (B : ℝ) {a : ℝ≥0} (ha : a ≤ 1) (u : Fin k → ℕ) : D (a : ℝ) ℝ :=
  a2PrefixPath m B n ha (a2SplitJoin hkr u (fun _ => 0))

private noncomputable def a2PrefixEndpoint (m : ℕ) (B : ℝ) (a : ℝ≥0)
    (x : D (a : ℝ) ℝ) : ℤ :=
  round (endValue a x * B + (m : ℝ) * (a : ℝ))

private noncomputable def a2ResidualEndpoint (m : ℕ) (B : ℝ) (a : ℝ≥0)
    (x : D (a : ℝ) ℝ) : ℤ :=
  (m : ℤ) - a2PrefixEndpoint m B a x

private theorem measurable_a2PrefixEndpoint (m : ℕ) (B : ℝ) (a : ℝ≥0) :
    Measurable (a2PrefixEndpoint m B a) := by
  apply BGW.Probability.measurable_round.comp
  exact ((measurable_eval (E := ℝ) _).mul_const _).add_const _

private theorem measurable_a2ResidualEndpoint (m : ℕ) (B : ℝ) (a : ℝ≥0) :
    Measurable (a2ResidualEndpoint m B a) := by
  apply measurable_const.sub
  apply BGW.Probability.measurable_round.comp
  exact ((measurable_eval (E := ℝ) _).mul_const _).add_const _

private theorem a2SplitJoin_left {k r n : ℕ} (hkr : k + r = n)
    (u : Fin k → ℕ) (v : Fin r → ℕ) (i : Fin k) :
    a2SplitJoin hkr u v (Fin.cast hkr (Fin.castAdd r i)) = u i := by
  simp [a2SplitJoin]

private theorem a2SplitJoin_right {k r n : ℕ} (hkr : k + r = n)
    (u : Fin k → ℕ) (v : Fin r → ℕ) (j : Fin r) :
    a2SplitJoin hkr u v (Fin.cast hkr (Fin.natAdd k j)) = v j := by
  simp [a2SplitJoin]

private theorem a2SplitLeft_join {k r n : ℕ} (hkr : k + r = n)
    (u : Fin k → ℕ) (v : Fin r → ℕ) : a2SplitLeft hkr (a2SplitJoin hkr u v) = u := by
  funext i
  exact a2SplitJoin_left hkr u v i

private theorem extendIncrements_a2SplitJoin_left {k r n : ℕ} (hkr : k + r = n)
    (u : Fin k → ℕ) (v : Fin r → ℕ) (i : Fin k) :
    extendIncrements (a2SplitJoin hkr u v) (i : ℕ) = u i := by
  have hin : (i : ℕ) < n := by omega
  simp only [extendIncrements, hin, ↓reduceDIte]
  have heq : (⟨(i : ℕ), hin⟩ : Fin n) = Fin.cast hkr (Fin.castAdd r i) := rfl
  rw [heq, a2SplitJoin_left]

private theorem a2PrefixPath_congr (m : ℕ) (B : ℝ) (n : ℕ) {a : ℝ≥0} (ha : a ≤ 1)
    {k r : ℕ} (hkr : k + r = n) (hk : k = ⌊(a : ℝ) * n⌋₊) {p q : Fin n → ℕ}
    (hpq : a2SplitLeft hkr p = a2SplitLeft hkr q) :
    a2PrefixPath m B n ha p = a2PrefixPath m B n ha q := by
  have hkn : k ≤ n := by omega
  ext t
  have ht : ⌊(n : ℝ) * (t : ℝ)⌋₊ ≤ k := by
    rw [hk]
    apply Nat.floor_mono
    calc
      (n : ℝ) * (t : ℝ) ≤ (n : ℝ) * (a : ℝ) := by
        have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
        gcongr
        exact t.property.2
      _ = (a : ℝ) * n := by ring
  have hsum : BGW.Probability.RealWalk.partialSum
      (fun i => (extendIncrements p i : ℝ)) ⌊(n : ℝ) * (t : ℝ)⌋₊ =
      BGW.Probability.RealWalk.partialSum
        (fun i => (extendIncrements q i : ℝ)) ⌊(n : ℝ) * (t : ℝ)⌋₊ := by
    unfold BGW.Probability.RealWalk.partialSum
    apply Finset.sum_congr rfl
    intro i hi
    have hit : i < ⌊(n : ℝ) * (t : ℝ)⌋₊ := Finset.mem_range.mp hi
    have hik : i < k := hit.trans_le ht
    have hin : i < n := hik.trans_le hkn
    have heq := congrFun hpq ⟨i, hik⟩
    simp only [a2SplitLeft] at heq
    simp only [extendIncrements, hin, ↓reduceDIte]
    exact congrArg (fun z : ℕ => (z : ℝ)) heq
  change BGW.Probability.RealWalk.partialSum
      (fun i => (extendIncrements p i : ℝ)) ⌊(n : ℝ) * (t : ℝ)⌋₊ / B -
      (m / B) * (t : ℝ) = BGW.Probability.RealWalk.partialSum
        (fun i => (extendIncrements q i : ℝ)) ⌊(n : ℝ) * (t : ℝ)⌋₊ / B -
        (m / B) * (t : ℝ)
  rw [hsum]

private theorem a2PrefixPath_split {k r n : ℕ} (hkr : k + r = n)
    (m : ℕ) (B : ℝ) {a : ℝ≥0} (ha : a ≤ 1) (hk : k = ⌊(a : ℝ) * n⌋₊)
    (p : Fin n → ℕ) :
    a2PrefixPath m B n ha p = a2PrefixFromLeft hkr m B ha (a2SplitLeft hkr p) := by
  rw [← a2SplitJoin_split hkr p]
  apply a2PrefixPath_congr _ _ _ _ hkr hk
  exact (a2SplitLeft_join hkr _ _).symm

private theorem partialSum_a2SplitJoin {k r n : ℕ} (hkr : k + r = n)
    (u : Fin k → ℕ) (v : Fin r → ℕ) :
    BGW.Probability.RealWalk.partialSum
      (fun i => (extendIncrements (a2SplitJoin hkr u v) i : ℝ)) k = ∑ i, (u i : ℝ) := by
  unfold BGW.Probability.RealWalk.partialSum
  rw [← Fin.sum_univ_eq_sum_range
    (fun i => (extendIncrements (a2SplitJoin hkr u v) i : ℝ)) k]
  apply Finset.sum_congr rfl
  intro i _
  rw [extendIncrements_a2SplitJoin_left]

private theorem endValue_a2PrefixFromLeft {k r n : ℕ} (hkr : k + r = n)
    (m : ℕ) (B : ℝ) {a : ℝ≥0} (ha : a ≤ 1) (hk : k = ⌊(a : ℝ) * n⌋₊)
    (hB : B ≠ 0) (u : Fin k → ℕ) :
    endValue a (a2PrefixFromLeft hkr m B ha u) * B + (m : ℝ) * (a : ℝ) =
      (∑ i, u i : ℕ) := by
  have htime : ⌊(n : ℝ) * (a : ℝ)⌋₊ = k := by simpa [mul_comm] using hk.symm
  change (BGW.Probability.RealWalk.partialSum
      (fun i => (extendIncrements (a2SplitJoin hkr u (fun _ => 0)) i : ℝ))
      ⌊(n : ℝ) * (a : ℝ)⌋₊ / B - (m / B) * (a : ℝ)) * B + (m : ℝ) * (a : ℝ) = _
  rw [htime, partialSum_a2SplitJoin]
  field_simp [hB]
  push_cast
  ring

private theorem prefixEndpoint_a2PrefixFromLeft {k r n : ℕ} (hkr : k + r = n)
    (m : ℕ) (B : ℝ) {a : ℝ≥0} (ha : a ≤ 1) (hk : k = ⌊(a : ℝ) * n⌋₊)
    (hB : B ≠ 0) (u : Fin k → ℕ) :
    a2PrefixEndpoint m B a (a2PrefixFromLeft hkr m B ha u) = ∑ i, (u i : ℤ) := by
  unfold a2PrefixEndpoint
  rw [endValue_a2PrefixFromLeft hkr m B ha hk hB u, round_natCast]
  push_cast
  rfl

private theorem residualEndpoint_a2PrefixFromLeft {k r n : ℕ} (hkr : k + r = n)
    (m : ℕ) (B : ℝ) {a : ℝ≥0} (ha : a ≤ 1) (hk : k = ⌊(a : ℝ) * n⌋₊)
    (hB : B ≠ 0) (u : Fin k → ℕ) :
    a2ResidualEndpoint m B a (a2PrefixFromLeft hkr m B ha u) + ∑ i, (u i : ℤ) =
      (m : ℤ) := by
  unfold a2ResidualEndpoint a2PrefixEndpoint
  rw [endValue_a2PrefixFromLeft hkr m B ha hk hB u, round_natCast]
  push_cast
  ring

private theorem total_event_a2SplitJoin {k r n : ℕ} (hkr : k + r = n)
    (m : ℕ) (B : ℝ) {a : ℝ≥0} (ha : a ≤ 1) (hk : k = ⌊(a : ℝ) * n⌋₊)
    (hB : B ≠ 0) (u : Fin k → ℕ) (v : Fin r → ℕ) :
    (a2PrefixEndpoint m B a (a2PrefixFromLeft hkr m B ha u) + ∑ j, (v j : ℤ) =
      (m : ℤ)) ↔ (∑ i, a2SplitJoin hkr u v i) = (m : ℕ) := by
  have hq := prefixEndpoint_a2PrefixFromLeft hkr m B ha hk hB u
  have hs : ((∑ i, a2SplitJoin hkr u v i : ℕ) : ℤ) =
      (∑ i, (u i : ℤ)) + ∑ j, (v j : ℤ) := by
    exact_mod_cast sum_a2SplitJoin hkr u v
  constructor
  · intro h
    have hz : ((∑ i, a2SplitJoin hkr u v i : ℕ) : ℤ) = (m : ℤ) := by
      rw [hs]
      linarith [hq, h]
    exact_mod_cast hz
  · intro h
    have hz : ((∑ i, a2SplitJoin hkr u v i : ℕ) : ℤ) = (m : ℤ) := by
      exact_mod_cast h
    rw [hs] at hz
    linarith [hq, hz]


private theorem movingWalkPath_eq_extend_prefix (m : ℕ) (B : ℝ) (n : ℕ) (ω : ℕ → ℕ) :
    movingWalkPath m B n ω = movingWalkPath m B n
      (extendIncrements (fun i : Fin n => ω (i : ℕ))) := by
  ext t
  have ht : ⌊(n : ℝ) * (t : ℝ)⌋₊ ≤ n := by
    apply Nat.floor_le_of_le
    have ht1 : (t : ℝ) ≤ 1 := t.property.2
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have hsum : BGW.Probability.RealWalk.partialSum (fun i => (ω i : ℝ))
      ⌊(n : ℝ) * (t : ℝ)⌋₊ = BGW.Probability.RealWalk.partialSum
      (fun i => (extendIncrements (fun j : Fin n => ω (j : ℕ)) i : ℝ))
      ⌊(n : ℝ) * (t : ℝ)⌋₊ := by
    unfold BGW.Probability.RealWalk.partialSum
    apply Finset.sum_congr rfl
    intro i hi
    have hit : i < ⌊(n : ℝ) * (t : ℝ)⌋₊ := Finset.mem_range.mp hi
    have hin : i < n := hit.trans_le ht
    simp [extendIncrements, hin]
  change BGW.Probability.RealWalk.partialSum (fun i => (ω i : ℝ))
      ⌊(n : ℝ) * (t : ℝ)⌋₊ / B - (m / B) * (t : ℝ) =
    BGW.Probability.RealWalk.partialSum
      (fun i => (extendIncrements (fun j : Fin n => ω (j : ℕ)) i : ℝ))
      ⌊(n : ℝ) * (t : ℝ)⌋₊ / B - (m / B) * (t : ℝ)
  rw [hsum]

private theorem measurable_movingWalkPath (m : ℕ) (B : ℝ) (n : ℕ) :
    Measurable (movingWalkPath m B n) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (movingWalkPath m B n)
      (inferInstance : MeasurableSpace (D 1 ℝ)) ≤ _
  rw [measurableSpace_eq_iSup_comap_eval (T := 1) (E := ℝ) (S := Set.univ)
    dense_univ zero_le_one (Set.mem_univ _)]
  simp only [MeasurableSpace.comap_iSup, iSup_le_iff, MeasurableSpace.comap_comp,
    Function.comp_def]
  intro t _
  have heval : Measurable (fun ω : ℕ → ℕ => movingWalkPath m B n ω t) := by
    change Measurable (fun ω : ℕ → ℕ =>
      (∑ i ∈ Finset.range ⌊(n : ℝ) * (t : ℝ)⌋₊, (ω i : ℝ)) / B -
        (m / B) * (t : ℝ))
    fun_prop
  exact heval.comap_le

/-- Actual discrete prefix measure is absolutely continuous with respect to its moving unconditioned
walk, with density `movingPrefixDensity`. The residual endpoint `m_n − round(…)` makes this a
probability `withDensity` identity, not merely a formal ratio. -/
theorem movingBridgeLaw_prefix_withDensity_of_ne_zero (μ : PMF ℕ) (θ : ℕ → ℝ) (m : ℕ → ℕ)
    (hθsum : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal))
    (B : ℕ → ℝ) {a : ℝ≥0} (ha : a ∈ Ioo (0 : ℝ≥0) 1)
    (n : ℕ) (hpos : 0 < WeightedBridge.normalizer (stepWeights μ) n (m n))
    (hB : B n ≠ 0) :
    ((prefixLaw (movingBridgeLaw μ m B n hpos) a ha.2.le :
      ProbabilityMeasure (D (a : ℝ) ℝ)) : Measure (D (a : ℝ) ℝ)) =
      ((prefixLaw (movingWalkLaw (movingStepLaw μ θ hθsum) m B n) a ha.2.le :
        ProbabilityMeasure (D (a : ℝ) ℝ)) : Measure (D (a : ℝ) ℝ)).withDensity
        (fun x => ENNReal.ofReal (movingPrefixDensity (movingStepLaw μ θ hθsum) m
          B n a x)) := by
  let ν := movingStepLaw μ θ hθsum
  let k := ⌊(a : ℝ) * n⌋₊
  let r := n - k
  have hkdef : k = ⌊(a : ℝ) * n⌋₊ := rfl
  have hk : k ≤ n := by
    apply Nat.floor_le_of_le
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have ha1 : (a : ℝ) ≤ 1 := by exact_mod_cast ha.2.le
    nlinarith [a.coe_nonneg]
  have hkr : k + r = n := by simp [r, Nat.add_sub_of_le hk]
  let P : Measure (Fin k → ℕ) := Measure.pi fun _ => (ν n).toMeasure
  let Q : Measure (Fin r → ℕ) := Measure.pi fun _ => (ν n).toMeasure
  let G : (Fin k → ℕ) → D (a : ℝ) ℝ :=
    a2PrefixFromLeft hkr (m n) (B n) ha.2.le
  let Y : (Fin r → ℕ) → ℤ := fun v => ∑ j, (v j : ℤ)
  let q : D (a : ℝ) ℝ → ℤ := a2PrefixEndpoint (m n) (B n) a
  let T : ((Fin k → ℕ) × (Fin r → ℕ)) → ℤ := fun z => q (G z.1) + Y z.2
  let E : Set ((Fin k → ℕ) × (Fin r → ℕ)) := {z | T z = (m n : ℤ)}
  let h0 := exponentialWeights_totalMass_ne_zero μ (θ n) (hθsum n)
  let htop := exponentialWeights_totalMass_ne_top μ (θ n) (hθsum n)
  have hwpos : 0 < WeightedBridge.normalizer (exponentialWeights μ (θ n)) n (m n) :=
    (WeightedBridge.normalizer_tilt_pos_iff (stepWeights μ) (by simp)
      (Real.exp_pos (θ n)) n (m n)).2 hpos
  have hsum0 : (Measure.pi (fun _ : Fin n => (ν n).toMeasure))
      (WeightedBridge.sumEvent n (m n)) ≠ 0 := by
    change (WeightedBridge.iidStepMeasure (exponentialWeights μ (θ n)) h0 htop n)
      (WeightedBridge.sumEvent n (m n)) ≠ 0
    rw [WeightedBridge.iidStepMeasure_sumEvent]
    exact ENNReal.div_ne_zero.mpr
      ⟨ENNReal.coe_ne_zero.mpr hwpos.ne', ENNReal.pow_ne_top htop⟩
  have hT : Measurable T := by
    change Measurable (fun z : (Fin k → ℕ) × (Fin r → ℕ) => q (G z.1) + Y z.2)
    apply Measurable.add
    · exact (measurable_a2PrefixEndpoint _ _ _).comp (measurable_of_countable _)
    · exact measurable_of_countable _
  have hpre : a2SplitEquiv hkr ⁻¹' E = WeightedBridge.sumEvent n (m n) := by
    ext p
    change q (G (a2SplitLeft hkr p)) + Y (a2SplitRight hkr p) = (m n : ℤ) ↔
      ∑ i, p i = m n
    conv_rhs => rw [← a2SplitJoin_split hkr p]
    exact total_event_a2SplitJoin hkr (m n) (B n) ha.2.le hkdef hB
      (a2SplitLeft hkr p) (a2SplitRight hkr p)
  have hE0 : (P.prod Q) E ≠ 0 := by
    have hEmeas : MeasurableSet E := by
      change MeasurableSet (T ⁻¹' {(m n : ℤ)})
      exact hT (measurableSet_singleton (m n : ℤ))
    rw [← map_a2SplitEquiv hkr (ν n), Measure.map_apply (measurable_of_countable _)
      hEmeas, hpre]
    exact hsum0
  have haux := map_conditioned_sum_withDensity_aux P Q G Y q
    (measurable_of_countable _) (measurable_of_countable _)
    (measurable_a2PrefixEndpoint _ _ _) hE0
  have htotal (p : Fin n → ℕ) : q (G (a2SplitLeft hkr p)) + Y (a2SplitRight hkr p) =
      ∑ i, (p i : ℤ) := by
    change a2PrefixEndpoint (m n) (B n) a
      (a2PrefixFromLeft hkr (m n) (B n) ha.2.le (a2SplitLeft hkr p)) +
        ∑ j, (a2SplitRight hkr p j : ℤ) = ∑ i, (p i : ℤ)
    rw [prefixEndpoint_a2PrefixFromLeft hkr (m n) (B n) ha.2.le hkdef hB]
    have hs := sum_a2SplitJoin hkr (a2SplitLeft hkr p) (a2SplitRight hkr p)
    rw [a2SplitJoin_split] at hs
    exact_mod_cast hs.symm
  have hYlaw : Measure.map Y Q = sumMeasureZ (ν n) r := by
    exact (sumMeasureZ_eq_map_sum (ν n) r).symm
  have hTlaw : Measure.map T (P.prod Q) = sumMeasureZ (ν n) n := by
    rw [← map_a2SplitEquiv hkr (ν n), Measure.map_map hT (measurable_of_countable _),
      show T ∘ a2SplitEquiv hkr = (fun p : Fin n → ℕ => ∑ i, (p i : ℤ)) by
        funext p
        exact htotal p]
    exact (sumMeasureZ_eq_map_sum (ν n) n).symm
  have hbridge : ((prefixLaw (movingBridgeLaw μ m B n hpos) a ha.2.le :
      ProbabilityMeasure (D (a : ℝ) ℝ)) : Measure (D (a : ℝ) ℝ)) =
      Measure.map (fun z => G z.1) ((P.prod Q)[|E]) := by
    have hbase : ((prefixLaw (movingBridgeLaw μ m B n hpos) a ha.2.le :
        ProbabilityMeasure (D (a : ℝ) ℝ)) : Measure (D (a : ℝ) ℝ)) =
        Measure.map (a2PrefixPath (m n) (B n) n ha.2.le)
          ((Measure.pi (fun _ : Fin n => (ν n).toMeasure))[|WeightedBridge.sumEvent n (m n)]) := by
      change Measure.map (BGW.Skorokhod.restrict (E := ℝ)
        (show (a : ℝ) ≤ 1 by exact_mod_cast ha.2.le))
        (movingBridgeLaw μ m B n hpos : Measure (D 1 ℝ)) = _
      rw [movingBridgeLaw_eq_conditionedIid μ θ m B hθsum n hpos,
        Measure.map_map (BGW.Skorokhod.measurable_restrict _) (measurable_of_countable _)]
      rfl
    have himg : a2SplitEquiv hkr '' WeightedBridge.sumEvent n (m n) = E := by
      rw [← hpre, Set.image_preimage_eq _ (a2SplitEquiv hkr).surjective]
    rw [hbase]
    calc
      Measure.map (a2PrefixPath (m n) (B n) n ha.2.le)
          ((Measure.pi (fun _ : Fin n => (ν n).toMeasure))[|WeightedBridge.sumEvent n (m n)]) =
          Measure.map (fun z : (Fin k → ℕ) × (Fin r → ℕ) => G z.1)
            (Measure.map (a2SplitEquiv hkr)
              ((Measure.pi (fun _ : Fin n => (ν n).toMeasure))[|WeightedBridge.sumEvent n
                (m n)])) := by
        rw [Measure.map_map (measurable_of_countable _
          : Measurable (fun z : (Fin k → ℕ) × (Fin r → ℕ) => G z.1))
          (measurable_of_countable _)]
        congr 1
        funext p
        exact a2PrefixPath_split hkr (m n) (B n) ha.2.le hkdef p
      _ = Measure.map (fun z => G z.1) ((P.prod Q)[|E]) := by
        rw [map_cond_measurableEquiv_aux (a2SplitEquiv hkr)
          (Measure.pi (fun _ : Fin n => (ν n).toMeasure)) (WeightedBridge.sumEvent n (m n))
          ((Set.to_countable _).measurableSet), map_a2SplitEquiv, himg]

  have hwalk : ((prefixLaw (movingWalkLaw ν m B n) a ha.2.le :
      ProbabilityMeasure (D (a : ℝ) ℝ)) : Measure (D (a : ℝ) ℝ)) = Measure.map G P := by
    have hmove : Measurable (movingWalkPath (m n) (B n) n) :=
      measurable_movingWalkPath (m n) (B n) n
    have hpath (ω : ℕ → ℕ) :
        (BGW.Skorokhod.restrict (E := ℝ) (show (a : ℝ) ≤ 1 by exact_mod_cast ha.2.le))
          (movingWalkPath (m n) (B n) n ω) =
        a2PrefixPath (m n) (B n) n ha.2.le (fun i : Fin n => ω (i : ℕ)) := by
      rw [movingWalkPath_eq_extend_prefix (m n) (B n) n ω]
      rfl
    calc
      ((prefixLaw (movingWalkLaw ν m B n) a ha.2.le :
        ProbabilityMeasure (D (a : ℝ) ℝ)) : Measure (D (a : ℝ) ℝ)) =
          Measure.map (a2PrefixPath (m n) (B n) n ha.2.le)
            (Measure.map (fun (ω : ℕ → ℕ) (i : Fin n) => ω (i : ℕ))
              (natIidLaw (ν n) : Measure (ℕ → ℕ))) := by
        change Measure.map (BGW.Skorokhod.restrict (E := ℝ)
          (show (a : ℝ) ≤ 1 by exact_mod_cast ha.2.le))
          (Measure.map (movingWalkPath (m n) (B n) n)
            (natIidLaw (ν n) : Measure (ℕ → ℕ))) = _
        rw [Measure.map_map (BGW.Skorokhod.measurable_restrict _) hmove,
          Measure.map_map (measurable_of_countable _) (by fun_prop)]
        congr 1
        funext ω
        exact hpath ω
      _ = Measure.map (a2PrefixPath (m n) (B n) n ha.2.le)
          (Measure.pi (fun _ : Fin n => (ν n).toMeasure)) := by rw [natIidLaw_map_prefix]
      _ = Measure.map (fun z : (Fin k → ℕ) × (Fin r → ℕ) => G z.1) (P.prod Q) := by
        rw [← map_a2SplitEquiv hkr (ν n), Measure.map_map (measurable_of_countable _
          : Measurable (fun z : (Fin k → ℕ) × (Fin r → ℕ) => G z.1))
          (measurable_of_countable _)]
        congr 1
        funext p
        exact a2PrefixPath_split hkr (m n) (B n) ha.2.le hkdef p
      _ = Measure.map G P := by
        change Measure.map (G ∘ Prod.fst) (P.prod Q) = Measure.map G P
        rw [← Measure.map_map (measurable_of_countable _) measurable_fst,
          Measure.map_fst_prod, measure_univ, one_smul]
  rw [hYlaw, hTlaw] at haux
  rw [hbridge, hwalk]
  simpa [movingPrefixDensity, a2ResidualEndpoint, a2PrefixEndpoint, r, k, ν, q, E, T] using haux

/-- Bulk-norming specialization of `movingBridgeLaw_prefix_withDensity_of_ne_zero`. -/
theorem movingBridgeLaw_prefix_withDensity (μ : PMF ℕ) (θ : ℕ → ℝ) (m : ℕ → ℕ)
    (hθsum : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal))
    {σ : ℝ} (hσ : 0 < σ) {a : ℝ≥0} (ha : a ∈ Ioo (0 : ℝ≥0) 1)
    (n : ℕ) (hpos : 0 < WeightedBridge.normalizer (stepWeights μ) n (m n))
    (hB : bulkNorm σ n ≠ 0) :
    ((prefixLaw (movingBridgeLaw μ m (bulkNorm σ) n hpos) a ha.2.le :
      ProbabilityMeasure (D (a : ℝ) ℝ)) : Measure (D (a : ℝ) ℝ)) =
      ((prefixLaw (movingWalkLaw (movingStepLaw μ θ hθsum) m (bulkNorm σ) n) a ha.2.le :
        ProbabilityMeasure (D (a : ℝ) ℝ)) : Measure (D (a : ℝ) ℝ)).withDensity
        (fun x => ENNReal.ofReal (movingPrefixDensity (movingStepLaw μ θ hθsum) m
          (bulkNorm σ) n a x)) := by
  unfold bulkNorm at *
  simp only [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hσ.le, mul_comm] at *
  exact movingBridgeLaw_prefix_withDensity_of_ne_zero μ θ m hθsum
    (fun n => σ * Real.sqrt n) ha n hpos hB

end BGW.Probability.BridgeConvergence
