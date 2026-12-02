/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.BridgeConvergence.TriangularFCLT

/-!
# Narrow test cases for the standalone triangular FCLT

All four S3a-4 theorems are applied to the fair Bernoulli law on `{0,1}` with the tuned moving
tilt `θ_n = 1/(n+1)`, row mean `p_n = exp θ_n / (1 + exp θ_n)`, endpoint `m_n = ⌊n p_n⌋₊`,
`σ = 1/2` and `lambda = 0`. Every hypothesis of the generic theorems is discharged by an explicit
lemma below.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal

namespace BGWTest

open BGW.Skorokhod BGW.Probability.BridgeConvergence

/-- Fair Bernoulli on `{0,1} ⊂ ℕ`, with mass one-half at each point. -/
noncomputable def bernoulliHalf : PMF ℕ :=
  (PMF.ofFintype (fun b : Bool => cond b (1 / 2 : ℝ≥0∞) (1 / 2 : ℝ≥0∞))
    (by simpa [two_mul, one_div] using (ENNReal.add_halves (1 : ℝ≥0∞)))).map
    (fun b => cond b 1 0)

theorem bernoulliHalf_toReal (k : ℕ) :
    (bernoulliHalf k).toReal = if k < 2 then 1 / 2 else 0 := by
  rcases k with _ | _ | k
  · simp [bernoulliHalf, PMF.map_apply, tsum_fintype]
  · simp [bernoulliHalf, PMF.map_apply, tsum_fintype]
  · simp [bernoulliHalf, PMF.map_apply, tsum_fintype]

theorem bernoulliHalf_tsum (f : ℕ → ℝ) :
    ∑' k : ℕ, f k * (bernoulliHalf k).toReal = (f 0 + f 1) / 2 := by
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ, bernoulliHalf_toReal]
    ring
  · intro k hk
    simp only [Finset.mem_range, not_lt] at hk
    simp [bernoulliHalf_toReal, show ¬ k < 2 by omega]

theorem bernoulliHalf_summable (f : ℕ → ℝ) :
    Summable (fun k : ℕ => f k * (bernoulliHalf k).toReal) := by
  apply summable_of_ne_finset_zero (s := Finset.range 2)
  intro k hk
  simp only [Finset.mem_range, not_lt] at hk
  simp [bernoulliHalf_toReal, show ¬ k < 2 by omega]

/-- Every real exponential tilt is summable for the finitely supported Bernoulli law. -/
theorem bernoulliHalf_exponentialSummable (θ : ℝ) :
    Summable (fun k : ℕ => Real.exp (θ * (k : ℝ)) * (bernoulliHalf k).toReal) :=
  bernoulliHalf_summable _

/-- The finitely supported Bernoulli law has an exponential-moment neighborhood. -/
theorem bernoulliHalf_exponentialMomentNeighborhood :
    ∃ η : ℝ, HasExponentialMomentNeighborhood bernoulliHalf η :=
  ⟨1, one_pos, fun θ _ => bernoulliHalf_exponentialSummable θ⟩

/-- Fair Bernoulli has mean `1/2` and variance `(1/2)^2`. -/
theorem bernoulliHalf_moments :
    stepMean bernoulliHalf = 1 / 2 ∧ stepVariance bernoulliHalf = (1 / 2 : ℝ) ^ 2 := by
  have hm : stepMean bernoulliHalf = 1 / 2 := by
    rw [stepMean, bernoulliHalf_tsum (fun k => (k : ℝ))]
    norm_num
  refine ⟨hm, ?_⟩
  rw [stepVariance, hm, stepSecondMoment, bernoulliHalf_tsum (fun k => (k : ℝ) ^ 2)]
  norm_num

/-- Tilted Bernoulli mean `p(θ)=exp(θ)/(1+exp(θ))`. -/
theorem bernoulliHalf_tiltedStepMean (θ : ℝ)
    (hθ : Summable (fun k : ℕ => Real.exp (θ * (k : ℝ)) * (bernoulliHalf k).toReal)) :
    stepMean (tiltedStepLaw bernoulliHalf θ hθ) = Real.exp θ / (1 + Real.exp θ) := by
  have h := tsum_pow_tiltedStepLaw bernoulliHalf θ hθ 1
  simp only [pow_one] at h
  rw [stepMean, h, tiltMoment, tiltMoment]
  have h1 := bernoulliHalf_tsum (fun k => (k : ℝ) ^ 1 * Real.exp (θ * k))
  have h0 := bernoulliHalf_tsum (fun k => (k : ℝ) ^ 0 * Real.exp (θ * k))
  simp only [mul_assoc] at h1 h0
  rw [h1, h0]
  have hpos : 0 < 1 + Real.exp θ := by positivity
  field_simp
  simp only [Nat.cast_zero, Nat.cast_one, zero_mul, mul_one, one_mul, Real.exp_zero, zero_add]
  ring

/-- The tuned moving tilt `θ_n=1/(n+1)`. -/
noncomputable def bernoulliTunedTilt (n : ℕ) : ℝ :=
  1 / ((n : ℝ) + 1)

theorem bernoulliTunedTilt_tendsto : Tendsto bernoulliTunedTilt atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- The tuned row mean `p_n=exp(θ_n)/(1+exp(θ_n))`. -/
noncomputable def bernoulliTunedRowMean (n : ℕ) : ℝ :=
  Real.exp (bernoulliTunedTilt n) / (1 + Real.exp (bernoulliTunedTilt n))

/-- The tuned endpoint `⌊n p_n⌋₊`. -/
noncomputable def bernoulliTunedEndpoint (n : ℕ) : ℕ :=
  ⌊(n : ℝ) * bernoulliTunedRowMean n⌋₊

/-- The tuned moving law. -/
noncomputable def bernoulliTunedStepLaw : ℕ → PMF ℕ :=
  movingStepLaw bernoulliHalf bernoulliTunedTilt
    (fun n => bernoulliHalf_exponentialSummable (bernoulliTunedTilt n))

theorem bernoulliTunedEndpoint_rowMean (n : ℕ) :
    stepMean (bernoulliTunedStepLaw n) = bernoulliTunedRowMean n :=
  bernoulliHalf_tiltedStepMean (bernoulliTunedTilt n)
    (bernoulliHalf_exponentialSummable (bernoulliTunedTilt n))

/-- Rounding the tuned row-mean endpoint gives normalized endpoint deviation zero. -/
theorem bernoulliTunedEndpoint_deviation :
    Tendsto
      (fun n => ((bernoulliTunedEndpoint n : ℝ) - (n : ℝ) *
        stepMean (bernoulliTunedStepLaw n)) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ => -(1 / Real.sqrt (n : ℝ))) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).neg
    simpa [Function.comp_def, one_div] using h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hsq : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    rw [bernoulliTunedEndpoint_rowMean, bernoulliTunedEndpoint, neg_div',
      div_le_div_iff_of_pos_right hsq]
    have hx : 0 ≤ (n : ℝ) * bernoulliTunedRowMean n := by
      unfold bernoulliTunedRowMean
      positivity
    linarith [Nat.lt_floor_add_one ((n : ℝ) * bernoulliTunedRowMean n)]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hsq : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    rw [bernoulliTunedEndpoint_rowMean, bernoulliTunedEndpoint]
    apply div_nonpos_of_nonpos_of_nonneg _ hsq.le
    have hx : 0 ≤ (n : ℝ) * bernoulliTunedRowMean n := by
      unfold bernoulliTunedRowMean
      positivity
    linarith [Nat.floor_le hx]

/-- **Moving FCLT on the tuned Bernoulli witness.** The moving endpoint-centered walks converge
to standard Brownian motion (drift `lambda/σ = 0`). -/
theorem bernoulliTuned_movingWalkLaw_tendsto :
    Tendsto (fun n => movingWalkLaw bernoulliTunedStepLaw bernoulliTunedEndpoint
      (bulkNorm (1 / 2)) n) atTop
      (𝓝 ((BGW.ContinuumTrees.BrownianD.wienerD 1 1).map (driftPath 0))) := by
  have h := movingWalkLaw_tendsto bernoulliHalf bernoulliTunedTilt bernoulliTunedEndpoint
    bernoulliHalf_exponentialMomentNeighborhood bernoulliTunedTilt_tendsto
    (fun n => bernoulliHalf_exponentialSummable (bernoulliTunedTilt n))
    (σ := 1 / 2) (by norm_num) bernoulliHalf_moments.2 bernoulliTunedEndpoint_deviation
  rw [zero_div] at h
  exact h

/-- **Prefix density on the tuned Bernoulli witness**, at `σ = 1/2`, `lambda = 0`, `a = 1/2`. -/
theorem bernoulliTuned_prefix_withDensity :
    ((prefixLaw (BGW.ContinuumTrees.BrownianD.bridgeD 1) (1 / 2)
        (show (1 / 2 : ℝ≥0) ≤ 1 by norm_num) :
      ProbabilityMeasure (D ((1 / 2 : ℝ≥0) : ℝ) ℝ)) : Measure (D ((1 / 2 : ℝ≥0) : ℝ) ℝ)) =
      ((prefixLaw ((BGW.ContinuumTrees.BrownianD.wienerD 1 1).map (driftPath (0 / (1 / 2))))
          (1 / 2) (show (1 / 2 : ℝ≥0) ≤ 1 by norm_num) :
        ProbabilityMeasure (D ((1 / 2 : ℝ≥0) : ℝ) ℝ)) :
          Measure (D ((1 / 2 : ℝ≥0) : ℝ) ℝ)).withDensity
        (fun x => ENNReal.ofReal (gaussianPrefixDensity 1 (0 / (1 / 2)) (1 / 2) x)) :=
  driftWiener_prefix_withDensity (σ := 1 / 2) (lambda := 0)
    (a := 1 / 2) ⟨by norm_num, by norm_num⟩

/-- **Restriction continuity on the tuned Bernoulli limit** at `a = 1/2`. -/
theorem bernoulliTuned_ae_continuousAt :
    ∀ᵐ x : D 1 ℝ ∂(((BGW.ContinuumTrees.BrownianD.wienerD 1 1).map
      (driftPath 0) : ProbabilityMeasure (D 1 ℝ)) : Measure (D 1 ℝ)),
      ContinuousAt x ⟨((1 / 2 : ℝ≥0) : ℝ), (1 / 2 : ℝ≥0).coe_nonneg,
        by exact_mod_cast (show (1 / 2 : ℝ≥0) ≤ 1 by norm_num)⟩ :=
  driftWiener_ae_continuousAt 0 (1 / 2) (by norm_num)

/-- **Terminal window of the bridge limit** for the tuned Bernoulli witness. -/
theorem bernoulliTuned_terminalWindow : ∃ δ ∈ Ioo (0 : ℝ) 1,
    (BGW.ContinuumTrees.BrownianD.bridgeD 1 : Measure (D 1 ℝ))
      (windowExceed (1 - δ) (1 / 2 : ℝ)) < ENNReal.ofReal (1 / 2 : ℝ) :=
  brownianBridge_terminalWindow (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)

end BGWTest
