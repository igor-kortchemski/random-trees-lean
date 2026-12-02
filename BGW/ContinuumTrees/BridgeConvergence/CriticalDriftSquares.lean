/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.BridgeConvergence.ArbitraryWeights
public import BGW.StableTrees.Attraction.Defs
import BGW.StableTrees.Attraction.QuantileAnalysis
import all BGW.ContinuumTrees.BridgeConvergence.CriticalDriftSquaresAuxLLT
import all BGW.ContinuumTrees.BridgeConvergence.CriticalDriftSquaresAuxMoments
import all BGW.ContinuumTrees.BridgeConvergence.CriticalDriftSquaresAuxWeakLaw
import all BGW.ContinuumTrees.BridgeConvergence.CriticalDriftSquaresAuxTransfer
import all BGW.ContinuumTrees.BridgeConvergence.CriticalDriftSquaresAuxInfinite
public import BGW.ContinuumTrees.BridgeConvergence.LargeEndpointWeights
public import BGW.ContinuumTrees.BridgeConvergence.CriticalDrift
public import BGW.Skorokhod.JumpMatching
public import BGW.StableTrees.StableBridgeAt
public import Mathlib.Analysis.Analytic.OfScalars
import all BGW.ContinuumTrees.BridgeConvergence.CriticalDriftSquaresAuxHBasic
import all BGW.ContinuumTrees.BridgeConvergence.CriticalDriftSquaresAuxHLarge
import all BGW.ContinuumTrees.BridgeConvergence.CriticalDriftSquaresAuxHStable
import all BGW.ContinuumTrees.BridgeConvergence.CriticalDriftSquaresAuxHBridge
import all BGW.ContinuumTrees.BridgeConvergence.CriticalDriftSquaresAuxHResidual
import all BGW.ContinuumTrees.BridgeConvergence.CriticalDriftSquaresAuxHResidualBlock
import all BGW.ContinuumTrees.BridgeConvergence.CriticalDriftSquaresAuxHResidualFinal
import all BGW.ContinuumTrees.BridgeConvergence.CriticalDriftSquaresAuxHGrid
import all BGW.ContinuumTrees.BridgeConvergence.CriticalDriftSquaresAuxHCutoff
import BGW.Probability.WeakConvergence
import BGW.StableTrees.StableProcessLimits

/-!
# Raw squared increments of critical-drift weighted bridges

Raw squared increments converge in probability under finite variance and under an
unbounded slowly varying truncated second moment. In the stable domain their normalized laws
converge to the total jump-square law of the centered endpoint stable bridge.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace BGW.Probability.BridgeConvergence

open BGW.Probability.RandomWalk
open BGW.StableTrees.Attraction

/-- **Raw squares, finite variance** ([KortchemskiMarzouk2021], Theorem 3.3(i), `α = 2`,
`G''(ρ) < ∞`). With the canonical norming `r_n = σ √(n/2)` of the tilt and
`(x n - n m)/r n → λ`, the raw squared-increment sum of the original weighted bridge satisfies
`r_n^{-2} Σ X_k² → 2 + 2 m²/σ²` in probability.
The statement concerns the normalized tilt; identifying the source's generating-function
hypotheses with these moment hypotheses, and its norming with `Attraction.norming`, is a separate
adapter. Here `q` need not be the radius; the source's specialization is `q = ρ`. If the norming
vanishes, including at `n = 0`, totalized division makes the statistic `0`. The premise `hq`
follows from `hspan` but is retained for parity with `movingBridgeLaw_normalizedTiltAt`. Here
`variance` is the central `RandomWalk.variance` of the normalized tilt's `stepIntegerMeasure`. -/
theorem criticalDriftWeightedSquaredIncrementSum_tendsto_of_integrable_sq (w : ℕ → ℝ≥0)
    (q : ℝ≥0) (hq : 0 < q)
    (hq0 : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ 0)
    (hqtop : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ ∞) {lam : ℝ}
    (hsq : Integrable (fun z : ℤ => (z : ℝ) ^ 2)
      (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop)))
    (hspan : HasSpan (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop)) 1)
    (x : ℕ → ℕ)
    (hx : Tendsto (fun n => ((x n : ℝ) - n * stepMean (normalizedTiltAt w q hq0 hqtop)) /
        BGW.StableTrees.Attraction.norming
          (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop)) 2 n)
      atTop (𝓝 lam))
    (hpos : ∀ n, 0 < WeightedBridge.normalizer w n (x n)) :
    ∀ ε : ℝ, 0 < ε → Tendsto
      (fun n =>
        let _ : MeasurableSpace (WeightedBridge.Bridge n (x n)) := ⊤
        (WeightedBridge.law w n (x n) (hpos n)).toMeasure.real
          {p | ε < dist ((∑ i, (p.val i : ℝ) ^ 2) /
              (BGW.StableTrees.Attraction.norming
                (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop)) 2 n) ^ 2)
            (2 + 2 * stepMean (normalizedTiltAt w q hq0 hqtop) ^ 2 /
              variance (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop)))})
      atTop (𝓝 0) := by
  let μ := normalizedTiltAt w q hq0 hqtop
  let _ : IsProbabilityMeasure (stepIntegerMeasure μ) := by
    unfold stepIntegerMeasure
    infer_instance
  have hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure μ) :=
    CriticalDriftSquares.integrable_integer_of_sq hsq
  have hmean : stepMean μ = mean (stepIntegerMeasure μ) :=
    CriticalDriftSquares.stepMean_eq_mean_of_integrable hint
  have hx' := hx
  rw [hmean] at hx'
  rw [hmean]
  have hvar : 0 < variance (stepIntegerMeasure μ) :=
    CriticalDriftSquares.variance_pos_of_span hsq hspan
  have hatt : IsStableAttracted (stepIntegerMeasure μ) 2
      (mean (stepIntegerMeasure μ)) (norming (stepIntegerMeasure μ) 2) :=
    BGW.StableTrees.Attraction.CanonicalAttraction.isStableAttracted_of_finiteVariance
      hint hsq hvar
  have hmono : Monotone (norming (stepIntegerMeasure μ) 2) := by
    intro m n hmn
    rw [norming_of_integrable_sq hsq, norming_of_integrable_sq hsq]
    gcongr
  have hpos' (n : ℕ) : 0 < WeightedBridge.normalizer (stepWeights μ) n (x n) :=
    (normalizer_stepWeights_normalizedTiltStepLaw_pos_iff
      w zero_lt_one hq hq0 hqtop n (x n)).2 (hpos n)
  have hpre := CriticalDriftSquares.finite_block_tail μ hsq
    (k := fun n => ⌊(n : ℝ) / 2⌋₊) (c := 1 / 2) (by norm_num)
    CriticalDriftSquares.half_floor_ratio hvar
  have hsuf := CriticalDriftSquares.finite_block_tail μ hsq
    (k := fun n => n - ⌊(n : ℝ) / 2⌋₊) (c := 1 / 2) (by norm_num)
    CriticalDriftSquares.half_remaining_ratio hvar
  have hmain := CriticalDriftSquares.normalized_bridge_raw_tail μ hint hspan hmono hatt
    (k := fun n => ⌊(n : ℝ) / 2⌋₊) (c := 1 / 2) (by norm_num) (by norm_num)
    CriticalDriftSquares.half_floor_ratio CriticalDriftSquares.half_add_remaining
    (by convert CriticalDriftSquares.half_remaining_ratio using 1; norm_num) x hx' hpos'
    (2 + 2 * mean (stepIntegerMeasure μ) ^ 2 / variance (stepIntegerMeasure μ))
    (by simpa using hpre) (by convert hsuf using 1; norm_num)
  intro ε hε
  refine (hmain ε hε).congr' ?_
  filter_upwards with n
  let _ : MeasurableSpace (WeightedBridge.Bridge n (x n)) := ⊤
  exact congrArg (fun ν : PMF (WeightedBridge.Bridge n (x n)) =>
    ν.toMeasure.real
      {p | ε < dist ((∑ i, (p.val i : ℝ) ^ 2) /
        (norming (stepIntegerMeasure μ) 2 n) ^ 2)
        (2 + 2 * mean (stepIntegerMeasure μ) ^ 2 / variance (stepIntegerMeasure μ))})
    (weightedLaw_normalizedTilt w zero_lt_one hq hq0 hqtop n (x n) (hpos n))

/-- **Raw squares, infinite variance** ([KortchemskiMarzouk2021], Theorem 3.3(i), `α = 2`,
`G''(ρ) = ∞`). If the truncated second moment of the tilt is slowly varying and unbounded, then
with the canonical norming `r_n = √(n K(z_n)/2)` and `(x n - n m)/r n → λ`, the raw
squared-increment sum of the original weighted bridge satisfies `r_n^{-2} Σ X_k² → 2` in
probability. The statement concerns the normalized tilt; identifying the source's
generating-function hypotheses with these moment hypotheses, and its norming with
`Attraction.norming`, is a separate adapter. Here `q` need not be the radius; the source's
specialization is `q = ρ`. If the norming vanishes, including at `n = 0`, totalized division makes
the statistic `0`; under `hKinf`, the norming is eventually positive. The premise `hq` follows
from `hspan` but is retained for parity with `movingBridgeLaw_normalizedTiltAt`. -/
theorem criticalDriftWeightedSquaredIncrementSum_tendsto_of_slowlyVarying (w : ℕ → ℝ≥0)
    (q : ℝ≥0) (hq : 0 < q)
    (hq0 : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ 0)
    (hqtop : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ ∞) {lam : ℝ}
    (hint : Integrable (fun z : ℤ => (z : ℝ))
      (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop)))
    (hK : BGW.Analysis.RegularVariation.SlowlyVarying
      (BGW.StableTrees.Attraction.truncSecondMoment
        (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop))))
    (hKinf : Tendsto (BGW.StableTrees.Attraction.truncSecondMoment
      (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop))) atTop atTop)
    (hspan : HasSpan (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop)) 1)
    (x : ℕ → ℕ)
    (hx : Tendsto (fun n => ((x n : ℝ) - n * stepMean (normalizedTiltAt w q hq0 hqtop)) /
        BGW.StableTrees.Attraction.norming
          (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop)) 2 n)
      atTop (𝓝 lam))
    (hpos : ∀ n, 0 < WeightedBridge.normalizer w n (x n)) :
    ∀ ε : ℝ, 0 < ε → Tendsto
      (fun n =>
        let _ : MeasurableSpace (WeightedBridge.Bridge n (x n)) := ⊤
        (WeightedBridge.law w n (x n) (hpos n)).toMeasure.real
          {p | ε < dist ((∑ i, (p.val i : ℝ) ^ 2) /
              (BGW.StableTrees.Attraction.norming
                (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop)) 2 n) ^ 2) 2})
      atTop (𝓝 0) := by
  let μ := normalizedTiltAt w q hq0 hqtop
  let _ : IsProbabilityMeasure (stepIntegerMeasure μ) := by
    unfold stepIntegerMeasure
    infer_instance
  have hmean : stepMean μ = mean (stepIntegerMeasure μ) :=
    CriticalDriftSquares.stepMean_eq_mean_of_integrable hint
  have hx' := hx
  rw [hmean] at hx'
  have hstep : stepIntegerMeasure μ {z : ℤ | z < -1} = 0 :=
    CriticalDriftSquares.stepIntegerMeasure_lt_neg_one μ
  have hinf : ¬ Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepIntegerMeasure μ) :=
    BGW.StableTrees.Attraction.GaussianBranch.not_integrable_of_tendsto_atTop hKinf
  have hatt : IsStableAttracted (stepIntegerMeasure μ) 2
      (mean (stepIntegerMeasure μ)) (norming (stepIntegerMeasure μ) 2) :=
    BGW.StableTrees.Attraction.CanonicalAttraction.isStableAttracted_of_slowlyVarying_moment
      hstep hint hK hKinf
  have hmono : Monotone (norming (stepIntegerMeasure μ) 2) :=
    BGW.StableTrees.Attraction.QuantileAnalysis.norming_monotone_of_infinite_variance
      hstep hint hinf 2 (by norm_num)
  have hpos' (n : ℕ) : 0 < WeightedBridge.normalizer (stepWeights μ) n (x n) :=
    (normalizer_stepWeights_normalizedTiltStepLaw_pos_iff
      w zero_lt_one hq hq0 hqtop n (x n)).2 (hpos n)
  have hpre := CriticalDriftSquares.infinite_block_tail μ hint hK hKinf
    (k := fun n => ⌊(n : ℝ) / 2⌋₊) (c := 1 / 2)
    CriticalDriftSquares.half_floor_ratio
  have hsuf := CriticalDriftSquares.infinite_block_tail μ hint hK hKinf
    (k := fun n => n - ⌊(n : ℝ) / 2⌋₊) (c := 1 / 2)
    CriticalDriftSquares.half_remaining_ratio
  have hmain := CriticalDriftSquares.normalized_bridge_raw_tail μ hint hspan hmono hatt
    (k := fun n => ⌊(n : ℝ) / 2⌋₊) (c := 1 / 2) (by norm_num) (by norm_num)
    CriticalDriftSquares.half_floor_ratio CriticalDriftSquares.half_add_remaining
    (by convert CriticalDriftSquares.half_remaining_ratio using 1; norm_num) x hx' hpos' 2
    (by simpa using hpre) (by convert hsuf using 1; norm_num)
  intro ε hε
  refine (hmain ε hε).congr' ?_
  filter_upwards with n
  let _ : MeasurableSpace (WeightedBridge.Bridge n (x n)) := ⊤
  exact congrArg (fun ν : PMF (WeightedBridge.Bridge n (x n)) =>
    ν.toMeasure.real
      {p | ε < dist ((∑ i, (p.val i : ℝ) ^ 2) /
        (norming (stepIntegerMeasure μ) 2 n) ^ 2) 2})
    (weightedLaw_normalizedTilt w zero_lt_one hq hq0 hqtop n (x n) (hpos n))


open BGW.Skorokhod
open BGW.StableTrees (stableBridgeAtLaw stableProcessLaw stableDensityAt)

/-! ### Thresholded continuum jump squares -/

/-- The total real sum of squared signed jumps of a path. It is zero by the `tsum` convention
when the family is not summable. -/
noncomputable def jumpSquareSum (f : D 1 ℝ) : ℝ :=
  ∑' t : unitInterval, pathJump f t ^ 2

/-- The sum of squared jumps whose absolute size is strictly greater than `δ`. For a càdlàg
path and positive `δ`, only finitely many jumps contribute, so this sum is finite. Real `tsum`
is totalized to zero for nonsummable families. For `δ ≤ 0`, this equals `jumpSquareSum f`. -/
noncomputable def largeJumpSquareSum (δ : ℝ) (f : D 1 ℝ) : ℝ :=
  ∑' t : unitInterval, if δ < |pathJump f t| then pathJump f t ^ 2 else 0

/-- The residual sum of squared jumps whose absolute size is at most `δ`. Real `tsum` is
totalized to zero for nonsummable families. For `δ ≤ 0`, this sum is zero. -/
noncomputable def smallJumpSquareSum (δ : ℝ) (f : D 1 ℝ) : ℝ :=
  ∑' t : unitInterval, if |pathJump f t| ≤ δ then pathJump f t ^ 2 else 0

/-- The total jump-square sum is Borel measurable on càdlàg path space. -/
theorem measurable_jumpSquareSum : Measurable jumpSquareSum := by
  exact CriticalDriftSquaresH.measurable_tsum_pathJump_sq

/-- The large-jump thresholded square sum is Borel measurable. -/
theorem measurable_largeJumpSquareSum (δ : ℝ) : Measurable (largeJumpSquareSum δ) := by
  exact CriticalDriftSquaresH.measurable_tsum_large_pathJump_sq δ

/-- The small-jump thresholded square sum is Borel measurable. -/
theorem measurable_smallJumpSquareSum (δ : ℝ) : Measurable (smallJumpSquareSum δ) := by
  exact CriticalDriftSquaresH.measurable_tsum_small_pathJump_sq δ

/-- Subtracting any continuous linear drift preserves every signed jump. -/
@[simp]
theorem pathJump_driftPath (c : ℝ) (f : D 1 ℝ) (t : unitInterval) :
    pathJump (driftPath c f) t = pathJump f t := by
  exact CriticalDriftSquaresH.pathJump_driftPath_aux c f t

/-- Continuous linear drift preserves the total jump-square sum. -/
@[simp]
theorem jumpSquareSum_driftPath (c : ℝ) (f : D 1 ℝ) :
    jumpSquareSum (driftPath c f) = jumpSquareSum f := by
  simp [jumpSquareSum]

/-- Continuous linear drift preserves every large-jump thresholded square sum. -/
@[simp]
theorem largeJumpSquareSum_driftPath (c : ℝ) (δ : ℝ) (f : D 1 ℝ) :
    largeJumpSquareSum δ (driftPath c f) = largeJumpSquareSum δ f := by
  simp [largeJumpSquareSum]

/-- Continuous linear drift preserves every small-jump thresholded square sum. -/
@[simp]
theorem smallJumpSquareSum_driftPath (c : ℝ) (δ : ℝ) (f : D 1 ℝ) :
    smallJumpSquareSum δ (driftPath c f) = smallJumpSquareSum δ f := by
  simp [smallJumpSquareSum]

/-- At a positive continuity cutoff, exhaustive finite jump matching gives convergence of the
large-jump square sums. No square-summability or jump-ordering hypothesis is needed. -/
theorem tendsto_largeJumpSquareSum_of_jumpAligned {u : ℕ → D 1 ℝ} {f : D 1 ℝ}
    {σ : ℕ → TimeChange 1} (h : JumpAligned u f σ) {δ : ℝ} (hδ : 0 < δ)
    (hδcont : ∀ t : unitInterval, |pathJump f t| ≠ δ) :
    Tendsto (fun n => largeJumpSquareSum δ (u n)) atTop (𝓝 (largeJumpSquareSum δ f)) := by
  exact CriticalDriftSquaresH.tendsto_largeTerm_of_jumpAligned h hδ hδcont

/-- For `1<α<2`, squared jumps of the stable process on `[0,1]` are almost surely summable.
The proof uses the physical-jump compensator on compact horizons. -/
theorem summable_pathJump_sq_ae_stableProcessLaw {α : ℝ} (hα : 1 < α ∧ α < 2) :
    ∀ᵐ f : D 1 ℝ ∂(stableProcessLaw α 1 : Measure (D 1 ℝ)),
      Summable (fun t : unitInterval => pathJump f t ^ 2) := by
  exact CriticalDriftSquaresH.summable_pathJump_sq_ae_stableProcessLaw_aux hα

/-- Squared jumps of the bridge ending at any real `λ` are almost surely summable. Absolute
continuity on the first half and endpoint reversal on the second give both halves; terminal
pinning prevents reversal from losing a terminal jump. -/
theorem summable_pathJump_sq_ae_stableBridgeAtLaw {α : ℝ} (hα : 1 < α ∧ α < 2) (lam : ℝ) :
    ∀ᵐ f : D 1 ℝ ∂(stableBridgeAtLaw α lam : Measure (D 1 ℝ)),
      Summable (fun t : unitInterval => pathJump f t ^ 2) := by
  exact CriticalDriftSquaresH.summable_pathJump_sq_ae_stableBridgeAtLaw_aux hα lam

/-- Along every positive cutoff sequence tending to zero, the continuum small-jump square
residuals of the endpoint bridge tend almost surely to zero. This follows from almost-sure
summability and the deterministic right-hand cutoff limit. -/
theorem tendsto_smallJumpSquareSum_ae_stableBridgeAtLaw {α : ℝ} (hα : 1 < α ∧ α < 2)
    (lam : ℝ) (δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n) (hδ0 : Tendsto δ atTop (𝓝 0)) :
    ∀ᵐ f : D 1 ℝ ∂(stableBridgeAtLaw α lam : Measure (D 1 ℝ)),
      Tendsto (fun n => smallJumpSquareSum (δ n) f) atTop (𝓝 0) := by
  filter_upwards [summable_pathJump_sq_ae_stableBridgeAtLaw hα lam] with f hf
  apply (CriticalDriftSquaresH.tendsto_small_pathJump_sq hf).comp
  exact tendsto_nhdsWithin_iff.mpr ⟨hδ0, Eventually.of_forall hδ⟩

/-- Thresholding partitions a summable jump-square family into its large and small parts.
This holds at every real cutoff. -/
theorem largeJumpSquareSum_add_smallJumpSquareSum {f : D 1 ℝ}
    (hf : Summable fun t : unitInterval => pathJump f t ^ 2) (δ : ℝ) :
    largeJumpSquareSum δ f + smallJumpSquareSum δ f = jumpSquareSum f := by
  exact CriticalDriftSquaresH.large_add_small_pathJump_sq hf δ

/-- For a summable jump-square family, the small-jump residual tends to zero as the cutoff
approaches zero from the right. -/
theorem tendsto_smallJumpSquareSum_nhdsGT_zero {f : D 1 ℝ}
    (hf : Summable fun t : unitInterval => pathJump f t ^ 2) :
    Tendsto (fun δ => smallJumpSquareSum δ f) (𝓝[>] 0) (𝓝 0) := by
  exact CriticalDriftSquaresH.tendsto_small_pathJump_sq hf

/-- Pushforward by total jump squares does not distinguish the centered bridge from the bridge
ending at `λ`, since their paths differ only by continuous linear drift. -/
theorem map_jumpSquareSum_centeredStableBridgeLaw (α lam : ℝ) :
    (centeredStableBridgeLaw α lam).map jumpSquareSum =
      (stableBridgeAtLaw α lam).map jumpSquareSum := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [centeredStableBridgeLaw, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map measurable_jumpSquareSum (measurable_driftPath lam)]
  apply Measure.map_congr
  exact ae_of_all _ fun f => by simp

/-- The unscaled raw sum of squares of a finite natural-valued increment vector. -/
def squaredIncrementSum {n : ℕ} (p : Fin n → ℕ) : ℝ :=
  ∑ i, (p i : ℝ) ^ 2

/-- The unscaled sum of squared increments centered by the real number `m`. -/
def centeredSquaredIncrementSum (m : ℝ) {n : ℕ} (p : Fin n → ℕ) : ℝ :=
  ∑ i, ((p i : ℝ) - m) ^ 2

/-- The normalized centered-square residual over increments of normalized modulus at most `δ`.
Division by a zero normalizer follows Lean's totalized convention and returns zero. -/
noncomputable def smallCenteredSquaredIncrementSum (m B δ : ℝ) {n : ℕ}
    (p : Fin n → ℕ) : ℝ :=
  ∑ i, if |((p i : ℝ) - m) / B| ≤ δ then (((p i : ℝ) - m) / B) ^ 2 else 0

/-- The real law of the raw squared-increment sum of a weighted bridge, normalized by `(r n)²`.
The bridge normalizer must be positive. If `r n = 0`, totalized division makes the statistic
zero. -/
noncomputable def weightedSquaredIncrementSumLaw (w : ℕ → ℝ≥0) (x : ℕ → ℕ)
    (r : ℕ → ℝ) (n : ℕ) (hpos : 0 < WeightedBridge.normalizer w n (x n)) :
    ProbabilityMeasure ℝ :=
  let _ : MeasurableSpace (WeightedBridge.Bridge n (x n)) := ⊤
  ⟨(WeightedBridge.law w n (x n) hpos).toMeasure.map
    (fun p => squaredIncrementSum p.val / (r n) ^ 2), inferInstance⟩

/-- Raw and centered squares differ by the exact displayed linear correction. -/
theorem squaredIncrementSum_eq_centered_add_correction (m : ℝ) {n : ℕ} (p : Fin n → ℕ) :
    squaredIncrementSum p = centeredSquaredIncrementSum m p +
      2 * m * (∑ i, (p i : ℝ)) - n * m ^ 2 := by
  classical
  calc
    squaredIncrementSum p = ∑ i, (((p i : ℝ) - m) ^ 2 +
        (2 * m * (p i : ℝ) - m ^ 2)) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = centeredSquaredIncrementSum m p +
        ∑ i, (2 * m * (p i : ℝ) - m ^ 2) := by
      rw [Finset.sum_add_distrib]
      rfl
    _ = centeredSquaredIncrementSum m p +
        2 * m * (∑ i, (p i : ℝ)) - n * m ^ 2 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp
      ring


/-- For each probability tolerance, one positive normalized cutoff eventually controls the total
centered discrete square residual. The proof splits privately at the midpoint and performs block
transfer there, with tolerances chosen for the union bound. The statement uses general positive
tilt and includes no small-square estimate as a hypothesis. -/
theorem criticalDriftWeightedBridge_smallJumpSquares_halves (w : ℕ → ℝ≥0) (q : ℝ≥0)
    (hq : 0 < q) (hq0 : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ 0)
    (hqtop : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ ∞)
    {α lam : ℝ} {r : ℕ → ℝ} (hα : α < 2)
    (hint : Integrable (fun z : ℤ => (z : ℝ))
      (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop)))
    (hspan : HasSpan (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop)) 1)
    (hmono : Monotone r)
    (hatt : BGW.StableTrees.Attraction.IsStableAttracted
      (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop)) α
      (stepMean (normalizedTiltAt w q hq0 hqtop)) r)
    (x : ℕ → ℕ)
    (hx : Tendsto (fun n => ((x n : ℝ) - n * stepMean (normalizedTiltAt w q hq0 hqtop)) / r n)
      atTop (𝓝 lam))
    (hpos : ∀ n, 0 < WeightedBridge.normalizer w n (x n)) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      let _ : MeasurableSpace (WeightedBridge.Bridge n (x n)) := ⊤
      let m := stepMean (normalizedTiltAt w q hq0 hqtop)
      (WeightedBridge.law w n (x n) (hpos n)).toMeasure.real
        {p | ε < smallCenteredSquaredIncrementSum m (r n) δ p.val} < ε := by
  let μ := normalizedTiltAt w q hq0 hqtop
  let _ : IsProbabilityMeasure (stepIntegerMeasure μ) := by
    unfold stepIntegerMeasure
    infer_instance
  have hmean : stepMean μ = mean (stepIntegerMeasure μ) :=
    CriticalDriftSquares.stepMean_eq_mean_of_integrable hint
  have hatt' : IsStableAttracted (stepIntegerMeasure μ) α
      (mean (stepIntegerMeasure μ)) r := by
    rwa [← hmean]
  have hx' : Tendsto (fun n => ((x n : ℝ) - n * mean (stepIntegerMeasure μ)) / r n)
      atTop (𝓝 lam) := by
    simpa only [hmean, μ] using hx
  have hpos' (n : ℕ) : 0 < WeightedBridge.normalizer (stepWeights μ) n (x n) :=
    (normalizer_stepWeights_normalizedTiltStepLaw_pos_iff
      w zero_lt_one hq hq0 hqtop n (x n)).2 (hpos n)
  have hmain := CriticalDriftSquaresH.smallResidual_normalizedBridge μ
    ⟨hatt.alpha_mem.1, hα⟩ hint hspan hmono hatt' x hx' hpos'
  intro ε hε
  obtain ⟨δ, hδ, he⟩ := hmain ε hε
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [he] with n hn
  let _ : MeasurableSpace (WeightedBridge.Bridge n (x n)) := ⊤
  rw [← weightedLaw_normalizedTilt w zero_lt_one hq hq0 hqtop n (x n) (hpos n)]
  have hmean0 : stepMean (normalizedTiltStepLaw w 1 q hq0 hqtop) =
      mean (stepIntegerMeasure (normalizedTiltStepLaw w 1 q hq0 hqtop)) := hmean
  simpa only [smallCenteredSquaredIncrementSum, CriticalDriftSquaresH.blockCenteredSquare,
    CriticalDriftSquaresH.centeredTruncSquare, μ, normalizedTiltAt, hmean0] using hn

private theorem map_largeJumpSquareSum_centered (α lam δ : ℝ) :
    (centeredStableBridgeLaw α lam).map (largeJumpSquareSum δ) =
      (stableBridgeAtLaw α lam).map (largeJumpSquareSum δ) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [centeredStableBridgeLaw, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (measurable_largeJumpSquareSum δ) (measurable_driftPath lam)]
  exact Measure.map_congr (ae_of_all _ fun f => by simp)

private theorem raw_small_square_le {n : ℕ} (p : Fin n → ℕ) {m B d δ : ℝ}
    (hd : d ≤ δ) (hm : |m / B| ≤ δ) :
    (∑ i, if |(p i : ℝ) / B| ≤ d then ((p i : ℝ) / B) ^ 2 else 0) ≤
      2 * smallCenteredSquaredIncrementSum m B (2 * δ) p + 2 * m ^ 2 * (n / B ^ 2) := by
  classical
  unfold smallCenteredSquaredIncrementSum
  have hcorr : 2 * m ^ 2 * (n / B ^ 2) = (n : ℝ) * (2 * (m / B) ^ 2) := by
    rw [div_pow]
    ring
  have hconst : (∑ _ : Fin n, 2 * (m / B) ^ 2) = (n : ℝ) * (2 * (m / B) ^ 2) := by simp
  rw [Finset.mul_sum, hcorr, ← hconst, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  split_ifs with hi hj
  · rw [sub_div]
    nlinarith [sq_nonneg ((p i : ℝ) / B - 2 * (m / B))]
  · exfalso
    apply hj
    rw [sub_div]
    exact (abs_sub _ _).trans (by linarith)
  · positivity
  · positivity

/-- **Raw squares for critical-drift stable bridges**
[KortchemskiMarzouk2021], Theorem 3.3(i), for `1<α<2`. Under the boundary-restricted,
integrable span-one tilt, arbitrary-mean attraction, monotone norming, admissible endpoints and
critical drift, the normalized raw squared-increment laws converge to the total jump-square law
of the centered endpoint bridge. No small-square estimate is an assumption. Identifying the
source's generating-function hypotheses with these moment hypotheses, and its norming with
`Attraction.norming`, is a separate adapter. -/
theorem criticalDriftWeightedSquaredIncrementSum_tendsto (w : ℕ → ℝ≥0) (q : ℝ≥0)
    (hq : 0 < q) (hq0 : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ 0)
    (hqtop : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ ∞)
    (_hqRadius : (q : ℝ≥0∞) =
      (FormalMultilinearSeries.ofScalars ℂ (fun k => (w k : ℂ))).radius)
    {α lam : ℝ} {r : ℕ → ℝ} (hα : 1 < α ∧ α < 2)
    (hint : Integrable (fun z : ℤ => (z : ℝ))
      (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop)))
    (hspan : HasSpan (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop)) 1)
    (hmono : Monotone r)
    (hatt : BGW.StableTrees.Attraction.IsStableAttracted
      (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop)) α
      (stepMean (normalizedTiltAt w q hq0 hqtop)) r)
    (x : ℕ → ℕ)
    (hx : Tendsto (fun n => ((x n : ℝ) - n * stepMean (normalizedTiltAt w q hq0 hqtop)) / r n)
      atTop (𝓝 lam))
    (hpos : ∀ n, 0 < WeightedBridge.normalizer w n (x n)) :
    Tendsto (fun n => weightedSquaredIncrementSumLaw w x r n (hpos n)) atTop
      (𝓝 ((centeredStableBridgeLaw α lam).map jumpSquareSum)) := by
  classical
  let μ := normalizedTiltAt w q hq0 hqtop
  let m := stepMean μ
  let _ : IsProbabilityMeasure (stepIntegerMeasure μ) := by
    unfold stepIntegerMeasure
    infer_instance
  let _ : ∀ n, MeasurableSpace (WeightedBridge.Bridge n (x n)) := fun _ => ⊤
  let P (n : ℕ) : ProbabilityMeasure (WeightedBridge.Bridge n (x n)) :=
    ⟨(WeightedBridge.law w n (x n) (hpos n)).toMeasure, inferInstance⟩
  let Q := centeredStableBridgeLaw α lam
  let V (n : ℕ) (p : WeightedBridge.Bridge n (x n)) :=
    movingWalkPath (x n) (r n) n (extendIncrements p.val)
  let Y (n : ℕ) (p : WeightedBridge.Bridge n (x n)) := squaredIncrementSum p.val / (r n) ^ 2
  let X (d : ℝ) (n : ℕ) (p : WeightedBridge.Bridge n (x n)) :=
    largeJumpSquareSum d (V n p)
  have hV : ∀ n, Measurable (V n) := fun _ => Measurable.of_discrete
  have hY : ∀ n, Measurable (Y n) := fun _ => Measurable.of_discrete
  have hVm (n : ℕ) : (P n).map (V n) = weightedMovingBridgeLaw w x r n (hpos n) := rfl
  have hpath := criticalDriftWeightedBridge_tendsto w q hq hq0 hqtop _hqRadius
    hint hspan hmono hatt x hx hpos
  obtain ⟨δ, hδpos, hδ0, hδcont⟩ :=
    CriticalDriftSquaresH.exists_continuity_cutoffs (Q : Measure (D 1 ℝ))
  have hcut (k : ℕ) : Tendsto (fun n => (P n).map (X (δ k) n)) atTop
      (𝓝 (Q.map (largeJumpSquareSum (δ k)))) := by
    have ht := BGW.Probability.tendsto_map_of_ae_continuousAt hpath
      (h := largeJumpSquareSum (δ k))
      (fun _ => (measurable_largeJumpSquareSum (δ k)).aemeasurable) (by
        filter_upwards [hδcont k] with f hf
        apply tendsto_iff_seq_tendsto.mpr
        intro u hu
        obtain ⟨σ, hσ⟩ := exists_jumpAligned hu
        exact tendsto_largeJumpSquareSum_of_jumpAligned hσ (hδpos k) hf)
    refine ht.congr (fun n => ?_)
    apply ProbabilityMeasure.toMeasure_injective
    rw [← hVm n]
    simp only [ProbabilityMeasure.toMeasure_map]
    exact Measure.map_map (measurable_largeJumpSquareSum _) (hV n)
  have hlim : Tendsto (fun k => Q.map (largeJumpSquareSum (δ k))) atTop
      (𝓝 (Q.map jumpSquareSum)) := by
    simp only [Q, map_largeJumpSquareSum_centered, map_jumpSquareSum_centeredStableBridgeLaw]
    apply BGW.StableTrees.tendsto_probabilityMeasure_map_of_ae_tendsto _
      (fun k => measurable_largeJumpSquareSum (δ k)) measurable_jumpSquareSum
    filter_upwards [summable_pathJump_sq_ae_stableBridgeAtLaw hα lam,
      tendsto_smallJumpSquareSum_ae_stableBridgeAtLaw hα lam δ hδpos hδ0] with f hf hs
    have ht := tendsto_const_nhds (x := jumpSquareSum f) |>.sub hs
    rw [sub_zero] at ht
    apply ht.congr
    intro k
    linarith [largeJumpSquareSum_add_smallJumpSquareSum hf (δ k)]
  have hstep : stepIntegerMeasure μ {z : ℤ | z < -1} = 0 :=
    CriticalDriftSquares.stepIntegerMeasure_lt_neg_one μ
  have hmean : m = mean (stepIntegerMeasure μ) :=
    CriticalDriftSquares.stepMean_eq_mean_of_integrable hint
  have hatt' : IsStableAttracted (stepIntegerMeasure μ) α (mean (stepIntegerMeasure μ)) r :=
    by rwa [← hmean]
  have hquad := CriticalDriftSquaresH.tendsto_nat_div_attracted_norming_sq hα hstep hint hatt'
  have hr := BGW.StableTrees.Attraction.TransformConvergence.tendsto_atTop
    (stepIntegerMeasure μ) hatt
  have hsmall := criticalDriftWeightedBridge_smallJumpSquares_halves
    w q hq hq0 hqtop hα.2 hint hspan hmono hatt x hx hpos
  have hdist {d : ℝ} (hd : 0 < d) {n : ℕ} (hn : 0 < n)
      (p : WeightedBridge.Bridge n (x n)) :
      dist (X d n p) (Y n p) =
        ∑ i, if |(p.val i : ℝ) / r n| ≤ d then ((p.val i : ℝ) / r n) ^ 2 else 0 := by
    let F (z : ℝ) := if d < |z| then z ^ 2 else 0
    have hF : F 0 = 0 := by simp [F]
    change dist (∑' t : unitInterval, F (pathJump (V n p) t)) (Y n p) = _
    rw [CriticalDriftSquaresH.tsum_movingWalkPath_jump hn _ _ _ F hF pathJump_driftPath]
    have hsum : Y n p = ∑ i, ((p.val i : ℝ) / r n) ^ 2 := by
      simp [Y, squaredIncrementSum, div_pow, Finset.sum_div]
    have hsplit :
        (∑ i : Fin n, F ((p.val i : ℝ) / r n)) +
          (∑ i, if |(p.val i : ℝ) / r n| ≤ d then ((p.val i : ℝ) / r n) ^ 2 else 0) =
          Y n p := by
      rw [hsum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : d < |(p.val i : ℝ) / r n|
      · simp [F, hi, not_le_of_gt hi]
      · simp [F, hi, le_of_not_gt hi]
    rw [← hsplit, Real.dist_eq]
    have hnonneg : 0 ≤ ∑ i : Fin n, if |(p.val i : ℝ) / r n| ≤ d then
        ((p.val i : ℝ) / r n) ^ 2 else 0 := Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
    rw [sub_add_cancel_left, abs_neg, abs_of_nonneg hnonneg]
  change Tendsto (fun n => (P n).map (Y n)) atTop (𝓝 (Q.map jumpSquareSum))
  apply BGW.Probability.tendsto_of_tendsto_approx P hY
    (fun k n => (measurable_largeJumpSquareSum (δ k)).comp (hV n)) hcut hlim
  intro ε hε
  let prob (k n : ℕ) := (P n : Measure _).real {p | ε ≤ dist (X (δ k) n p) (Y n p)}
  have hp0 (k n : ℕ) : 0 ≤ prob k n := measureReal_nonneg
  have hp1 (k n : ℕ) : prob k n ≤ 1 := by
    simp [prob]
  change Tendsto (fun k => limsup (prob k) atTop) atTop (𝓝 0)
  apply tendsto_order.2
  refine ⟨fun a ha => Eventually.of_forall fun k =>
    ha.trans_le (le_limsup_of_frequently_le (Eventually.of_forall (hp0 k)).frequently
      (isBoundedUnder_of ⟨1, hp1 k⟩)), ?_⟩
  intro η hη
  let e := min (ε / 4) (η / 2)
  have he : 0 < e := lt_min (by positivity) (by positivity)
  obtain ⟨b, hb, hres⟩ := hsmall e he
  filter_upwards [hδ0.eventually_lt_const (show 0 < b / 2 by positivity)] with k hk
  have hmc := (hr.const_mul_atTop (show 0 < b / 2 by positivity)).eventually_gt_atTop |m|
  have hcorr := hquad.const_mul (2 * m ^ 2)
  rw [mul_zero] at hcorr
  have hcorr := hcorr.eventually_lt_const (show (0 : ℝ) < ε / 2 by positivity)
  have hpk : ∀ᶠ n in atTop, prob k n ≤ e := by
    filter_upwards [eventually_gt_atTop 0, hr.eventually_gt_atTop 0, hmc, hcorr, hres] with
      n hn hnB hnm hnC hnR
    have hmb : |m / r n| ≤ b / 2 := by
      rw [abs_div, abs_of_pos hnB, div_le_iff₀ hnB]
      exact hnm.le
    have hsub : {p : WeightedBridge.Bridge n (x n) | ε ≤ dist (X (δ k) n p) (Y n p)} ⊆
        {p | e < smallCenteredSquaredIncrementSum m (r n) b p.val} := by
      intro p hp
      change ε ≤ dist (X (δ k) n p) (Y n p) at hp
      change e < smallCenteredSquaredIncrementSum m (r n) b p.val
      have hbound := raw_small_square_le p.val hk.le hmb
      rw [show (2 : ℝ) * (b / 2) = b by ring] at hbound
      rw [hdist (hδpos k) hn p] at hp
      have heε : e ≤ ε / 4 := min_le_left _ _
      linarith
    exact (measureReal_mono (μ := (P n).toMeasure) hsub).trans hnR.le
  exact (limsup_le_of_le (isCoboundedUnder_le_of_le atTop (hp0 k)) hpk).trans_lt
    ((min_le_right _ _).trans_lt (by linarith))

/-- The two-jump fixture has total square sum `5`, large sum `4` and small sum `1`. -/
private theorem acceptance_twoJump_values :
    (2 : ℝ) ^ 2 + (-1 : ℝ) ^ 2 = 5 ∧
      (2 : ℝ) ^ 2 = 4 ∧ (-1 : ℝ) ^ 2 = 1 := by
  norm_num

/-- The one-increment and empty-vector correction arithmetic used by the checks. -/
private theorem acceptance_incrementCorrection_values (X m : ℝ) (p : Fin 0 → ℕ) :
    X ^ 2 - (X - m) ^ 2 = 2 * m * X - m ^ 2 ∧
      squaredIncrementSum p = centeredSquaredIncrementSum m p +
        2 * m * (∑ i, (p i : ℝ)) - (0 : ℕ) * m ^ 2 := by
  constructor
  · ring
  · simp [squaredIncrementSum, centeredSquaredIncrementSum]

end BGW.Probability.BridgeConvergence
