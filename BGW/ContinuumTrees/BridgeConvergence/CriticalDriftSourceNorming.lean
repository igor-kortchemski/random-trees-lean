/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.Attraction.GeneratingFunctionSource
public import BGW.ContinuumTrees.BridgeConvergence.CriticalDrift
public import BGW.ContinuumTrees.BridgeConvergence.CriticalDriftSquares
public import BGW.StableTrees.StableBridgeAt
public import Mathlib.Analysis.Analytic.OfScalars

import all BGW.ContinuumTrees.BridgeConvergence.CriticalDriftSourceNormingAux
import all BGW.ContinuumTrees.BridgeConvergence.CriticalDriftAuxLLT

/-!
# Norming at the critical-drift boundary

The boundary-tilt generating function and the path and raw-square bridge limits in
[KortchemskiMarzouk2021], Theorem 3.3(i). The infinite-variance wrappers transport the canonical
norming through its ratio to the source norming without assuming monotonicity of that scale.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace BGW.Probability.BridgeConvergence

open BGW.Skorokhod BGW.Probability.RandomWalk
open BGW.StableTrees.Attraction (generatingFunction IsGeneratingFunctionStable norming)

/-! ### §C. The boundary tilt in source form -/

/-- The generating function of the normalized tilt of `w` at `q` is `G(q s)/G(q)`, where
`G(s) = Σ w_k s^k`: the source's boundary form at `ρ = q` is the offspring form for this law.
At the endpoint `s = 0`, the source expansion extends by setting
`L 1 := generatingFunction ν 0 - 1 + mean ν`, leaving every tail condition unchanged. -/
theorem generatingFunction_stepIntegerMeasure_tilt (w : ℕ → ℝ≥0) (q : ℝ≥0)
    (hq0 : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ 0)
    (hqtop : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ ∞)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    generatingFunction
      (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop)) s =
      (∑' k : ℕ, (w k : ℝ) * ((q : ℝ) * s) ^ k) /
        ∑' k : ℕ, (w k : ℝ) * (q : ℝ) ^ k := by
  let μ := normalizedTiltAt w q hq0 hqtop
  have hmass : (WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q)).toReal =
      ∑' k : ℕ, (w k : ℝ) * (q : ℝ) ^ k := by
    rw [WeightedBridge.stepTotalMass, ENNReal.tsum_toReal_eq]
    · apply tsum_congr
      intro k
      simp only [WeightedBridge.tilt, one_mul, ENNReal.coe_toReal, NNReal.coe_mul,
        NNReal.coe_pow]
      ring
    · exact fun k => ENNReal.coe_ne_top
  have hint : Integrable (fun k : ℕ => s ^ k) μ.toMeasure := by
    apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
    filter_upwards with k
    rw [norm_pow, Real.norm_of_nonneg hs.1]
    exact pow_le_one₀ hs.1 hs.2
  change (∫ z : ℤ, s ^ z ∂(stepIntegerMeasure μ)) = _
  unfold stepIntegerMeasure
  rw [integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  simp only [zpow_natCast]
  rw [PMF.integral_eq_tsum μ _ hint]
  simp only [normalizedTiltAt, normalizedTiltStepLaw, WeightedBridge.normalizedStepLaw_apply,
    ENNReal.toReal_div, WeightedBridge.tilt, one_mul, ENNReal.coe_toReal, NNReal.coe_mul,
    NNReal.coe_pow, smul_eq_mul, μ]
  rw [hmass, ← tsum_div_const]
  apply tsum_congr
  intro k
  rw [mul_pow]
  ring

/-! ### §D. Source wrappers for the critical-drift bridge -/

/-- **Critical-drift path limit with the source norming** ([KortchemskiMarzouk2021],
Theorem 3.3(i), path statement, infinite variance). At the boundary tilt, if the step law
satisfies the generating-function expansion with index `α > 1` and infinite variance, `r` is a
divergent sequence with `r_n^α ∼ n L(r_n)`, and `(x_n - n m)/r_n → λ`, then
`(S_⌊nt⌋ - x_n t)/r_n` under the weighted bridge converges to the centered `α`-stable bridge.
No monotonicity of `r` is assumed. -/
theorem criticalDriftWeightedBridge_tendsto_of_isGeneratingFunctionStable
    (w : ℕ → ℝ≥0) (q : ℝ≥0) (hq : 0 < q)
    (hq0 : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ 0)
    (hqtop : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ ∞)
    (hqRadius : (q : ℝ≥0∞) =
      (FormalMultilinearSeries.ofScalars ℂ (fun k => (w k : ℂ))).radius)
    {α lam : ℝ} {L : ℝ → ℝ} {r : ℕ → ℝ} (hα : 1 < α)
    (hgf : IsGeneratingFunctionStable (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop)) α L)
    (hsq : α = 2 → ¬ Integrable (fun z : ℤ => (z : ℝ) ^ 2)
      (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop)))
    (hspan : HasSpan (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop)) 1)
    (hr : Tendsto r atTop atTop)
    (hrL : Asymptotics.IsEquivalent atTop (fun n => r n ^ α) (fun n => (n : ℝ) * L (r n)))
    (x : ℕ → ℕ)
    (hx : Tendsto (fun n => ((x n : ℝ) -
      n * stepMean (normalizedTiltAt w q hq0 hqtop)) / r n)
      atTop (𝓝 lam))
    (hpos : ∀ n, 0 < WeightedBridge.normalizer w n (x n)) :
    Tendsto (fun n => weightedMovingBridgeLaw w x r n (hpos n)) atTop
      (𝓝 (centeredStableBridgeLaw α lam)) := by
  let ν := normalizedTiltAt w q hq0 hqtop
  let ρ := stepIntegerMeasure ν
  let B := norming ρ α
  let _ : IsProbabilityMeasure ρ := by
    unfold ρ stepIntegerMeasure
    infer_instance
  have hnat : ρ {z : ℤ | z < 0} = 0 := by
    unfold ρ stepIntegerMeasure
    rw [Measure.map_apply (measurable_of_countable _) (Set.to_countable _).measurableSet]
    have he : (fun k : ℕ => (k : ℤ)) ⁻¹' {z : ℤ | z < 0} = ∅ := by
      ext k
      simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      omega
    rw [he, measure_empty]
  have hint : Integrable (fun z : ℤ => (z : ℝ)) ρ := hgf.integrable hnat hα
  have hm : stepMean ν = mean ρ := stepMean_eq_mean_of_integrable hint
  have hatt_print : BGW.StableTrees.Attraction.IsStableAttracted ρ α (mean ρ) r :=
    hgf.isStableAttracted hnat hα hsq (r := r) hr hrL
  have hatt' : BGW.StableTrees.Attraction.IsStableAttracted ρ α (mean ρ) B :=
    BGW.StableTrees.Attraction.Norming.locallimit_i ρ
      (stepIntegerMeasure_neg_one ν) hint ⟨r, hatt_print⟩
  have hatt : BGW.StableTrees.Attraction.IsStableAttracted ρ α (stepMean ν) B := by
    rw [hm]
    exact hatt'
  have hmono : Monotone B :=
    (BGW.StableTrees.Attraction.Norming.locallimit_ii ρ
      (stepIntegerMeasure_neg_one ν) hint ⟨B, hatt'⟩).1
  have hratio : Tendsto (fun n => B n / r n) atTop (𝓝 1) :=
    hgf.tendsto_norming_div hnat hα hsq (r := r) hr hrL
  obtain ⟨N, hN⟩ := hatt'.pos
  have hB : ∀ᶠ n in atTop, B n ≠ 0 := by
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (hN n hn).ne'
  have hxB : Tendsto (fun n => ((x n : ℝ) - n * stepMean ν) / B n)
      atTop (𝓝 lam) := by
    have hxB0 := hx.div hratio one_ne_zero
    simp only [div_one] at hxB0
    apply hxB0.congr'
    filter_upwards [hB, hr.eventually_gt_atTop 0] with n hn hrn
    change (((x n : ℝ) - n * stepMean ν) / r n) / (B n / r n) =
      ((x n : ℝ) - n * stepMean ν) / B n
    field_simp
  have hcanon := criticalDriftWeightedBridge_tendsto w q hq hq0 hqtop hqRadius
    hint hspan hmono hatt x hxB hpos
  exact tendsto_weightedMovingBridgeLaw_of_ratio hpos hcanon hratio hB

/-- **Finite-variance critical-drift path limit with the source norming**
([KortchemskiMarzouk2021], Theorem 3.3(i), case `G''(ρ) < ∞`). With `r_n = √(n σ²/2)`
the limit is the centered `2`-stable bridge, i.e. `√2` times the standard Brownian bridge for
every `λ` (through `centeredStableBridgeLaw_two`). This is only the adapter
of `criticalDriftWeightedBridge_tendsto_of_integrable_sq`, rewritten by
`norming_eq_sqrt_variance`. The expansion is not needed in this case. -/
theorem criticalDriftWeightedBridge_tendsto_sqrt_variance (w : ℕ → ℝ≥0) (q : ℝ≥0)
    (hq : 0 < q) (hq0 : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ 0)
    (hqtop : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ ∞)
    (hqRadius : (q : ℝ≥0∞) =
      (FormalMultilinearSeries.ofScalars ℂ (fun k => (w k : ℂ))).radius) {lam : ℝ}
    (hsq : Integrable (fun z : ℤ => (z : ℝ) ^ 2)
      (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop)))
    (hspan : HasSpan (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop)) 1)
    (x : ℕ → ℕ)
    (hx : Tendsto (fun n => ((x n : ℝ) - n * stepMean (normalizedTiltAt w q hq0 hqtop)) /
        Real.sqrt (n * RandomWalk.variance (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop)) /
          2))
      atTop (𝓝 lam))
    (hpos : ∀ n, 0 < WeightedBridge.normalizer w n (x n)) :
    Tendsto (fun n => weightedMovingBridgeLaw w x (fun n => Real.sqrt
        (n * RandomWalk.variance (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop)) / 2))
        n (hpos n)) atTop
      (𝓝 (centeredStableBridgeLaw 2 lam)) := by
  have hx' : Tendsto (fun n => ((x n : ℝ) -
      n * stepMean (normalizedTiltAt w q hq0 hqtop)) /
      norming (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop)) 2 n)
      atTop (𝓝 lam) := by
    simpa only [BGW.StableTrees.Attraction.norming_eq_sqrt_variance hsq] using hx
  have hscale : norming (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop)) 2 =
      (fun n : ℕ => Real.sqrt (n * RandomWalk.variance
        (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop)) / 2)) :=
    funext fun n => BGW.StableTrees.Attraction.norming_eq_sqrt_variance hsq 2 n
  have hout := criticalDriftWeightedBridge_tendsto_of_integrable_sq w q hq hq0 hqtop
    hqRadius hsq hspan x hx' hpos
  rw [hscale] at hout
  exact hout

/-- **Raw squares with the source norming** ([KortchemskiMarzouk2021], Theorem 3.3(i), `α < 2`).
Under the expansion with `1 < α < 2` (infinite variance is then automatic) and the source
norming, `r_n^{-2} Σ_k X_k²` converges in law to the jump-square sum of the centered stable
bridge. No monotonicity of `r` is assumed. -/
theorem criticalDriftWeightedSquaredIncrementSum_tendsto_of_isGeneratingFunctionStable
    (w : ℕ → ℝ≥0) (q : ℝ≥0) (hq : 0 < q)
    (hq0 : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ 0)
    (hqtop : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ ∞)
    (hqRadius : (q : ℝ≥0∞) =
      (FormalMultilinearSeries.ofScalars ℂ (fun k => (w k : ℂ))).radius)
    {α lam : ℝ} {L : ℝ → ℝ} {r : ℕ → ℝ} (hα : 1 < α ∧ α < 2)
    (hgf : IsGeneratingFunctionStable (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop)) α L)
    (hspan : HasSpan (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop)) 1)
    (hr : Tendsto r atTop atTop)
    (hrL : Asymptotics.IsEquivalent atTop (fun n => r n ^ α) (fun n => (n : ℝ) * L (r n)))
    (x : ℕ → ℕ)
    (hx : Tendsto (fun n => ((x n : ℝ) -
      n * stepMean (normalizedTiltAt w q hq0 hqtop)) / r n)
      atTop (𝓝 lam))
    (hpos : ∀ n, 0 < WeightedBridge.normalizer w n (x n)) :
    Tendsto (fun n => weightedSquaredIncrementSumLaw w x r n (hpos n)) atTop
      (𝓝 ((centeredStableBridgeLaw α lam).map jumpSquareSum)) := by
  let ν := normalizedTiltAt w q hq0 hqtop
  let ρ := stepIntegerMeasure ν
  let B := norming ρ α
  let _ : IsProbabilityMeasure ρ := by
    unfold ρ stepIntegerMeasure
    infer_instance
  have hnat : ρ {z : ℤ | z < 0} = 0 := by
    unfold ρ stepIntegerMeasure
    rw [Measure.map_apply (measurable_of_countable _) (Set.to_countable _).measurableSet]
    have he : (fun k : ℕ => (k : ℤ)) ⁻¹' {z : ℤ | z < 0} = ∅ := by
      ext k
      simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      omega
    rw [he, measure_empty]
  have hint : Integrable (fun z : ℤ => (z : ℝ)) ρ := hgf.integrable hnat hα.1
  have hsq : α = 2 → ¬ Integrable (fun z : ℤ => (z : ℝ) ^ 2) ρ := by
    intro _ hs
    exact hα.2.ne (hgf.eq_two_of_integrable_sq hnat hs)
  have hm : stepMean ν = mean ρ := stepMean_eq_mean_of_integrable hint
  have hatt_print : BGW.StableTrees.Attraction.IsStableAttracted ρ α (mean ρ) r :=
    hgf.isStableAttracted hnat hα.1 hsq (r := r) hr hrL
  have hatt' : BGW.StableTrees.Attraction.IsStableAttracted ρ α (mean ρ) B :=
    BGW.StableTrees.Attraction.Norming.locallimit_i ρ
      (stepIntegerMeasure_neg_one ν) hint ⟨r, hatt_print⟩
  have hatt : BGW.StableTrees.Attraction.IsStableAttracted ρ α (stepMean ν) B := by
    rw [hm]
    exact hatt'
  have hmono : Monotone B :=
    (BGW.StableTrees.Attraction.Norming.locallimit_ii ρ
      (stepIntegerMeasure_neg_one ν) hint ⟨B, hatt'⟩).1
  have hratio : Tendsto (fun n => B n / r n) atTop (𝓝 1) :=
    hgf.tendsto_norming_div hnat hα.1 hsq (r := r) hr hrL
  obtain ⟨N, hN⟩ := hatt'.pos
  have hB : ∀ᶠ n in atTop, B n ≠ 0 := by
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (hN n hn).ne'
  have hxB : Tendsto (fun n => ((x n : ℝ) - n * stepMean ν) / B n)
      atTop (𝓝 lam) := by
    have hxB0 := hx.div hratio one_ne_zero
    simp only [div_one] at hxB0
    apply hxB0.congr'
    filter_upwards [hB, hr.eventually_gt_atTop 0] with n hn hrn
    change (((x n : ℝ) - n * stepMean ν) / r n) / (B n / r n) =
      ((x n : ℝ) - n * stepMean ν) / B n
    field_simp
  have hcanon := criticalDriftWeightedSquaredIncrementSum_tendsto w q hq hq0 hqtop hqRadius
    hα hint hspan hmono hatt x hxB hpos
  exact tendsto_weightedSquaredIncrementSumLaw_of_ratio hpos hcanon hratio hB

end BGW.Probability.BridgeConvergence
