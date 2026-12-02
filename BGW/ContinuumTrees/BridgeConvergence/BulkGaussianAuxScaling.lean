/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.BridgeConvergence.BulkGaussianAuxDensity
public import BGW.Skorokhod.ScalingMultiplication

import BGW.Probability.SkorokhodRepresentation
import BGW.StableTrees.StableProcessLimits

/-!
# Change of norming for moving bridges

Changing the spatial norming of a moving bridge multiplies its paths by the ratio of normings.
When this ratio tends to one, weak convergence of the bridge laws is unaffected; this is the case
for the row-wise variance norming `√(n Var(ν_n))` of exponentially tilted rows.

## Main statements

* `movingBridgeLaw_map_mulPath`: the bridge law with a second norming is a spatial rescaling.
* `tendsto_map_mulPath`: weak convergence survives spatial factors tending to one.
* `tendsto_bulkNorm_div_movingVariance`: the fixed and row-wise variance normings are equivalent.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace BGW.Probability.BridgeConvergence

open BGW.Skorokhod BGW.Probability.RealWalk

/-- Multiplication of unit-interval real paths by a constant is measurable. -/
theorem measurable_mulPath (c : ℝ) : Measurable (mulPath (T := 1) c) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (mulPath (T := 1) c)
      (inferInstance : MeasurableSpace (D 1 ℝ)) ≤ (inferInstance : MeasurableSpace (D 1 ℝ))
  conv_lhs =>
    rw [measurableSpace_eq_iSup_comap_eval (T := 1) (E := ℝ) (S := Set.univ)
      dense_univ (by norm_num) (by simp)]
  simp only [MeasurableSpace.comap_iSup, iSup_le_iff, MeasurableSpace.comap_comp,
    Function.comp_def]
  intro t _
  have hm : Measurable (fun x : D 1 ℝ => c * x t) := (measurable_eval t).const_mul c
  exact hm.comap_le

/-- Changing the norming of a moving path multiplies it by the ratio of normings. -/
theorem movingWalkPath_eq_mulPath (m : ℕ) {B : ℝ} (B' : ℝ) (hB : B ≠ 0) (n : ℕ)
    (ω : ℕ → ℕ) :
    movingWalkPath m B' n ω = mulPath (B / B') (movingWalkPath m B n ω) := by
  ext t
  change partialSum (fun i => (ω i : ℝ)) ⌊(n : ℝ) * (t : ℝ)⌋₊ / B' - (m : ℝ) / B' * (t : ℝ) =
    B / B' * (partialSum (fun i => (ω i : ℝ)) ⌊(n : ℝ) * (t : ℝ)⌋₊ / B - (m : ℝ) / B * (t : ℝ))
  by_cases hB' : B' = 0
  · simp [hB']
  · field_simp

/-- The moving bridge law with a second norming is the spatial rescaling of the first one. -/
theorem movingBridgeLaw_map_mulPath (μ : PMF ℕ) (m : ℕ → ℕ) (B B' : ℕ → ℝ)
    {n : ℕ} (hpos : 0 < WeightedBridge.normalizer (stepWeights μ) n (m n)) (hB : B n ≠ 0) :
    (movingBridgeLaw μ m B n hpos).map (mulPath (B n / B' n)) =
      movingBridgeLaw μ m B' n hpos := by
  let _ : MeasurableSpace (WeightedBridge.Bridge n (m n)) := ⊤
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  change Measure.map (mulPath (B n / B' n))
      ((WeightedBridge.law (stepWeights μ) n (m n) hpos).toMeasure.map
        (fun p => movingWalkPath (m n) (B n) n (extendIncrements p.val))) =
    (WeightedBridge.law (stepWeights μ) n (m n) hpos).toMeasure.map
      (fun p => movingWalkPath (m n) (B' n) n (extendIncrements p.val))
  rw [Measure.map_map (measurable_mulPath _) measurable_from_top]
  congr 1
  funext p
  exact (movingWalkPath_eq_mulPath (m n) (B' n) hB n _).symm

/-- **Spatial factors tending to one.** Weak convergence of unit-interval path laws survives
multiplication of the paths by constants tending to one. -/
theorem tendsto_map_mulPath {P : ℕ → ProbabilityMeasure (D 1 ℝ)}
    {Q : ProbabilityMeasure (D 1 ℝ)} (hPQ : Tendsto P atTop (𝓝 Q)) {c : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 1)) :
    Tendsto (fun n => (P n).map (mulPath (c n))) atTop (𝓝 Q) := by
  obtain ⟨X, Y, hXm, hYm, hXlaw, hYlaw, hXY⟩ :=
    BGW.Probability.exists_tendsto_ae_of_tendsto hPQ
  let V : ProbabilityMeasure unitInterval := ⟨volume, inferInstance⟩
  have hlim := BGW.StableTrees.tendsto_probabilityMeasure_map_of_ae_tendsto V
    (g := fun n ω => mulPath (c n) (X n ω)) (f := Y)
    (fun n => (measurable_mulPath (c n)).comp (hXm n)) hYm (by
      filter_upwards [hXY] with ω hω
      exact tendsto_mulPath_one zero_le_one hω hc)
  have hleft (n : ℕ) : V.map (fun ω => mulPath (c n) (X n ω)) = (P n).map (mulPath (c n)) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [← hXlaw n, Measure.map_map (measurable_mulPath (c n)) (hXm n)]
    rfl
  have hright : V.map Y = Q := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ← hYlaw]
    rfl
  simpa only [hleft, hright] using hlim

/-- The fixed norming `σ√n` and the row-wise variance norming `√(n Var(ν_n))` of vanishing
exponential tilts are asymptotically equivalent. -/
theorem tendsto_bulkNorm_div_movingVariance (μ : PMF ℕ) (θ : ℕ → ℝ)
    (hμexp : ∃ η : ℝ, HasExponentialMomentNeighborhood μ η)
    (hθ : Tendsto θ atTop (𝓝 0))
    (hθsum : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal))
    {σ : ℝ} (hσ : 0 < σ) (hvar : stepVariance μ = σ ^ 2) :
    Tendsto (fun n => bulkNorm σ n /
      bulkNorm (Real.sqrt (stepVariance (movingStepLaw μ θ hθsum n))) n) atTop (𝓝 1) := by
  obtain ⟨η, hη, hμ⟩ := hμexp
  have hV : Tendsto (fun n => stepVariance (movingStepLaw μ θ hθsum n)) atTop
      (𝓝 (σ ^ 2)) := by
    rw [← hvar]
    have h2 := tendsto_stepRawMoment_tilted μ hη hμ θ hθ hθsum 2
    have h1 := tendsto_stepMean_tilted μ hη hμ θ hθ hθsum
    simp only [stepRawMoment_two] at h2
    exact h2.sub (h1.pow 2)
  have hsq : Tendsto (fun n => Real.sqrt (stepVariance (movingStepLaw μ θ hθsum n))) atTop
      (𝓝 σ) := by
    have h := hV.sqrt
    rwa [Real.sqrt_sq hσ.le] at h
  have hlim : Tendsto (fun n => σ / Real.sqrt (stepVariance (movingStepLaw μ θ hθsum n)))
      atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := σ)).div hsq hσ.ne'
    rwa [div_self hσ.ne'] at h
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hsq.eventually (lt_mem_nhds hσ)] with n hn hVn
  have hs : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  rw [bulkNorm_eq_mul_sqrt hσ, bulkNorm_eq_mul_sqrt hVn, mul_div_mul_right _ _ hs]

end BGW.Probability.BridgeConvergence
