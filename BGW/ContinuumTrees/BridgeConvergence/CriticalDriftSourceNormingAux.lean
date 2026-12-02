/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.BridgeConvergence.CriticalDrift
public import BGW.ContinuumTrees.BridgeConvergence.CriticalDriftSquares

import BGW.ContinuumTrees.BridgeConvergence.BulkGaussianAuxScaling
import BGW.Probability.WeakConvergence

/-!
# Private scale transport for the bridge wrappers
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal

namespace BGW.Probability.BridgeConvergence

open BGW.Skorokhod BGW.Probability.RandomWalk
/-- Changing the norming of a direct weighted moving bridge multiplies its paths by the ratio. -/
private theorem weightedMovingBridgeLaw_map_mulPath (w : ℕ → ℝ≥0) (x : ℕ → ℕ)
    (B B' : ℕ → ℝ) {n : ℕ} (hpos : 0 < WeightedBridge.normalizer w n (x n))
    (hB : B n ≠ 0) :
    (weightedMovingBridgeLaw w x B n hpos).map (mulPath (B n / B' n)) =
      weightedMovingBridgeLaw w x B' n hpos := by
  let _ : MeasurableSpace (WeightedBridge.Bridge n (x n)) := ⊤
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  change Measure.map (mulPath (B n / B' n))
      ((WeightedBridge.law w n (x n) hpos).toMeasure.map
        (fun p => movingWalkPath (x n) (B n) n (extendIncrements p.val))) =
    (WeightedBridge.law w n (x n) hpos).toMeasure.map
      (fun p => movingWalkPath (x n) (B' n) n (extendIncrements p.val))
  rw [Measure.map_map (measurable_mulPath _) measurable_from_top]
  congr 1
  funext p
  exact (movingWalkPath_eq_mulPath (x n) (B' n) hB n _).symm

/-- A ratio tending to one transports convergence of direct weighted moving bridge laws. -/
private theorem tendsto_weightedMovingBridgeLaw_of_ratio {w : ℕ → ℝ≥0} {x : ℕ → ℕ} {B r : ℕ → ℝ}
    {Q : ProbabilityMeasure (D 1 ℝ)}
    (hpos : ∀ n, 0 < WeightedBridge.normalizer w n (x n))
    (hcanon : Tendsto (fun n => weightedMovingBridgeLaw w x B n (hpos n)) atTop (𝓝 Q))
    (hratio : Tendsto (fun n => B n / r n) atTop (𝓝 1))
    (hB : ∀ᶠ n in atTop, B n ≠ 0) :
    Tendsto (fun n => weightedMovingBridgeLaw w x r n (hpos n)) atTop (𝓝 Q) := by
  have hmap := tendsto_map_mulPath hcanon hratio
  apply hmap.congr'
  filter_upwards [hB] with n hn
  exact weightedMovingBridgeLaw_map_mulPath w x B r (hpos n) hn

/-- Scalar multiplication by deterministic factors is preserved by convergence in law. -/
private theorem tendsto_map_mul_of_tendsto {μ : ℕ → ProbabilityMeasure ℝ}
    {P : ProbabilityMeasure ℝ} {c : ℕ → ℝ} {a : ℝ}
    (hμ : Tendsto μ atTop (𝓝 P)) (hc : Tendsto c atTop (𝓝 a)) :
    Tendsto (fun n => (μ n).map (fun y => y * c n)) atTop
      (𝓝 (P.map (fun y => y * a))) := by
  have hμid : Tendsto (fun n => (μ n).map (fun y : ℝ => y)) atTop (𝓝 P) := by
    apply hμ.congr'
    exact Filter.Eventually.of_forall fun n => by
      symm
      apply Subtype.ext
      change Measure.map (fun y : ℝ => y) (μ n : Measure ℝ) = (μ n : Measure ℝ)
      rw [Measure.map_id']
  have hpair := BGW.Probability.tendsto_map_prodMk_of_tendsto_of_error μ
    (X := fun _ y => y) (Y := fun n _ => c n)
    (fun _ => measurable_id) (fun _ => measurable_const) hμid (by
      intro ε hε
      have hevent : ∀ᶠ n in atTop, dist (c n) a < ε := (Metric.tendsto_nhds.1 hc) ε hε
      have hzero : ∀ᶠ n in atTop,
          (μ n : Measure ℝ).real {y | ε < dist (c n) a} = 0 := by
        filter_upwards [hevent] with n hn
        have hset : {y : ℝ | ε < dist (c n) a} = ∅ := by
          ext y
          simp [not_lt_of_ge hn.le]
        simp [hset]
      exact tendsto_const_nhds.congr' (hzero.mono fun _ hn => hn.symm))
  have hmul : Continuous (fun p : ℝ × ℝ => p.1 * p.2) := by fun_prop
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (fun n => (μ n).map (fun y => (y, c n))) (P.map (fun y => (y, a))) hpair hmul
  have hseq (n : ℕ) :
      ((μ n).map (fun y => (y, c n))).map (fun p : ℝ × ℝ => p.1 * p.2) =
        (μ n).map (fun y => y * c n) := by
    apply Subtype.ext
    change Measure.map (fun p : ℝ × ℝ => p.1 * p.2)
        (Measure.map (fun y : ℝ => (y, c n)) (μ n : Measure ℝ)) =
      Measure.map (fun y : ℝ => y * c n) (μ n : Measure ℝ)
    rw [Measure.map_map hmul.measurable (by fun_prop)]
    rfl
  have hlim : (P.map (fun y => (y, a))).map (fun p : ℝ × ℝ => p.1 * p.2) =
      P.map (fun y => y * a) := by
    apply Subtype.ext
    change Measure.map (fun p : ℝ × ℝ => p.1 * p.2)
        (Measure.map (fun y : ℝ => (y, a)) (P : Measure ℝ)) =
      Measure.map (fun y : ℝ => y * a) (P : Measure ℝ)
    rw [Measure.map_map hmul.measurable (by fun_prop)]
    rfl
  simpa only [hseq, hlim] using hmap

/-- Changing a squared norming multiplies the raw-square law by the squared ratio. -/
private theorem weightedSquaredIncrementSumLaw_map_mul (w : ℕ → ℝ≥0) (x : ℕ → ℕ)
    (B B' : ℕ → ℝ) {n : ℕ} (hpos : 0 < WeightedBridge.normalizer w n (x n))
    (hB : B n ≠ 0) :
    (weightedSquaredIncrementSumLaw w x B n hpos).map
        (fun y => y * (B n / B' n) ^ 2) = weightedSquaredIncrementSumLaw w x B' n hpos := by
  let _ : MeasurableSpace (WeightedBridge.Bridge n (x n)) := ⊤
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  change Measure.map (fun y : ℝ => y * (B n / B' n) ^ 2)
      ((WeightedBridge.law w n (x n) hpos).toMeasure.map
        (fun p => squaredIncrementSum p.val / B n ^ 2)) =
    (WeightedBridge.law w n (x n) hpos).toMeasure.map
      (fun p => squaredIncrementSum p.val / B' n ^ 2)
  rw [Measure.map_map (by fun_prop) measurable_from_top]
  congr 1
  funext p
  change squaredIncrementSum p.val / B n ^ 2 * (B n / B' n) ^ 2 =
    squaredIncrementSum p.val / B' n ^ 2
  by_cases hB' : B' n = 0
  · simp [hB']
  · field_simp

/-- A squared ratio tending to one transports convergence of raw-square bridge laws. -/
private theorem tendsto_weightedSquaredIncrementSumLaw_of_ratio
    {w : ℕ → ℝ≥0} {x : ℕ → ℕ} {B r : ℕ → ℝ} {Q : ProbabilityMeasure ℝ}
    (hpos : ∀ n, 0 < WeightedBridge.normalizer w n (x n))
    (hcanon : Tendsto (fun n => weightedSquaredIncrementSumLaw w x B n (hpos n)) atTop (𝓝 Q))
    (hratio : Tendsto (fun n => B n / r n) atTop (𝓝 1))
    (hB : ∀ᶠ n in atTop, B n ≠ 0) :
    Tendsto (fun n => weightedSquaredIncrementSumLaw w x r n (hpos n)) atTop (𝓝 Q) := by
  have hmap := tendsto_map_mul_of_tendsto hcanon (hratio.pow 2)
  have hQ : Q.map (fun y : ℝ => y) = Q := by
    apply Subtype.ext
    exact Measure.map_id'
  have hmid : Tendsto (fun n => (weightedSquaredIncrementSumLaw w x B n
      (hpos n)).map (fun y => y * (B n / r n) ^ 2)) atTop (𝓝 Q) := by
    simpa only [one_pow, mul_one, hQ] using hmap
  apply hmid.congr'
  filter_upwards [hB] with n hn
  exact weightedSquaredIncrementSumLaw_map_mul w x B r (hpos n) hn

end BGW.Probability.BridgeConvergence
