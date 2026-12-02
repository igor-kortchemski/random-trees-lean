/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.BridgeConvergence.ArbitraryWeights
public import BGW.ContinuumTrees.BridgeConvergence.LargeEndpointBridge
public import BGW.Skorokhod.VervaatContinuity

import all BGW.ContinuumTrees.BridgeConvergence.LargeEndpointWeightsAux
import BGW.Probability.WeakConvergence
import BGW.Skorokhod.VervaatMeasurable

/-!
# Large-endpoint bridges for arbitrary weights

Normalized positive tilting reduces arbitrary nonnegative weights to the supplied-PMF
large-endpoint theorems. The scalar Vervaat statement is obtained by continuous mapping.
-/

/-
The moving-law identities and the three weighted large-endpoint limits belong here.
-/

@[expose] public section

namespace BGW.Probability.BridgeConvergence

open BGW.Analysis.Complex BGW.Probability.RandomWalk BGW.Skorokhod
open Filter Set MeasureTheory ProbabilityTheory
open scoped Asymptotics BigOperators ENNReal NNReal Topology

/-- The original weighted bridge, endpoint-centered and scaled as in the large-endpoint
bridge construction. At `n = 0`, `hpos` forces `x 0 = 0` and the carrier is the empty bridge.
When `B n = 0`, the law is concentrated on the zero path. -/
noncomputable def weightedMovingBridgeLaw (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (B : ℕ → ℝ)
    (n : ℕ) (hpos : 0 < WeightedBridge.normalizer w n (x n)) :
    ProbabilityMeasure (D 1 ℝ) :=
  let _ : MeasurableSpace (WeightedBridge.Bridge n (x n)) := ⊤
  ⟨(WeightedBridge.law w n (x n) hpos).toMeasure.map
    (fun p => movingWalkPath (x n) (B n) n (extendIncrements p.val)), inferInstance⟩

/-- The moving bridge at `stepWeights μ` is definitionally the direct weighted moving
bridge for those weights. -/
theorem movingBridgeLaw_eq_weightedMovingBridgeLaw (μ : PMF ℕ) (x : ℕ → ℕ)
    (B : ℕ → ℝ)
    (n : ℕ) (hpos : 0 < WeightedBridge.normalizer (stepWeights μ) n (x n)) :
    movingBridgeLaw μ x B n hpos = weightedMovingBridgeLaw (stepWeights μ) x B n hpos := by
  rfl

/-- Normalized raw tilting leaves the entire centered and scaled moving bridge law unchanged.
The normalized normalizer proof is obtained from `normalizer_tilt_pos_iff` via the public
positivity equivalence. -/
theorem movingBridgeLaw_normalizedTiltAt (w : ℕ → ℝ≥0) (q : ℝ≥0) (hq : 0 < q)
    (hq0 : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ 0)
    (hqtop : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ ∞)
    (x : ℕ → ℕ) (B : ℕ → ℝ) (n : ℕ)
    (hpos : 0 < WeightedBridge.normalizer w n (x n)) :
    movingBridgeLaw (normalizedTiltAt w q hq0 hqtop) x B n
        ((normalizer_stepWeights_normalizedTiltStepLaw_pos_iff
          w zero_lt_one hq hq0 hqtop n (x n)).2 hpos) =
      weightedMovingBridgeLaw w x B n hpos := by
  let μ := normalizedTiltStepLaw w 1 q hq0 hqtop
  have hnorm : 0 < WeightedBridge.normalizer (stepWeights μ) n (x n) :=
    (normalizer_stepWeights_normalizedTiltStepLaw_pos_iff
      w zero_lt_one hq hq0 hqtop n (x n)).2 hpos
  change movingBridgeLaw μ x B n hnorm = _
  refine (movingBridgeLaw_eq_weightedMovingBridgeLaw μ x B n hnorm).trans ?_
  apply ProbabilityMeasure.toMeasure_injective
  let _ : MeasurableSpace (WeightedBridge.Bridge n (x n)) := ⊤
  let mapBridge (ν : PMF (WeightedBridge.Bridge n (x n))) : Measure (D 1 ℝ) :=
    ν.toMeasure.map (fun p => movingWalkPath (x n) (B n) n (extendIncrements p.val))
  change mapBridge (WeightedBridge.law (stepWeights μ) n (x n) hnorm) =
    mapBridge (WeightedBridge.law w n (x n) hpos)
  exact congrArg mapBridge (weightedLaw_normalizedTilt w zero_lt_one hq hq0 hqtop n (x n) hpos)

/-- **Large-endpoint weighted Brownian bridge.** Eventual exact matching and the large-endpoint
limit theorem give the original weighted law limit; `x n/n → ∞` also supplies the eventual lower
bound. Original-row positivity holds for every `n`. The wrapper forwards `hspan` to the
large-endpoint theorem, and the local limit theorem follows from the analytic hypotheses;
there is no internal span-transport step. This is the functional limit in v3 Theorem 3.2(iii)
of [KortchemskiMarzouk2021]. -/
theorem largeEndpointWeightedBridge_tendsto (w : ℕ → ℝ≥0) (G : ℂ → ℂ)
    (ρ c α : ℝ) (q : ℝ≥0) (hc : 0 < c) (hα : 0 < α) (hq : 0 < q) (hqρ : (q : ℝ) < ρ)
    (hqG : 0 < (G (q : ℂ)).re)
    (hq0 : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ 0)
    (hqtop : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ ∞)
    (x : ℕ → ℕ) (hΔ : DeltaAnalyticAtRadius G ρ)
    (hG : AlgebraicSingularityAtRadius G ρ c α)
    (hPGF : ∀ z : ℂ, ‖z‖ < ρ → G z = weightPGF w z)
    (hspan : HasSpan (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop)) 1)
    (hx : Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop atTop)
    (hpos : ∀ n, 0 < WeightedBridge.normalizer w n (x n)) :
    Tendsto
      (fun n => weightedMovingBridgeLaw w x (largeEndpointNorm α x) n (hpos n)) atTop
      (𝓝 (BGW.ContinuumTrees.BrownianD.bridgeD 1)) := by
  obtain ⟨hC, hΔ', hG', hPGF', b, hθ, hb, hmatch⟩ :=
    exists_weightedBridge_rowTilts w G ρ c α q hc hα hq hqρ hqG hq0 hqtop x hΔ hG hPGF hx
  have hpos' (n : ℕ) : 0 < WeightedBridge.normalizer
      (stepWeights (normalizedTiltAt w q hq0 hqtop)) n (x n) :=
    (normalizer_stepWeights_normalizedTiltStepLaw_pos_iff
      w zero_lt_one hq hq0 hqtop n (x n)).2 (hpos n)
  refine (largeEndpointMovingBridge_tendsto (normalizedTiltAt w q hq0 hqtop)
    (normalizedComplexPGF G q) _ _ α b hC hα hθ x hΔ' hG' hPGF' hspan hb hmatch hx
    hpos').congr' ?_
  exact Eventually.of_forall fun n =>
    movingBridgeLaw_normalizedTiltAt w q hq hq0 hqtop x (largeEndpointNorm α x) n (hpos n)

/-- **Raw squared increments for arbitrary weights.** The strict real-measure tail and scale are
those of the large-endpoint bridge theorem, under the original unnormalized bridge. If the scale
is zero, totalized division makes the statistic zero, including for the empty bridge at `n = 0`;
`x n/n → ∞` supplies the eventual mean lower bound. The wrapper forwards `hspan` to the
large-endpoint theorem, and the local limit theorem follows from the analytic hypotheses;
there is no internal span-transport step. This is the increment limit in v3 Theorem 3.2(iii)
and Proposition A.3 of [KortchemskiMarzouk2021]. -/
theorem largeEndpointWeightedSquaredIncrementSum_tendsto (w : ℕ → ℝ≥0) (G : ℂ → ℂ)
    (ρ c α : ℝ) (q : ℝ≥0) (hc : 0 < c) (hα : 0 < α) (hq : 0 < q) (hqρ : (q : ℝ) < ρ)
    (hqG : 0 < (G (q : ℂ)).re)
    (hq0 : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ 0)
    (hqtop : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ ∞)
    (x : ℕ → ℕ) (hΔ : DeltaAnalyticAtRadius G ρ)
    (hG : AlgebraicSingularityAtRadius G ρ c α)
    (hPGF : ∀ z : ℂ, ‖z‖ < ρ → G z = weightPGF w z)
    (hspan : HasSpan (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop)) 1)
    (hx : Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop atTop)
    (hpos : ∀ n, 0 < WeightedBridge.normalizer w n (x n)) :
    ∀ ε : ℝ, 0 < ε → Tendsto
      (fun n =>
        let _ : MeasurableSpace (WeightedBridge.Bridge n (x n)) := ⊤
        (WeightedBridge.law w n (x n) (hpos n)).toMeasure.real
          {p | ε < dist ((∑ i, (p.val i : ℝ) ^ 2) / (largeEndpointNorm α x n) ^ 2)
            (α + 1)})
      atTop (𝓝 0) := by
  intro ε hε
  obtain ⟨hC, hΔ', hG', hPGF', b, hθ, hb, hmatch⟩ :=
    exists_weightedBridge_rowTilts w G ρ c α q hc hα hq hqρ hqG hq0 hqtop x hΔ hG hPGF hx
  have hpos' (n : ℕ) : 0 < WeightedBridge.normalizer
      (stepWeights (normalizedTiltAt w q hq0 hqtop)) n (x n) :=
    (normalizer_stepWeights_normalizedTiltStepLaw_pos_iff
      w zero_lt_one hq hq0 hqtop n (x n)).2 (hpos n)
  refine (largeEndpointSquaredIncrementSum_tendsto (normalizedTiltAt w q hq0 hqtop)
    (normalizedComplexPGF G q) _ _ α b hC hα hθ x hΔ' hG' hPGF' hspan hb hmatch hx
    hpos' ε hε).congr' ?_
  filter_upwards with n
  let _ : MeasurableSpace (WeightedBridge.Bridge n (x n)) := ⊤
  exact congrArg (fun ν : PMF (WeightedBridge.Bridge n (x n)) =>
    ν.toMeasure.real
      {p | ε < dist ((∑ i, (p.val i : ℝ) ^ 2) / (largeEndpointNorm α x n) ^ 2) (α + 1)})
    (weightedLaw_normalizedTilt w zero_lt_one hq hq0 hqtop n (x n) (hpos n))

/-- The scalar Vervaat adapter applies `vervaatD` to the original weighted large-endpoint bridge
and to the standard Brownian bridge. It requires almost-everywhere continuity at `bridgeD 1`,
proved from the standard bridge's unique interior minimum or an explicit equivalent scaling
argument. Full `CVluka` tree assembly is not claimed; `x n/n → ∞` supplies the lower bound. The
underlying wrapper forwards `hspan` to the large-endpoint theorem, and the local limit theorem
follows from the analytic hypotheses; there is no internal span-transport step. -/
theorem largeEndpointWeightedVervaat_tendsto (w : ℕ → ℝ≥0) (G : ℂ → ℂ)
    (ρ c α : ℝ) (q : ℝ≥0) (hc : 0 < c) (hα : 0 < α) (hq : 0 < q) (hqρ : (q : ℝ) < ρ)
    (hqG : 0 < (G (q : ℂ)).re)
    (hq0 : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ 0)
    (hqtop : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ ∞)
    (x : ℕ → ℕ) (hΔ : DeltaAnalyticAtRadius G ρ)
    (hG : AlgebraicSingularityAtRadius G ρ c α)
    (hPGF : ∀ z : ℂ, ‖z‖ < ρ → G z = weightPGF w z)
    (hspan : HasSpan (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop)) 1)
    (hx : Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop atTop)
    (hpos : ∀ n, 0 < WeightedBridge.normalizer w n (x n)) :
    Tendsto
      (fun n => (weightedMovingBridgeLaw w x (largeEndpointNorm α x) n (hpos n)).map
        BGW.Skorokhod.vervaatD)
      atTop (𝓝 ((BGW.ContinuumTrees.BrownianD.bridgeD 1).map
        BGW.Skorokhod.vervaatD)) := by
  exact BGW.Probability.tendsto_map_of_ae_continuousAt
    (largeEndpointWeightedBridge_tendsto w G ρ c α q hc hα hq hqρ hqG hq0 hqtop
      x hΔ hG hPGF hspan hx hpos)
    (fun _ => measurable_vervaatD.aemeasurable) bridgeD_one_ae_continuousAt_vervaatD

end BGW.Probability.BridgeConvergence
