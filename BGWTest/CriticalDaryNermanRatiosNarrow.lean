/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.BranchingRandomWalk.CriticalDaryNermanRatios

/-!
# Narrow ordinary-import consumer of the critical d-ary Nerman interface

These checks use only public declarations.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology
namespace BGW.BranchingRandomWalk.DaryNermanRatioFixtures
open BGW.LocallyFinite BGW.BranchingRandomWalk
open AddressedNermanRatio

private theorem hd3 : 2 ≤ 3 := by norm_num

example : IsProbabilityMeasure (fieldLaw (sharedShiftCriticalDaryLaw 3 hd3)) := by infer_instance

example : IsProbabilityMeasure (criticalDaryLadderModel 3 hd3).law := by
  let _ := isProbabilityMeasure_criticalDaryLadderModel_law 3 hd3
  infer_instance

example : IsProbabilityMeasure (criticalDaryStepLaw 3 hd3) := by
  let _ := criticalDaryStepLaw_probability 3 hd3
  infer_instance

example := criticalDaryTiltOneStoppedLine 3
example := criticalDaryTiltOneStoppedLineCount 3
example := ae_criticalDaryTiltOneStoppedLineCount_finite_and_pos 3 hd3
example := criticalDaryLadderPosition 3
example := criticalDaryLadderCountCharacteristic 3
example := criticalDaryLadderExponentialCharacteristic 3
example := criticalDaryLadderRemainderCharacteristic 3
example := criticalDaryLadderCountCharacteristicSum 3
example := criticalDaryLadderExponentialCharacteristicSum 3
example := criticalDaryLadderRemainderCharacteristicSum 3
example := criticalDaryTiltOneStoppedLineExponentialSum 3
example := criticalDaryTiltOneStoppedLineRemainder 3
example := criticalDaryTiltOneStoppedLineExponentialAverage 3
example := criticalDaryTiltOneStoppedLineRemainderAverage 3
example := criticalDaryNermanNumerator 3 hd3
example := criticalDaryNermanDenominator 3 hd3
example := criticalDaryNermanRatioLimit 3 hd3
example := criticalDaryNermanRemainderNumerator 3 hd3
example := integrable_criticalDaryUndershoot_sq 3 hd3
example := criticalDaryNermanRemainderRatioLimit 3 hd3
example := criticalDaryNermanDenominator_eq 3 hd3
example := criticalDaryNermanNumerator_eq 3 hd3
example := criticalDaryNermanRemainderNumerator_eq 3 hd3
example := criticalDaryNermanRatioLimit_eq 3 hd3
example := criticalDaryNermanRemainderRatioLimit_eq 3 hd3
example := integral_criticalDaryStoppedLine_one_sub_exp 3 hd3
example := integral_criticalDaryStoppedLine_neg_tiltedPosition_mul_exp 3 hd3
example := integral_criticalDaryStoppedLine_sq_tiltedPosition_mul_exp 3 hd3
example := criticalDaryNermanDenominator_pos 3 hd3

example (s : ℝ) (ω : ReproductionField) (hs : 0 ≤ s)
    (hfin : criticalDaryTiltOneStoppedLineCount 3 s ω ≠ ⊤) :
    criticalDaryLadderCountCharacteristicSum 3 s ω =
      (criticalDaryTiltOneStoppedLineCount 3 s ω).toReal ∧
    criticalDaryLadderExponentialCharacteristicSum 3 s ω =
      criticalDaryTiltOneStoppedLineExponentialSum 3 s ω ∧
    criticalDaryLadderRemainderCharacteristicSum 3 s ω =
      criticalDaryTiltOneStoppedLineRemainder 3 s ω := by
  exact ⟨criticalDaryLadderCountCharacteristicSum_eq 3 hd3 s ω hs hfin,
    criticalDaryLadderExponentialCharacteristicSum_eq 3 hd3 s ω hs hfin,
    criticalDaryLadderRemainderCharacteristicSum_eq 3 hd3 s ω hs hfin⟩

example : ((1 - sharedShiftCriticalTilt (3 : ℝ≥0∞)) ^ 2 =
      (3 : ℝ) * sharedShiftCriticalRate (3 : ℝ≥0∞)) ∧
    criticalDaryNermanRemainderRatioLimit 3 hd3 = sharedShiftCriticalTilt (3 : ℝ≥0∞) / 3 := by
  exact ⟨(criticalDary_rate_mul_eq_laplaceRate_sq 3).symm,
    criticalDaryNermanRemainderRatioLimit_eq 3 hd3⟩

example : ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw 3 hd3),
    ((∀ s : ℝ, criticalDaryTiltOneStoppedLineCount 3 s ω ≠ ⊤) ∧
      ∀ s : ℝ, 0 ≤ s → 0 < criticalDaryTiltOneStoppedLineCount 3 s ω) ∧
    Tendsto (fun s : ℝ => criticalDaryTiltOneStoppedLineExponentialAverage 3 s ω) atTop
      (𝓝 (criticalDaryNermanRatioLimit 3 hd3)) ∧
    Tendsto (fun s : ℝ => criticalDaryTiltOneStoppedLineRemainderAverage 3 s ω) atTop
      (𝓝 (sharedShiftCriticalTilt (3 : ℝ≥0∞) / 3)) ∧
    Tendsto (fun s : ℝ => criticalDaryTiltOneStoppedLineRemainder 3 s ω /
        (s * (criticalDaryTiltOneStoppedLineCount 3 s ω).toReal)) atTop (𝓝 0) := by
  filter_upwards [ae_criticalDaryTiltOneStoppedLineCount_finite_and_pos 3 hd3,
    ae_tendsto_criticalDaryTiltOneStoppedLineExponentialAverage 3 hd3,
    ae_tendsto_criticalDaryTiltOneStoppedLineRemainderAverage 3 hd3,
    ae_tendsto_criticalDaryTiltOneStoppedLineRemainder_div 3 hd3] with ω hfin hexp hrem hdiv
  rw [criticalDaryNermanRemainderRatioLimit_eq 3 hd3] at hrem
  exact ⟨hfin, hexp, hrem, hdiv⟩

end BGW.BranchingRandomWalk.DaryNermanRatioFixtures
