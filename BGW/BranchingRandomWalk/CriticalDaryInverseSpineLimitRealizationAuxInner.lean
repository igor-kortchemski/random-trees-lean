/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxBarrier
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxTest
import BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxWindowInterface

/-!
# Fixed-window inner limits for the inverse-spine realization

The reverse-path conditional limit and marked history-mass limit give the restricted-integral
inner limit whenever the barrier-one functional has countable positive-time discontinuity sets.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk.CriticalDaryInverseSpineRealization

open BGW.LocallyFinite

/-- The fixed-window restricted-integral limit follows from countable discontinuity sets. -/
private theorem tendsto_setIntegral_infiniteWindowFunctional_of_countable (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀)
    (Λ : Measure (ℝ × (ℕ → ℝ))) {x : ℝ} (hx : 0 ≤ x)
    (hlim : ∀ (K : ℕ) (F : ℝ × (Fin K → ℝ) → ℝ), ReverseExitTest K F →
      Tendsto (fun L : ℝ => criticalDaryMarkedReverseExitConditionalExpectation _d₀ _hd₀ L x K F)
        atTop (𝓝 (∫ p, F (reverseExitLimitObservation K p) ∂Λ)))
    (κ : Option ℝ) (K : ℕ) (f : ℝ → ℝ) (hf : Measurable f)
    (hcount : ∀ z : Fin K → ℝ, (∀ j, 0 ≤ z j) →
      {t : ℝ | 0 < t ∧ ¬ContinuousAt
        (fun t => criticalDaryInfiniteWindowFunctional _d₀ _hd₀ κ 1 K f (t, z)) t}.Countable) :
    Tendsto (fun L : ℝ =>
      ∫ m in markedStrictAboveHistoryEvent L x K,
        criticalDaryInfiniteWindowFunctional _d₀ _hd₀ κ L K f (markedStrictAboveReverseExit L x K m)
        ∂criticalDaryPositiveMarkedFieldLaw _d₀ _hd₀ x) atTop
      (𝓝 (∫ p, criticalDaryInfiniteWindowFunctional _d₀ _hd₀ κ 1 K f
        (reverseExitLimitObservation K p) ∂Λ)) := by
  have htest := reverseExitTest_infiniteWindowFunctional_one_of_countable _d₀ _hd₀ κ K f hf hcount
  have hcond := hlim K (criticalDaryInfiniteWindowFunctional _d₀ _hd₀ κ 1 K f) htest
  have hmass := tendsto_criticalDaryMarkedStrictAboveHistoryMass _d₀ _hd₀ hx K
  have hprod : Tendsto (fun L : ℝ =>
      criticalDaryMarkedReverseExitConditionalExpectation _d₀ _hd₀ L x K
          (criticalDaryInfiniteWindowFunctional _d₀ _hd₀ κ 1 K f) *
        (criticalDaryPositiveMarkedFieldLaw _d₀ _hd₀ x (markedStrictAboveHistoryEvent L x
          K)).toReal)
      atTop (𝓝 (∫ p, criticalDaryInfiniteWindowFunctional _d₀ _hd₀ κ 1 K f
        (reverseExitLimitObservation K p) ∂Λ)) := by
    simpa only [mul_one] using hcond.mul hmass
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_criticalDaryMarkedStrictAboveHistoryMass_pos _d₀ _hd₀ hx K] with L hL hmassL
  calc
    criticalDaryMarkedReverseExitConditionalExpectation _d₀ _hd₀ L x K
          (criticalDaryInfiniteWindowFunctional _d₀ _hd₀ κ 1 K f) *
        (criticalDaryPositiveMarkedFieldLaw _d₀ _hd₀ x (markedStrictAboveHistoryEvent L x
          K)).toReal =
        ∫ m in markedStrictAboveHistoryEvent L x K,
          criticalDaryInfiniteWindowFunctional _d₀ _hd₀ κ 1 K f (markedStrictAboveReverseExit L x K
            m)
          ∂criticalDaryPositiveMarkedFieldLaw _d₀ _hd₀ x := by
      let _ := criticalDaryPositiveMarkedFieldLaw_probability _d₀ _hd₀ hx
      have hmeas := (measurable_criticalDaryInfiniteWindowFunctional _d₀ _hd₀ κ 1 K f hf).comp
        (measurable_markedStrictAboveReverseExit L x K)
      refine (integral_eq_criticalDaryMarkedReverseExitConditionalExpectation_mul _d₀ _hd₀ hmassL
        (measure_ne_top _ _) ?_).symm
      exact (Integrable.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun m => by
        rw [Real.norm_eq_abs]
        exact abs_infiniteWindowFunctional_le_one _d₀ _hd₀ κ K f _)).integrableOn
    _ = ∫ m in markedStrictAboveHistoryEvent L x K,
          criticalDaryInfiniteWindowFunctional _d₀ _hd₀ κ L K f (markedStrictAboveReverseExit L x K
            m)
          ∂criticalDaryPositiveMarkedFieldLaw _d₀ _hd₀ x := by
      apply integral_congr_ae
      filter_upwards with m
      exact (infiniteWindowFunctional_eq_of_pos _d₀ _hd₀ κ hL K f hf _).symm

end BGW.BranchingRandomWalk.CriticalDaryInverseSpineRealization
