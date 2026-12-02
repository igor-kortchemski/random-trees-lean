/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxWindowBounds
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxWindowBounds
import BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxWindowInterface

/-!
# Reverse-exit test reduction for the inverse-spine realization

The uniform bound and measurability of the averaged infinite-window functional, and the
resulting reduction of its reverse-exit test to countable discontinuity sets.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk.CriticalDaryInverseSpineRealization

open BGW.LocallyFinite

/-- Every averaged infinite-window functional has absolute value at most one. -/
private theorem abs_infiniteWindowFunctional_le_one (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀)
    (κ : Option ℝ) (K : ℕ) (f :
  ℝ →
  ℝ)
    (z : ℝ × (Fin K → ℝ)) :
    |criticalDaryInfiniteWindowFunctional _d₀ _hd₀ κ 1 K f z| ≤ 1 := by
  let _ : IsProbabilityMeasure (criticalDaryMarkedTiltedFieldLaw _d₀ _hd₀ 0) :=
    criticalDaryMarkedTiltedFieldLaw_probability _d₀ _hd₀ 0
  let _ : IsMarkovKernel (selectedIncrementSiblingKernel
      (sharedShiftCriticalDaryLaw _d₀ _hd₀) (sharedShiftCriticalTilt _d₀)
      (criticalDaryLaw_isCriticalLaw _d₀ _hd₀).intensity_eq) := by
    dsimp [selectedIncrementSiblingKernel]
    infer_instance
  let μ := criticalDaryReverseWindowSiblingMarkMeasure _d₀ _hd₀ 1 K z
  let _ : IsProbabilityMeasure μ := by
    simp only [μ, criticalDaryReverseWindowSiblingMarkMeasure_def _d₀ _hd₀,
      selectedIncrementSiblingKernel]
    infer_instance
  have h := norm_integral_le_of_norm_le_const (μ := μ) (C := 1)
    (Eventually.of_forall (fun w =>
      BGW.BranchingRandomWalk.critical_infiniteWindowRatio_norm_le_one _d₀ _hd₀ κ 1 K f z w))
  simpa only [μ, criticalDaryInfiniteWindowFunctional, Real.norm_eq_abs, measure_univ,
    Measure.real, ENNReal.toReal_one, mul_one] using h

/-- Countable positive-time discontinuity sets suffice for the required reverse-exit test. -/
private theorem reverseExitTest_infiniteWindowFunctional_one_of_countable (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀)
    (κ : Option ℝ) (K : ℕ) (f : ℝ → ℝ) (hf : Measurable f)
    (hcount : ∀ z : Fin K → ℝ, (∀ j, 0 ≤ z j) →
      {t : ℝ | 0 < t ∧ ¬ContinuousAt
        (fun t => criticalDaryInfiniteWindowFunctional _d₀ _hd₀ κ 1 K f (t, z)) t}.Countable) :
    ReverseExitTest K (criticalDaryInfiniteWindowFunctional _d₀ _hd₀ κ 1 K f) := by
  refine (reverseExitTest_iff K _).mpr
    ⟨measurable_criticalDaryInfiniteWindowFunctional _d₀ _hd₀ κ 1 K f hf, ⟨1, ?_⟩, hcount⟩
  intro z
  exact abs_infiniteWindowFunctional_le_one _d₀ _hd₀ κ K f z

end BGW.BranchingRandomWalk.CriticalDaryInverseSpineRealization
