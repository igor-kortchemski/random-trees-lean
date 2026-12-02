/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitWindowFunctionals
import all BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitWindowFunctionals

/-!
# Reverse-exit test reduction for the inverse-spine realization

The uniform bound and measurability of the averaged infinite-window functional, and the
resulting reduction of its reverse-exit test to countable discontinuity sets.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk.CriticalBinaryInverseSpineRealization

open BGW.LocallyFinite

/-- Every averaged infinite-window functional has absolute value at most one. -/
theorem abs_infiniteWindowFunctional_le_one (κ : Option ℝ) (K : ℕ) (f : ℝ → ℝ)
    (z : ℝ × (Fin K → ℝ)) :
    |criticalInfiniteWindowFunctional κ 1 K f z| ≤ 1 := by
  let _ : IsProbabilityMeasure (criticalMarkedTiltedFieldLaw 0) :=
    criticalMarkedTiltedFieldLaw_probability 0
  let _ : IsMarkovKernel criticalSelectedIncrementSiblingKernel := by
    dsimp [criticalSelectedIncrementSiblingKernel]
    infer_instance
  let μ := criticalReverseWindowSiblingMarkMeasure 1 K z
  let _ : IsProbabilityMeasure μ := by
    simp only [μ, criticalReverseWindowSiblingMarkMeasure_def,
      criticalSelectedIncrementSiblingKernel]
    infer_instance
  have h := norm_integral_le_of_norm_le_const (μ := μ) (C := 1)
    (Eventually.of_forall (fun w =>
      BGW.BranchingRandomWalk.critical_infiniteWindowRatio_norm_le_one κ 1 K f z w))
  simpa only [μ, criticalInfiniteWindowFunctional_def, Real.norm_eq_abs, measure_univ,
    Measure.real, ENNReal.toReal_one, mul_one] using h

/-- Countable positive-time discontinuity sets suffice for the required reverse-exit test. -/
theorem reverseExitTest_infiniteWindowFunctional_one_of_countable
    (κ : Option ℝ) (K : ℕ) (f : ℝ → ℝ) (hf : Measurable f)
    (hcount : ∀ z : Fin K → ℝ, (∀ j, 0 ≤ z j) →
      {t : ℝ | 0 < t ∧ ¬ContinuousAt
        (fun t => criticalInfiniteWindowFunctional κ 1 K f (t, z)) t}.Countable) :
    ReverseExitTest K (criticalInfiniteWindowFunctional κ 1 K f) := by
  refine (reverseExitTest_iff K _).mpr
    ⟨measurable_criticalInfiniteWindowFunctional κ 1 K f hf, ⟨1, ?_⟩, hcount⟩
  intro z
  exact abs_infiniteWindowFunctional_le_one κ K f z

end BGW.BranchingRandomWalk.CriticalBinaryInverseSpineRealization
