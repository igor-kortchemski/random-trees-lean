/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.TimeChange.LogJumpGeneratorAuxKernel

/-!
# Integrability against [BertoinKortchemski2016] jump and truncated measures

Smooth compactly supported increments are bounded and continuous, hence integrable against every
discrete jump law and every truncated kernel.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal NNReal Topology ProbabilityTheory ZeroAtInfty

namespace BGW.Probability.TimeChange

open BGW.Skorokhod BGW.Probability.Feller

namespace LogJumpApproximation

private theorem integrable_increment_of_finite {f : ℝ → ℝ} (hf : f ∈ smoothCompactSupportTestSet) (x : ℝ)
    {μ : Measure ℝ} [IsFiniteMeasure μ] :
    Integrable (fun y => f (x + y) - f x) μ := by
  let f₀ : C₀(ℝ, ℝ) := {
    toFun := f
    continuous_toFun := hf.1.continuous
    zero_at_infty' := hf.2.is_zero_at_infty }
  obtain ⟨C, hC⟩ := ZeroAtInftyContinuousMap.bounded f₀
  apply (integrable_const (max C 0)).mono'
    ((hf.1.continuous.comp (continuous_const.add continuous_id)).sub
      continuous_const).aestronglyMeasurable
  filter_upwards [] with y
  simpa [f₀, Real.dist_eq, abs_of_nonneg (le_max_right C 0)] using
    (hC (x + y) x).trans (le_max_left C 0)

/-- Smooth compactly supported increments are integrable against every valid discrete jump law. -/
theorem integrable_logRatioJumpLaw_sub (data : LogJumpGeneratorData) (hdata : data.Valid)
    (f : ℝ → ℝ) (hf : f ∈ smoothCompactSupportTestSet) (j : ℕ) (x : ℝ) :
    Integrable (fun y => f (x + y) - f x) (logRatioJumpLaw data.P j) := by
  let _ : IsMarkovKernel data.P := hdata.1
  have hfinite : IsFiniteMeasure (logRatioJumpLaw data.P j) := by
    by_cases hj : j = 0
    · simp only [logRatioJumpLaw, hj, ↓reduceIte]
      infer_instance
    · simp only [logRatioJumpLaw, hj, ↓reduceIte]
      infer_instance
  let _ := hfinite
  exact integrable_increment_of_finite hf x

/-- Smooth compactly supported increments are integrable against every truncated kernel. -/
theorem integrable_truncated_sub (data : LogJumpGeneratorData) (hdata : data.Valid)
    (f : ℝ → ℝ) (hf : f ∈ smoothCompactSupportTestSet) (n : ℕ) (x : ℝ) :
    Integrable (fun y => f (x + y) - f x) (truncatedJumpKernel data n x) := by
  let _ : IsMarkovKernel data.P := hdata.1
  obtain ⟨C, hCtop, hC⟩ := truncatedJumpKernel_bounded data n
  have hfinite : IsFiniteMeasure (truncatedJumpKernel data n x) := by
    constructor
    exact (hC x).trans_lt (lt_top_iff_ne_top.2 hCtop)
  let _ := hfinite
  exact integrable_increment_of_finite hf x

end LogJumpApproximation
end BGW.Probability.TimeChange
