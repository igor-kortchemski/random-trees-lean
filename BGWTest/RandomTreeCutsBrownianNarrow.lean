/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Fragmentation.BrownianCuts

/-! Narrow checks for the constructed Brownian sampled-stick and cut laws. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace BGW.Fragmentation.RandomTreeCutsBrownianNarrow

open BGW.MetricMeasure

example :
    brownianSampledStickLaw =
      ((ContinuumTrees.VervaatBridge.treeLaw.map RootedMeasuredGHSpace.forgetRoot :
        ProbabilityMeasure MeasuredGHSpace.{0}) : Measure MeasuredGHSpace.{0}).bind
        (fun T => (sampledStickLaw T : Measure (ℕ → ℝ))) := by
  symm
  exact Measure.bind_map RootedMeasuredGHSpace.measurable_forgetRoot.aemeasurable
    measurable_sampledStickLaw.aemeasurable

example (T : ℝ≥0) (n : ℕ) :
    (brownianSkeletonCutLaw T).map (fun ξ => ξ.restrict (stickExhaustionPrefix n)) =
      brownianSampledStickLaw.bind (fun ℓ => (stickExhaustionCutLaw T ℓ).map
        (fun ξ => ξ.restrict (stickExhaustionPrefix n))) := by
  rw [brownianSkeletonCutLaw, mixedSkeletonCutLaw_prefix]

end BGW.Fragmentation.RandomTreeCutsBrownianNarrow
