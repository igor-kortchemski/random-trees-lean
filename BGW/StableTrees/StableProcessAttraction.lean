/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.StableProcessLaw
public import BGW.StableTrees.RealAttractionInteger

/-!
# Application functional convergence to the stable process

This module specializes the real-walk functional limit theorem to centered integer attraction and
to offspring stable-domain witnesses.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace BGW.StableTrees

open BGW.Skorokhod BGW.Probability.RealWalk

/-- Integer-step corollary through `Attraction.IsStableAttracted.isRealStableAttracted`
(centering `0`, eventual positivity of `B`). -/
theorem Attraction.IsStableAttracted.tendsto_stepPathLaw {ν : Measure ℤ}
    [IsProbabilityMeasure ν] {θ : ℝ} {B : ℕ → ℝ}
    (h : Attraction.IsStableAttracted ν θ 0 B) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun n => stepPathLaw (castLaw ν) T B n) atTop (𝓝 (stableProcessLaw θ T)) := by
  exact h.isRealStableAttracted.tendsto_stepPathLaw hT

/-- Offspring corollary: the step `K - 1` as a real law, normalizer `a` of `StableDomain`. -/
theorem StableDomain.tendsto_stepPathLaw {μ : PMF ℕ} {θ : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ θ a) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun n => stepPathLaw (realOffspringStepLaw μ) T a n) atTop
      (𝓝 (stableProcessLaw θ T)) := by
  exact h.isRealStableAttracted.tendsto_stepPathLaw hT


end BGW.StableTrees
