/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.IndexOne.Defs
public import BGW.StableTrees.Attraction.Defs
public import BGW.StableTrees.Attraction.MonotoneDensity

import Mathlib.Tactic.Linarith

/-!
# The offspring step-law bridge

Identifies an offspring law with finite mean and regularly varying indexed step tail as an
index-one step law.

The formalization of arXiv:2503.07530 works with offspring laws directly. Here the integrability
argument adapts `integrable_offspring` (`Attraction/Defs.lean`), which assumes criticality, to a
finite mean. `stepLaw_lt_neg_one` supplies skip-freeness, and the regular-variation hypothesis
passes through unchanged.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace BGW.StableTrees.IndexOne
open BGW.Probability.RandomWalk
open BGW.Analysis.RegularVariation

open BGW.StableTrees BGW.StableTrees.Attraction

private theorem integrable_natCast_of_mean_ne_top {μ : PMF ℕ}
    (hmean : ∑' j : ℕ, (j : ℝ≥0∞) * μ j ≠ ∞) :
    Integrable (fun j : ℕ => (j : ℝ)) μ.toMeasure := by
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun j => Nat.cast_nonneg j),
    lintegral_countable']
  simp only [ENNReal.ofReal_natCast,
    PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)]
  exact hmean.lt_top

/-- An offspring law with finite mean and regularly varying step tail is an index-one step law. -/
theorem isIndexOneStepLaw_stepLaw {μ : PMF ℕ}
    (hmean : ∑' j : ℕ, (j : ℝ≥0∞) * μ j ≠ ∞)
    (htail : IsRegVaryAtTop (fun x : ℝ => (stepLaw μ).real {z : ℤ | x < (z : ℝ)}) (-1)) :
    IsIndexOneStepLaw (stepLaw μ) := by
  refine ⟨stepLaw_lt_neg_one μ, ?_, htail⟩
  rw [stepLaw, integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
    (measurable_of_countable _).aemeasurable]
  have h := (integrable_natCast_of_mean_ne_top hmean).sub (integrable_const (1 : ℝ))
  simp only [Function.comp_def, Int.cast_sub, Int.cast_natCast, Int.cast_one]
  exact h

end BGW.StableTrees.IndexOne
