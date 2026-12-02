/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# A Hausdorff mass-distribution bound

This supplies a generic lower-bound tool using the actual Hausdorff measure and Hausdorff
dimension in Mathlib. The uniform small-diameter measure inequality is an explicit hypothesis,
and no measurability hypothesis on the underlying set is required.

Provenance: donor `2402.04098v3-levymaps`.
Snapshot SHA-256: 822ec4cab9b3c5df1a58afbfc695a9afb92651d01b43e3febc69abb25ed32b5e.
Sources:
`LevyMaps/Geometry/MassDistribution.lean`.
-/

@[expose] public section

namespace BGW.Geometry.Dimension

open scoped ENNReal NNReal
open MeasureTheory

variable {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Positive measure on a set forces a Hausdorff-dimension lower bound when
that measure is dominated by the corresponding Hausdorff measure. No
measurability hypothesis on the set is needed for these outer measure values. -/
theorem le_dimH_of_measure_le_hausdorff {μ : Measure X} {d : ℝ≥0} {s : Set X}
    (hdom : μ ≤ Measure.hausdorffMeasure (d : ℝ)) (hμ : 0 < μ s) :
    (d : ℝ≥0∞) ≤ dimH s := by
  apply le_dimH_of_hausdorffMeasure_ne_zero
  exact ne_of_gt (lt_of_lt_of_le hμ (hdom s))

/-- Uniform control of the mass of every sufficiently small-diameter set gives
a genuine Hausdorff-dimension lower bound on any set of positive mass. The
radius threshold is strictly positive and the bound includes nonmeasurable sets. -/
theorem le_dimH_of_small_ediam_mass_bound {μ : Measure X} {d : ℝ≥0}
    {ε : ℝ≥0∞} (hε : 0 < ε)
    (hbound : ∀ t : Set X, Metric.ediam t ≤ ε →
      μ t ≤ Metric.ediam t ^ (d : ℝ)) {s : Set X} (hμ : 0 < μ s) :
    (d : ℝ≥0∞) ≤ dimH s :=
  le_dimH_of_measure_le_hausdorff
    (Measure.le_hausdorffMeasure (d : ℝ) μ ε hε hbound) hμ

end BGW.Geometry.Dimension
