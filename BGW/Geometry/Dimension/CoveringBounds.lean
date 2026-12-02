/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Hausdorff-dimension bounds from raw covers

These results bound Hausdorff dimension by a nonnegative exponent whenever covers with mesh
tending to zero have non-infinite liminf diameter-power cost. The indices may be countable or
finite, and the cover and mesh conditions are required only eventually along a specified filter.
-/

@[expose] public section

open scoped ENNReal NNReal Topology

namespace BGW.Geometry.Dimension

/-- Countable covers with mesh tending to zero and non-infinite liminf diameter-power cost give
an upper Hausdorff-dimension bound at the same nonnegative exponent. Covering and mesh estimates
are required only eventually along the specified filter. -/
theorem dimH_le_of_covering_liminf_ne_top
    {X β : Type*} [EMetricSpace X]
    {ι : β → Type*} [∀ n, Countable (ι n)] {l : Filter β}
    {s : Set X} {d : ℝ≥0} {r : β → ℝ≥0∞}
    (hr : Filter.Tendsto r l (𝓝 0))
    {t : ∀ n, ι n → Set X}
    (ht : ∀ᶠ n in l, ∀ i, Metric.ediam (t n i) ≤ r n)
    (hst : ∀ᶠ n in l, s ⊆ ⋃ i, t n i)
    (hcost : Filter.liminf
      (fun n => ∑' i, Metric.ediam (t n i) ^ (d : ℝ)) l ≠ ∞) :
    dimH s ≤ (d : ℝ≥0∞) := by
  -- Construct the Borel instance locally; the `letI`/`haveI` idiom is intentional here.
  set_option linter.style.haveILetI false in
    letI := borel X
    haveI : BorelSpace X := ⟨rfl⟩
    apply dimH_le_of_hausdorffMeasure_ne_top
    exact ne_top_of_le_ne_top hcost
      (MeasureTheory.Measure.hausdorffMeasure_le_liminf_tsum (d : ℝ) s r hr t ht hst)

/-- Finite-type covers with mesh tending to zero and non-infinite liminf diameter-power cost give
an upper Hausdorff-dimension bound at the same nonnegative exponent. The finite sum is the actual
covering cost; no covering-number or critical-exponent interface is involved. -/
theorem dimH_le_of_finite_covering_liminf_ne_top
    {X β : Type*} [EMetricSpace X]
    {ι : β → Type*} [∀ n, Fintype (ι n)] {l : Filter β}
    {s : Set X} {d : ℝ≥0} {r : β → ℝ≥0∞}
    (hr : Filter.Tendsto r l (𝓝 0))
    {t : ∀ n, ι n → Set X}
    (ht : ∀ᶠ n in l, ∀ i, Metric.ediam (t n i) ≤ r n)
    (hst : ∀ᶠ n in l, s ⊆ ⋃ i, t n i)
    (hcost : Filter.liminf
      (fun n => ∑ i, Metric.ediam (t n i) ^ (d : ℝ)) l ≠ ∞) :
    dimH s ≤ (d : ℝ≥0∞) := by
  -- Construct the Borel instance locally; the `letI`/`haveI` idiom is intentional here.
  set_option linter.style.haveILetI false in
    letI := borel X
    haveI : BorelSpace X := ⟨rfl⟩
    apply dimH_le_of_hausdorffMeasure_ne_top
    exact ne_top_of_le_ne_top hcost
      (MeasureTheory.Measure.hausdorffMeasure_le_liminf_sum (d : ℝ) s r hr t ht hst)

end BGW.Geometry.Dimension
