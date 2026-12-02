/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Geometry.Dimension

/-!
# Narrow Hausdorff-dimension consumer

This checks the Hölder-surjection route on the unit interval and applies the mass-distribution
bound to Lebesgue measure on the real interval $[0,1]$.

Provenance: Lévy-maps project, `MassDistribution.lean` (SHA-256 `822ec4ca…`) and
`HausdorffBounds.lean` (SHA-256 `e45ca5ba…`).
-/

@[expose] public section

namespace BGWTest.DimensionNarrow

open scoped ENNReal NNReal
open MeasureTheory Set
open BGW.Geometry.Dimension

/-- A Hölder surjection from the unit interval onto itself bounds its dimension by the
reciprocal Hölder exponent. -/
theorem dimH_unitInterval_le_of_holder_surjective
    {C r : ℝ≥0} {f : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1}
    (hf : HolderWith C r f) (hr : 0 < r) (hsurj : Function.Surjective f) :
    dimH (univ : Set (Icc (0 : ℝ) 1)) ≤ 1 / (r : ℝ≥0∞) :=
  dimH_univ_le_inv_of_unitInterval_holder_surjective hf hr hsurj

/-- The identity is a concrete Hölder-surjective coding of the unit interval. -/
example : dimH (univ : Set (Icc (0 : ℝ) 1)) ≤ 1 := by
  simpa using
    (dimH_univ_le_inv_of_unitInterval_holder_surjective
      (f := id) holderWith_id (by norm_num) Function.surjective_id)

/-- Doubling the real line preserves the Hausdorff dimension of the unit interval. -/
example : dimH ((fun x : ℝ => 2 * x) '' Icc (0 : ℝ) 1) = dimH (Icc (0 : ℝ) 1) := by
  have hdist (x y : ℝ) : dist (2 * x) (2 * y) = 2 * dist x y := by
    rw [Real.dist_eq, Real.dist_eq, show 2 * x - 2 * y = 2 * (x - y) by ring, abs_mul]
    norm_num
  apply dimH_image_eq_of_dist_comparison (K := 2) (L := 1 / 2)
  · intro x y
    rw [hdist]
    norm_num
  · intro x y
    rw [hdist]
    norm_num
    ring_nf
    exact le_refl (dist x y)

/-- Lebesgue measure and the small-diameter mass bound give the unit interval dimension at
least one. -/
theorem one_le_dimH_unitInterval : 1 ≤ dimH (Icc (0 : ℝ) 1) := by
  have hbound : ∀ t : Set ℝ, Metric.ediam t ≤ (1 : ℝ≥0∞) →
      (volume : Measure ℝ) t ≤ Metric.ediam t ^ ((1 : ℝ≥0) : ℝ) := by
    intro t _
    simpa only [NNReal.coe_one, ENNReal.rpow_one] using Real.volume_le_diam t
  simpa using
    (le_dimH_of_small_ediam_mass_bound (μ := (volume : Measure ℝ)) (d := (1 : ℝ≥0))
      (ε := (1 : ℝ≥0∞)) (by simp) hbound (s := Icc (0 : ℝ) 1) (by simp))

end BGWTest.DimensionNarrow
