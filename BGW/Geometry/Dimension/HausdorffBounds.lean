/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Hausdorff bounds for Hölder and bi-Lipschitz maps

These lemmas use Mathlib's Hausdorff dimension, defined from Hausdorff measure. They compute
the dimension of closed intervals, specialize the Hölder-image bound to surjective maps, and
package preservation under bi-Lipschitz maps and direct distance comparisons.

Provenance: donor `2402.04098v3-levymaps`.
Snapshot SHA-256: e45ca5badc09f16c7f4e67a7dfb69063ab8a32c96754606b404a1c11a18d2ebd.
Sources:
`LevyMaps/Geometry/HausdorffBounds.lean`.
-/

@[expose] public section

namespace BGW.Geometry.Dimension

open scoped ENNReal NNReal
open Set

/-- Every nontrivial closed real interval has Hausdorff dimension one. -/
theorem dimH_Icc {a b : ℝ} (hab : a < b) : dimH (Icc a b) = 1 := by
  simpa only [segment_eq_Icc hab.le] using
    (Real.dimH_segment (x := a) (y := b) (ne_of_lt hab))

/-- The same interval, viewed as a metric type rather than an ambient real set. -/
theorem dimH_Icc_univ {a b : ℝ} (hab : a < b) :
    dimH (univ : Set (Icc a b)) = 1 := by
  have h := (isometry_subtype_coe : Isometry (fun x : Icc a b => (x : ℝ))).dimH_image
    (univ : Set (Icc a b))
  have himage : (fun x : Icc a b => (x : ℝ)) '' (univ : Set (Icc a b)) = Icc a b := by
    ext x
    constructor
    · rintro ⟨y, _, rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x, hx⟩, mem_univ _, rfl⟩
  rw [himage, dimH_Icc hab] at h
  exact h.symm

/-- The actual Euclidean unit-interval coding domain has dimension one. -/
theorem dimH_unitInterval : dimH (univ : Set (Icc (0 : ℝ) 1)) = 1 :=
  dimH_Icc_univ zero_lt_one

section Images

variable {X Y : Type*} [EMetricSpace X] [EMetricSpace Y]
variable {C K L r : ℝ≥0} {f : X → Y}

/-- A surjective Hölder map bounds the dimension of the entire target space. -/
theorem dimH_univ_le_of_holder_surjective (hf : HolderWith C r f) (hr : 0 < r)
    (hsurj : Function.Surjective f) :
    dimH (univ : Set Y) ≤ dimH (univ : Set X) / (r : ℝ≥0∞) := by
  simpa only [Set.range_eq_univ.mpr hsurj] using hf.dimH_range_le hr

/-- A map that is both Lipschitz and antilipschitz preserves every subset's dimension. -/
theorem dimH_image_eq_of_lipschitz_antilipschitz
    (hlip : LipschitzWith K f) (hanti : AntilipschitzWith L f) (s : Set X) :
    dimH (f '' s) = dimH s :=
  le_antisymm (hlip.dimH_image_le s) (hanti.le_dimH_image s)

/-- For a surjective map the same two bounds give equality of whole-space dimensions. -/
theorem dimH_univ_eq_of_bilipschitz_surjective
    (hlip : LipschitzWith K f) (hanti : AntilipschitzWith L f)
    (hsurj : Function.Surjective f) :
    dimH (univ : Set Y) = dimH (univ : Set X) := by
  have h := dimH_image_eq_of_lipschitz_antilipschitz hlip hanti (univ : Set X)
  simpa only [Set.image_univ, Set.range_eq_univ.mpr hsurj] using h

end Images

/-- A positive-exponent Hölder coding of a space by the unit interval gives
its genuine Hausdorff-dimension upper bound. -/
theorem dimH_univ_le_inv_of_unitInterval_holder_surjective
    {Y : Type*} [EMetricSpace Y] {C r : ℝ≥0}
    {f : Icc (0 : ℝ) 1 → Y} (hf : HolderWith C r f) (hr : 0 < r)
    (hsurj : Function.Surjective f) :
    dimH (univ : Set Y) ≤ 1 / (r : ℝ≥0∞) := by
  simpa only [dimH_unitInterval] using dimH_univ_le_of_holder_surjective hf hr hsurj

section DistComparison

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
variable {K L : ℝ≥0} {f : X → Y}

/-- Direct real-distance comparisons suffice to preserve the Hausdorff dimension
of every subset; the actual maps and bounds must be supplied by the application. -/
theorem dimH_image_eq_of_dist_comparison
    (hupper : ∀ x y, dist (f x) (f y) ≤ (K : ℝ) * dist x y)
    (hlower : ∀ x y, dist x y ≤ (L : ℝ) * dist (f x) (f y)) (s : Set X) :
    dimH (f '' s) = dimH s :=
  dimH_image_eq_of_lipschitz_antilipschitz
    (LipschitzWith.of_dist_le_mul hupper) (AntilipschitzWith.of_le_mul_dist hlower) s

/-- Surjective comparable metrics have equal whole-space Hausdorff dimensions. -/
theorem dimH_univ_eq_of_dist_comparison_surjective
    (hupper : ∀ x y, dist (f x) (f y) ≤ (K : ℝ) * dist x y)
    (hlower : ∀ x y, dist x y ≤ (L : ℝ) * dist (f x) (f y))
    (hsurj : Function.Surjective f) :
    dimH (univ : Set Y) = dimH (univ : Set X) :=
  dimH_univ_eq_of_bilipschitz_surjective
    (LipschitzWith.of_dist_le_mul hupper) (AntilipschitzWith.of_le_mul_dist hlower) hsurj

end DistComparison

end BGW.Geometry.Dimension
