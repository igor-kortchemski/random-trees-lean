/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Geometry.Dimension.HausdorffBounds
public import BGW.Looptrees.ExcursionQuotient

/-!
# Conditional Hausdorff dimension of coded looptrees

A positive-exponent Hölder estimate for the projection of a fixed loop excursion gives an upper
bound on the Hausdorff dimension of its coded separation quotient. The estimate is a premise;
no stable-process regularity or almost-sure dimension statement is made here.

Provenance of the imported unit-interval Hausdorff-dimension bound: Lévy-maps project,
`LevyMaps/Geometry/HausdorffBounds.lean`;
SHA-256 `e45ca5badc09f16c7f4e67a7dfb69063ab8a32c96754606b404a1c11a18d2ebd`.
-/

@[expose] public section

open scoped ENNReal NNReal Topology

namespace BGW.Looptrees

/-- If the projection coding a fixed looptree is Hölder with positive exponent, then the coded
looptree's whole-space Hausdorff dimension is at most the reciprocal exponent. This is a
conditional deterministic statement, not a stable-process regularity or almost-sure dimension
claim. -/
theorem dimH_codedLooptree_univ_le_of_holder_projection
    {e : LoopExcursion} {C r : ℝ≥0}
    (hf : HolderWith C r (looptreeProjection e)) (hr : 0 < r) :
    dimH (Set.univ : Set (CodedLooptree e)) ≤ 1 / (r : ℝ≥0∞) := by
  exact BGW.Geometry.Dimension.dimH_univ_le_inv_of_unitInterval_holder_surjective
    hf hr (looptreeProjection_surjective e)

end BGW.Looptrees
