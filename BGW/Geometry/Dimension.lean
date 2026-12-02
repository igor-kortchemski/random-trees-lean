/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Geometry.Dimension.CoveringBounds
public import BGW.Geometry.Dimension.CoveringExponent
public import BGW.Geometry.Dimension.HausdorffBounds
public import BGW.Geometry.Dimension.LocalMassDistribution
public import BGW.Geometry.Dimension.MassDistribution

/-!
# Hausdorff-dimension tools

Generic Hausdorff-dimension bounds, with Mathlib imports only: the mass-distribution lower
bounds (`MassDistribution`), the interval, Hölder-surjection, bi-Lipschitz and distance-comparison
bounds (`HausdorffBounds`), upper bounds from coverings of small diameter (`CoveringBounds`) and
from covering exponents (`CoveringExponent`), and the almost-everywhere local version of the
mass-distribution principle (`LocalMassDistribution`).

Provenance of the first two modules: Lévy-maps project, donor paths and SHA-256 hashes as
recorded in `MassDistribution.lean` and `HausdorffBounds.lean` in this directory.
-/

@[expose] public section
