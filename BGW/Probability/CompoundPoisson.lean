/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.CompoundPoisson.Basic
public import BGW.Probability.CompoundPoisson.Transforms

/-!
# Compound Poisson laws

Compound Poisson laws on the real line with finite jump measure, defined as the Poisson mixture
of the laws of the random walk with the normalized jump law (`CompoundPoisson.Basic`), with their
translations and their Laplace transforms for nonnegative jumps (`CompoundPoisson.Transforms`).
These modules depend only on `BGW.Probability.RealWalk` and not on trees.
-/
