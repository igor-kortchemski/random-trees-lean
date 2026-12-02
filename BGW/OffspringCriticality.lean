/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Critical offspring laws

A probability mass function on the natural numbers is critical when its offspring mean is one.

Extracted from `PoissonDeclumping/Statements/Defs.lean` in
`igor-kortchemski/rare-subtree-patterns`, commit
`fc5ef722392b1af41e8b9d5fc45d5a521b7823dd` (Apache-2.0).
-/

@[expose] public section

open scoped ENNReal

namespace BGW.StableTrees

/-- The offspring mean is one, including finiteness of the mean. -/
def IsCritical (μ : PMF ℕ) : Prop := ∑' j : ℕ, (j : ℝ≥0∞) * μ j = 1

end BGW.StableTrees
