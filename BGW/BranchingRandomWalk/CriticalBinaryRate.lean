/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.KilledRenewal

/-!
# The critical binary sibling-clock rate

This module owns the critical sibling-clock rate for deterministic binary reproduction. Its separate
home precedes the critical binary tilt and preserves the elaborated auxiliary proof of the rate.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

/-- The critical sibling-clock rate for deterministic binary reproduction. -/
def criticalBinaryRate : ℝ := sharedShiftCriticalRate 2

end BGW.BranchingRandomWalk
