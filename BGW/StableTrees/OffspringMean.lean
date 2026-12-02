/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.SurvivalBridges
public import BGW.StableTrees.Defs

/-!
# Criticality and the generic offspring mean

This upper-layer adapter identifies the PMF criticality predicate with the generic extended
offspring mean, without adding a stable-tree dependency to the locally finite modules.
-/

@[expose] public section

namespace BGW.StableTrees

open MeasureTheory
open scoped ENNReal

/-- The existing PMF criticality predicate agrees with the generic extended offspring mean. -/
theorem isCritical_iff_offspringMean_eq_one (μ : PMF ℕ) :
    BGW.StableTrees.IsCritical μ ↔ BGW.LocallyFinite.offspringMean μ.toMeasure = 1 := by
  rw [BGW.StableTrees.IsCritical, BGW.LocallyFinite.offspringMean_toMeasure]

end BGW.StableTrees
