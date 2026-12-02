/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
import BGW.LocallyFinite.FiniteTreeEvent
import BGW.StableTrees.LeafConditioning.LeafMass.Defs

/-!
# Compatibility of the leaf-count events

Check definitional equality and finite-tree membership through the upper and lower names.
-/

open BGW

example (n : ℕ) :
    BGW.StableTrees.LeafConditioning.leafCountEvent n = BGW.LocallyFinite.leafCountEvent n := rfl

example (n : ℕ) (t : PlaneTree) (h : t.degreeCount 0 = n) :
    t.toLocallyFinite ∈ BGW.StableTrees.LeafConditioning.leafCountEvent n :=
  ⟨t, rfl, h⟩

example (n : ℕ) (t : PlaneTree) :
    t.toLocallyFinite ∈ BGW.LocallyFinite.leafCountEvent n ↔ t.degreeCount 0 = n :=
  BGW.StableTrees.LeafConditioning.toLocallyFinite_mem_finiteTreeEvent_iff _ t
