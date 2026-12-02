/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.Topology
public import BGW.Tree.LocallyFinite
public import BGW.Tree.DFS

/-!
# Events defined by finite plane trees

Every predicate on finite plane trees defines an event on locally finite trees through
`PlaneTree.toLocallyFinite`, and this event is measurable. The names in
`BGW.StableTrees.LeafConditioning` are compatibility names for existing leaf-conditioning clients;
this module is their sole physical home.
-/

@[expose] public section

namespace BGW.StableTrees.LeafConditioning

open MeasureTheory

/-- The set of trees `t.toLocallyFinite` with `t` a finite plane tree satisfying `Q`. -/
def finiteTreeEvent (Q : PlaneTree → Prop) : Set LocallyFinite.Tree :=
  {T | ∃ t : PlaneTree, t.toLocallyFinite = T ∧ Q t}

/-- Every predicate on finite plane trees defines a measurable locally finite tree event. -/
theorem measurableSet_finiteTreeEvent (Q : PlaneTree → Prop) :
    MeasurableSet (finiteTreeEvent Q) := by
  have : finiteTreeEvent Q = PlaneTree.toLocallyFinite '' {t | Q t} := by
    ext T
    simp only [finiteTreeEvent, Set.mem_ofPred_eq, Set.mem_image]
    constructor <;> rintro ⟨t, a, b⟩ <;> exact ⟨t, b, a⟩
  rw [this]
  exact ((Set.to_countable _).image _).measurableSet

/-- A finite tree's realization lies in a finite-tree event exactly when it satisfies the
predicate. -/
theorem toLocallyFinite_mem_finiteTreeEvent_iff (Q : BGW.PlaneTree → Prop)
    (t : BGW.PlaneTree) : t.toLocallyFinite ∈ finiteTreeEvent Q ↔ Q t := by
  constructor
  · rintro ⟨s, hs, hQ⟩
    have hst : s = t := BGW.PlaneTree.toLocallyFinite_injective hs
    simpa only [hst] using hQ
  · intro ht
    exact ⟨t, rfl, ht⟩

end BGW.StableTrees.LeafConditioning

namespace BGW.LocallyFinite

open BGW.StableTrees.LeafConditioning (finiteTreeEvent toLocallyFinite_mem_finiteTreeEvent_iff)

/-- The event that the tree is finite with exactly `n` leaves (outdegree-zero vertices). -/
def leafCountEvent (n : ℕ) : Set Tree :=
  finiteTreeEvent fun t => t.degreeCount 0 = n

end BGW.LocallyFinite
