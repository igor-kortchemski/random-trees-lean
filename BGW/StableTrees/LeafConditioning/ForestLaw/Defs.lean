/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.LocallyFinite.ForestWalkLaw
import BGW.LocallyFinite.Law
public import BGW.StableTrees.Attraction.Defs
public import BGW.StableTrees.LeafConditioning.MarkedForest.Defs

/-!
# Leaf conditioning: ForestLaw definitions and adapters

Adapted from the formalization accompanying [Kortchemski2012],
`BGWLeaves/ForestLaw/Defs.lean`.
-/

@[expose] public section

namespace BGW.StableTrees.LeafConditioning

open MeasureTheory ProbabilityTheory Filter Asymptotics BGW
open BGW.StableTrees BGW.LocallyFinite BGW.StableTrees.Attraction
open BGW.Probability.RandomWalk BGW.Analysis.RegularVariation
open scoped ENNReal NNReal Topology

/-- Law of `K - 1` given `K > 0`, `K ∼ μ`: the jump law `η(r) = μ(r+1)/(1-μ(0))` of `W'`.
-/
noncomputable def eta (μ : Measure ℕ) : Measure ℕ :=
  (μ[|Set.Ici 1]).map (fun k => k - 1)

/-- A forest of `j` finite trees with `p` vertices and `n` leaves in total, as an event for the
product of `j` independent locally finite Galton–Watson trees.
-/
def forestEvent (j p n : ℕ) : Set (Fin j → LocallyFinite.Tree) :=
  {F | ∃ ts : Fin j → PlaneTree, (∑ i, (ts i).size = p) ∧ (∑ i, (ts i).degreeCount 0 = n) ∧
    F = fun i => (ts i).toLocallyFinite}

end BGW.StableTrees.LeafConditioning
