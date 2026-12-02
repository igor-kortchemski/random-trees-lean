/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module


public import BGW.LocallyFinite.ForestWalkLaw
public import BGW.Tree.DegreeCount

/-!
# Leaf conditioning: MarkedForest definitions and adapters

Adapted from the formalization accompanying [Kortchemski2012],
`BGWLeaves/MarkedForest/Defs.lean`.
-/

@[expose] public section

namespace BGW.StableTrees.LeafConditioning

open MeasureTheory ProbabilityTheory Filter Asymptotics BGW
open BGW.StableTrees BGW.LocallyFinite
open scoped ENNReal NNReal Topology

/-- The number of leaves of an ordered forest: vertices of outdegree `0`, over all its trees.
-/
def forestLeafCount (ts : PlaneForest) : ℕ := (ts.map fun t => t.degreeCount 0).sum

/-- `F_w(j, p, n)`: the total weight of the ordered forests with `j` trees, `p` vertices in total
and `n` leaves in total. The weight of a forest is the product of the weights of its trees, and
the weight of a tree is the product of `w` over the outdegrees of its vertices.
-/
noncomputable def forestLeafWeight (w : ℕ → ℝ≥0∞) (j p n : ℕ) : ℝ≥0∞ :=
  ∑' ts : PlaneForest,
    if ts.length = j ∧ PlaneForest.size ts = p ∧ forestLeafCount ts = n then
      (ts.map (PlaneTree.weight w)).prod
    else 0

/-- Offspring-count vectors `ω : Fin p → ℕ` with `∑ i, ω i + j = p` and exactly `n` coordinates
equal to `0`.
-/
def leafMarkedForestBridges (j p n : ℕ) : Set (Fin p → ℕ) :=
  {ω | ∑ i, ω i + j = p ∧ (Finset.univ.filter fun i => ω i = 0).card = n}

end BGW.StableTrees.LeafConditioning
