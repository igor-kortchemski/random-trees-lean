/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.ForestSize
public import BGW.StableTrees.Attraction.Defs
public import BGW.StableTrees.LeafConditioning.ForestLaw.Defs

/-!
# Leaf conditioning: Passage definitions and adapters

Adapted from the formalization accompanying [Kortchemski2012],
`BGWLeaves/Passage/Defs.lean`.
-/

@[expose] public section

namespace BGW.StableTrees.LeafConditioning

open MeasureTheory ProbabilityTheory Filter Asymptotics BGW
open BGW.StableTrees BGW.LocallyFinite BGW.StableTrees.Attraction
open BGW.Probability.RandomWalk BGW.Analysis.RegularVariation
open scoped ENNReal NNReal Topology

/-- `p` is the first time at which the walk `W_n = ∑_{i<n} (ω i - 1)` hits `-j`.
-/
def IsFirstHit (j : ℕ) (ω : ℕ → ℕ) (p : ℕ) : Prop :=
  (∑ i ∈ Finset.range p, ((ω i : ℤ) - 1)) = -(j : ℤ) ∧
    ∀ q < p, -(j : ℤ) < ∑ i ∈ Finset.range q, ((ω i : ℤ) - 1)

/-- The walk with steps `ω i - 1` hits `-j` for the first time at time `x.length`, and its steps up
to that time are the word `x`.
-/
def stoppedWordEvent (j : ℕ) (x : List ℤ) : Set (ℕ → ℕ) :=
  {ω | IsFirstHit j ω x.length ∧ ∀ (i : ℕ) (hi : i < x.length), (ω i : ℤ) - 1 = x[i]}

/-- The Łukasiewicz word (increments) of the forest of `j` finite trees is `x`.
-/
def forestCodeEvent (j : ℕ) (x : List ℤ) : Set (Fin j → LocallyFinite.Tree) :=
  {F | ∃ ts : Fin j → PlaneTree, PlaneForest.increments (List.ofFn ts) = x ∧
    F = fun i => (ts i).toLocallyFinite}

/-- A forest of `j` finite trees with `p` vertices in total.
-/
abbrev forestSizeEvent (j p : ℕ) : Set (Fin j → LocallyFinite.Tree) :=
  LocallyFinite.forestSizeEvent j p

/-- A single finite tree with `p` vertices and `n` leaves.
-/
def treeSizeLeavesEvent (p n : ℕ) : Set LocallyFinite.Tree :=
  {T | ∃ t : PlaneTree, t.size = p ∧ t.degreeCount 0 = n ∧ T = t.toLocallyFinite}

end BGW.StableTrees.LeafConditioning
