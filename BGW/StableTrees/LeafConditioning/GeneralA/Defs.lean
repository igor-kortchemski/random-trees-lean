/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module


public import BGW.StableTrees.Attraction.Defs

/-!
# Leaf conditioning: GeneralA definitions and adapters

Adapted from the formalization accompanying [Kortchemski2012],
`BGWLeaves/GeneralA/Defs.lean`.
-/

@[expose] public section

namespace BGW.StableTrees.LeafConditioning

open MeasureTheory ProbabilityTheory Filter Asymptotics BGW
open BGW.StableTrees BGW.LocallyFinite BGW.StableTrees.Attraction
open BGW.Probability.RandomWalk BGW.Analysis.RegularVariation
open scoped ENNReal NNReal Topology

/-- The integers whose gcd is the arithmetic factor: the offspring numbers `k ∈ supp μ ∩ A` and the
shifted offspring numbers `k - 1` for `k ∈ supp μ ∖ A`.
-/
def arithSet (μ : PMF ℕ) (A : Set ℕ) : Set ℤ :=
  {s | ∃ k : ℕ, μ k ≠ 0 ∧ ((k ∈ A ∧ s = (k : ℤ)) ∨ (k ∉ A ∧ s = (k : ℤ) - 1))}

/-- The largest positive integer dividing every element of `arithSet μ A` (the gcd). It is positive
and finite as soon as `arithSet` contains a nonzero integer, which holds for a critical `μ` with
`μ 1 ≠ 1` (see `arithFactor_isGreatest`).
-/
noncomputable def arithFactor (μ : PMF ℕ) (A : Set ℕ) : ℕ :=
  sSup {e : ℕ | 1 ≤ e ∧ ∀ s ∈ arithSet μ A, (e : ℤ) ∣ s}

/-- `ζ_A(τ)`: the number of vertices `u` of `τ` whose offspring number lies in `A`, as an extended
natural number (infinite trees may have `ζ_A = ∞`).
-/
noncomputable def zetaA (A : Set ℕ) (T : Tree) : ℕ∞ :=
  {u : Address | Present T u ∧ T.val u ∈ A}.encard

end BGW.StableTrees.LeafConditioning
