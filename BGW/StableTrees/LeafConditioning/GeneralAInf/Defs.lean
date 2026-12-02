/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.Attraction.Defs
public import BGW.StableTrees.LeafConditioning.GeneralA.Defs
public import BGW.StableTrees.LeafConditioning.LeafMass.Defs
import BGW.Analysis.RegularVariation.Potter
import BGW.StableTrees.Attraction.Defs
import BGW.StableTrees.Attraction.Norming
import BGW.StableTrees.Scalar.DensityLaw
import BGW.StableTrees.Scalar.FiniteVariance
import BGW.StableTrees.Scalar.ForestBounds
import BGW.StableTrees.Scalar.LocalLimit
import BGW.StableTrees.Scalar.Normalization

/-!
# Leaf conditioning: GeneralAInf definitions and adapters

Adapted from the formalization accompanying [Kortchemski2012],
`BGWLeaves/GeneralAInf/Defs.lean`.
Definition-only prerequisites also come from BGWLeaves/GeneralA/MarkedWalk.lean
and BGWLeaves/GeneralA/Regroup.lean of the same formalization.
-/

@[expose] public section

namespace BGW.StableTrees.LeafConditioning.GeneralA.MarkedWalk

open MeasureTheory ProbabilityTheory Filter Asymptotics BGW
open BGW.StableTrees BGW.LocallyFinite BGW.StableTrees.Attraction
open BGW.Probability.RandomWalk BGW.Analysis.RegularVariation
open scoped ENNReal NNReal Topology

/-- The weighted step measure `∑ₖ w k • δ_{k-1}` on `ℤ`.
-/
noncomputable def weightedStep (w : ℕ → ℝ≥0∞) : Measure ℤ :=
  Measure.sum fun k => w k • Measure.dirac ((k : ℤ) - 1)

open Classical in
/-- The part of `weightedStep w` carried by the jumps `k - 1` with `k ∈ A`.
-/
noncomputable def markedStep (w : ℕ → ℝ≥0∞) (A : Set ℕ) : Measure ℤ :=
  weightedStep fun k => if k ∈ A then w k else 0

open Classical in
/-- The part of `weightedStep w` carried by the jumps `k - 1` with `k ∉ A`.
-/
noncomputable def unmarkedStep (w : ℕ → ℝ≥0∞) (A : Set ℕ) : Measure ℤ :=
  markedStep w Aᶜ

end BGW.StableTrees.LeafConditioning.GeneralA.MarkedWalk

namespace BGW.StableTrees.LeafConditioning.GeneralA.Regroup

open MeasureTheory ProbabilityTheory Filter Asymptotics BGW
open BGW.StableTrees BGW.LocallyFinite BGW.StableTrees.Attraction
open BGW.Probability.RandomWalk BGW.Analysis.RegularVariation
open scoped ENNReal NNReal Topology

/-- `α` convolved with the renewal measure `∑ₖ β^{*k}`.
-/
noncomputable def blockLaw (α β : Measure ℤ) : Measure ℤ :=
  α.conv (Measure.sum fun k : ℕ => intWalk β k)

end BGW.StableTrees.LeafConditioning.GeneralA.Regroup

namespace BGW.StableTrees.LeafConditioning

open MeasureTheory ProbabilityTheory Filter Asymptotics BGW
open BGW.StableTrees BGW.LocallyFinite BGW.StableTrees.Attraction
open BGW.Probability.RandomWalk BGW.Analysis.RegularVariation
open scoped ENNReal NNReal Topology

open BGW.StableTrees.LeafConditioning.GeneralA.MarkedWalk
    BGW.StableTrees.LeafConditioning.GeneralA.Regroup in
/-- The step law `ν = ν^A` of the A-time walk of the finite-variance proof:
`ν = α * ∑ₖ β^{*k}`
with `α = markedStep` (the part of `K - 1` carried by `K ∈ A`, mass `μ(A)`) and
`β = unmarkedStep`
(the part carried by `K ∉ A`).  It is the law of one marked step followed by a geometric number
of unmarked steps.  `MarkedSeries.zetaA_blockLaw` states `P[ζ_A = n] = (1/n) P[W^ν_n = -1]`.
-/
noncomputable abbrev blockStep (μ : PMF ℕ) (A : Set ℕ) : Measure ℤ :=
  blockLaw (markedStep (fun k => μ k) A) (unmarkedStep (fun k => μ k) A)

/-- `P_μ[ζ_A = n]` as a real number, with the count compared in `ℕ∞`. -/
noncomputable abbrev zetaAProb (μ : PMF ℕ) (A : Set ℕ) (n : ℕ) : ℝ :=
  (bienaymeLaw μ.toMeasure).real {T | zetaA A T = (n : ℕ∞)}

/-- The function `q₁(x) = x p₁(-x)` of the paper (line 1904, used in `eq:gen`).
-/
noncomputable def q₁ (θ x : ℝ) : ℝ := x * Scalar.stableDensity θ (-x)

end BGW.StableTrees.LeafConditioning
