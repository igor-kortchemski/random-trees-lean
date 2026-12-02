/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Generic integer random walks

Convolution powers of an arbitrary integer step law, their point probabilities, means and
variances, and the lattice-law and span predicates.

This content was moved from `BGW.StableTrees.Attraction.Defs` during the November 2026
consolidation.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace BGW.Probability.RandomWalk

/-- `n`-fold convolution power of a step law on `ℤ`; the empty sum is `δ₀`.
For `ν = stepLaw μ` this is `walkLaw μ` (`intWalk_stepLaw`). -/
noncomputable def intWalk (ν : Measure ℤ) : ℕ → Measure ℤ
  | 0 => Measure.dirac 0
  | m + 1 => (intWalk ν m).conv ν

/-- `P[W_n = k]` for the walk with step law `ν`. -/
noncomputable def intWalkProb (ν : Measure ℤ) (n : ℕ) (k : ℤ) : ℝ := (intWalk ν n).real {k}

/-- Mean and variance of a law on `ℤ`. -/
noncomputable def mean (ν : Measure ℤ) : ℝ := ∫ z, (z : ℝ) ∂ν

/-- The second central moment of a law on `ℤ`. -/
noncomputable def variance (ν : Measure ℤ) : ℝ := ∫ z, ((z : ℝ) - mean ν) ^ 2 ∂ν

/-- Definition 1.8: the law is lattice if its support lies in `b + dℤ` for some `d ≥ 2`.
On the countable space `ℤ`, "support contained in" is "almost surely in". -/
def IsLatticeLaw (ν : Measure ℤ) : Prop :=
  ∃ (b : ℤ) (d : ℕ), 2 ≤ d ∧ ∀ᵐ z ∂ν, (d : ℤ) ∣ z - b

/-- `d` is the span: the largest `d` with support in some `b + dℤ`, in the divisibility sense
(every admissible `d'` divides `d`); `0 < d` excludes point masses. -/
def HasSpan (ν : Measure ℤ) (d : ℕ) : Prop :=
  0 < d ∧ (∃ b : ℤ, ∀ᵐ z ∂ν, (d : ℤ) ∣ z - b) ∧
    ∀ d' : ℕ, (∃ b : ℤ, ∀ᵐ z ∂ν, (d' : ℤ) ∣ z - b) → d' ∣ d

end BGW.Probability.RandomWalk
