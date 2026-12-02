/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinaryField
public import BGW.BranchingRandomWalk.CriticalProgenyMoments

/-!
# Critical binary finite high-barrier exits

This module defines the finite-exit address and overshoot measures used by the critical binary
reverse-exit and inverse-spine constructions.  Equal overshoots at different addresses
contribute separate atoms; no finiteness assertion is made for an arbitrary raw field.  The module
sits below `CriticalBinarySpinalChange`; statements about that module's full overshoot measure
live above it.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

/-- Addresses carry their discrete measurable structure for exit-address point measures. -/
local instance : MeasurableSpace (List ℕ) := ⊤

/-! ## Finite-exit address and overshoot measures -/

open scoped Classical in
/-- The point measure of first strict upper-exit addresses before a lower exit. -/
def highBarrierExitAddressMeasure (L x : ℝ) (ω : ReproductionField) : Measure Address :=
  Measure.sum fun n : ℕ =>
    ∑ u ∈ (generation (tree ω) n).filter (fun u =>
      (∀ k < u.length, position x ω (u.take k) ∈ Set.Icc 0 L) ∧ L < position x ω u),
      Measure.dirac u

open scoped Classical in
/-- The point measure of first strict upper-exit addresses without killing below zero. -/
def nonkilledHighBarrierExitAddressMeasure (L x : ℝ)
    (ω : ReproductionField) : Measure Address :=
  Measure.sum fun n : ℕ =>
    ∑ u ∈ (generation (tree ω) n).filter (fun u =>
      (∀ k < u.length, position x ω (u.take k) ≤ L) ∧ L < position x ω u),
      Measure.dirac u

open scoped Classical in
/-- The good killed first-exit addresses at the source sibling barrier. -/
def highBarrierGoodExitAddressMeasure (κ L x : ℝ)
    (ω : ReproductionField) : Measure Address :=
  Measure.sum fun n : ℕ =>
    ∑ u ∈ (generation (tree ω) n).filter (fun u =>
      ((∀ k < u.length, position x ω (u.take k) ∈ Set.Icc 0 L) ∧
        L < position x ω u) ∧
      GoodSiblingPath criticalBinaryTilt (L + 2 * Real.log κ / criticalBinaryTilt) x ω u),
      Measure.dirac u

open scoped Classical in
/-- The good nonkilled first-exit addresses at the source sibling barrier. -/
def nonkilledHighBarrierGoodExitAddressMeasure (κ L x : ℝ)
    (ω : ReproductionField) : Measure Address :=
  Measure.sum fun n : ℕ =>
    ∑ u ∈ (generation (tree ω) n).filter (fun u =>
      ((∀ k < u.length, position x ω (u.take k) ≤ L) ∧ L < position x ω u) ∧
      GoodSiblingPath criticalBinaryTilt (L + 2 * Real.log κ / criticalBinaryTilt) x ω u),
      Measure.dirac u

open scoped Classical in
/-- The good overshoot measure filters strict upper exits by `GoodSiblingPath`. Its source
meaning is for `κ ≥ 1`; the root filter is vacuous, and `Real.log` is totalized outside that
domain. -/
def highBarrierGoodOvershootMeasure (κ L x : ℝ)
    (ω : ReproductionField) : Measure ℝ :=
  Measure.sum fun n : ℕ =>
    ∑ u ∈ (generation (tree ω) n).filter (fun u =>
      ((∀ k < u.length, position x ω (u.take k) ∈ Set.Icc 0 L) ∧
        L < position x ω u) ∧
      GoodSiblingPath criticalBinaryTilt (L + 2 * Real.log κ / criticalBinaryTilt) x ω u),
      Measure.dirac (position x ω u - L)

open scoped Classical in
/-- Overshoots at first strict upper exits without killing below zero. -/
def nonkilledHighBarrierOvershootMeasure (L x : ℝ)
    (ω : ReproductionField) : Measure ℝ :=
  (nonkilledHighBarrierExitAddressMeasure L x ω).map (fun u => position x ω u - L)

open scoped Classical in
/-- Good nonkilled overshoots, with the local source sibling filter. At an inactive
coordinate a root above the barrier can still contribute a Dirac atom. -/
def nonkilledHighBarrierGoodOvershootMeasure (κ L x : ℝ)
    (ω : ReproductionField) : Measure ℝ :=
  (nonkilledHighBarrierGoodExitAddressMeasure κ L x ω).map (fun u => position x ω u - L)

end BGW.BranchingRandomWalk
