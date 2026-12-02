/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.BranchingRandomWalk.CriticalDaryAHZBinary

/-!
# Narrow consumer for the binary critical d-ary AHZ tails

Checks the binary bridge and three corollaries at explicit starts and connected sets, the binary
weight normalizations, and the two independent routes to the concrete root-only limit.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

example (x : ℝ) (n : ℕ) :
    criticalDaryFirstNegativeTailStart 2 (by omega) x n = criticalFirstNegativeTailStart x n :=
  criticalDaryFirstNegativeTailStart_two x n

example {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ =>
        (n * Real.log n ^ 2) * criticalDaryFirstNegativeTailStart 2 (by omega) x n)
      atTop (𝓝 ((((2 : ℕ) : ℝ) - 1) * criticalDaryFixedStartWeight 2 x)) :=
  ahzCriticalDaryFirstNegativeTail_two hx

example {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ =>
        (n * Real.log n ^ 2) * criticalDaryProgenyTailStart 2 (by omega) x n)
      atTop (𝓝 (criticalDaryFixedStartWeight 2 x)) :=
  ahzCriticalDaryFixedStartTail_two hx

example :
    Tendsto (fun n : ℕ =>
        (n * Real.log n ^ 2) * criticalDaryFirstNegativeTailStart 2 (by omega) 0 n)
      atTop (𝓝 ((((2 : ℕ) : ℝ) - 1) * criticalDaryFixedStartWeight 2 0)) :=
  ahzCriticalDaryFirstNegativeTail_two le_rfl

example :
    Tendsto (fun n : ℕ =>
        (n * Real.log n ^ 2) * criticalDaryProgenyTailStart 2 (by omega) 0 n)
      atTop (𝓝 (criticalDaryFixedStartWeight 2 0)) :=
  ahzCriticalDaryFixedStartTail_two le_rfl

example :
    Tendsto (fun n : ℕ =>
        (n * Real.log n ^ 2) * criticalDaryFirstNegativeTailStart 2 (by omega) 1 n)
      atTop (𝓝 ((((2 : ℕ) : ℝ) - 1) * criticalDaryFixedStartWeight 2 1)) :=
  ahzCriticalDaryFirstNegativeTail_two zero_le_one

example :
    Tendsto (fun n : ℕ =>
        (n * Real.log n ^ 2) * criticalDaryProgenyTailStart 2 (by omega) 1 n)
      atTop (𝓝 (criticalDaryFixedStartWeight 2 1)) :=
  ahzCriticalDaryFixedStartTail_two zero_le_one

example (x : ℝ) : (((2 : ℕ) : ℝ) - 1) * criticalDaryFixedStartWeight 2 x =
    criticalFixedStartWeight x := by
  rw [show (((2 : ℕ) : ℝ) - 1) = 1 by norm_num, one_mul,
    criticalDaryFixedStartWeight_two]

example : criticalDaryFixedStartWeight 2 0 = 1 + Real.sqrt 2 := by
  have h := criticalDaryFixedStartWeight_zero 2 (by omega)
  norm_num at h ⊢
  exact h

example : (((2 : ℕ) : ℝ) - 1) * criticalDaryFixedStartWeight 2 0 = 1 + Real.sqrt 2 := by
  calc
    (((2 : ℕ) : ℝ) - 1) * criticalDaryFixedStartWeight 2 0 =
        criticalDaryFixedStartWeight 2 0 := by norm_num
    _ = criticalDaryBoundaryWeight 2 {[]} := by
      rw [criticalDaryBoundaryWeight_two_root,
        criticalDaryFixedStartWeight_zero 2 (Nat.le_refl 2)]
      norm_num
    _ = 1 + Real.sqrt 2 := criticalDaryBoundaryWeight_two_root

example :
    Tendsto (fun n : ℕ => (n * Real.log n ^ 2) *
        criticalDaryConnectedFiniteSetTail 2 (by omega) {[]} n)
      atTop (𝓝 (criticalDaryBoundaryWeight 2 {[]})) :=
  tendsto_criticalDaryConnectedFiniteSetTail_two {[]}
    (isCriticalDaryInitialSet_singleton_root 2 (by omega))

private theorem twoVertexInitialSet :
    IsCriticalDaryInitialSet 2 ({[], [1]} : Finset Address) := by
  norm_num [IsCriticalDaryInitialSet, IsDaryAddress]

example :
    Tendsto (fun n : ℕ => (n * Real.log n ^ 2) *
        criticalDaryConnectedFiniteSetTail 2 (by omega) {[], [1]} n)
      atTop (𝓝 (criticalDaryBoundaryWeight 2 {[], [1]})) :=
  tendsto_criticalDaryConnectedFiniteSetTail_two _ twoVertexInitialSet

/-- The AHZ premise is discharged. -/
example :
    Tendsto (fun n : ℕ => (n * Real.log n ^ 2) *
        criticalDaryConnectedFiniteSetTail 2 (by omega) {[]} n)
      atTop (𝓝 (1 + Real.sqrt 2)) := by
  have hAd : IsCriticalDaryInitialSet 2 {[]} :=
    isCriticalDaryInitialSet_singleton_root 2 (by omega)
  have hA : IsChaseEscapeInitialSet {[]} := (isCriticalDaryInitialSet_two _).mp hAd
  have h := tendsto_chaseEscape_finiteSet_tail_mul {[]} hA ahzCriticalBinaryFixedStartTail
  have h' : Tendsto (fun n : ℕ => (n * Real.log n ^ 2) *
      criticalDaryConnectedFiniteSetTail 2 (by omega) {[]} n)
      atTop (𝓝 (criticalDaryBoundaryWeight 2 {[]})) := by
    simpa only [criticalDaryConnectedFiniteSetTail_two {[]} hA,
      criticalDaryBoundaryWeight_two] using h
  rwa [criticalDaryBoundaryWeight_two_root] at h'

/-- The same concrete limit through the rewritten binary corollary. -/
example :
    Tendsto (fun n : ℕ => (n * Real.log n ^ 2) *
        criticalDaryConnectedFiniteSetTail 2 (by omega) {[]} n)
      atTop (𝓝 (1 + Real.sqrt 2)) := by
  have h := tendsto_criticalDaryConnectedFiniteSetTail_two {[]}
    (isCriticalDaryInitialSet_singleton_root 2 (by omega))
  rwa [criticalDaryBoundaryWeight_two_root] at h

end BGW.BranchingRandomWalk
