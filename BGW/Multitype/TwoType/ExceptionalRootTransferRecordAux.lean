/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.RandomWalk.NegativeDriftHittingTail

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Weak upper-record conventions

Weak upper records use positive times and arbitrary integer increments. The corresponding tail
events are monotone in the real exponent used for their thresholds.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace BGW.Multitype.TwoType

/-- Positive weak upper-record times through `n`, inclusively indexed by `Icc 1 n`. Equality with
a preceding maximum is allowed. This private signed-walk helper supports Step 3: its partial sums
have arbitrary integer increments, rather than only natural-valued packet counts. -/
private noncomputable def weakUpperRecords (x : ℕ → ℤ) (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun j => ∀ k, k ≤ j → x k ≤ x j

/-- Sum of the first `k` integer increments, reusing the VM-clean `RandomWalk.walkPath` body. -/
private def weakRecordPartialSum {Ω : Type*} (X : ℕ → Ω → ℤ) (k : ℕ) (ω : Ω) : ℤ :=
  BGW.Probability.RandomWalk.walkPath (fun i => X i ω) k

/-- Maximum of a path through time `n`, including time zero. -/
private noncomputable def pathMaximum (x : ℕ → ℤ) (n : ℕ) : ℤ :=
  ((Finset.range (n + 1)).image x).max'
    (Finset.Nonempty.image ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ x)

/-- First positive weak upper-ladder time; zero is the documented no-ladder fallback. -/
private noncomputable def firstLadderTime (x : ℕ → ℤ) : ℕ :=
  sInf {k | 0 < k ∧ x k = pathMaximum x k}

/-- Height of the first positive weak upper ladder; its value is zero when the time fallback is
used. -/
private noncomputable def firstLadderHeight {Ω : Type*} (X : ℕ → Ω → ℤ) (ω : Ω) : ℤ :=
  weakRecordPartialSum X (firstLadderTime (fun k => weakRecordPartialSum X k ω)) ω

/-- Monotonicity of the weak-upper-record-count tail event in the exponent. -/
private theorem weakUpperRecord_tail_mono {Ω : Type*}
    (x : ℕ → Ω → ℤ) (horizon : ℕ) (n ε₁ ε₂ : ℝ)
    (hn : 1 ≤ n) (hε : ε₁ ≤ ε₂) :
    {ω | ((weakUpperRecords (fun k => weakRecordPartialSum x k ω) horizon).card : ℝ) ≥
        n ^ (1 / 2 + ε₂)} ⊆
      {ω | ((weakUpperRecords (fun k => weakRecordPartialSum x k ω) horizon).card : ℝ) ≥
        n ^ (1 / 2 + ε₁)} := by
  intro ω hω
  change n ^ (1 / 2 + ε₂) ≤
    ((weakUpperRecords (fun k => weakRecordPartialSum x k ω) horizon).card : ℝ) at hω
  change n ^ (1 / 2 + ε₁) ≤
    ((weakUpperRecords (fun k => weakRecordPartialSum x k ω) horizon).card : ℝ)
  have hpow := Real.rpow_le_rpow_of_exponent_le (x := n) hn
    (show (1 / 2 : ℝ) + ε₁ ≤ (1 / 2 : ℝ) + ε₂ by linarith)
  exact hpow.trans hω

end BGW.Multitype.TwoType
