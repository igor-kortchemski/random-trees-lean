/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalDaryAHZ
public import BGW.BranchingRandomWalk.CriticalFixedStartAHZ

/-!
# Binary cases of the critical deterministic d-ary AHZ tails

The reproduction-law bridge identifies the binary first-negative-leaf tail. The binary leaf,
fixed-start progeny and connected-finite-set tail limits are recovered directly from the binary
fixed-start theory and comparison bridges, without specializing the general d-ary limit theorems.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

/-! ## Binary tail and weight bridge -/

/-- At `d = 2`, for every real `x`, the general first-negative-leaf tail agrees with the
binary tail through the equality of reproduction laws. -/
theorem criticalDaryFirstNegativeTailStart_two (x : ℝ) (n : ℕ) :
    criticalDaryFirstNegativeTailStart 2 (by omega) x n = criticalFirstNegativeTailStart x n := by
  simp only [criticalDaryFirstNegativeTailStart, criticalFirstNegativeTailStart,
    sharedShiftCriticalDaryLaw_two]

/-! ## Corollaries proved directly from the binary theory -/

/-- The binary first-negative-leaf limit, with the general coefficient and
normalization retained verbatim. Its proof uses the binary tail identity directly, not the
general-d theorem. -/
theorem ahzCriticalDaryFirstNegativeTail_two {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ =>
        (n * Real.log n ^ 2) * criticalDaryFirstNegativeTailStart 2 (by omega) x n)
      atTop (𝓝 ((((2 : ℕ) : ℝ) - 1) * criticalDaryFixedStartWeight 2 x)) := by
  have h := ahzCriticalBinaryLeafTail hx
  simpa only [criticalDaryFirstNegativeTailStart_two, criticalDaryFixedStartWeight_two,
    show (((2 : ℕ) : ℝ) - 1) = 1 by norm_num, one_mul] using h

/-- The binary fixed-start progeny limit, with the general weight and
normalization retained verbatim. Its proof uses the binary tail identity directly, not the
general-d theorem. -/
theorem ahzCriticalDaryFixedStartTail_two {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ =>
        (n * Real.log n ^ 2) * criticalDaryProgenyTailStart 2 (by omega) x n)
      atTop (𝓝 (criticalDaryFixedStartWeight 2 x)) := by
  have h := ahzCriticalBinaryFixedStartTail x hx
  simpa only [criticalDaryProgenyTailStart_two, criticalDaryFixedStartWeight_two] using h

/-- The binary connected-finite-set limit. The hypothesis `_hA` supplies root
membership, valid binary addresses and parent closure; it supplies the required domain premise.
The binary analytical limit follows after the binary tail identity discharges its AHZ premise,
and the binary bridges convert both sides. -/
theorem tendsto_criticalDaryConnectedFiniteSetTail_two (A : Finset Address)
    (_hA : IsCriticalDaryInitialSet 2 A) :
    Tendsto (fun n : ℕ =>
        (n * Real.log n ^ 2) * criticalDaryConnectedFiniteSetTail 2 (by omega) A n)
      atTop (𝓝 (criticalDaryBoundaryWeight 2 A)) := by
  have hA : IsChaseEscapeInitialSet A := (isCriticalDaryInitialSet_two A).mp _hA
  have h := tendsto_chaseEscape_finiteSet_tail_mul A hA ahzCriticalBinaryFixedStartTail
  simpa only [criticalDaryConnectedFiniteSetTail_two A hA,
    criticalDaryBoundaryWeight_two] using h

end BGW.BranchingRandomWalk
