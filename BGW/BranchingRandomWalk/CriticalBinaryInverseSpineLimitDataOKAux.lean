/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitMarkedLaw

/-!
# First strict upper exits of the marked path

On a crossing marked path, the first strict upper-exit time is the stopped spine time. The
almost-sure finiteness of the selected window data is owned by
`CriticalBinaryReverseExitWindowFunctionals`.
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology Classical
namespace BGW.BranchingRandomWalk
open BGW.LocallyFinite

private theorem firstStrictAbove_eq_upperSpineTime_of_cross {L x : ℝ}
    (m : CriticalMarkedField) (hcross : ∃ n, L < criticalMarkedPosition x m n) :
    firstStrictAbove L (criticalMarkedPath x m) =
      (criticalUpperSpineTime L x m : ℕ∞) := by
  have hex : ∃ j, 0 ≤ j ∧ criticalMarkedPath x m j ∈ Set.Ioi L :=
    ⟨hcross.choose, Nat.zero_le _, by
      rw [CriticalBinaryInverseSpineRealization.criticalMarkedPath_apply]
      exact hcross.choose_spec⟩
  rw [firstStrictAbove_eq_hittingAfter, MeasureTheory.hittingAfter]
  split_ifs with h
  · congr 1
    unfold criticalUpperSpineTime
    congr 1
    ext j
    simp only [Nat.zero_le, true_and, CriticalBinaryInverseSpineRealization.criticalMarkedPath_apply, Set.mem_Ioi]
  · exact (h hex).elim

end BGW.BranchingRandomWalk
