/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxWindowDefinitions
import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxWindowComparisons
import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxWindowKernel

/-! Law-free observation and retention identities used by the d-ary window. -/

public section

open MeasureTheory

namespace BGW.BranchingRandomWalk.CriticalDaryReverseExitWindow

theorem markedPath_apply (x : ℝ) (m : CriticalMarkedField) (n : ℕ) :
    criticalMarkedPath x m n = criticalMarkedPosition x m n := by
  rw [← walkPositions_criticalMarkedIncrements]
  induction n with
  | zero => simp [walkPositions_zero, criticalMarkedPosition]
  | succ n ih =>
    rw [walkPositions_succ, ih, criticalMarkedIncrements]
    abel

theorem firstStrictAbove_eq_time {L x : ℝ} (m : CriticalMarkedField)
    (hcross : ∃ n, L < criticalMarkedPosition x m n) :
    firstStrictAbove L (criticalMarkedPath x m) = (criticalUpperSpineTime L x m : ℕ∞) := by
  have hex : ∃ j, 0 ≤ j ∧ criticalMarkedPath x m j ∈ Set.Ioi L :=
    ⟨hcross.choose, Nat.zero_le _, by
      rw [Set.mem_Ioi, markedPath_apply]
      exact hcross.choose_spec⟩
  rw [firstStrictAbove_eq_hittingAfter, MeasureTheory.hittingAfter]
  split_ifs with h
  · congr 1
    unfold criticalUpperSpineTime
    congr 1
    ext j
    simp only [Nat.zero_le, true_and, markedPath_apply, Set.mem_Ioi]
  · exact (h hex).elim

theorem measurable_retain_uncurry (L : ℝ) (K : ℕ) :
    Measurable (Function.uncurry (criticalReverseWindowRetain L K)) := by
  change Measurable (fun p : (ℝ × (Fin K → ℝ)) × CriticalReverseWindowData =>
    criticalReverseWindowRetain L K p.1 p.2)
  simpa only [CriticalBinaryReverseExitWindow.retain_eq] using measurable_criticalReverseWindowRetain_uncurry L K

end BGW.BranchingRandomWalk.CriticalDaryReverseExitWindow
