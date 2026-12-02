/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxParameters
public import BGW.BranchingRandomWalk.CriticalDaryReverseExitWindowFunctionals
import all BGW.BranchingRandomWalk.CriticalDaryReverseExitWindowFunctionals

/-! # Private reverse-window characteristic equations -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology Classical

namespace BGW.BranchingRandomWalk.CriticalDaryInverseSpineRealization

open BGW.LocallyFinite
open BGW.BranchingRandomWalk

private theorem criticalDaryReverseWindowGoodEdge_iff (d : ℕ) (hd : 2 ≤ d)
    (κ : ℝ) (K : ℕ) (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowStoppedData)
    (selected : ℕ) (i : Fin K) :
    criticalDaryReverseWindowGoodEdge d hd κ K z w selected i ↔
      let k := w.1 - (i.val + 1)
      let r := (w.2.2 k).1
      (∑ j ∈ Finset.univ.filter (fun j : Fin r.1 => (j : ℕ) + 1 ≠ selected),
        (1 + Real.exp (sharedShiftCriticalTilt d * active r j))) ≤
        Real.exp (Real.log κ + sharedShiftCriticalTilt d * (z.2 i - z.1) / 2) :=
  Iff.rfl

private theorem criticalDaryReverseWindowGoodFrom_iff (d : ℕ) (hd : 2 ≤ d)
    (κ : ℝ) (K : ℕ) (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowStoppedData)
    (i : ℕ) :
    criticalDaryReverseWindowGoodFrom d hd κ K z w i ↔
      ∀ j : Fin K, i ≤ j.val → criticalDaryReverseWindowGoodEdge d hd κ K z w
        (w.2.1 (w.1 - (j.val + 1))) j :=
  Iff.rfl

private theorem criticalDaryReverseWindowRootGood_iff (d : ℕ) (hd : 2 ≤ d)
    (κ : ℝ) (K : ℕ) (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowStoppedData) :
    criticalDaryReverseWindowRootGood d hd κ K z w ↔
      criticalDaryReverseWindowGoodFrom d hd κ K z w 0 :=
  Iff.rfl

private theorem criticalDaryReverseWindowSiblingGood_iff (d : ℕ) (hd : 2 ≤ d)
    (κ : ℝ) (K : ℕ) (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowStoppedData)
    (kj : ℕ × ℕ) :
    criticalDaryReverseWindowSiblingGood d hd κ K z w kj ↔
      (∀ j : Fin K, j.val = w.1 - (kj.1 + 1) →
        criticalDaryReverseWindowGoodEdge d hd κ K z w kj.2 j) ∧
      criticalDaryReverseWindowGoodFrom d hd κ K z w (w.1 - (kj.1 + 1) + 1) :=
  Iff.rfl


end BGW.BranchingRandomWalk.CriticalDaryInverseSpineRealization
