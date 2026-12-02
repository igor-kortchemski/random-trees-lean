/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitFiniteComputations
public import BGW.BranchingRandomWalk.CriticalDaryReverseExitFiniteExits
public import BGW.BranchingRandomWalk.CriticalDaryReverseExitWindowFunctionals

/-! # Private deterministic computations for the realization -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk
open BGW.LocallyFinite

/-- At `K = 0`, inactive data are canonical and the denominator keeps its marked atom. -/
private theorem acceptanceCriticalDaryZeroWindow_assemble (d : ℕ) (hd : 2 ≤ d) (L t : ℝ)
    (litters : Fin 0 → Reproduction × ℕ)
    (fields : (ℕ × ℕ) → ReproductionField) :
    let z : ℝ × (Fin 0 → ℝ) := (t, fun i => Fin.elim0 i)
    let w := criticalReverseWindowAssemble L 0 z litters fields
    (∀ kj, w.2.1 kj = criticalEmptyField) ∧
      (∀ kj, w.2.2 kj = 0) ∧
      criticalDaryReverseWindowDenominatorMass d hd L 0 z w =
        ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt d * t)) := by
  simp [criticalReverseWindowAssemble_def, criticalReverseWindowDataSibling_iff,
    criticalReverseWindowOffSpineSibling_iff,
    criticalDaryReverseWindowDenominatorMass_def]


end BGW.BranchingRandomWalk
