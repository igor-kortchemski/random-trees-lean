/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitFiniteComputations
import BGW.BranchingRandomWalk.CriticalFixedStartAHZAuxDecomposition

/-! # Barrier and coefficient transfer for the critical `d`-ary AHZ assembly. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

/-- The original-position AHZ barrier for the critical `d`-ary field. -/
private def criticalDaryAhzBarrier (d : ℕ) (n : ℕ) (A : ℝ) : ℝ :=
  (Real.log n + Real.log (Real.log n) - A) / sharedShiftCriticalTilt d

/-- The explicit fixed-start coefficient is the I3 start weight times `c*/C_R`. -/
private theorem criticalDaryLeafTailCoefficient_eq_startWeight_mul (d : ℕ) (hd : 2 ≤ d)
    {x : ℝ} (hx : 0 ≤ x) :
    ((d : ℝ) - 1 + Real.sqrt ((d : ℝ) * ((d : ℝ) - 1))) *
        (1 + (1 - sharedShiftCriticalTilt d) * x) *
          Real.exp (sharedShiftCriticalTilt d * x) =
      criticalDaryHighBarrierStartWeight d hd x *
        (Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)) / criticalDaryHighBarrierCR d) := by
  have ha : (1 + sharedShiftCriticalRate d) / 2 = 1 - sharedShiftCriticalTilt d := by
    rw [sharedShiftCriticalTilt_eq]
    ring
  rw [criticalDaryHighBarrierStartWeight_eq d hd hx,
    criticalDaryHighBarrierCR, ha, criticalDary_criticalConstant_div_laplaceRate_eq d hd]
  ring

end BGW.BranchingRandomWalk
