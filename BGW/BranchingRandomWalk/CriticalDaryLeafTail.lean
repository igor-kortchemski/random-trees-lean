/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalDaryDerivativeTail

import all BGW.BranchingRandomWalk.CriticalDaryLeafTailAuxAssembly

/-! # The fixed-start leaf tail of the critical `d`-ary branching random walk. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

/-- [AidekonHuZindy2013], Theorem 2(i): the first-strict-lower-exit tail for the critical
deterministic `d`-ary field, conditional on the strict Cauchy tail of its derivative-martingale
limit. The hypothesis includes `x = 0`; a negative start instead has one exit and eventually zero
tail. Here `.toReal` converts a finite probability mass to a real number. The probability and
coefficient are unfolded for acyclic consumption by the progeny-estimates home. Here `a = 1 -
sharedShiftCriticalTilt d` and the leading factor is `d - 1 + sqrt(d*(d-1))`; neither abbreviation
introduces a definition. -/
theorem ahzCriticalDaryLeafTail_of_derivativeTail (d : ℕ) (hd : 2 ≤ d)
    (htail : Tendsto (fun s : ℝ => s * (fieldLaw (sharedShiftCriticalDaryLaw d hd)).real
      {ω | s < criticalDaryDerivativeMartingaleLimit d hd ω}) atTop
      (𝓝 (1 / sharedShiftCriticalTilt d)))
    {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ => (n * Real.log n ^ 2) *
      (fieldLaw (sharedShiftCriticalDaryLaw d hd)
        {ω | (n : ℝ≥0∞) < firstNegativeProgeny x ω}).toReal)
      atTop (𝓝 (((d : ℝ) - 1 + Real.sqrt ((d : ℝ) * ((d : ℝ) - 1))) *
        (1 + (1 - sharedShiftCriticalTilt d) * x) *
        Real.exp (sharedShiftCriticalTilt d * x))) := by
  exact daryLeafTail_assembly d hd htail hx

/-- [AidekonHuZindy2013], Theorem 2(i): the unconditional leaf tail of the critical deterministic
`d`-ary field. The hypothesis includes `x = 0`; a negative start instead has one exit and eventually
zero tail. Here `.toReal` converts a finite probability mass to a real number. Its coefficient is
`(d-1+s)*(1+a*x)*exp(rho*x)` with `s = sqrt(d*(d-1))` and `a = 1-rho`, stated without any
fixed-start-weight or progeny-estimates dependency. -/
theorem ahzCriticalDaryLeafTail (d : ℕ) (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ => (n * Real.log n ^ 2) *
      (fieldLaw (sharedShiftCriticalDaryLaw d hd)
        {ω | (n : ℝ≥0∞) < firstNegativeProgeny x ω}).toReal)
      atTop (𝓝 (((d : ℝ) - 1 + Real.sqrt ((d : ℝ) * ((d : ℝ) - 1))) *
        (1 + (1 - sharedShiftCriticalTilt d) * x) *
        Real.exp (sharedShiftCriticalTilt d * x))) := by
  exact ahzCriticalDaryLeafTail_of_derivativeTail d hd
    (tendsto_mul_criticalDaryDerivativeMartingaleLimit_tail d hd) hx

end BGW.BranchingRandomWalk
