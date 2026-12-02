/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinaryDerivativeMartingale
public import BGW.BranchingRandomWalk.CriticalBinarySpinalChange
public import BGW.BranchingRandomWalk.RandomStartProgenyTail

/-!
# Base definitions of the fixed-start AHZ assembly

The original-position AHZ barrier `L_{n,A}`, with `ρ L_{n,A} = log n + log log n - A`, the
number `M_L` of first strict lower exits that descend from the first strict upper exits of the
two-barrier walk ([AidekonHuZindy2013], proof of Theorem 2(i)), and the fixed-start weight
transfer `W(x) = S(x) c* / C_R`. The asymptotic statements on `M_{L_{n,A}}` are proved in
`CriticalFixedStartAHZAuxExitTail`; `CriticalFixedStartAHZAuxExitSum` re-exports them.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

/-- The original-position barrier `L_{n,A}` of [AidekonHuZindy2013], proof of Theorem 2(i):
`ρ L_{n,A} = log n + log log n - A`, with `ρ = criticalBinaryTilt` restoring the rescaling to
tilt one. Only large `n` matter. -/
def ahzBarrier (n : ℕ) (A : ℝ) : ℝ :=
  (Real.log n + Real.log (Real.log n) - A) / criticalBinaryTilt

open scoped Classical in
/-- The number `M_L` of first strict lower exits that descend from a first strict upper exit
`u` of the two barriers `0` and `L`: each such `u` contributes the first strict lower exits of
its descendant field, started at its own position. -/
def exitSubtreeProgeny (L x : ℝ) (ω : ReproductionField) : ℝ≥0∞ :=
  ∑' n : ℕ, ∑ u ∈ (generation (tree ω) n).filter (fun u =>
      (∀ k < u.length, position x ω (u.take k) ∈ Set.Icc 0 L) ∧ L < position x ω u),
    firstNegativeProgeny (position x ω u) (criticalDescendantField ω u)

/-- The fixed-start weight transfer: at a nonnegative start, the explicit weight is the
high-barrier start weight `R(x) e^{ρx}` times `c* / C_R`, with `c* = sqrt 2`
(`criticalHighStartConstant_eq_sqrt_two`) and `C_R = (1 + λ_c) / 2`. -/
theorem criticalFixedStartWeight_eq_startWeight_mul {x : ℝ} (hx : 0 ≤ x) :
    criticalFixedStartWeight x = criticalHighBarrierStartWeight x *
      (Real.sqrt 2 / ((1 + sharedShiftCriticalRate 2) / 2)) := by
  have hrate : sharedShiftCriticalRate 2 = 3 - 2 * Real.sqrt 2 := by
    norm_num [sharedShiftCriticalRate]
  have htilt : sharedShiftCriticalTilt 2 = Real.sqrt 2 - 1 := by
    unfold sharedShiftCriticalTilt
    norm_num
    ring
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hden : (2 : ℝ) - Real.sqrt 2 ≠ 0 := by
    have : Real.sqrt 2 < 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  rw [criticalHighBarrierStartWeight_eq hx, criticalFixedStartWeight, ite_eq_left hx, hrate,
    htilt]
  have hC : (1 + (3 - 2 * Real.sqrt 2)) / 2 = 2 - Real.sqrt 2 := by ring
  rw [hC]
  field_simp
  linear_combination (-2 * (1 + (2 - Real.sqrt 2) * x)) * hs

end BGW.BranchingRandomWalk
