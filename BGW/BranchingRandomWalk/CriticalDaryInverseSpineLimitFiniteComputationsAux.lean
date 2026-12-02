/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitFiniteComputations

/-! # Private access to the binary evaluator

Only the d-ary finite-computations family imports this helper. No consequence is re-exported.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace BGW.BranchingRandomWalk.CriticalDaryInverseSpineFiniteComputations

open BGW.BranchingRandomWalk

private theorem binary_laplaceValue_eq (L x : ℝ) (f : ℝ → ℝ) (ω : ReproductionField) :
    highBarrierLaplaceValue L x f ω =
      if (∫⁻ y, ENNReal.ofReal (f y) ∂highBarrierOvershootMeasure L x ω) = ⊤ then 0
      else Real.exp (-(∫⁻ y, ENNReal.ofReal (f y)
        ∂highBarrierOvershootMeasure L x ω).toReal) := by
  rw [highBarrierLaplaceValue, laplaceValueOfMeasure, laplaceMassOfMeasure]

private theorem binary_jointLaplace_eq (L x : ℝ) (f : ℝ → ℝ) :
    criticalHighBarrierJointLaplace L x f =
      (∫⁻ ω in highBarrierHitEvent L x,
        ENNReal.ofReal (highBarrierLaplaceValue L x f ω)
        ∂fieldLaw sharedShiftCriticalBinaryLaw).toReal := by
  rw [criticalHighBarrierJointLaplace, criticalHighBarrierJointLaplaceENNReal]

private theorem binary_goodJointLaplace_eq (κ L x : ℝ) (f : ℝ → ℝ) :
    criticalHighBarrierGoodJointLaplace κ L x f =
      (∫⁻ ω in highBarrierHitEvent L x,
        ENNReal.ofReal (laplaceValueOfMeasure
          (highBarrierGoodOvershootMeasure κ L x ω) f)
        ∂fieldLaw sharedShiftCriticalBinaryLaw).toReal := by
  rw [criticalHighBarrierGoodJointLaplace, criticalHighBarrierGoodJointLaplaceENNReal]

private theorem binary_laplaceValueOfMeasure_eq (μ : Measure ℝ) (f : ℝ → ℝ) :
    laplaceValueOfMeasure μ f =
      if (∫⁻ y, ENNReal.ofReal (f y) ∂μ) = ⊤ then 0
      else Real.exp (-(∫⁻ y, ENNReal.ofReal (f y) ∂μ).toReal) := by
  rw [laplaceValueOfMeasure, laplaceMassOfMeasure]

end BGW.BranchingRandomWalk.CriticalDaryInverseSpineFiniteComputations
