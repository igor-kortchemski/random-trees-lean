/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitFiniteComputations
import BGW.BranchingRandomWalk.CriticalDaryReverseExitAuxLaw

/-! # Private parameter adapters for the realization -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology Classical

namespace BGW.BranchingRandomWalk.CriticalDaryInverseSpineRealization

open BGW.LocallyFinite
open BGW.BranchingRandomWalk
open BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAux

private theorem laplaceRate_eq (d : ℕ) :
    1 - sharedShiftCriticalTilt d = (1 + sharedShiftCriticalRate d) / 2 := by
  rw [sharedShiftCriticalTilt_eq]
  ring

private theorem tilt_pos (d : ℕ) (hd : 2 ≤ d) : 0 < sharedShiftCriticalTilt d :=
  (criticalDaryLaw_isCriticalLaw d hd).params.rho_pos

private theorem rate_pos (d : ℕ) (hd : 2 ≤ d) : 0 < sharedShiftCriticalRate d := by
  apply sharedShiftCriticalRate_pos
  simp only [ENNReal.toReal_natCast]
  exact_mod_cast (show 1 < d by omega)

private theorem criticalDaryHighBarrierCR_pos (d : ℕ) (hd : 2 ≤ d) :
    0 < criticalDaryHighBarrierCR d := by
  have ha := (criticalDaryLaw_isCriticalLaw d hd).params.a_pos
  have ht := sharedShiftCriticalTilt_eq d
  unfold criticalDaryHighBarrierCR
  nlinarith

private theorem startWeight_pos (d : ℕ) (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    0 < criticalDaryHighBarrierStartWeight d hd x := by
  rw [criticalDaryHighBarrierStartWeight_eq d hd hx]
  apply mul_pos _ (Real.exp_pos _)
  have h := criticalDaryHighBarrierCR_pos d hd
  nlinarith [mul_nonneg h.le hx]

private theorem positiveStartWeight_eq (d : ℕ) (hd : 2 ≤ d) (x : ℝ) :
    positiveStartWeight (sharedShiftCriticalTilt d)
      (fun y => if 0 ≤ y then 1 + (1 - sharedShiftCriticalTilt d) * y else 0) x =
      criticalDaryHighBarrierStartWeight d hd x := by
  by_cases hx : 0 ≤ x
  · rw [positiveStartWeight, ite_eq_left hx, ite_eq_left hx,
      criticalDaryHighBarrierStartWeight_eq d hd hx]
    congr 2
    rw [laplaceRate_eq]
    rfl
  · rw [positiveStartWeight, ite_eq_right hx,
      criticalDaryHighBarrierStartWeight_of_neg d hd (lt_of_not_ge hx)]



private def daryPositiveWalkKernel (d : ℕ) (hd : 2 ≤ d) (y : ℝ) : Measure ℝ :=
  positiveWalkKernel (criticalDaryStepLaw d hd)
    (fun z => if 0 ≤ z then 1 + (1 - sharedShiftCriticalTilt d) * z else 0) y

private theorem measurable_daryPositiveWalkKernel (d : ℕ) (hd : 2 ≤ d) :
    Measurable (daryPositiveWalkKernel d hd) := by
  let _ := criticalDaryStepLaw_probability d hd
  unfold daryPositiveWalkKernel
  exact measurable_positiveWalkKernel (criticalDaryStepLaw d hd)
    (criticalDary_laplaceLaw_killedHarmonic d hd).1

private theorem daryPositiveWalkKernel_probability (d : ℕ) (hd : 2 ≤ d)
    {y : ℝ} (hy : 0 ≤ y) : IsProbabilityMeasure (daryPositiveWalkKernel d hd y) := by
  exact positiveWalkKernel_probability (criticalDaryStepLaw d hd)
    (criticalDary_laplaceLaw_killedHarmonic d hd) hy

/-- The explicit d-ary stopped positive density. -/
private def positiveStoppedDensity (d : ℕ) (_hd : 2 ≤ d) (L x : ℝ)
    (ω : ReproductionField) : ℝ≥0∞ :=
  BGW.BranchingRandomWalk.positiveStoppedDensity (sharedShiftCriticalTilt d)
    (fun y => if 0 ≤ y then 1 + (1 - sharedShiftCriticalTilt d) * y else 0) L x ω

private theorem positiveStoppedDensity_eq_lintegral (d : ℕ) (hd : 2 ≤ d)
    (L x : ℝ) (ω : ReproductionField) :
    positiveStoppedDensity d hd L x ω =
      (ENNReal.ofReal (criticalDaryHighBarrierStartWeight d hd x))⁻¹ *
        ∫⁻ z, ENNReal.ofReal (criticalDaryHighBarrierStartWeight d hd (L + z))
          ∂highBarrierOvershootMeasure L x ω := by
  unfold positiveStoppedDensity
  rw [BGW.BranchingRandomWalk.positiveStoppedDensity_eq_lintegral]
  congr 1
  · exact congrArg (fun r => (ENNReal.ofReal r)⁻¹) (positiveStartWeight_eq d hd x)
  · apply lintegral_congr
    intro z
    exact congrArg ENNReal.ofReal (positiveStartWeight_eq d hd (L + z))

private theorem measurable_positiveStoppedDensity (d : ℕ) (hd : 2 ≤ d) (L x : ℝ) :
    Measurable[criticalUpperLineMeasurableSpace L x] (positiveStoppedDensity d hd L x) := by
  unfold positiveStoppedDensity
  exact BGW.BranchingRandomWalk.measurable_positiveStoppedDensity
    (sharedShiftCriticalTilt d) (criticalDary_laplaceLaw_killedHarmonic d hd).1 L x

end BGW.BranchingRandomWalk.CriticalDaryInverseSpineRealization
