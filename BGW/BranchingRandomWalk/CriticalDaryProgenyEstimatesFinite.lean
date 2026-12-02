/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.RandomStartProgenyTail
public import BGW.BranchingRandomWalk.CriticalUndershoot
public import BGW.BranchingRandomWalk.CriticalDaryField
import BGW.BranchingRandomWalk.CriticalDaryAHZAuxWeights
import BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAux
import BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAuxShared

/-!
# Almost-sure finite progeny for the critical deterministic d-ary field

The total surviving progeny is almost surely finite under the critical deterministic d-ary
shared-litter field, from every real start. `CriticalDaryProgenyEstimates` re-exports this module.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

private theorem offspringMean_dirac (d : ℕ) :
    offspringMean (Measure.dirac d) = (d : ℝ≥0∞) := by
  simp [offspringMean]

private theorem one_lt_offspringMean_dirac (d : ℕ) (hd : 2 ≤ d) :
    1 < (offspringMean (Measure.dirac d)).toReal := by
  norm_num [offspringMean]
  exact_mod_cast (show 1 < d by omega)

/-- The total surviving progeny is almost surely finite under the critical deterministic d-ary
field, for every real start. This generalizes `ae_totalSurvivingProgeny_ne_top`. -/
theorem ae_criticalDaryTotalSurvivingProgeny_ne_top (d : ℕ) (hd : 2 ≤ d) (x : ℝ) :
    ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd),
      totalSurvivingProgeny x ω ≠ ⊤ := by
  by_cases hx : 0 ≤ x
  · have hm := one_lt_offspringMean_dirac d hd
    have hmean := offspringMean_dirac d
    have hI : exponentialIntensity (sharedShiftCriticalDaryLaw d hd)
        (sharedShiftCriticalTilt d) = 1 := by
      simpa only [sharedShiftCriticalDaryLaw, hmean] using
        exponentialIntensity_sharedShiftLaw_criticalTilt (Measure.dirac d) hm
    have : IsProbabilityMeasure (tiltedStepLaw (sharedShiftCriticalDaryLaw d hd)
        (sharedShiftCriticalTilt d)) :=
      isProbabilityMeasure_tiltedStepLaw_of_eq_one _ hI
    have hwalk : ∀ᵐ ξ ∂Measure.infinitePi (fun _ : ℕ =>
        tiltedStepLaw (sharedShiftCriticalDaryLaw d hd) (sharedShiftCriticalTilt d)),
        firstNegative (walkPositions x ξ) ≠ ⊤ := by
      simpa only [sharedShiftCriticalDaryLaw, hmean] using
        critical_firstNegative_ne_top_ae (Measure.dirac d) hm hx
    exact CriticalDaryProgenyEstimatesAux.ae_totalSurvivingProgeny_ne_top_of_tendsto _ x
      (CriticalDaryProgenyEstimatesAux.tendsto_lintegral_card_survivingGeneration _
        (CriticalDaryAHZAux.criticalDary_tilt_pos d hd).le hI hwalk)
  · exact Filter.Eventually.of_forall fun ω => by
      rw [totalSurvivingProgeny_eq_zero_of_neg (lt_of_not_ge hx)]
      exact ENNReal.zero_ne_top

end BGW.BranchingRandomWalk
