/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitWindowMeasurability
import all BGW.BranchingRandomWalk.CriticalBinarySpinalChange

/-!
# Marked critical-binary laws

This module keeps a former import path. The marked-field and positive-walk laws and the
fixed-window reverse-exit interfaces are owned by `CriticalBinaryReverseExitCoordinates`; this
module adds only the private double-exponential density of the tilted binary step law.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

private theorem binary_density :
    criticalBinaryStepLaw = volume.withDensity (fun u : ℝ => ENNReal.ofReal
      (sharedShiftCriticalRate 2 * (2 : ℝ≥0∞).toReal / (1 + sharedShiftCriticalRate 2) *
        Real.exp (-(1 + sharedShiftCriticalRate 2) * |u| / 2))) := by
  have hm : offspringMean (Measure.dirac (2 : ℕ)) = 2 := by simp [offspringMean]
  have hmean : 1 < (offspringMean (Measure.dirac (2 : ℕ))).toReal := by
    rw [hm]
    norm_num
  simpa only [criticalBinaryStepLaw, sharedShiftCriticalBinaryLaw, hm] using
    tiltedStepLaw_sharedShiftLaw_critical (Measure.dirac (2 : ℕ)) hmean

end BGW.BranchingRandomWalk
