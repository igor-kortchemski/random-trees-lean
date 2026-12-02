/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.JointExcursion
import BGW.StableTrees.ExactContourJoint
import BGW.StableTrees.VervaatIto
import BGW.StableTrees.ExcursionHeightReversalAux

/-!
# Normalized-height reversal

`reverseHeight` is continuous precomposition with `unitInterval.symm`. Conditioned contour
mirroring and the second-coordinate weak limit give invariance of the normalized height marginal.
-/

@[expose] public section

open Set MeasureTheory ProbabilityTheory Filter Topology
open BGW.Skorokhod BGW.StableTrees

/-! ## Reversal of the normalized height excursion -/

namespace BGW.StableTrees

/-- Reflect the time parameter of a continuous path on `unitInterval`. -/
def reverseHeight (H : C(unitInterval, ℝ)) : C(unitInterval, ℝ) :=
  H.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩

/-- Time reversal is continuous because it is precomposition by a continuous map. -/
theorem continuous_reverseHeight : Continuous reverseHeight := by
  exact ContinuousMap.continuous_precomp ⟨unitInterval.symm, unitInterval.continuous_symm⟩

/-- Time reversal is measurable, as a consequence of `continuous_reverseHeight`. -/
theorem measurable_reverseHeight : Measurable reverseHeight := by
  exact continuous_reverseHeight.measurable

/-- The normalized height marginal is invariant under time reversal in the strict stable range
`1 < θ < 2`. At the boundary, `excLaw 2` is the Brownian specialization and is not covered by
this theorem. -/
theorem map_reverseHeight_excLaw_snd {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    Measure.map reverseHeight (Measure.map Prod.snd (excLaw θ).toMeasure) =
      Measure.map Prod.snd (excLaw θ).toMeasure := by
  let w := Classical.choice (VervaatIto.exists_discreteWitness ⟨hθ.1, hθ.2.le⟩)
  let P : ProbabilityMeasure (C(unitInterval, ℝ)) := (excLaw θ).map Prod.snd
  have hlim := ExactContour.tendsto_exactHeightLibContourLaw w.h w.hqtop w.hq
  have hsnd : Tendsto (fun k =>
      (ExactContour.exactHeightLibContourLaw w.μ w.B (w.q k) (w.hq k)).map Prod.snd)
      atTop (𝓝 P) := by
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim
      continuous_snd
    have htarget : (((excLaw θ).map (fun p => (p.2, p.2))).map Prod.snd) = P := by
      apply Subtype.ext
      change ((excLaw θ).toMeasure.map (fun p => (p.2, p.2))).map Prod.snd =
        (excLaw θ).toMeasure.map Prod.snd
      rw [Measure.map_map measurable_snd (by fun_prop)]
      rfl
    rwa [htarget] at h
  have hrev : Tendsto (fun k =>
      (ExactContour.exactHeightLibContourLaw w.μ w.B (w.q k) (w.hq k)).map Prod.snd)
      atTop (𝓝 (P.map reverseHeight)) := by
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim
      (continuous_reverseHeight.comp continuous_snd)
    have hseq (k : ℕ) :
        (ExactContour.exactHeightLibContourLaw w.μ w.B (w.q k) (w.hq k)).map
          (reverseHeight ∘ Prod.snd) =
        (ExactContour.exactHeightLibContourLaw w.μ w.B (w.q k) (w.hq k)).map Prod.snd := by
      exact ExcursionHeightReversalAux.map_contourReverse_exactHeightLibContourLaw (w.hq k)
    have htarget : (((excLaw θ).map (fun p => (p.2, p.2))).map
        (reverseHeight ∘ Prod.snd)) = P.map reverseHeight := by
      apply Subtype.ext
      change ((excLaw θ).toMeasure.map (fun p => (p.2, p.2))).map
        (reverseHeight ∘ Prod.snd) =
        ((excLaw θ).toMeasure.map Prod.snd).map reverseHeight
      rw [Measure.map_map (continuous_reverseHeight.comp continuous_snd).measurable (by fun_prop),
        Measure.map_map continuous_reverseHeight.measurable measurable_snd]
      rfl
    rw [htarget] at h
    simpa only [hseq] using h
  have hP : P.map reverseHeight = P := tendsto_nhds_unique hrev hsnd
  exact congrArg ProbabilityMeasure.toMeasure hP

end BGW.StableTrees
