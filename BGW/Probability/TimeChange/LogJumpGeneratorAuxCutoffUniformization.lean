/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.TimeChange.LogJumpGeneratorAuxCutoff
import all BGW.Probability.TimeChange.LogJumpGeneratorAuxUniformized
import BGW.Probability.Feller.UniformizationJumpHold

/-!
# Jump-and-hold identification for the cutoff process

The cutoff cemetery process is the normalized jump-and-hold process for its translated real
destination kernel. This identifies its transported path law with the padded uniformization.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace BGW.Probability.TimeChange.LogJumpApproximationCutoffUniformization

open BGW.Probability.Feller BGW.Probability.TimeChange BGW.Skorokhod
open BGW.Probability.TimeChange.LogJumpApproximation BGW.Probability.TimeChange.LogJumpApproximationCutoff

/-- The real destination kernel of the cutoff cemetery process. -/
noncomputable def cutoffDestinationKernel (data : LogJumpGeneratorData) [IsMarkovKernel data.P]
    (n : ℕ) : Kernel ℝ ℝ where
  toFun := destinationJumpMeasure data n
  measurable' := measurable_destinationJumpMeasure data n

@[simp] theorem cutoffDestinationKernel_apply (data : LogJumpGeneratorData)
    [IsMarkovKernel data.P] (n : ℕ) (x : ℝ) :
    cutoffDestinationKernel data n x = destinationJumpMeasure data n x := rfl

private theorem cemeteryJumpMeasure_eq_destination (data : LogJumpGeneratorData)
    [IsMarkovKernel data.P] (n : ℕ) (x : ℝ) :
    cemeteryJumpMeasure (cutoffData data n) n (x : WithTop ℝ) =
      (cutoffDestinationKernel data n x).map (fun y : ℝ => (y : WithTop ℝ)) := by
  change (interpJumpMeasure (cutoffData data n) n x).map _ = _
  rw [interpJumpMeasure_cutoffData]
  change (truncatedJumpKernel data n x).map _ =
    ((truncatedJumpKernel data n x).map (fun y => x + y)).map _
  rw [Measure.map_map WithTop.measurable_coe (by fun_prop)]
  rfl

private theorem cemeteryRate_eq_destination (data : LogJumpGeneratorData)
    [IsMarkovKernel data.P] (n : ℕ) (x : ℝ) :
    cemeteryRate (cutoffData data n) n (x : WithTop ℝ) =
      cutoffDestinationKernel data n x univ := by
  change cemeteryJumpMeasure (cutoffData data n) n (x : WithTop ℝ) univ = _
  rw [cemeteryJumpMeasure_eq_destination,
    Measure.map_apply WithTop.measurable_coe MeasurableSet.univ, preimage_univ]

private theorem canonicalChainLaw_eq_jumpHold
    (κ : Kernel (WithTop ℝ) (WithTop ℝ)) (hκ : IsMarkovKernel κ) (x : WithTop ℝ) :
    canonicalCemeteryChainLaw κ hκ x = JumpHold.canonicalChainLaw κ hκ x := by
  unfold canonicalCemeteryChainLaw JumpHold.canonicalChainLaw
  rfl

private theorem sourceLaw_eq_jumpHold
    (κ : Kernel (WithTop ℝ) (WithTop ℝ)) (hκ : IsMarkovKernel κ) (x : ℝ) :
    (canonicalCemeteryChainLaw κ hκ (x : WithTop ℝ)).prod iidUnitExponentialLaw =
      JumpHold.sourceLaw κ hκ x := by
  unfold JumpHold.sourceLaw JumpHold.canonicalChainLaw JumpHold.unitExponentialLaw
  unfold canonicalCemeteryChainLaw iidUnitExponentialLaw
  rfl

private theorem minimalPathValue_eq_jumpHold (z : ℕ → WithTop ℝ)
    (q : WithTop ℝ → ℝ≥0∞) (hold : ℕ → ℝ) (t : ℝ) :
    minimalCemeteryPathValue z q hold t = JumpHold.minimalPathValue z q hold t := by
  unfold minimalCemeteryPathValue JumpHold.minimalPathValue
  have hj : cemeteryJumpTime z q hold = JumpHold.jumpTime z q hold := by
    funext k
    rfl
  rw [hj]

private theorem cutoff_jumpKernel_eq_normalized (data : LogJumpGeneratorData) (hdata : data.Valid)
    [IsMarkovKernel data.P] (n : ℕ) (x : ℝ) :
    (cutoffMinimalProcess data hdata n x).jumpKernel =
      normalizedJumpHoldKernel (cutoffDestinationKernel data n) := by
  apply Kernel.ext
  intro z
  rw [(cutoffMinimalProcess data hdata n x).jumpKernel_apply]
  induction z using WithTop.recTopCoe with
  | top => simp [normalizedJumpHoldKernel, cemeteryRate,
      cemeteryJumpMeasure]
  | coe y =>
      change (if cemeteryRate (cutoffData data n) n (y : WithTop ℝ) = 0 then _
        else _) = if cutoffDestinationKernel data n y univ = 0 then _ else _
      rw [cemeteryRate_eq_destination, cemeteryJumpMeasure_eq_destination]

private theorem cutoff_law_eq_pathLaw (data : LogJumpGeneratorData) (hdata : data.Valid)
    [IsMarkovKernel data.P] (n : ℕ) (x : ℝ) (T : ℝ≥0)
    (hκ : IsMarkovKernel (normalizedJumpHoldKernel (cutoffDestinationKernel data n))) :
    ((cutoffMinimalProcess data hdata n x).law T : Measure _) =
      JumpHold.pathLaw (normalizedJumpHoldKernel (cutoffDestinationKernel data n)) hκ x
        ((cutoffMinimalProcess data hdata n x).path T) := by
  rw [(cutoffMinimalProcess data hdata n x).law_eq]
  unfold JumpHold.pathLaw
  simp only [← cutoff_jumpKernel_eq_normalized data hdata n x]
  rw [sourceLaw_eq_jumpHold]

private theorem cutoff_path_eval (data : LogJumpGeneratorData) (hdata : data.Valid)
    [IsMarkovKernel data.P] (n : ℕ) (x : ℝ) (T : ℝ≥0)
    (hκ : IsMarkovKernel (normalizedJumpHoldKernel (cutoffDestinationKernel data n))) :
    ∀ᵐ w ∂JumpHold.sourceLaw
      (normalizedJumpHoldKernel (cutoffDestinationKernel data n)) hκ x,
      ∀ t : Set.Icc (0 : ℝ) (T : ℝ),
        ((cutoffMinimalProcess data hdata n x).path T w).1 t =
          JumpHold.minimalPathValue w.1 (jumpHoldRate (cutoffDestinationKernel data n))
            w.2 t.1 := by
  have h := (cutoffMinimalProcess data hdata n x).path_eval T
  have hq : cemeteryRate (cutoffData data n) n =
      jumpHoldRate (cutoffDestinationKernel data n) := by
    funext z
    induction z using WithTop.recTopCoe with
    | top => rfl
    | coe y => exact cemeteryRate_eq_destination data n y
  simp only [← cutoff_jumpKernel_eq_normalized data hdata n x, ← hq]
  rw [← sourceLaw_eq_jumpHold]
  simpa only [minimalPathValue_eq_jumpHold] using h

/-- The cutoff real transport is the padded uniformized path law. -/
theorem cutoffTransport_eq_uniformized (data : LogJumpGeneratorData) (hdata : data.Valid)
    [IsMarkovKernel data.P] (n : ℕ) (x : ℝ) (T : ℝ≥0) {C : ℝ≥0∞}
    (hC₀ : C ≠ 0) (hCtop : C ≠ ⊤)
    (hq : ∀ y, truncatedJumpKernel data n y univ ≤ C)
    (G : CemeteryPath (T : ℝ) → D (T : ℝ) ℝ) (hG : Measurable G)
    (hGeval : ∀ᵐ p ∂((cutoffMinimalProcess data hdata n x).law T : Measure _),
      ∀ t, G p t = (p.1 t).recTopCoe 0 id) :
    letI := isMarkovKernel_paddedJumpKernel data n hC₀ hCtop hq
    ((cutoffMinimalProcess data hdata n x).law T : Measure _).map G =
      uniformizedPathLaw (paddedJumpKernel data n C) C.toNNReal T x := by
  let _ := isMarkovKernel_paddedJumpKernel data n hC₀ hCtop hq
  have hq' (y : ℝ) : cutoffDestinationKernel data n y univ ≤ C := by
    simpa only [cutoffDestinationKernel_apply, destinationJumpMeasure_univ] using hq y
  have hfin (y : ℝ) : cutoffDestinationKernel data n y univ ≠ ⊤ :=
    ne_top_of_le_ne_top hCtop (hq' y)
  let hκ := isMarkovKernel_normalizedJumpHoldKernel (cutoffDestinationKernel data n) hfin
  have hpath := cutoff_law_eq_pathLaw data hdata n x T hκ
  have hFeval := cutoff_path_eval data hdata n x T hκ
  have hpadded : paddedJumpKernel data n C =
      jumpHoldPaddedKernel (cutoffDestinationKernel data n) C := by
    apply Kernel.ext
    intro y
    change (1 - C⁻¹ * truncatedJumpKernel data n y univ) • Measure.dirac y +
      C⁻¹ • destinationJumpMeasure data n y =
        (1 - C⁻¹ * cutoffDestinationKernel data n y univ) • Measure.dirac y +
          C⁻¹ • cutoffDestinationKernel data n y
    rw [cutoffDestinationKernel_apply, destinationJumpMeasure_univ]
  rw [hpath] at hGeval ⊢
  simpa only [hpadded] using
    normalizedJumpHold_realPathLaw_eq_uniformizedPathLaw
      (cutoffDestinationKernel data n) hC₀ hCtop hq' hκ x T
      ((cutoffMinimalProcess data hdata n x).path T)
      ((cutoffMinimalProcess data hdata n x).measurable_path T) hFeval G hG hGeval

end BGW.Probability.TimeChange.LogJumpApproximationCutoffUniformization
