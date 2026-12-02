/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalDaryField
public import BGW.BranchingRandomWalk.TiltedSpinalChange
public import BGW.BranchingRandomWalk.PositiveSpinalChange
public import BGW.BranchingRandomWalk.LaplaceReverseExitCoordinates

/-! Specialized positive and tilted marked laws for the reverse-exit implementation. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Classical Topology

namespace BGW.BranchingRandomWalk.CriticalDaryMarkedField

open BGW.LocallyFinite BGW.BranchingRandomWalk
open BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAux

/-- The specialized tilted marked law used by the d-ary reverse-exit implementation. -/
def criticalDaryMarkedTiltedFieldLaw (d : ℕ) (hd : 2 ≤ d) (x : ℝ) :
    Measure CriticalMarkedField :=
  tiltedMarkedFieldLaw (sharedShiftCriticalDaryLaw d hd) (sharedShiftCriticalTilt d)
    (criticalDaryLaw_isCriticalLaw d hd).intensity_eq x

/-- The specialized positive marked law used by the d-ary reverse-exit implementation. -/
def criticalDaryPositiveMarkedFieldLaw (d : ℕ) (hd : 2 ≤ d) (x : ℝ) :
    Measure CriticalMarkedField :=
  if 0 ≤ x then positiveMarkedFieldLaw (sharedShiftCriticalDaryLaw d hd)
    (sharedShiftCriticalTilt d)
    (criticalDaryLaw_isCriticalLaw d hd).intensity_eq
    (fun y => if 0 ≤ y then 1 + (1 - sharedShiftCriticalTilt d) * y else 0)
    (criticalDary_laplaceLaw_killedHarmonic d hd) x else 0


theorem criticalDaryMarkedTiltedFieldLaw_probability (d : ℕ) (hd : 2 ≤ d) (x : ℝ) :
    IsProbabilityMeasure (criticalDaryMarkedTiltedFieldLaw d hd x) := by
  exact tiltedMarkedFieldLaw_probability _ _ _ x

theorem criticalDaryPositiveMarkedFieldLaw_probability
    (d : ℕ) (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    IsProbabilityMeasure (criticalDaryPositiveMarkedFieldLaw d hd x) := by
  simp only [criticalDaryPositiveMarkedFieldLaw, ite_eq_left hx]
  exact positiveMarkedFieldLaw_probability _ _ _ _ _ hx

private theorem criticalDary_tiltedWalkCrossing (d : ℕ) (hd : 2 ≤ d) :
    TiltedWalkCrossing (sharedShiftCriticalDaryLaw d hd) (sharedShiftCriticalTilt d)
      (criticalDaryLaw_isCriticalLaw d hd).intensity_eq := by
  unfold TiltedWalkCrossing WalkCrossesAbove
  intro x L _hxL
  rw [(criticalDaryLaw_isCriticalLaw d hd).tilted_eq]
  have ha : 0 < 1 - sharedShiftCriticalTilt d := by
    have h := (criticalDaryLaw_isCriticalLaw d hd).params.rho_lt_half
    linarith
  let _ : IsProbabilityMeasure (laplaceLaw (1 - sharedShiftCriticalTilt d)) :=
    laplaceLaw_probability ha
  filter_upwards [LaplaceReverseExit.ae_unbounded ha] with ξ hξ
  obtain ⟨n, hn⟩ := hξ.2 (L - x)
  refine ⟨n, ?_⟩
  simp only [walkPositions] at hn ⊢
  linarith

theorem ae_criticalDaryPositiveMarkedRay (d : ℕ) (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    ∀ᵐ m ∂criticalDaryPositiveMarkedFieldLaw d hd x,
      criticalIsMarkedRay m ∧ ∀ n, 0 ≤ criticalMarkedPosition x m n := by
  simp only [criticalDaryPositiveMarkedFieldLaw, ite_eq_left hx]
  exact ae_positiveMarkedRay _ _ _ _ _ hx

theorem ae_criticalDaryPositiveMarkedCrossing (d : ℕ) (hd : 2 ≤ d)
    {x L : ℝ} (hx : 0 ≤ x) (hxL : x < L) :
    ∀ᵐ m ∂criticalDaryPositiveMarkedFieldLaw d hd x,
      ∃ n : ℕ, L < criticalMarkedPosition x m n := by
  simp only [criticalDaryPositiveMarkedFieldLaw, ite_eq_left hx]
  exact ae_positiveMarkedFieldLaw_crossing _ _ _ _ _
    (criticalDary_tiltedWalkCrossing d hd) hx hxL

theorem ae_criticalDaryPositiveMarkedFieldLaw_crossing (d : ℕ) (hd : 2 ≤ d)
    {x L : ℝ} (hx : 0 ≤ x) (hxL : x < L) :
    ∀ᵐ m ∂criticalDaryPositiveMarkedFieldLaw d hd x,
      ∃ n : ℕ, L < criticalMarkedPosition x m n :=
  ae_criticalDaryPositiveMarkedCrossing d hd hx hxL

private theorem ae_criticalDaryPositiveMarkedSelectedExit (d : ℕ) (hd : 2 ≤ d)
    {x L : ℝ} (hx : 0 ≤ x) (hxL : x < L) :
    ∀ᵐ m ∂criticalDaryPositiveMarkedFieldLaw d hd x,
      criticalUpperExit L x m.1
        (criticalSpineAddress m.2 (criticalUpperSpineTime L x m)) := by
  simp only [criticalDaryPositiveMarkedFieldLaw, ite_eq_left hx]
  exact ae_positiveMarkedFieldLaw_upperExit _ _ _ _ _
    (criticalDary_tiltedWalkCrossing d hd) hx hxL

private theorem criticalDaryPositiveMarkedFieldLaw_generation_withDensity
    (d : ℕ) (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    criticalMarkedGenerationMeasure (criticalDaryPositiveMarkedFieldLaw d hd x) n =
      (originalGenerationMeasure (sharedShiftCriticalDaryLaw d hd) n).withDensity
        (positiveGenerationDensity (sharedShiftCriticalTilt d)
          (fun y => if 0 ≤ y then 1 + (1 - sharedShiftCriticalTilt d) * y else 0) x n) := by
  simp only [criticalDaryPositiveMarkedFieldLaw, ite_eq_left hx]
  exact positiveMarkedFieldLaw_generation_withDensity _ _ _ _ _ hx n

private theorem criticalDaryPositiveMarkedFieldLaw_generation_spine_selection
    (d : ℕ) (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (u : Address)
    (A : Set ReproductionField)
    (hA : MeasurableSet[criticalGenerationMeasurableSpace n] A) :
    criticalDaryPositiveMarkedFieldLaw d hd x
        {m | m.1 ∈ A ∧ criticalSpineAddress m.2 n = u} =
      ∫⁻ ω in A, (ENNReal.ofReal (positiveStartWeight (sharedShiftCriticalTilt d)
        (fun y => if 0 ≤ y then 1 + (1 - sharedShiftCriticalTilt d) * y else 0) x))⁻¹ *
        (if u.length = n then ENNReal.ofReal (positiveVertexWeight (sharedShiftCriticalTilt d)
          (fun y => if 0 ≤ y then 1 + (1 - sharedShiftCriticalTilt d) * y else 0) x ω u)
        else 0) ∂fieldLaw (sharedShiftCriticalDaryLaw d hd) := by
  simp only [criticalDaryPositiveMarkedFieldLaw, ite_eq_left hx]
  exact positiveMarkedFieldLaw_generation_spine_selection _ _ _ _ _ hx n u A hA

private theorem criticalDaryMarkedTiltedFieldLaw_generation_spine_selection
    (d : ℕ) (hd : 2 ≤ d) (x : ℝ) (n : ℕ) (u : Address) (A : Set ReproductionField)
    (hA : MeasurableSet[criticalGenerationMeasurableSpace n] A) :
    criticalDaryMarkedTiltedFieldLaw d hd x
        {m | m.1 ∈ A ∧ criticalSpineAddress m.2 n = u} =
      ∫⁻ ω in A, tiltedVertexWeight (sharedShiftCriticalTilt d) x n ω u
        ∂fieldLaw (sharedShiftCriticalDaryLaw d hd) := by
  exact tiltedMarkedFieldLaw_generation_spine_selection _ _ _ x n u A hA

private theorem criticalDaryMarkedTiltedFieldLaw_rootMarkedDisplacement (d : ℕ) (hd : 2 ≤ d) :
    (criticalDaryMarkedTiltedFieldLaw d hd 0).map criticalRootMarkedDisplacement =
      criticalDaryStepLaw d hd := by
  exact tiltedMarkedFieldLaw_rootMarkedDisplacement _ _ _

theorem criticalDaryPositiveMarkedFieldLaw_walkTransform (d : ℕ) (hd : 2 ≤ d)
    {x : ℝ} (hx : 0 ≤ x) :
    letI : IsProbabilityMeasure (criticalDaryStepLaw d hd) :=
      criticalDaryStepLaw_probability d hd
    IsPositiveWalkTransform (criticalDaryStepLaw d hd)
      (fun y => if 0 ≤ y then 1 + (1 - sharedShiftCriticalTilt d) * y else 0)
      ((criticalDaryPositiveMarkedFieldLaw d hd x).map (criticalMarkedIncrements x)) x := by
  simp only [criticalDaryPositiveMarkedFieldLaw, ite_eq_left hx]
  exact positiveMarkedFieldLaw_walkTransform _ _ _ _ _ hx

private theorem criticalDaryPositiveMarkedFieldLaw_walkTransition (d : ℕ) (hd : 2 ≤ d)
    {x : ℝ} (hx : 0 ≤ x) :
    IsPositiveWalkTransition (criticalDaryStepLaw d hd)
      (fun y => if 0 ≤ y then 1 + (1 - sharedShiftCriticalTilt d) * y else 0)
      ((criticalDaryPositiveMarkedFieldLaw d hd x).map (criticalMarkedIncrements x)) x := by
  simp only [criticalDaryPositiveMarkedFieldLaw, ite_eq_left hx]
  exact positiveMarkedFieldLaw_walkTransition _ _ _ _ _ hx

theorem criticalDaryPositiveMarkedFieldLaw_prefix_jointLaw (d : ℕ) (hd : 2 ≤ d)
    {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (criticalDaryPositiveMarkedFieldLaw d hd x).map (fun m =>
      ((fun i : Fin n => criticalMarkedIncrements x m i),
        (fun i : Fin n =>
          (restrictActive (m.1 (criticalSpineAddress m.2 i.1)), m.2 i.1)))) =
    ((criticalDaryPositiveMarkedFieldLaw d hd x).map (fun m =>
      fun i : Fin n => criticalMarkedIncrements x m i)).bind (fun z =>
        (Measure.infinitePi fun i : Fin n =>
          selectedIncrementSiblingKernel (sharedShiftCriticalDaryLaw d hd)
            (sharedShiftCriticalTilt d) (criticalDaryLaw_isCriticalLaw d hd).intensity_eq
            (z i)).map (fun a => (z, a))) := by
  simp only [criticalDaryPositiveMarkedFieldLaw, ite_eq_left hx]
  exact positiveMarkedFieldLaw_prefix_jointLaw _ _ _ _ _ hx n

theorem criticalDaryPositiveMarkedFieldLaw_offSpine_independence
    (d : ℕ) (hd : 2 ≤ d) {L x : ℝ} (hx : 0 ≤ x) (hxL : x < L) :
    (criticalDaryPositiveMarkedFieldLaw d hd x).map (fun m =>
      (criticalStoppedSpineData L x m, criticalOffSpineFields L x m)) =
      ((criticalDaryPositiveMarkedFieldLaw d hd x).map (criticalStoppedSpineData L x)).bind
        (offSpineAttachLaw (sharedShiftCriticalDaryLaw d hd)) := by
  simp only [criticalDaryPositiveMarkedFieldLaw, ite_eq_left hx]
  exact positiveMarkedFieldLaw_offSpine_independence _ _ _ _ _
    (criticalDary_tiltedWalkCrossing d hd) hx hxL

private theorem criticalDaryPositiveMarkedFieldLaw_of_neg (d : ℕ) (hd : 2 ≤ d) {x : ℝ}
    (hx : x < 0) : criticalDaryPositiveMarkedFieldLaw d hd x = 0 := by
  simp [criticalDaryPositiveMarkedFieldLaw, not_le.mpr hx]

end BGW.BranchingRandomWalk.CriticalDaryMarkedField
