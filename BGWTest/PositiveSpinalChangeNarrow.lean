/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.BranchingRandomWalk.PositiveSpinalChange
import BGW.BranchingRandomWalk.TiltedSpinalChange
import BGW.BranchingRandomWalk.CriticalDaryField
import BGW.BranchingRandomWalk.SubcriticalProgenyEstimates
import BGW.BranchingRandomWalk.SubcriticalProgenyEstimatesAuxRenewal
import BGW.BranchingRandomWalk.CriticalBinarySpinalChange
import BGW.BranchingRandomWalk.CriticalBinaryHighBarrierBasic
import BGW.BranchingRandomWalk.ManyToOne
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Narrow test for positive spinal changes

Ordinary importers activate the four scoped off-spine probability instances. The positive
interface is instantiated at the critical deterministic `d`-ary law (unit intensity from the
critical tilt, ordinary killed harmonicity only from `criticalDary_laplaceLaw_killedHarmonic`,
and tilted crossing from Laplace symmetry and `critical_firstNegative_ne_top_ae`). At `d = 2`
the instance is checked against the binary objects. A deterministic two-child field at unit
intensity `ρ = -log 2` shows that observations do not determine raw off-spine attachment.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology BGW.BranchingRandomWalk

namespace BGWTest.PositiveSpinalChangeNarrow

open BGW BGW.Probability BGW.LocallyFinite BGW.BranchingRandomWalk
open BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAux

/-! ## Scoped instances after `open scoped BGW.BranchingRandomWalk` -/

example (R : Measure Reproduction) [IsProbabilityMeasure R] (d : CriticalStoppedSpineData) :
    IsProbabilityMeasure (offSpineProductLaw R d) := inferInstance

example (R : Measure Reproduction) [IsProbabilityMeasure R] (d : CriticalStoppedSpineData) :
    IsProbabilityMeasure (offSpineAttachLaw R d) := inferInstance

example (R : Measure Reproduction) [IsProbabilityMeasure R] (L x : ℝ)
    (d : CriticalStoppedSpineData) :
    IsProbabilityMeasure (stoppedOffSpineProductLaw R L x d) := inferInstance

example (R : Measure Reproduction) [IsProbabilityMeasure R] (L x : ℝ)
    (d : CriticalStoppedSpineData) :
    IsProbabilityMeasure (stoppedOffSpineAttachLaw R L x d) := inferInstance

/-! ## Hand checks on the general interface -/

example (ρ : ℝ) (h : ℝ → ℝ) : positiveStartWeight ρ h 0 = h 0 := by simp

example (ρ : ℝ) {h : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x) (hpos : 0 < h x) (ω : ReproductionField) :
    positiveGenerationDensity ρ h x 0 ω = 1 := by simp [hx, hpos]

example (ρ : ℝ) {h : ℝ → ℝ} {L x : ℝ} (hx : 0 ≤ x) (hpos : 0 < h x) (hLx : L < x)
    (ω : ReproductionField) : positiveStoppedDensity ρ h L x ω = 1 := by
  simp [hx, hpos, hLx]

example (ρ : ℝ) (h : ℝ → ℝ) {x : ℝ} (hx : x < 0) : positiveStartWeight ρ h x = 0 :=
  positiveStartWeight_of_neg ρ h hx

/-! ## Critical deterministic `d`-ary law -/

private theorem narrow_mean (d : ℕ) : offspringMean (Measure.dirac d) = (d : ℝ≥0∞) := by
  simp [offspringMean]

private theorem narrow_one_lt_mean {d : ℕ} (hd : 2 ≤ d) :
    1 < (offspringMean (Measure.dirac d)).toReal := by
  rw [narrow_mean, ENNReal.toReal_natCast]
  exact_mod_cast (show 1 < d by omega)

/-- Unit intensity at the critical tilt, from `exponentialIntensity_sharedShiftLaw_criticalTilt`. -/
private theorem criticalDary_unit (d : ℕ) (hd : 2 ≤ d) :
    exponentialIntensity (sharedShiftCriticalDaryLaw d hd) (sharedShiftCriticalTilt d) = 1 := by
  simpa only [sharedShiftCriticalDaryLaw, narrow_mean] using
    exponentialIntensity_sharedShiftLaw_criticalTilt (Measure.dirac d) (narrow_one_lt_mean hd)

/-- The affine critical weight. -/
private def criticalWeight (d : ℕ) : ℝ → ℝ :=
  fun y => if 0 ≤ y then 1 + (1 - sharedShiftCriticalTilt d) * y else 0

/-- Ordinary killed harmonicity, only from `criticalDary_laplaceLaw_killedHarmonic`. -/
private theorem criticalDary_harmonic (d : ℕ) (hd : 2 ≤ d) :
    IsKilledHarmonic (tiltedStepLaw (sharedShiftCriticalDaryLaw d hd) (sharedShiftCriticalTilt d))
      (criticalWeight d) :=
  criticalDary_laplaceLaw_killedHarmonic d hd

private theorem laplaceLaw_map_neg (a : ℝ) : (laplaceLaw a).map (fun z => -z) = laplaceLaw a := by
  ext s hs
  let f : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal (a / 2 * Real.exp (-a * |u|))
  have hns : MeasurableSet ((fun z : ℝ => -z) ⁻¹' s) := measurable_neg hs
  rw [Measure.map_apply measurable_neg hs]
  change (volume.withDensity f) _ = (volume.withDensity f) s
  rw [withDensity_apply _ hns, withDensity_apply _ hs, ← lintegral_indicator hns,
    ← lintegral_indicator hs]
  calc ∫⁻ u, ((fun z : ℝ => -z) ⁻¹' s).indicator f u
      = ∫⁻ u, s.indicator f (-u) := by
        congr 1
        funext u
        by_cases h : -u ∈ s <;> simp [Set.indicator, h, f, abs_neg]
    _ = ∫⁻ u, s.indicator f u := lintegral_neg_eq_self (s.indicator f)

private theorem walkPositions_neg_shift (L x : ℝ) (ξ : ℕ → ℝ) (n : ℕ) :
    walkPositions (L - x) (fun k => -ξ k) n = L - walkPositions x ξ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [walkPositions_succ, walkPositions_succ, ih]; ring

/-- A symmetric step law whose walks enter the negative half-line crosses every upper level. -/
private theorem crossing_of_symm (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsym : ν.map (fun z => -z) = ν)
    (hneg : ∀ y : ℝ, 0 ≤ y → ∀ᵐ η ∂Measure.infinitePi (fun _ : ℕ => ν),
      firstNegative (walkPositions y η) ≠ ⊤) {x L : ℝ} (hxL : x ≤ L) :
    ∀ᵐ ξ ∂Measure.infinitePi (fun _ : ℕ => ν), ∃ n, L < walkPositions x ξ n := by
  have hΦ : Measurable (fun ξ : ℕ → ℝ => fun n => -ξ n) :=
    Measurable.of_eval fun n => (measurable_pi_apply n).neg
  have hmap : (Measure.infinitePi fun _ : ℕ => ν).map (fun ξ : ℕ → ℝ => fun n => -ξ n) =
      Measure.infinitePi fun _ : ℕ => ν := by
    rw [Measure.infinitePi_map_pi (μ := fun _ : ℕ => ν) (f := fun _ => fun z : ℝ => -z)
      (fun _ => measurable_neg)]
    congr 1
    funext n
    exact hsym
  have hmp : MeasurePreserving (fun ξ : ℕ → ℝ => fun n => -ξ n)
      (Measure.infinitePi fun _ : ℕ => ν) (Measure.infinitePi fun _ : ℕ => ν) := ⟨hΦ, hmap⟩
  filter_upwards [hmp.quasiMeasurePreserving.ae (hneg (L - x) (sub_nonneg.mpr hxL))] with ξ hξ
  by_contra hno
  push Not at hno
  apply hξ
  refine MeasureTheory.hittingAfter_eq_top_iff.mpr fun m _ => ?_
  change ¬ (walkPositions (L - x) (fun k => -ξ k) m < 0)
  rw [walkPositions_neg_shift]
  linarith [hno m]

private theorem criticalDary_firstNegative (d : ℕ) (hd : 2 ≤ d) {y : ℝ} (hy : 0 ≤ y) :
    letI : IsProbabilityMeasure (criticalDaryStepLaw d hd) := criticalDaryStepLaw_probability d hd
    ∀ᵐ η ∂Measure.infinitePi (fun _ : ℕ => criticalDaryStepLaw d hd),
      firstNegative (walkPositions y η) ≠ ⊤ := by
  have h := critical_firstNegative_ne_top_ae (Measure.dirac d) (narrow_one_lt_mean hd) hy
  simp only [narrow_mean] at h
  exact h

/-- Tilted crossing at the critical `d`-ary law: Laplace symmetry and
`critical_firstNegative_ne_top_ae`. It is discharged before every positive crossing and stopping
interface below. -/
private theorem criticalDary_crossing (d : ℕ) (hd : 2 ≤ d) :
    TiltedWalkCrossing (sharedShiftCriticalDaryLaw d hd) (sharedShiftCriticalTilt d)
      (criticalDary_unit d hd) := by
  unfold TiltedWalkCrossing WalkCrossesAbove
  intro x L hxL
  let _ : IsProbabilityMeasure (criticalDaryStepLaw d hd) := criticalDaryStepLaw_probability d hd
  have hsym : (criticalDaryStepLaw d hd).map (fun z => -z) = criticalDaryStepLaw d hd := by
    rw [criticalDaryStepLaw_eq_laplaceLaw]
    exact laplaceLaw_map_neg _
  exact crossing_of_symm (criticalDaryStepLaw d hd) hsym
    (fun y hy => criticalDary_firstNegative d hd hy) hxL

/-- Strict reflected harmonicity from `criticalDaryStepLaw_strictlyKilledHarmonic_reflected`. -/
private theorem criticalDary_strict (d : ℕ) (hd : 2 ≤ d) :
    IsStrictlyKilledHarmonic
      ((tiltedStepLaw (sharedShiftCriticalDaryLaw d hd) (sharedShiftCriticalTilt d)).map
        (fun z => -z)) (criticalWeight d) :=
  criticalDaryStepLaw_strictlyKilledHarmonic_reflected d hd

/-! ### Every positive export at the critical `d`-ary law -/

section CriticalDary

variable (d : ℕ) (hd : 2 ≤ d)
include d hd

example {x : ℝ} (hx : 0 ≤ x) :=
  exists_positiveMarkedFieldLaw _ _ (criticalDary_unit d hd) _ (criticalDary_harmonic d hd) hx

example {x : ℝ} (hx : 0 ≤ x) :=
  positiveMarkedFieldLaw_probability _ _ (criticalDary_unit d hd) _ (criticalDary_harmonic d hd) hx

example {x : ℝ} (hx : 0 ≤ x) :=
  ae_positiveMarkedRay _ _ (criticalDary_unit d hd) _ (criticalDary_harmonic d hd) hx

example {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :=
  positiveMarkedFieldLaw_generation_withDensity _ _ (criticalDary_unit d hd) _
    (criticalDary_harmonic d hd) hx n

example {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (u : Address) (A : Set ReproductionField)
    (hA : MeasurableSet[criticalGenerationMeasurableSpace n] A) :=
  positiveMarkedFieldLaw_generation_spine_selection _ _ (criticalDary_unit d hd) _
    (criticalDary_harmonic d hd) hx n u A hA

/-- Spine selection identifies the observation law of any law with the same selection masses. -/
example {x : ℝ} (hx : 0 ≤ x) :=
  positiveMarkedFieldLaw_map_observation_eq _ _ (criticalDary_unit d hd) _
    (criticalDary_harmonic d hd) hx _
    (positiveMarkedFieldLaw_generation_spine_selection _ _ (criticalDary_unit d hd) _
      (criticalDary_harmonic d hd) hx)

example {x : ℝ} (hx : 0 ≤ x) :=
  positiveMarkedFieldLaw_walkTransform _ _ (criticalDary_unit d hd) _
    (criticalDary_harmonic d hd) hx

example {x : ℝ} (hx : 0 ≤ x) :=
  positiveMarkedFieldLaw_walkTransition _ _ (criticalDary_unit d hd) _
    (criticalDary_harmonic d hd) hx

example {x L : ℝ} (hx : 0 ≤ x) (hxL : x < L) :=
  ae_positiveMarkedFieldLaw_crossing _ _ (criticalDary_unit d hd) _
    (criticalDary_harmonic d hd) (criticalDary_crossing d hd) hx hxL

example {x L : ℝ} (hx : 0 ≤ x) (hxL : x < L) :=
  ae_positiveMarkedFieldLaw_upperExit _ _ (criticalDary_unit d hd) _
    (criticalDary_harmonic d hd) (criticalDary_crossing d hd) hx hxL

example {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :=
  positiveMarkedFieldLaw_prefix_jointLaw _ _ (criticalDary_unit d hd) _
    (criticalDary_harmonic d hd) hx n

/-- The empty prefix is included. -/
example {x : ℝ} (hx : 0 ≤ x) :=
  positiveMarkedFieldLaw_prefix_jointLaw _ _ (criticalDary_unit d hd) _
    (criticalDary_harmonic d hd) hx 0

example {x L : ℝ} (hx : 0 ≤ x) (hxL : x < L) :=
  positiveMarkedFieldLaw_stopped_withDensity _ _ (criticalDary_unit d hd) _
    (criticalDary_harmonic d hd) (criticalDary_crossing d hd) hx hxL

example {x L : ℝ} (hx : 0 ≤ x) (hxL : x < L) (u : Address) (A : Set ReproductionField)
    (hA : MeasurableSet[criticalUpperLineMeasurableSpace L x] A) :=
  positiveMarkedFieldLaw_stopped_spine_selection _ _ (criticalDary_unit d hd) _
    (criticalDary_harmonic d hd) (criticalDary_crossing d hd) hx hxL u A hA

example {x L : ℝ} (hx : 0 ≤ x) (hxL : x < L) (A : Set ReproductionField)
    (hA : MeasurableSet[criticalUpperLineMeasurableSpace L x] A)
    (F : (ℕ → ℝ) → ℝ≥0∞) (hF : Measurable F) :=
  positiveStopped_manyToOne _ _ (criticalDary_unit d hd) _ (criticalDary_harmonic d hd)
    (criticalDary_crossing d hd) hx hxL A hA F hF

example {x L : ℝ} (hx : 0 ≤ x) (hxL : x < L) (F : (ℕ → ℝ) → ℝ≥0∞) (hF : Measurable F) :=
  positiveStopped_manyToOne_univ _ _ (criticalDary_unit d hd) _ (criticalDary_harmonic d hd)
    (criticalDary_crossing d hd) hx hxL F hF

example {x L : ℝ} (hx : 0 ≤ x) (hxL : x < L) :=
  positiveMarkedFieldLaw_offSpine_independence _ _ (criticalDary_unit d hd) _
    (criticalDary_harmonic d hd) (criticalDary_crossing d hd) hx hxL

example {x L : ℝ} (hx : 0 ≤ x) (hxL : x < L) :=
  positiveMarkedFieldLaw_stoppedOffSpine_independence _ _ (criticalDary_unit d hd) _
    (criticalDary_harmonic d hd) (criticalDary_crossing d hd) hx hxL

example (L x : ℝ) :=
  measurable_positiveStoppedDensity (sharedShiftCriticalTilt d) (criticalDary_harmonic d hd).1 L x

example (x : ℝ) (n : ℕ) :=
  measurable_positiveGenerationDensity (sharedShiftCriticalTilt d)
    (criticalDary_harmonic d hd).1 x n

example {x : ℝ} (hx : 0 ≤ x) :
    letI := criticalDaryStepLaw_probability d hd
    ∃ Q : Measure (ℕ → ℝ), IsPositiveWalkTransform (criticalDaryStepLaw d hd)
      (criticalWeight d) Q x :=
  letI := criticalDaryStepLaw_probability d hd
  exists_positiveWalkTransform (criticalDaryStepLaw d hd) (criticalDary_harmonic d hd) hx

example {y : ℝ} (hy : 0 ≤ y) :=
  positiveWalkKernel_probability (criticalDaryStepLaw d hd) (criticalDary_harmonic d hd) hy

example :
    letI := criticalDaryStepLaw_probability d hd
    Measurable (positiveWalkKernel (criticalDaryStepLaw d hd) (criticalWeight d)) :=
  letI := criticalDaryStepLaw_probability d hd
  measurable_positiveWalkKernel (criticalDaryStepLaw d hd) (criticalDary_harmonic d hd).1

/-- Strict selection from the reflected weight; at `a > 0` the root mass is one. -/
example (a : ℝ) (ha : 0 < a) :=
  exists_strictUpperMarkedFieldLaw _ _ (criticalDary_unit d hd) _ (criticalDary_strict d hd) a ha

end CriticalDary

/-! ## Binary instance at `d = 2` -/

private theorem binary_unit :
    exponentialIntensity sharedShiftCriticalBinaryLaw criticalBinaryTilt = 1 := by
  have hm : 1 < (offspringMean (Measure.dirac (2 : ℕ))).toReal := by simp [offspringMean]
  simpa [sharedShiftCriticalBinaryLaw, offspringMean, criticalBinaryTilt] using
    exponentialIntensity_sharedShiftLaw_criticalTilt (Measure.dirac 2) hm

private theorem binary_step : criticalDaryStepLaw 2 (by omega) = criticalBinaryStepLaw := by
  simp only [criticalDaryStepLaw, criticalBinaryStepLaw, sharedShiftCriticalDaryLaw_two]
  norm_num only [Nat.cast_ofNat]

/-- Killed harmonicity at the binary law, from the critical `d`-ary supplier at `d = 2`. -/
private theorem binary_harmonic :
    IsKilledHarmonic (tiltedStepLaw sharedShiftCriticalBinaryLaw criticalBinaryTilt)
      (criticalWeight 2) := by
  have h := criticalDary_harmonic 2 (by omega)
  change IsKilledHarmonic (criticalDaryStepLaw 2 (by omega)) (criticalWeight 2) at h
  rw [binary_step] at h
  exact h

private theorem binary_affine :
    1 - sharedShiftCriticalTilt 2 = (1 + sharedShiftCriticalRate 2) / 2 := by
  rw [sharedShiftCriticalTilt_eq]
  ring

/-- The two start weights agree at a nonnegative start without unfolding the binary body. -/
private theorem binary_startWeight_eq_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    positiveStartWeight criticalBinaryTilt (criticalWeight 2) x =
      criticalHighBarrierStartWeight x := by
  rw [positiveStartWeight, ite_eq_left hx, criticalHighBarrierStartWeight_eq hx]
  simp only [criticalWeight, hx, ite_true, Nat.cast_ofNat]
  change (1 + (1 - sharedShiftCriticalTilt 2) * x) *
    Real.exp (sharedShiftCriticalTilt 2 * x) = _
  rw [binary_affine]
  congr 2
  ring

/-- The exposed positive vertex weight is the binary one, using survival at the endpoint. -/
private theorem binary_vertexWeight_eq (x : ℝ) (ω : ReproductionField) (u : Address) :
    positiveVertexWeight criticalBinaryTilt (criticalWeight 2) x ω u =
      criticalPositiveVertexWeight x ω u := by
  unfold positiveVertexWeight criticalPositiveVertexWeight
  split_ifs with h
  · apply binary_startWeight_eq_of_nonneg
    simpa using h.2 ⟨u.length, by omega⟩
  · rfl

/-- Substituted elaborated generation densities agree at `d = 2`. -/
example {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (ω : ReproductionField) :
    positiveGenerationDensity criticalBinaryTilt (criticalWeight 2) x n ω =
      criticalPositiveGenerationDensity x n ω := by
  unfold positiveGenerationDensity criticalPositiveGenerationDensity
  rw [binary_startWeight_eq_of_nonneg hx]
  simp only [binary_vertexWeight_eq]

/-- Observation recovery: the two chosen positive laws agree on the observed coordinates. -/
example {x : ℝ} (hx : 0 ≤ x) :
    (positiveMarkedFieldLaw sharedShiftCriticalBinaryLaw criticalBinaryTilt binary_unit
        (criticalWeight 2) binary_harmonic x).map criticalMarkedObservation =
      (criticalPositiveMarkedFieldLaw x).map criticalMarkedObservation := by
  symm
  apply positiveMarkedFieldLaw_map_observation_eq _ _ binary_unit _ binary_harmonic hx
  intro n u A hA
  simpa only [binary_startWeight_eq_of_nonneg hx, binary_vertexWeight_eq] using
    criticalPositiveMarkedFieldLaw_generation_spine_selection hx n u A hA

/-- Tilted crossing at the binary law. -/
private theorem binary_crossing :
    TiltedWalkCrossing sharedShiftCriticalBinaryLaw criticalBinaryTilt binary_unit := by
  unfold TiltedWalkCrossing WalkCrossesAbove
  intro x L hxL
  let _ : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
  have hsym : criticalBinaryStepLaw.map (fun z => -z) = criticalBinaryStepLaw := by
    rw [← binary_step, criticalDaryStepLaw_eq_laplaceLaw]
    exact laplaceLaw_map_neg _
  have hneg : ∀ y : ℝ, 0 ≤ y → ∀ᵐ η ∂Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw),
      firstNegative (walkPositions y η) ≠ ⊤ := by
    intro y hy
    have h := criticalDary_firstNegative 2 (by omega) hy
    simp only [binary_step] at h
    exact h
  exact crossing_of_symm criticalBinaryStepLaw hsym hneg hxL

example {x L : ℝ} (hx : 0 ≤ x) (hxL : x < L) :=
  ae_positiveMarkedFieldLaw_crossing _ _ binary_unit _ binary_harmonic binary_crossing hx hxL

example {x L : ℝ} (hx : 0 ≤ x) (hxL : x < L) :=
  positiveMarkedFieldLaw_stopped_withDensity _ _ binary_unit _ binary_harmonic binary_crossing
    hx hxL

/-- The binary twin's unconditional crossing, beside the positive one recovered above. -/
example {x L : ℝ} (hx : 0 ≤ x) (hxL : x < L) :
    ∀ᵐ m ∂criticalPositiveMarkedFieldLaw x, ∃ n : ℕ, L < criticalMarkedPosition x m n :=
  ae_criticalPositiveMarkedFieldLaw_crossing hx hxL

/-- The raw attach law is the binary one by unfolding. -/
example : offSpineAttachLaw sharedShiftCriticalBinaryLaw = criticalOffSpineAttachLaw := rfl

/-- The binary prefix joint law and the positive one, side by side. -/
example {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :=
  positiveMarkedFieldLaw_prefix_jointLaw _ _ binary_unit _ binary_harmonic hx n

/-! ### The selected-increment kernel at `d = 2`, almost everywhere -/

/-- The root displacement and marked litter read from the observation. -/
private def observedRoot (o : ((n : ℕ) → Address → CriticalObservedReproduction) × (ℕ → ℕ)) :
    ℝ × (Reproduction × ℕ) :=
  let r : Reproduction := Sum.elim id (fun _ => (0, fun _ => 0)) (o.1 1 [])
  (r.2 (o.2 0 - 1), (r, o.2 0))

private theorem measurable_observedRoot : Measurable observedRoot := by
  have hr : Measurable (fun o : ((n : ℕ) → Address → CriticalObservedReproduction) × (ℕ → ℕ) =>
      (Sum.elim id (fun _ => ((0, fun _ => 0) : Reproduction)) (o.1 1 []) : Reproduction)) :=
    (Measurable.sumElim measurable_id measurable_const).comp
      ((measurable_pi_apply []).comp ((measurable_pi_apply 1).comp measurable_fst))
  have hj : Measurable (fun o : ((n : ℕ) → Address → CriticalObservedReproduction) × (ℕ → ℕ) =>
      o.2 0) := (measurable_pi_apply 0).comp measurable_snd
  have heval : Measurable (fun p : Reproduction × ℕ => p.1.2 (p.2 - 1)) :=
    measurable_from_prod_countable_left fun j : ℕ =>
      ((measurable_pi_apply (j - 1)).comp measurable_snd :
        Measurable (fun r : Reproduction => r.2 (j - 1)))
  exact (heval.comp (hr.prodMk hj)).prodMk (hr.prodMk hj)

private theorem observedRoot_eq (m : CriticalMarkedField) (hm : criticalIsMarkedRay m) :
    observedRoot (criticalMarkedObservation m) =
      (criticalRootMarkedDisplacement m, criticalRootLitterMark m) := by
  have hroot : criticalGenerationRestriction 1 m.1 [] = Sum.inl (restrictActive (m.1 [])) := by
    unfold criticalGenerationRestriction
    rw [ite_eq_left ⟨present_nil _, by simp⟩]
  have h1 : Present (tree m.1) [m.2 0] := by simpa [criticalSpineAddress] using hm 1
  have hj : 1 ≤ m.2 0 ∧ m.2 0 ≤ (m.1 []).1 := by simpa [Present, degree_tree] using h1
  apply Prod.ext
  · change (Sum.elim id (fun _ => ((0, fun _ => 0) : Reproduction))
      (criticalGenerationRestriction 1 m.1 [])).2 (m.2 0 - 1) = criticalMarkedPosition 0 m 1
    rw [hroot]
    change (restrictActive (m.1 [])).2 (m.2 0 - 1) = position 0 m.1 (criticalSpineAddress m.2 1)
    rw [restrictActive_displacement, ite_eq_left (by omega)]
    simp [criticalSpineAddress, position_cons, position_nil]
  · change ((Sum.elim id (fun _ => ((0, fun _ => 0) : Reproduction))
      (criticalGenerationRestriction 1 m.1 [])), m.2 0) = (restrictActive (m.1 []), m.2 0)
    rw [hroot]
    rfl

private theorem rootJoint_of_observation {Q P : Measure CriticalMarkedField}
    (hobs : Q.map criticalMarkedObservation = P.map criticalMarkedObservation)
    (hQ : ∀ᵐ m ∂Q, criticalIsMarkedRay m) (hP : ∀ᵐ m ∂P, criticalIsMarkedRay m) :
    Q.map (fun m => (criticalRootMarkedDisplacement m, criticalRootLitterMark m)) =
      P.map (fun m => (criticalRootMarkedDisplacement m, criticalRootLitterMark m)) := by
  have hfac (M : Measure CriticalMarkedField) (hM : ∀ᵐ m ∂M, criticalIsMarkedRay m) :
      M.map (fun m => (criticalRootMarkedDisplacement m, criticalRootLitterMark m)) =
        (M.map criticalMarkedObservation).map observedRoot := by
    rw [Measure.map_map measurable_observedRoot measurable_criticalMarkedObservation]
    exact Measure.map_congr (hM.mono fun m hm => (observedRoot_eq m hm).symm)
  rw [hfac Q hQ, hfac P hP, hobs]

/-- The two chosen selected-increment kernels agree almost everywhere under the common step law. -/
example : selectedIncrementSiblingKernel sharedShiftCriticalBinaryLaw criticalBinaryTilt binary_unit
    =ᵐ[criticalBinaryStepLaw] criticalSelectedIncrementSiblingKernel := by
  let _ : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
  let _ := selectedIncrementSiblingKernel_isMarkov sharedShiftCriticalBinaryLaw
    criticalBinaryTilt binary_unit
  let _ : IsMarkovKernel criticalSelectedIncrementSiblingKernel := by
    dsimp [criticalSelectedIncrementSiblingKernel]
    infer_instance
  let _ := criticalMarkedTiltedFieldLaw_probability 0
  have hobs : (tiltedMarkedFieldLaw sharedShiftCriticalBinaryLaw criticalBinaryTilt
      binary_unit 0).map criticalMarkedObservation =
      (criticalMarkedTiltedFieldLaw 0).map criticalMarkedObservation :=
    (tiltedMarkedFieldLaw_map_observation_eq _ _ binary_unit 0 (criticalMarkedTiltedFieldLaw 0)
      (fun n u A hA => criticalMarkedTiltedFieldLaw_generation_spine_selection 0 n u A hA)).symm
  have hjoint := rootJoint_of_observation hobs (ae_tiltedMarkedRay _ _ binary_unit 0)
    (ae_criticalIsMarkedRay_tilted 0)
  rw [selectedIncrementSiblingKernel_jointLaw, criticalSelectedIncrementSiblingKernel_jointLaw]
    at hjoint
  have hpair (κ : Kernel ℝ (Reproduction × ℕ)) [IsMarkovKernel κ] :
      criticalBinaryStepLaw.bind (fun z => (κ z).map (fun mark => (z, mark))) =
        criticalBinaryStepLaw ⊗ₘ κ := by
    ext E hE
    have hrow : AEMeasurable (fun z => (κ z).map (fun mark => (z, mark)))
        criticalBinaryStepLaw := by
      apply Measurable.aemeasurable
      apply Measure.measurable_of_measurable_coe _ fun F hF => ?_
      simp_rw [Measure.map_apply measurable_prodMk_left hF]
      exact Kernel.measurable_kernel_prodMk_left hF
    rw [Measure.bind_apply hE hrow, Measure.compProd_apply hE]
    exact lintegral_congr fun z => Measure.map_apply measurable_prodMk_left hE
  change criticalBinaryStepLaw.bind _ = criticalBinaryStepLaw.bind _ at hjoint
  rw [hpair, hpair] at hjoint
  exact Kernel.ae_eq_of_compProd_eq hjoint

/-! ### The four good measures at `ρ = criticalBinaryTilt` -/

private theorem present_of_mem_generation {ω : ReproductionField} {n : ℕ} {u : Address}
    (hu : u ∈ generation (tree ω) n) : Present (tree ω) u :=
  ((mem_generation _ _ _).mp hu).1

open scoped Classical in
example (κ L x : ℝ) (ω : ReproductionField) :
    tiltedHighBarrierGoodExitAddressMeasure criticalBinaryTilt κ L x ω =
      highBarrierGoodExitAddressMeasure κ L x ω := by
  unfold tiltedHighBarrierGoodExitAddressMeasure highBarrierGoodExitAddressMeasure
  congr 1
  funext n
  refine Finset.sum_congr (Finset.filter_congr fun u hu => ?_) fun _ _ => rfl
  exact ⟨fun ⟨⟨_, h1, h2⟩, h3⟩ => ⟨⟨h1, h2⟩, h3⟩,
    fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨present_of_mem_generation hu, h1, h2⟩, h3⟩⟩

open scoped Classical in
private theorem nonkilledGoodExit_eq (κ L x : ℝ) (ω : ReproductionField) :
    nonkilledTiltedHighBarrierGoodExitAddressMeasure criticalBinaryTilt κ L x ω =
      nonkilledHighBarrierGoodExitAddressMeasure κ L x ω := by
  unfold nonkilledTiltedHighBarrierGoodExitAddressMeasure
    nonkilledHighBarrierGoodExitAddressMeasure
  congr 1
  funext n
  refine Finset.sum_congr (Finset.filter_congr fun u hu => ?_) fun _ _ => rfl
  exact ⟨fun ⟨⟨_, h1, h2⟩, h3⟩ => ⟨⟨h1, h2⟩, h3⟩,
    fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨present_of_mem_generation hu, h1, h2⟩, h3⟩⟩

open scoped Classical in
example (κ L x : ℝ) (ω : ReproductionField) :
    tiltedHighBarrierGoodOvershootMeasure criticalBinaryTilt κ L x ω =
      highBarrierGoodOvershootMeasure κ L x ω := by
  unfold tiltedHighBarrierGoodOvershootMeasure highBarrierGoodOvershootMeasure
  congr 1
  funext n
  refine Finset.sum_congr (Finset.filter_congr fun u hu => ?_) fun _ _ => rfl
  exact ⟨fun ⟨⟨_, h1, h2⟩, h3⟩ => ⟨⟨h1, h2⟩, h3⟩,
    fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨present_of_mem_generation hu, h1, h2⟩, h3⟩⟩

example (κ L x : ℝ) (ω : ReproductionField) :
    nonkilledTiltedHighBarrierGoodOvershootMeasure criticalBinaryTilt κ L x ω =
      nonkilledHighBarrierGoodOvershootMeasure κ L x ω := by
  unfold nonkilledTiltedHighBarrierGoodOvershootMeasure nonkilledHighBarrierGoodOvershootMeasure
  rw [nonkilledGoodExit_eq]

/-! ## Raw-coordinate regression at unit intensity `ρ = -log 2` -/

/-- Two children, both displaced by `+1`. -/
private def twoChildLitter : Reproduction := (2, fun _ => 1)

private def twoChildLaw : Measure Reproduction := Measure.dirac twoChildLitter

private instance : IsProbabilityMeasure twoChildLaw := by
  unfold twoChildLaw
  infer_instance

private theorem twoChild_unit : exponentialIntensity twoChildLaw (-Real.log 2) = 1 := by
  have he : Real.exp (-Real.log 2 * 1) = 2⁻¹ := by
    rw [mul_one, Real.exp_neg, Real.exp_log two_pos]
  rw [exponentialIntensity, lintegral_intensity]
  · rw [twoChildLaw, lintegral_dirac]
    show ∑ _i : Fin 2, ENNReal.ofReal (Real.exp (-Real.log 2 * 1)) = 1
    rw [he, Fin.sum_univ_two, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat,
      ENNReal.inv_two_add_inv_two]
  · fun_prop

/-- The base field: every vertex carries the two-child litter. -/
private def baseField : ReproductionField := fun _ => twoChildLitter

/-- The mutated field changes coordinate `5` of the litter at `[2]` from `1` to `7`; that
displacement is inactive, since the litter has two children. -/
private def mutatedField : ReproductionField :=
  Function.update baseField [2] (2, Function.update (fun _ => (1 : ℝ)) 5 7)

private def spineOne : ℕ → ℕ := fun _ => 1

private theorem mutated_activeEq (u : Address) : ActiveEq (mutatedField u) (baseField u) := by
  by_cases hu : u = [2]
  · subst hu
    have hm : mutatedField [2] = (2, Function.update (fun _ => (1 : ℝ)) 5 7) := by
      simp [mutatedField]
    rw [hm]
    refine ⟨rfl, fun i hi => ?_⟩
    have hi5 : i ≠ 5 := by
      change i < 2 at hi
      omega
    simp [baseField, twoChildLitter, Function.update_of_ne hi5]
  · rw [mutatedField, Function.update_of_ne hu]
    exact ActiveEq.refl _

private theorem mutated_count (u : Address) : (mutatedField u).1 = (baseField u).1 :=
  (mutated_activeEq u).1

private theorem spineTime_eq (ω : ReproductionField) (hω : ω [] = twoChildLitter) :
    criticalUpperSpineTime (1 / 2) 0 (ω, spineOne) = 1 := by
  have hpos (n : ℕ) (hn : n ≤ 1) : criticalMarkedPosition 0 (ω, spineOne) n = n := by
    interval_cases n
    · simp [criticalMarkedPosition, criticalSpineAddress, position_nil]
    · simp [criticalMarkedPosition, criticalSpineAddress, position_cons, position_nil, hω,
        spineOne, twoChildLitter]
  have h1 : 1 ∈ {n : ℕ | 1 / 2 < criticalMarkedPosition 0 (ω, spineOne) n} := by
    change (1 : ℝ) / 2 < criticalMarkedPosition 0 (ω, spineOne) 1
    rw [hpos 1 le_rfl]
    norm_num
  have h0 : 0 ∉ {n : ℕ | 1 / 2 < criticalMarkedPosition 0 (ω, spineOne) n} := by
    change ¬ ((1 : ℝ) / 2 < criticalMarkedPosition 0 (ω, spineOne) 0)
    rw [hpos 0 (by norm_num)]
    norm_num
  unfold criticalUpperSpineTime
  refine le_antisymm (Nat.sInf_le h1) ?_
  by_contra hlt
  have hz : sInf {n : ℕ | 1 / 2 < criticalMarkedPosition 0 (ω, spineOne) n} = 0 := by omega
  have hmem := Nat.sInf_mem (⟨1, h1⟩ : Set.Nonempty
    {n : ℕ | 1 / 2 < criticalMarkedPosition 0 (ω, spineOne) n})
  rw [hz] at hmem
  exact h0 hmem

/-- Mutating an inactive displacement inside the raw field of the active off-spine sibling
`(0, 2)` keeps the whole marked observation and the stopped spine data, but changes the raw
sibling field: observation-level clauses cannot determine raw attachment. -/
example :
    exponentialIntensity twoChildLaw (-Real.log 2) = 1 ∧
    criticalMarkedObservation (mutatedField, spineOne) =
      criticalMarkedObservation (baseField, spineOne) ∧
    criticalStoppedSpineData (1 / 2) 0 (mutatedField, spineOne) =
      criticalStoppedSpineData (1 / 2) 0 (baseField, spineOne) ∧
    criticalOffSpineSibling (criticalStoppedSpineData (1 / 2) 0 (baseField, spineOne)) (0, 2) ∧
    criticalOffSpineFields (1 / 2) 0 (mutatedField, spineOne) (0, 2) ≠
      criticalOffSpineFields (1 / 2) 0 (baseField, spineOne) (0, 2) := by
  have htree : tree mutatedField = tree baseField := tree_congr mutated_count
  have hres (u : Address) : restrictActive (mutatedField u) = restrictActive (baseField u) :=
    (restrictActive_eq_restrictActive_iff _ _).mpr (mutated_activeEq u)
  have hroot : mutatedField [] = twoChildLitter := by
    simp [mutatedField, baseField]
  have hT₁ := spineTime_eq mutatedField hroot
  have hT₀ := spineTime_eq baseField rfl
  have hdata : criticalStoppedSpineData (1 / 2) 0 (mutatedField, spineOne) =
      criticalStoppedSpineData (1 / 2) 0 (baseField, spineOne) := by
    unfold criticalStoppedSpineData
    rw [hT₁, hT₀]
    simp only [hres]
  refine ⟨twoChild_unit, ?_, hdata, ?_, ?_⟩
  · have hgen (n : ℕ) : criticalGenerationRestriction n mutatedField =
        criticalGenerationRestriction n baseField := by
      funext u
      unfold criticalGenerationRestriction
      rw [htree, hres]
    show (fun n => criticalGenerationRestriction n mutatedField, spineOne) =
      (fun n => criticalGenerationRestriction n baseField, spineOne)
    simp only [hgen]
  · unfold criticalStoppedSpineData criticalOffSpineSibling
    rw [hT₀]
    simp [spineOne, baseField, twoChildLitter, restrictActive_count]
  · intro heq
    have hsib : criticalOffSpineSibling
        (criticalStoppedSpineData (1 / 2) 0 (baseField, spineOne)) (0, 2) := by
      unfold criticalStoppedSpineData criticalOffSpineSibling
      rw [hT₀]
      simp [spineOne, baseField, twoChildLitter, restrictActive_count]
    have h := congrFun heq []
    unfold criticalOffSpineFields at h
    rw [hdata, ite_eq_left hsib, ite_eq_left hsib, criticalDescendantField_apply,
      criticalDescendantField_apply] at h
    have h5 := congrArg (fun r : Reproduction => r.2 5) h
    norm_num [mutatedField, baseField, twoChildLitter, criticalSpineAddress] at h5

end BGWTest.PositiveSpinalChangeNarrow
