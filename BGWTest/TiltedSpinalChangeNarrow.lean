/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.BranchingRandomWalk.TiltedSpinalChange
import BGW.BranchingRandomWalk.CriticalDaryField
import BGW.BranchingRandomWalk.SubcriticalProgenyEstimates
import BGW.BranchingRandomWalk.CriticalBinarySpinalChange
import BGW.BranchingRandomWalk.CriticalBinaryHighBarrierBasic

/-!
# Narrow test for tilted spinal changes

Ordinary importers activate the four scoped off-spine probability instances, and the general
tilted interface is instantiated at the critical deterministic `d`-ary law (unit intensity from
the critical tilt, the affine weight assembled into `IsKilledHarmonic` , its
stopped-renewal reading) and at the subcritical law at `ρ₊` and `ρ₋` for the fixtures
`(d, λ) = (3, 1/10)` and `(2, 1/10)`.

The independent ordinary-import companion `BGWTest/TiltedSpinalChangeFixtures.lean` proves all
five harmonic clauses and positive-drift crossing at `ρ₊` for both fixtures, and instantiates a
stopped `d = 3` interface. Here the exposed tilted predicates, generation bodies, selected kernel
and good measures have concrete clients: the second part builds critical `d`-ary crossing and
strict harmonicity, recovers the binary root joint law through the marked observation, and proves
selected-kernel equality almost everywhere under the common step law. The binary stopped-law
identity stays in the probe because `criticalOriginalUpperLineMeasure` is unexposed;
`criticalTiltedStoppedDensity` is exposed and is not the obstruction.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal BGW.BranchingRandomWalk

namespace BGWTest.TiltedSpinalChangeNarrow

open BGW BGW.Probability BGW.LocallyFinite BGW.BranchingRandomWalk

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

example (ρ x : ℝ) (ω : ReproductionField) : tiltedGenerationDensity ρ x 0 ω = 1 := by
  classical
  unfold tiltedGenerationDensity tiltedVertexWeight
  simp only [List.length_eq_zero_iff]
  rw [tsum_eq_single [] (fun u hu => by simp [hu])]
  simp

example (R : Measure Reproduction) [IsProbabilityMeasure R] (n : ℕ) :
    originalGenerationMeasure R n = (fieldLaw R).trim (criticalGenerationMeasurableSpace_le n) := by
  rfl

-- Before the exit time nothing is active, so every product factor is the empty Dirac.
open scoped Classical in
example (R : Measure Reproduction) [IsProbabilityMeasure R] (s : ℕ → ℕ)
    (o : ℕ → CriticalObservedReproduction) :
    (fun kj : ℕ × ℕ => if criticalOffSpineSibling (0, s, o) kj then fieldLaw R
      else Measure.dirac criticalEmptyField) = fun _ => Measure.dirac criticalEmptyField := by
  funext kj
  simp [criticalOffSpineSibling]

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

/-- The affine weight is `IsKilledHarmonic`, by `criticalDary_laplaceLaw_killedHarmonic`. -/
private theorem criticalDary_isKilledHarmonic (d : ℕ) (hd : 2 ≤ d) :
    IsKilledHarmonic (tiltedStepLaw (sharedShiftCriticalDaryLaw d hd) (sharedShiftCriticalTilt d))
      (fun y => if 0 ≤ y then 1 + (1 - sharedShiftCriticalTilt d) * y else 0) :=
  criticalDary_laplaceLaw_killedHarmonic d hd

/-- The affine weight is the stopped renewal, by `criticalDary_stoppedRenewal_eq_affine`. -/
private theorem criticalDary_weight_eq_renewal (d : ℕ) (hd : 2 ≤ d) {y : ℝ} (hy : 0 ≤ y) :
    letI : IsProbabilityMeasure (criticalDaryStepLaw d hd) := criticalDaryStepLaw_probability d hd
    (if 0 ≤ y then 1 + (1 - sharedShiftCriticalTilt d) * y else 0) =
      (stoppedRenewal (criticalDaryStepLaw d hd) y).toReal := by
  have ha : 0 < 1 - sharedShiftCriticalTilt d :=
    sub_pos.mpr (sharedShiftCriticalTilt_lt_one (by
      rw [ENNReal.toReal_natCast]; exact_mod_cast (show 1 < d by omega)))
  have h := criticalDary_stoppedRenewal_eq_affine d hd hy
  rw [h, ENNReal.toReal_ofReal (by nlinarith), ite_eq_left hy]

/-- Generation densities and selection at the critical `d`-ary law. -/
private theorem criticalDary_generation (d : ℕ) (hd : 2 ≤ d) (x : ℝ) (n : ℕ) :
    criticalMarkedGenerationMeasure
        (tiltedMarkedFieldLaw (sharedShiftCriticalDaryLaw d hd) (sharedShiftCriticalTilt d)
          (criticalDary_unit d hd) x) n =
      (originalGenerationMeasure (sharedShiftCriticalDaryLaw d hd) n).withDensity
        (tiltedGenerationDensity (sharedShiftCriticalTilt d) x n) :=
  tiltedMarkedFieldLaw_generation_withDensity _ _ _ x n

/-- The selected root displacement has the critical `d`-ary step law. -/
private theorem criticalDary_rootDisplacement (d : ℕ) (hd : 2 ≤ d) :
    (tiltedMarkedFieldLaw (sharedShiftCriticalDaryLaw d hd) (sharedShiftCriticalTilt d)
        (criticalDary_unit d hd) 0).map criticalRootMarkedDisplacement =
      criticalDaryStepLaw d hd :=
  tiltedMarkedFieldLaw_rootMarkedDisplacement _ _ _

/-- The selected-increment kernel factors the root joint law at the critical `d`-ary law. -/
private theorem criticalDary_jointLaw (d : ℕ) (hd : 2 ≤ d) :
    (tiltedMarkedFieldLaw (sharedShiftCriticalDaryLaw d hd) (sharedShiftCriticalTilt d)
        (criticalDary_unit d hd) 0).map (fun m =>
      (criticalRootMarkedDisplacement m, criticalRootLitterMark m)) =
    (criticalDaryStepLaw d hd).bind (fun z =>
      ((selectedIncrementSiblingKernel (sharedShiftCriticalDaryLaw d hd)
        (sharedShiftCriticalTilt d) (criticalDary_unit d hd) z).map (fun mark => (z, mark)))) :=
  selectedIncrementSiblingKernel_jointLaw _ _ _

/-- Marked positions form the critical `d`-ary walk. -/
private theorem criticalDary_positions (d : ℕ) (hd : 2 ≤ d) (x : ℝ) :
    letI : IsProbabilityMeasure (criticalDaryStepLaw d hd) := criticalDaryStepLaw_probability d hd
    (tiltedMarkedFieldLaw (sharedShiftCriticalDaryLaw d hd) (sharedShiftCriticalTilt d)
        (criticalDary_unit d hd) x).map (fun m n => criticalMarkedPosition x m n) =
      (Measure.infinitePi fun _ : ℕ => criticalDaryStepLaw d hd).map (walkPositions x) :=
  tiltedMarkedFieldLaw_map_markedPosition _ _ _ x

-- Spine selection identifies the observation law of any law with the same selection masses.
example (d : ℕ) (hd : 2 ≤ d) (x : ℝ) :
    (tiltedMarkedFieldLaw (sharedShiftCriticalDaryLaw d hd) (sharedShiftCriticalTilt d)
        (criticalDary_unit d hd) x).map criticalMarkedObservation =
      (tiltedMarkedFieldLaw (sharedShiftCriticalDaryLaw d hd) (sharedShiftCriticalTilt d)
        (criticalDary_unit d hd) x).map criticalMarkedObservation :=
  tiltedMarkedFieldLaw_map_observation_eq _ _ _ x _
    (tiltedMarkedFieldLaw_generation_spine_selection _ _ _ x)

example (d : ℕ) (hd : 2 ≤ d) (x : ℝ) :
    ∀ᵐ m ∂tiltedMarkedFieldLaw (sharedShiftCriticalDaryLaw d hd) (sharedShiftCriticalTilt d)
      (criticalDary_unit d hd) x, criticalIsMarkedRay m :=
  ae_tiltedMarkedRay _ _ _ x

/-! ## Subcritical deterministic `d`-ary law at `ρ₊` and `ρ₋` -/

private theorem narrow_hd3 : 2 ≤ 3 := by norm_num

private theorem narrow_hd2 : 2 ≤ 2 := le_rfl

private theorem narrow_hlam : (0 : ℝ) < 1 / 10 := by norm_num

private theorem narrow_hsub3 : (1 : ℝ) / 10 < sharedShiftCriticalRate ((3 : ℕ) : ℝ≥0∞) := by
  have hs : Real.sqrt 6 < 49 / 20 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hr : sharedShiftCriticalRate ((3 : ℕ) : ℝ≥0∞) = 5 - 2 * Real.sqrt 6 := by
    unfold sharedShiftCriticalRate
    rw [ENNReal.toReal_natCast]
    norm_num
  rw [hr]
  linarith

private theorem narrow_hsub2 : (1 : ℝ) / 10 < sharedShiftCriticalRate ((2 : ℕ) : ℝ≥0∞) := by
  have hs : Real.sqrt 2 < 29 / 20 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hr : sharedShiftCriticalRate ((2 : ℕ) : ℝ≥0∞) = 3 - 2 * Real.sqrt 2 := by
    unfold sharedShiftCriticalRate
    rw [ENNReal.toReal_natCast]
    norm_num
  rw [hr]
  linarith

/-- Unit intensity at `ρ₊`, from `exponentialIntensity_sharedShiftLaw_rhoPlus`. -/
private theorem subcritical_unit_rhoPlus {d : ℕ} (hd : 2 ≤ d) {lam : ℝ} (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) :
    exponentialIntensity (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)
      (sharedShiftRhoPlus d lam) = 1 := by
  have hle : lam ≤ sharedShiftCriticalRate (offspringMean (Measure.dirac d)) := by
    rw [narrow_mean]
    exact hsub.le
  simpa only [sharedShiftSubcriticalDaryLaw, narrow_mean] using
    exponentialIntensity_sharedShiftLaw_rhoPlus (Measure.dirac d) (narrow_one_lt_mean hd) hlam hle

/-- Unit intensity at `ρ₋`, from the logarithmic intensity and `sharedShiftPsi_rhoMinus`. -/
private theorem subcritical_unit_rhoMinus {d : ℕ} (hd : 2 ≤ d) {lam : ℝ} (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) :
    exponentialIntensity (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)
      (sharedShiftRhoMinus d lam) = 1 := by
  have hdR : 1 < ((d : ℕ) : ℝ≥0∞).toReal := by
    rw [ENNReal.toReal_natCast]
    exact_mod_cast (show 1 < d by omega)
  have h1 := sharedShiftRhoMinus_pos hdR hlam hsub
  have h2 := sharedShiftRhoMinus_lt_sharedShiftRhoPlus hdR hlam hsub
  have h3 := sharedShiftRhoPlus_lt_one hdR hlam hsub.le
  have ht : -lam < sharedShiftRhoMinus d lam ∧ sharedShiftRhoMinus d lam < 1 := by
    constructor <;> linarith
  have hm0 : 0 < offspringMean (Measure.dirac d) := by
    rw [narrow_mean]
    exact_mod_cast (show 0 < d by omega)
  have hmfin : offspringMean (Measure.dirac d) ≠ ⊤ := by
    rw [narrow_mean]
    exact ENNReal.natCast_ne_top d
  have h := exponentialIntensity_sharedShiftLaw_exp_eq_exp_psi (Measure.dirac d) hlam hm0 hmfin ht
  rw [narrow_mean, sharedShiftPsi_rhoMinus hdR hlam hsub, Real.exp_zero, ENNReal.ofReal_one] at h
  exact h

private theorem narrow_rhoPlus3 : sharedShiftRhoPlus ((3 : ℕ) : ℝ≥0∞) (1 / 10) = 1 / 2 := by
  have hdisc : ((1 : ℝ) / 10) ^ 2 - 2 * (1 / 10) * (2 * ((3 : ℕ) : ℝ≥0∞).toReal - 1) + 1 =
      (1 / 10) ^ 2 := by
    rw [ENNReal.toReal_natCast]
    norm_num
  unfold sharedShiftRhoPlus
  rw [hdisc, Real.sqrt_sq (by norm_num)]
  norm_num

-- At the `(3, 1/10)` fixture, `ρ₊ = 1/2` has unit intensity.
example : exponentialIntensity
    (sharedShiftSubcriticalDaryLaw 3 narrow_hd3 (1 / 10) narrow_hlam narrow_hsub3) (1 / 2) = 1 := by
  rw [← narrow_rhoPlus3]
  exact subcritical_unit_rhoPlus narrow_hd3 narrow_hlam narrow_hsub3

-- Generation densities at `ρ₊` for the `(3, 1/10)` and `(2, 1/10)` fixtures.
example (x : ℝ) (n : ℕ) :
    criticalMarkedGenerationMeasure
        (tiltedMarkedFieldLaw
          (sharedShiftSubcriticalDaryLaw 3 narrow_hd3 (1 / 10) narrow_hlam narrow_hsub3)
          (sharedShiftRhoPlus ((3 : ℕ) : ℝ≥0∞) (1 / 10))
          (subcritical_unit_rhoPlus narrow_hd3 narrow_hlam narrow_hsub3) x) n =
      (originalGenerationMeasure
          (sharedShiftSubcriticalDaryLaw 3 narrow_hd3 (1 / 10) narrow_hlam narrow_hsub3)
          n).withDensity
        (tiltedGenerationDensity (sharedShiftRhoPlus ((3 : ℕ) : ℝ≥0∞) (1 / 10)) x n) :=
  tiltedMarkedFieldLaw_generation_withDensity _ _ _ x n

example (x : ℝ) (n : ℕ) :
    criticalMarkedGenerationMeasure
        (tiltedMarkedFieldLaw
          (sharedShiftSubcriticalDaryLaw 2 narrow_hd2 (1 / 10) narrow_hlam narrow_hsub2)
          (sharedShiftRhoPlus ((2 : ℕ) : ℝ≥0∞) (1 / 10))
          (subcritical_unit_rhoPlus narrow_hd2 narrow_hlam narrow_hsub2) x) n =
      (originalGenerationMeasure
          (sharedShiftSubcriticalDaryLaw 2 narrow_hd2 (1 / 10) narrow_hlam narrow_hsub2)
          n).withDensity
        (tiltedGenerationDensity (sharedShiftRhoPlus ((2 : ℕ) : ℝ≥0∞) (1 / 10)) x n) :=
  tiltedMarkedFieldLaw_generation_withDensity _ _ _ x n

-- At `ρ₋`, only the generation clauses are exercised.
example (x : ℝ) (n : ℕ) :
    criticalMarkedGenerationMeasure
        (tiltedMarkedFieldLaw
          (sharedShiftSubcriticalDaryLaw 3 narrow_hd3 (1 / 10) narrow_hlam narrow_hsub3)
          (sharedShiftRhoMinus ((3 : ℕ) : ℝ≥0∞) (1 / 10))
          (subcritical_unit_rhoMinus narrow_hd3 narrow_hlam narrow_hsub3) x) n =
      (originalGenerationMeasure
          (sharedShiftSubcriticalDaryLaw 3 narrow_hd3 (1 / 10) narrow_hlam narrow_hsub3)
          n).withDensity
        (tiltedGenerationDensity (sharedShiftRhoMinus ((3 : ℕ) : ℝ≥0∞) (1 / 10)) x n) :=
  tiltedMarkedFieldLaw_generation_withDensity _ _ _ x n

example (x : ℝ) (n : ℕ) (u : Address) (A : Set ReproductionField)
    (hA : MeasurableSet[criticalGenerationMeasurableSpace n] A) :
    tiltedMarkedFieldLaw
        (sharedShiftSubcriticalDaryLaw 2 narrow_hd2 (1 / 10) narrow_hlam narrow_hsub2)
        (sharedShiftRhoMinus ((2 : ℕ) : ℝ≥0∞) (1 / 10))
        (subcritical_unit_rhoMinus narrow_hd2 narrow_hlam narrow_hsub2) x
        {m | m.1 ∈ A ∧ criticalSpineAddress m.2 n = u} =
      ∫⁻ ω in A, tiltedVertexWeight (sharedShiftRhoMinus ((2 : ℕ) : ℝ≥0∞) (1 / 10)) x n ω u
        ∂fieldLaw (sharedShiftSubcriticalDaryLaw 2 narrow_hd2 (1 / 10) narrow_hlam narrow_hsub2) :=
  tiltedMarkedFieldLaw_generation_spine_selection _ _ _ x n u A hA

-- The renewal bridge at `ρ₊`: the Feller weight is positive and is the stopped renewal.
example {x : ℝ} (hx : 0 ≤ x) : 0 < subcriticalDaryRenewalFunction 3 (1 / 10) x :=
  subcriticalDaryRenewalFunction_pos 3 narrow_hd3 (1 / 10) narrow_hlam narrow_hsub3 hx

example {x : ℝ} (hx : 0 ≤ x) :=
  stoppedRenewal_sharedShiftSubcriticalDaryLaw_eq 3 narrow_hd3 (1 / 10) narrow_hlam
    narrow_hsub3 hx

end BGWTest.TiltedSpinalChangeNarrow

/-! # Body-dependent checks -/

namespace BGWTest.TiltedSpinalChangeNarrowBodies

open BGW BGW.Probability BGW.LocallyFinite BGW.BranchingRandomWalk
open BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAux

private theorem narrow_mean (d : ℕ) : offspringMean (Measure.dirac d) = (d : ℝ≥0∞) := by
  simp [offspringMean]

private theorem narrow_one_lt_mean {d : ℕ} (hd : 2 ≤ d) :
    1 < (offspringMean (Measure.dirac d)).toReal := by
  rw [narrow_mean, ENNReal.toReal_natCast]
  exact_mod_cast (show 1 < d by omega)

private theorem criticalDary_unit (d : ℕ) (hd : 2 ≤ d) :
    exponentialIntensity (sharedShiftCriticalDaryLaw d hd) (sharedShiftCriticalTilt d) = 1 := by
  simpa only [sharedShiftCriticalDaryLaw, narrow_mean] using
    exponentialIntensity_sharedShiftLaw_criticalTilt (Measure.dirac d) (narrow_one_lt_mean hd)

/-! ## Laplace symmetry and crossing -/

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

/-- Transformed crossing at the critical `d`-ary law: Laplace symmetry and
`critical_firstNegative_ne_top_ae`. -/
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
        (fun z => -z))
      (fun y => if 0 ≤ y then 1 + (1 - sharedShiftCriticalTilt d) * y else 0) :=
  criticalDaryStepLaw_strictlyKilledHarmonic_reflected d hd

/-! ## The crossing-conditioned interface at the critical `d`-ary law -/

example (d : ℕ) (hd : 2 ≤ d) {L x : ℝ} (hxL : x ≤ L) :=
  tiltedMarkedFieldLaw_offSpine_independence _ _ (criticalDary_unit d hd)
    (criticalDary_crossing d hd) hxL

example (d : ℕ) (hd : 2 ≤ d) {L x : ℝ} (hxL : x ≤ L) :=
  tiltedMarkedFieldLaw_stoppedOffSpine_independence _ _ (criticalDary_unit d hd)
    (criticalDary_crossing d hd) hxL

example (d : ℕ) (hd : 2 ≤ d) {L x : ℝ} (hxL : x ≤ L) :=
  tiltedMarkedFieldLaw_stopped_withDensity _ _ (criticalDary_unit d hd)
    (criticalDary_crossing d hd) hxL

example (d : ℕ) (hd : 2 ≤ d) {L x : ℝ} (hxL : x ≤ L) :=
  tiltedMarkedFieldLaw_stopped_spine_selection _ _ (criticalDary_unit d hd)
    (criticalDary_crossing d hd) hxL

example (d : ℕ) (hd : 2 ≤ d) {L x : ℝ} (hxL : x ≤ L) :=
  ae_tiltedMarkedFieldLaw_firstUpperExit _ _ (criticalDary_unit d hd)
    (criticalDary_crossing d hd) hxL

/-- Strict selection; at `a > 0` the root mass is `h a / h a = 1`. -/
example (d : ℕ) (hd : 2 ≤ d) (a : ℝ) (ha : 0 < a) :
    ∃ Q : Measure CriticalMarkedField, IsProbabilityMeasure Q ∧
      Q {m | m.1 ∈ Set.univ ∧ criticalSpineAddress m.2 0 = []} = 1 := by
  obtain ⟨Q, hQ, hsel⟩ := exists_strictUpperMarkedFieldLaw _ _ (criticalDary_unit d hd) _
    (criticalDary_strict d hd) a ha
  refine ⟨Q, hQ, ?_⟩
  have h1 : 0 < 1 - sharedShiftCriticalTilt d :=
    sub_pos.mpr (sharedShiftCriticalTilt_lt_one (by
      rw [ENNReal.toReal_natCast]; exact_mod_cast (show 1 < d by omega)))
  have hpos : 0 < 1 + (1 - sharedShiftCriticalTilt d) * a := by nlinarith
  rw [hsel 0 [] Set.univ (@MeasurableSet.univ _ (criticalGenerationMeasurableSpace 0)),
    Measure.restrict_univ]
  simp [tiltedVertexWeight, ha, ha.le, hpos.ne']

/-! ## Binary recovery at `d = 2` -/

private theorem binary_unit :
    exponentialIntensity sharedShiftCriticalBinaryLaw criticalBinaryTilt = 1 := by
  have hm : 1 < (offspringMean (Measure.dirac (2 : ℕ))).toReal := by simp [offspringMean]
  simpa [sharedShiftCriticalBinaryLaw, offspringMean, criticalBinaryTilt] using
    exponentialIntensity_sharedShiftLaw_criticalTilt (Measure.dirac 2) hm

private local instance narrowAddressMeasurableSpace : MeasurableSpace Address := ⊤

private def observedRootLitter (o :
    ((n : ℕ) → Address → CriticalObservedReproduction) × (ℕ → ℕ)) : Reproduction × ℕ :=
  (Sum.elim id (fun _ : Unit => (0, fun _ : ℕ => (0 : ℝ))) (o.1 1 []), o.2 0)

private theorem measurable_observedRootLitter : Measurable observedRootLitter := by
  have hobs : Measurable (fun o : ((n : ℕ) → Address → CriticalObservedReproduction) ×
      (ℕ → ℕ) => o.1 1 []) :=
    (measurable_pi_apply []).comp ((measurable_pi_apply 1).comp measurable_fst)
  exact ((Measurable.sumElim measurable_id measurable_const).comp hobs).prodMk
    ((measurable_pi_apply 0).comp measurable_snd)

private def observedRootJoint (o :
    ((n : ℕ) → Address → CriticalObservedReproduction) × (ℕ → ℕ)) :
    ℝ × (Reproduction × ℕ) :=
  let r := observedRootLitter o
  (r.1.2 (o.2 0 - 1), r)

private theorem measurable_observedRootJoint : Measurable observedRootJoint := by
  have heval : Measurable (fun p : (ℕ → ℝ) × ℕ => p.1 p.2) :=
    measurable_from_prod_countable_left fun j => measurable_pi_apply j
  have hpair : Measurable (fun o : ((n : ℕ) → Address → CriticalObservedReproduction) ×
      (ℕ → ℕ) => ((observedRootLitter o).1.2, o.2 0 - 1)) :=
    (measurable_snd.comp (measurable_fst.comp measurable_observedRootLitter)).prodMk
      (((measurable_pi_apply 0).comp measurable_snd).sub_const 1)
  exact (heval.comp hpair).prodMk measurable_observedRootLitter

private theorem observedRootJoint_of_ray {m : CriticalMarkedField} (hm : criticalIsMarkedRay m) :
    observedRootJoint (criticalMarkedObservation m) =
      (criticalRootMarkedDisplacement m, criticalRootLitterMark m) := by
  have hj : 1 ≤ m.2 0 ∧ m.2 0 ≤ (m.1 []).1 := by
    have h : Present (tree m.1) [m.2 0] := by
      simpa only [criticalSpineAddress, List.nil_append] using hm 1
    rw [present_cons] at h
    refine ⟨h.1, ?_⟩
    simpa only [degree_tree, Nat.cast_le] using h.2.1
  have hpos : criticalRootMarkedDisplacement m = (m.1 []).2 (m.2 0 - 1) := by
    simp [criticalRootMarkedDisplacement, criticalMarkedPosition, criticalSpineAddress,
      position_cons]
  have hroot : criticalGenerationRestriction 1 m.1 [] = Sum.inl (restrictActive (m.1 [])) := by
    simp [criticalGenerationRestriction]
  simp only [observedRootJoint, observedRootLitter, criticalMarkedObservation, hroot,
    Sum.elim_inl, criticalRootLitterMark]
  dsimp only [id_eq]
  rw [hpos, restrictActive_displacement, ite_eq_left (by omega)]

private theorem binary_rootJoint :
    (tiltedMarkedFieldLaw sharedShiftCriticalBinaryLaw criticalBinaryTilt binary_unit 0).map
        (fun m => (criticalRootMarkedDisplacement m, criticalRootLitterMark m)) =
      (criticalMarkedTiltedFieldLaw 0).map
        (fun m => (criticalRootMarkedDisplacement m, criticalRootLitterMark m)) := by
  let G := tiltedMarkedFieldLaw sharedShiftCriticalBinaryLaw criticalBinaryTilt binary_unit 0
  let C := criticalMarkedTiltedFieldLaw 0
  have hG : (fun m : CriticalMarkedField =>
      (criticalRootMarkedDisplacement m, criticalRootLitterMark m)) =ᵐ[G]
      observedRootJoint ∘ criticalMarkedObservation := by
    filter_upwards [ae_tiltedMarkedRay _ _ binary_unit 0] with m hm
    exact (observedRootJoint_of_ray hm).symm
  have hC : (fun m : CriticalMarkedField =>
      (criticalRootMarkedDisplacement m, criticalRootLitterMark m)) =ᵐ[C]
      observedRootJoint ∘ criticalMarkedObservation := by
    filter_upwards [ae_criticalIsMarkedRay_tilted 0] with m hm
    exact (observedRootJoint_of_ray hm).symm
  calc
    G.map (fun m => (criticalRootMarkedDisplacement m, criticalRootLitterMark m)) =
        G.map (observedRootJoint ∘ criticalMarkedObservation) := Measure.map_congr hG
    _ = (G.map criticalMarkedObservation).map observedRootJoint :=
      (Measure.map_map measurable_observedRootJoint measurable_criticalMarkedObservation).symm
    _ = (C.map criticalMarkedObservation).map observedRootJoint := by
      rw [show G.map criticalMarkedObservation = C.map criticalMarkedObservation from
        (tiltedMarkedFieldLaw_map_observation_eq _ _ binary_unit 0 C
          (fun n u A hA =>
            criticalMarkedTiltedFieldLaw_generation_spine_selection 0 n u A hA)).symm]
    _ = C.map (observedRootJoint ∘ criticalMarkedObservation) :=
      Measure.map_map measurable_observedRootJoint measurable_criticalMarkedObservation
    _ = C.map (fun m => (criticalRootMarkedDisplacement m, criticalRootLitterMark m)) :=
      (Measure.map_congr hC).symm

/-- Observation recovery: the two chosen laws agree after `map criticalMarkedObservation`. -/
private theorem binary_observation (x : ℝ) :
    (tiltedMarkedFieldLaw sharedShiftCriticalBinaryLaw criticalBinaryTilt binary_unit x).map
        criticalMarkedObservation =
      (criticalMarkedTiltedFieldLaw x).map criticalMarkedObservation :=
  (tiltedMarkedFieldLaw_map_observation_eq _ _ binary_unit x (criticalMarkedTiltedFieldLaw x)
    (fun n u A hA => criticalMarkedTiltedFieldLaw_generation_spine_selection x n u A hA)).symm

/-- Position-law and root-displacement recovery. -/
example (x : ℝ) :
    (tiltedMarkedFieldLaw sharedShiftCriticalBinaryLaw criticalBinaryTilt binary_unit x).map
        (fun m n => criticalMarkedPosition x m n) =
      (criticalMarkedTiltedFieldLaw x).map (fun m n => criticalMarkedPosition x m n) :=
  (tiltedMarkedFieldLaw_map_markedPosition _ _ binary_unit x).trans
    (criticalMarkedTiltedFieldLaw_map_markedPosition x).symm

example :
    (tiltedMarkedFieldLaw sharedShiftCriticalBinaryLaw criticalBinaryTilt binary_unit 0).map
        criticalRootMarkedDisplacement =
      (criticalMarkedTiltedFieldLaw 0).map criticalRootMarkedDisplacement :=
  (tiltedMarkedFieldLaw_rootMarkedDisplacement _ _ binary_unit).trans
    criticalMarkedTiltedFieldLaw_rootMarkedDisplacement.symm

/-- The binary crossing premise is recovered from the unconditional crossing. -/
example (x L : ℝ) (hxL : x ≤ L) :
    ∀ᵐ m ∂criticalMarkedTiltedFieldLaw x, ∃ n : ℕ, L < criticalMarkedPosition x m n :=
  ae_criticalMarkedTiltedFieldLaw_crossing hxL

/-- The binary instance of the transformed crossing premise. -/
private theorem binary_crossing :
    TiltedWalkCrossing sharedShiftCriticalBinaryLaw criticalBinaryTilt binary_unit := by
  unfold TiltedWalkCrossing WalkCrossesAbove
  intro x L hxL
  have hstep : criticalDaryStepLaw 2 (by omega) = criticalBinaryStepLaw := by
    simp only [criticalDaryStepLaw, criticalBinaryStepLaw, sharedShiftCriticalDaryLaw_two]
    norm_num only [Nat.cast_ofNat]
  let _ : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
  have hsym : criticalBinaryStepLaw.map (fun z => -z) = criticalBinaryStepLaw := by
    rw [← hstep, criticalDaryStepLaw_eq_laplaceLaw]
    exact laplaceLaw_map_neg _
  have hneg : ∀ y : ℝ, 0 ≤ y → ∀ᵐ η ∂Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw),
      firstNegative (walkPositions y η) ≠ ⊤ := by
    intro y hy
    have h := criticalDary_firstNegative 2 (by omega) hy
    simp only [hstep] at h
    exact h
  exact crossing_of_symm criticalBinaryStepLaw hsym hneg hxL

private theorem measurable_spineAddress (n : ℕ) :
    Measurable (fun s => criticalSpineAddress s n) := by
  induction n with
  | zero => simp [criticalSpineAddress]
  | succ n ih =>
      have happ : Measurable (fun p : Address × ℕ => p.1 ++ [p.2]) := measurable_of_countable _
      simpa only [criticalSpineAddress, Function.comp_def] using
        happ.comp (ih.prodMk (measurable_pi_apply n))

private theorem binary_step :
    tiltedStepLaw sharedShiftCriticalBinaryLaw criticalBinaryTilt = criticalBinaryStepLaw := by
  change tiltedStepLaw sharedShiftCriticalBinaryLaw
    (sharedShiftCriticalTilt ((2 : ℕ) : ℝ≥0∞)) = criticalBinaryStepLaw
  have hstep : criticalDaryStepLaw 2 (by omega) = criticalBinaryStepLaw := by
    simp only [criticalDaryStepLaw, criticalBinaryStepLaw, sharedShiftCriticalDaryLaw_two]
    norm_num only [Nat.cast_ofNat]
  simpa only [criticalDaryStepLaw, sharedShiftCriticalDaryLaw_two] using hstep

/-- Selected-kernel recovery under the common binary step law, via the root joint law. -/
example : (fun z => selectedIncrementSiblingKernel sharedShiftCriticalBinaryLaw
      criticalBinaryTilt binary_unit z) =ᵐ[criticalBinaryStepLaw]
    criticalSelectedIncrementSiblingKernel := by
  let G := tiltedMarkedFieldLaw sharedShiftCriticalBinaryLaw criticalBinaryTilt binary_unit 0
  let C := criticalMarkedTiltedFieldLaw 0
  let κ := criticalSelectedIncrementSiblingKernel
  let _ : IsProbabilityMeasure G := tiltedMarkedFieldLaw_probability _ _ binary_unit 0
  let _ : IsProbabilityMeasure C := criticalMarkedTiltedFieldLaw_probability 0
  let _ : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
  let _ : IsMarkovKernel κ := by dsimp [κ, criticalSelectedIncrementSiblingKernel]; infer_instance
  have hX : AEMeasurable criticalRootMarkedDisplacement G := by
    unfold criticalRootMarkedDisplacement criticalMarkedPosition
    have hpa : Measurable (fun p : ReproductionField × Address => position 0 p.1 p.2) :=
      measurable_from_prod_countable_left fun u => measurable_position 0 u
    exact (hpa.comp (measurable_fst.prodMk
      ((measurable_spineAddress 1).comp measurable_snd))).aemeasurable
  have hY : AEMeasurable criticalRootLitterMark G :=
    ((measurable_restrictActive.comp ((measurable_pi_apply []).comp
      measurable_fst)).prodMk ((measurable_pi_apply 0).comp measurable_snd)).aemeasurable
  have hmarg : G.map criticalRootMarkedDisplacement = criticalBinaryStepLaw := by
    dsimp [G]
    rw [tiltedMarkedFieldLaw_rootMarkedDisplacement _ _ binary_unit, binary_step]
  have hXC : AEMeasurable criticalRootMarkedDisplacement C := by
    unfold criticalRootMarkedDisplacement criticalMarkedPosition
    have hpa : Measurable (fun p : ReproductionField × Address => position 0 p.1 p.2) :=
      measurable_from_prod_countable_left fun u => measurable_position 0 u
    exact (hpa.comp (measurable_fst.prodMk
      ((measurable_spineAddress 1).comp measurable_snd))).aemeasurable
  have hYC : AEMeasurable criticalRootLitterMark C :=
    ((measurable_restrictActive.comp ((measurable_pi_apply []).comp
      measurable_fst)).prodMk ((measurable_pi_apply 0).comp measurable_snd)).aemeasurable
  have hjoint : G.map (fun m =>
      (criticalRootMarkedDisplacement m, criticalRootLitterMark m)) = G.map
        criticalRootMarkedDisplacement ⊗ₘ κ := by
    calc
      G.map (fun m => (criticalRootMarkedDisplacement m, criticalRootLitterMark m)) =
          C.map (fun m => (criticalRootMarkedDisplacement m, criticalRootLitterMark m)) :=
        binary_rootJoint
      _ = C.map criticalRootMarkedDisplacement ⊗ₘ κ :=
        (compProd_map_condDistrib hXC hYC).symm
      _ = G.map criticalRootMarkedDisplacement ⊗ₘ κ := by
        rw [criticalMarkedTiltedFieldLaw_rootMarkedDisplacement, hmarg]
  have hae : ProbabilityTheory.condDistrib criticalRootLitterMark
      criticalRootMarkedDisplacement G =ᵐ[G.map criticalRootMarkedDisplacement] κ :=
    ProbabilityTheory.condDistrib_ae_eq_of_measure_eq_compProd hX hY hjoint
  rw [hmarg] at hae
  change ProbabilityTheory.condDistrib criticalRootLitterMark criticalRootMarkedDisplacement G
    =ᵐ[criticalBinaryStepLaw] κ
  exact hae

/-! ## The four good measures at `ρ = criticalBinaryTilt` -/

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

end BGWTest.TiltedSpinalChangeNarrowBodies
