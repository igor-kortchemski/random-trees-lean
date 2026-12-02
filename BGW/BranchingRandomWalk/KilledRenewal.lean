/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.ExponentialMoments
public import BGW.BranchingRandomWalk.Killed
public import BGW.Probability.RealWalk
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Measure.WithDensity
import BGW.Probability.ExponentialResidual

/-!
# Tilted step laws and stopped renewal for a killed branching random walk

The exponential tilt of the one-generation displacement intensity defines the step law of the
auxiliary real walk. This module proves the critical and subcritical root formulas, records the
strict killing and weak-return stopping conventions, and computes the critical step density.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

/-! ## Exponentially weighted intensity and its normalized law -/

/-- The one-generation displacement intensity weighted by `exp (t * y)`, with the exponential
converted to `ℝ≥0∞` through `ENNReal.ofReal`. -/
def weightedIntensity (L : Measure Reproduction) [IsProbabilityMeasure L]
    (t : ℝ) : Measure ℝ :=
  (intensity L).withDensity (fun y => ENNReal.ofReal (Real.exp (t * y)))

/-- The total exponentially weighted intensity is exactly the existing exponential intensity.
-/
@[simp]
theorem weightedIntensity_univ (L : Measure Reproduction) [IsProbabilityMeasure L]
    (t : ℝ) :
    weightedIntensity L t Set.univ = exponentialIntensity L t := by
  rw [weightedIntensity, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    exponentialIntensity]

/-- The exponentially weighted displacement intensity normalized by its total mass. This raw
construction is zero at zero or infinite mass and is a probability law under the guarded theorem
below. -/
def tiltedStepLaw (L : Measure Reproduction) [IsProbabilityMeasure L]
    (t : ℝ) : Measure ℝ :=
  (exponentialIntensity L t)⁻¹ • weightedIntensity L t

/-- Positive finite exponential intensity makes the tilted displacement law a probability
measure. The theorem returns an instance value without installing a global instance on
`Measure ℝ`. -/
theorem isProbabilityMeasure_tiltedStepLaw (L : Measure Reproduction)
    [IsProbabilityMeasure L] (t : ℝ)
    (hm0 : 0 < exponentialIntensity L t) (hmfin : exponentialIntensity L t ≠ ⊤) :
    IsProbabilityMeasure (tiltedStepLaw L t) := by
  refine ⟨?_⟩
  change (exponentialIntensity L t)⁻¹ * weightedIntensity L t Set.univ = 1
  rw [weightedIntensity_univ]
  exact ENNReal.inv_mul_cancel hm0.ne' hmfin

/-- Unit exponential intensity makes the tilted displacement law a probability measure. -/
theorem isProbabilityMeasure_tiltedStepLaw_of_eq_one (L : Measure Reproduction)
    [IsProbabilityMeasure L] {t : ℝ} (ht : exponentialIntensity L t = 1) :
    IsProbabilityMeasure (tiltedStepLaw L t) := by
  apply isProbabilityMeasure_tiltedStepLaw L t
  · rw [ht]
    exact zero_lt_one
  · rw [ht]
    exact ENNReal.one_ne_top

/-- Integration against the tilted step law is inverse exponential intensity times the sum of the
exponentially weighted observable over all active children. No independence between active
children is assumed. -/
theorem lintegral_tiltedStepLaw (L : Measure Reproduction) [IsProbabilityMeasure L]
    (t : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ y, g y ∂tiltedStepLaw L t) =
      (exponentialIntensity L t)⁻¹ *
        ∫⁻ r, ∑ i : Fin r.1,
          ENNReal.ofReal (Real.exp (t * r.2 i)) * g (r.2 i) ∂L := by
  rw [tiltedStepLaw, lintegral_smul_measure, smul_eq_mul, weightedIntensity,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hg]
  simp only [Pi.mul_apply]
  rw [lintegral_intensity L (by fun_prop)]

/-- At unit exponential intensity, normalization disappears and the tilted law is the weighted
intensity itself. -/
theorem tiltedStepLaw_of_exponentialIntensity_eq_one (L : Measure Reproduction)
    [IsProbabilityMeasure L] {t : ℝ} (ht : exponentialIntensity L t = 1) :
    tiltedStepLaw L t = weightedIntensity L t := by
  simp [tiltedStepLaw, ht]

/-! ## Critical and subcritical roots for the shared-shift reproduction -/

/-- The critical sibling-clock rate `2d - 1 - 2√(d(d-1))` for extended offspring mean `d`.
Here `d.toReal` sends `⊤` to zero and `Real.sqrt` is zero on negative inputs. Its probabilistic
domain is `1 < d.toReal`, which already excludes `d = ⊤`. -/
def sharedShiftCriticalRate (d : ℝ≥0∞) : ℝ :=
  2 * d.toReal - 1 - 2 * Real.sqrt (d.toReal * (d.toReal - 1))

/-- The critical exponential tilt `1 + √(d(d-1)) - d`, unconditionally equal to
`(1 - sharedShiftCriticalRate d) / 2`. Here `d.toReal` sends `⊤` to zero and `Real.sqrt` is zero
on negative inputs; the probabilistic domain is `1 < d.toReal`. -/
def sharedShiftCriticalTilt (d : ℝ≥0∞) : ℝ :=
  1 + Real.sqrt (d.toReal * (d.toReal - 1)) - d.toReal

/-- The root `(1 - λ + √Δ) / 2`, where `Δ = λ² - 2λ(2d - 1) + 1`. On the domain
`1 < d.toReal` and `0 < λ ≤ sharedShiftCriticalRate d`, this is the larger quadratic root;
at the critical rate the two roots coincide. Here `d.toReal` sends `⊤` to zero and `Real.sqrt`
is zero on negative inputs. -/
def sharedShiftRhoPlus (d : ℝ≥0∞) (lam : ℝ) : ℝ :=
  (1 - lam + Real.sqrt (lam ^ 2 - 2 * lam * (2 * d.toReal - 1) + 1)) / 2

/-- The critical tilt equals half the difference between one and the critical rate. -/
theorem sharedShiftCriticalTilt_eq (d : ℝ≥0∞) :
    sharedShiftCriticalTilt d = (1 - sharedShiftCriticalRate d) / 2 := by
  unfold sharedShiftCriticalTilt sharedShiftCriticalRate
  ring

/-- At the critical rate, the larger root equals the critical tilt. -/
theorem sharedShiftRhoPlus_criticalRate {d : ℝ≥0∞} (hd : 1 < d.toReal) :
    sharedShiftRhoPlus d (sharedShiftCriticalRate d) = sharedShiftCriticalTilt d := by
  let a := d.toReal
  let s := Real.sqrt (a * (a - 1))
  have ha : 1 < a := hd
  have hs_sq : s ^ 2 = a * (a - 1) := by
    dsimp [s]
    rw [Real.sq_sqrt]
    nlinarith
  have hdisc : (2 * a - 1 - 2 * s) ^ 2 -
      2 * (2 * a - 1 - 2 * s) * (2 * a - 1) + 1 = 0 := by
    nlinarith [hs_sq]
  simp only [sharedShiftRhoPlus, sharedShiftCriticalRate, sharedShiftCriticalTilt]
  change (1 - (2 * a - 1 - 2 * s) +
    Real.sqrt ((2 * a - 1 - 2 * s) ^ 2 -
      2 * (2 * a - 1 - 2 * s) * (2 * a - 1) + 1)) / 2 = 1 + s - a
  rw [hdisc]
  simp
  ring

/-- On the supercritical-mean domain, the critical sibling-clock rate is strictly positive. -/
theorem sharedShiftCriticalRate_pos {d : ℝ≥0∞} (hd : 1 < d.toReal) :
    0 < sharedShiftCriticalRate d := by
  let a := d.toReal
  let s := Real.sqrt (a * (a - 1))
  have ha : 1 < a := hd
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = a * (a - 1) := by
    dsimp [s]
    rw [Real.sq_sqrt]
    nlinarith
  change 0 < 2 * a - 1 - 2 * s
  by_contra h
  have hle : 2 * a - 1 ≤ 2 * s := by linarith
  have hprod : 0 ≤ (2 * s - (2 * a - 1)) * (2 * s + (2 * a - 1)) :=
    mul_nonneg (by linarith) (by nlinarith)
  nlinarith [hs_sq]

/-- The critical tilt is strictly positive for mean greater than one. -/
theorem sharedShiftCriticalTilt_pos {d : ℝ≥0∞} (hd : 1 < d.toReal) :
    0 < sharedShiftCriticalTilt d := by
  let a := d.toReal
  let s := Real.sqrt (a * (a - 1))
  have ha : 1 < a := hd
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = a * (a - 1) := by
    dsimp [s]
    rw [Real.sq_sqrt]
    nlinarith
  change 0 < 1 + s - a
  by_contra h
  have hle : s ≤ a - 1 := by linarith
  have hprod : 0 ≤ (a - 1 - s) * (a - 1 + s) :=
    mul_nonneg (by linarith) (by nlinarith)
  nlinarith [hs_sq]

/-- The critical tilt is strictly below the rate-one upper transform boundary. -/
theorem sharedShiftCriticalTilt_lt_one {d : ℝ≥0∞} (hd : 1 < d.toReal) :
    sharedShiftCriticalTilt d < 1 := by
  let a := d.toReal
  let s := Real.sqrt (a * (a - 1))
  have ha : 1 < a := hd
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = a * (a - 1) := by
    dsimp [s]
    rw [Real.sq_sqrt]
    nlinarith
  change 1 + s - a < 1
  by_contra h
  have hle : a ≤ s := by linarith
  have hprod : 0 ≤ (s - a) * (s + a) := mul_nonneg (by linarith) (by nlinarith)
  nlinarith [hs_sq]

/-- The critical tilt lies above the negative critical sibling-clock rate, completing its
transform-domain bounds for the shared-shift exponential intensity. -/
theorem neg_sharedShiftCriticalRate_lt_sharedShiftCriticalTilt {d : ℝ≥0∞}
    (hd : 1 < d.toReal) :
    -sharedShiftCriticalRate d < sharedShiftCriticalTilt d := by
  rw [sharedShiftCriticalTilt_eq]
  have hrate := sharedShiftCriticalRate_pos hd
  linarith

private theorem sharedShift_discriminant_nonneg {d : ℝ≥0∞} (hd : 1 < d.toReal)
    {lam : ℝ} (hle : lam ≤ sharedShiftCriticalRate d) :
    0 ≤ lam ^ 2 - 2 * lam * (2 * d.toReal - 1) + 1 := by
  let a := d.toReal
  let s := Real.sqrt (a * (a - 1))
  have ha : 1 < a := hd
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = a * (a - 1) := by
    dsimp [s]
    rw [Real.sq_sqrt]
    nlinarith
  have hle' : lam ≤ 2 * a - 1 - 2 * s := hle
  have hfirst : 0 ≤ (2 * a - 1 - 2 * s) - lam := sub_nonneg.mpr hle'
  have hsecond : 0 ≤ 2 * (2 * a - 1) - lam - (2 * a - 1 - 2 * s) := by
    nlinarith
  have hprod := mul_nonneg hfirst hsecond
  change 0 ≤ lam ^ 2 - 2 * lam * (2 * a - 1) + 1
  nlinarith [hs_sq, hprod]

private theorem sharedShiftCriticalRate_lt_one {d : ℝ≥0∞} (hd : 1 < d.toReal) :
    sharedShiftCriticalRate d < 1 := by
  have ht := sharedShiftCriticalTilt_pos hd
  rw [sharedShiftCriticalTilt_eq] at ht
  linarith

/-- On the subcritical-or-critical rate domain, the root `ρ_+` is strictly positive. The
positivity guard `0 < λ` records the application domain; this estimate uses only `hd` and `hle`.
-/
@[nolint unusedArguments]
theorem sharedShiftRhoPlus_pos {d : ℝ≥0∞} (hd : 1 < d.toReal)
    {lam : ℝ} (_hlam : 0 < lam) (hle : lam ≤ sharedShiftCriticalRate d) :
    0 < sharedShiftRhoPlus d lam := by
  have hrate := sharedShiftCriticalRate_lt_one hd
  have hlam : lam < 1 := lt_of_le_of_lt hle hrate
  have hsqrt := Real.sqrt_nonneg
    (lam ^ 2 - 2 * lam * (2 * d.toReal - 1) + 1)
  unfold sharedShiftRhoPlus
  linarith

/-- On the subcritical-or-critical rate domain, the root `ρ_+` stays strictly below the upper
transform boundary one. -/
theorem sharedShiftRhoPlus_lt_one {d : ℝ≥0∞} (hd : 1 < d.toReal)
    {lam : ℝ} (hlam : 0 < lam) (hle : lam ≤ sharedShiftCriticalRate d) :
    sharedShiftRhoPlus d lam < 1 := by
  have hdisc := sharedShift_discriminant_nonneg hd hle
  have hsqrt := Real.sqrt_nonneg (lam ^ 2 - 2 * lam * (2 * d.toReal - 1) + 1)
  have hsq := Real.sq_sqrt hdisc
  unfold sharedShiftRhoPlus
  by_contra h
  have hle : 1 + lam ≤ Real.sqrt (lam ^ 2 - 2 * lam * (2 * d.toReal - 1) + 1) := by
    linarith
  have hprod : 0 ≤
      (Real.sqrt (lam ^ 2 - 2 * lam * (2 * d.toReal - 1) + 1) - (1 + lam)) *
      (Real.sqrt (lam ^ 2 - 2 * lam * (2 * d.toReal - 1) + 1) + (1 + lam)) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith [hsq, hprod]

/-- On the subcritical-or-critical rate domain, the root `ρ_+` lies above `-λ`, completing its
transform-domain bounds for the shared-shift exponential intensity. -/
theorem neg_lam_lt_sharedShiftRhoPlus {d : ℝ≥0∞} (hd : 1 < d.toReal)
    {lam : ℝ} (hlam : 0 < lam) (hle : lam ≤ sharedShiftCriticalRate d) :
    -lam < sharedShiftRhoPlus d lam := by
  have hdisc := sharedShift_discriminant_nonneg hd hle
  have hsq := Real.sq_sqrt hdisc
  have hsqrt := Real.sqrt_nonneg (lam ^ 2 - 2 * lam * (2 * d.toReal - 1) + 1)
  unfold sharedShiftRhoPlus
  nlinarith [hsq]

private theorem sharedShiftFactor_rhoPlus {d : ℝ≥0∞} (hd : 1 < d.toReal)
    {lam : ℝ} (hlam : 0 < lam) (hle : lam ≤ sharedShiftCriticalRate d) :
    lam / ((1 - sharedShiftRhoPlus d lam) * (lam + sharedShiftRhoPlus d lam)) =
      1 / d.toReal := by
  let r := sharedShiftRhoPlus d lam
  have hrpos : 0 < r := sharedShiftRhoPlus_pos hd hlam hle
  have hrlt : r < 1 := sharedShiftRhoPlus_lt_one hd hlam hle
  have hrlam : -lam < r := neg_lam_lt_sharedShiftRhoPlus hd hlam hle
  have hdisc := sharedShift_discriminant_nonneg hd hle
  have hsq := Real.sq_sqrt hdisc
  have hr : 2 * r = 1 - lam + Real.sqrt (lam ^ 2 - 2 * lam * (2 * d.toReal - 1) + 1) := by
    dsimp [r, sharedShiftRhoPlus]
    ring
  have hd0 : 0 < d.toReal := zero_lt_one.trans hd
  have h₁ : 1 - r ≠ 0 := by linarith
  have h₂ : lam + r ≠ 0 := by linarith
  change lam / ((1 - r) * (lam + r)) = 1 / d.toReal
  field_simp [h₁, h₂, hd0.ne']
  nlinarith [hsq, hr]

private theorem sharedShiftPsi_eq_zero_of_factor {d : ℝ≥0∞} {lam t : ℝ}
    (hq : lam / ((1 - t) * (lam + t)) = 1 / d.toReal) :
    sharedShiftPsi d lam t = 0 := by
  simp [sharedShiftPsi, hq, one_div, Real.log_inv]

/-- The critical rate and tilt are a zero of the shared-shift logarithmic exponential intensity. -/
theorem sharedShiftPsi_criticalTilt {d : ℝ≥0∞} (hd : 1 < d.toReal) :
    sharedShiftPsi d (sharedShiftCriticalRate d) (sharedShiftCriticalTilt d) = 0 := by
  rw [← sharedShiftRhoPlus_criticalRate hd]
  apply sharedShiftPsi_eq_zero_of_factor
  exact sharedShiftFactor_rhoPlus hd (sharedShiftCriticalRate_pos hd) le_rfl

/-- For `0 < λ ≤ λ_c`, the root `ρ_+` is a zero of the shared-shift logarithmic exponential
intensity. -/
theorem sharedShiftPsi_rhoPlus {d : ℝ≥0∞} (hd : 1 < d.toReal)
    {lam : ℝ} (hlam : 0 < lam) (hle : lam ≤ sharedShiftCriticalRate d) :
    sharedShiftPsi d lam (sharedShiftRhoPlus d lam) = 0 := by
  apply sharedShiftPsi_eq_zero_of_factor
  exact sharedShiftFactor_rhoPlus hd hlam hle

/-- At the critical shared-shift parameters, the one-generation exponential intensity is one.
The mean hypothesis supplies the domain required by the exponential-intensity formula. -/
theorem exponentialIntensity_sharedShiftLaw_criticalTilt (μ : Measure ℕ)
    [IsProbabilityMeasure μ] (hm : 1 < (offspringMean μ).toReal) :
    letI : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
      isProbabilityMeasure_expMeasure zero_lt_one
    letI : IsProbabilityMeasure
        (expMeasure (sharedShiftCriticalRate (offspringMean μ))) :=
      isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos hm)
    exponentialIntensity
      (sharedShiftLaw μ (expMeasure 1)
        (expMeasure (sharedShiftCriticalRate (offspringMean μ))))
        (sharedShiftCriticalTilt (offspringMean μ)) = 1 := by
  have hm0 : 0 < offspringMean μ := by
    apply pos_iff_ne_zero.mpr
    intro h
    rw [h] at hm
    norm_num at hm
  have hmfin : offspringMean μ ≠ ⊤ := by
    intro h
    rw [h] at hm
    norm_num at hm
  rw [exponentialIntensity_sharedShiftLaw_exp_eq_exp_psi μ
    (sharedShiftCriticalRate_pos hm) hm0 hmfin
    ⟨neg_sharedShiftCriticalRate_lt_sharedShiftCriticalTilt hm,
      sharedShiftCriticalTilt_lt_one hm⟩, sharedShiftPsi_criticalTilt hm]
  simp

/-- At a subcritical-or-critical rate and its root `ρ_+`, the shared-shift exponential intensity
is one. The hypotheses supply the domain required by the exponential-intensity formula. -/
theorem exponentialIntensity_sharedShiftLaw_rhoPlus (μ : Measure ℕ)
    [IsProbabilityMeasure μ] (hm : 1 < (offspringMean μ).toReal) {lam : ℝ} (hlam : 0 < lam)
    (hle : lam ≤ sharedShiftCriticalRate (offspringMean μ)) :
    letI : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
      isProbabilityMeasure_expMeasure zero_lt_one
    letI : IsProbabilityMeasure (expMeasure lam) :=
      isProbabilityMeasure_expMeasure hlam
    exponentialIntensity
      (sharedShiftLaw μ (expMeasure 1) (expMeasure lam))
        (sharedShiftRhoPlus (offspringMean μ) lam) = 1 := by
  have hm0 : 0 < offspringMean μ := by
    apply pos_iff_ne_zero.mpr
    intro h
    rw [h] at hm
    norm_num at hm
  have hmfin : offspringMean μ ≠ ⊤ := by
    intro h
    rw [h] at hm
    norm_num at hm
  rw [exponentialIntensity_sharedShiftLaw_exp_eq_exp_psi μ hlam hm0 hmfin
    ⟨neg_lam_lt_sharedShiftRhoPlus hm hlam hle, sharedShiftRhoPlus_lt_one hm hlam hle⟩,
    sharedShiftPsi_rhoPlus hm hlam hle]
  simp

/-! ## The canonical real walk and its stopping conventions -/

/-- The real walk with initial position `x` and increments `ξ`, defined by the existing partial-sum
API as `S n = x + RealWalk.partialSum ξ n`. Under `Measure.infinitePi`, independence of the steps
is given by `RealWalk.iIndepFun_coord` and identification of the product law by
`RealWalk.coe_iidLaw`. -/
def walkPositions (x : ℝ) (ξ : ℕ → ℝ) (n : ℕ) : ℝ :=
  x + BGW.Probability.RealWalk.partialSum ξ n

/-- The shifted walk is the initial position plus the canonical partial sum. -/
theorem walkPositions_eq (x : ℝ) (ξ : ℕ → ℝ) (n : ℕ) :
    walkPositions x ξ n = x + BGW.Probability.RealWalk.partialSum ξ n := by
  rfl

/-- The canonical real walk starts at its prescribed initial position. -/
@[simp]
theorem walkPositions_zero (x : ℝ) (ξ : ℕ → ℝ) : walkPositions x ξ 0 = x := by
  simp [walkPositions, BGW.Probability.RealWalk.partialSum]

/-- One step appends the next increment to the canonical real walk. -/
@[simp]
theorem walkPositions_succ (x : ℝ) (ξ : ℕ → ℝ) (n : ℕ) :
    walkPositions x ξ (n + 1) = walkPositions x ξ n + ξ n := by
  simp [walkPositions, BGW.Probability.RealWalk.partialSum, Finset.sum_range_succ]
  ring

/-- Every finite walk position is measurable as a function of the infinite increment sequence,
by `RealWalk.measurable_partialSum`. -/
theorem measurable_walkPositions (x : ℝ) (n : ℕ) :
    Measurable (fun ξ : ℕ → ℝ => walkPositions x ξ n) := by
  exact measurable_const.add (BGW.Probability.RealWalk.measurable_partialSum n)

/-- Under the infinite product of a probability step law `ν`, the first increment `S_1 - S_0` of
the canonical walk has law `ν`, for every fixed initial position. -/
theorem map_walkPositions_one_sub (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ℝ) :
    (Measure.infinitePi fun _ : ℕ => ν).map
      (fun ξ => walkPositions x ξ 1 - walkPositions x ξ 0) = ν := by
  simpa [walkPositions, BGW.Probability.RealWalk.partialSum] using
    (Measure.infinitePi_map_eval (fun _ : ℕ => ν) 0)

/-- The first weak return to the nonnegative half-line at a positive time, with `⊤` if there is
no such return. Time zero is deliberately excluded. -/
def firstNonnegative (S : ℕ → ℝ) : ℕ∞ :=
  MeasureTheory.hittingAfter (fun n (_ : Unit) => S n) (Set.Ici 0) 1 ()

/-- There is no positive-time weak return exactly when every positive-time position is strictly
negative. -/
theorem firstNonnegative_eq_top_iff (S : ℕ → ℝ) :
    firstNonnegative S = ⊤ ↔ ∀ n : ℕ, 1 ≤ n → S n < 0 := by
  change MeasureTheory.hittingAfter (fun n (_ : Unit) => S n) (Set.Ici 0) 1 () =
    (⊤ : WithTop ℕ) ↔ _
  rw [MeasureTheory.hittingAfter_eq_top_iff]
  simp only [Set.mem_Ici, not_le]

private theorem coe_lt_hittingAfter_iff (S : ℕ → ℝ) (A : Set ℝ) (n j : ℕ) :
    (j : ℕ∞) < MeasureTheory.hittingAfter (fun k (_ : Unit) => S k) A n () ↔
      ∀ k, n ≤ k → k ≤ j → S k ∉ A := by
  constructor
  · intro h k hnk hkj
    apply MeasureTheory.notMem_of_lt_hittingAfter (u := fun k (_ : Unit) => S k)
      (s := A) (n := n) (ω := ()) ?_ hnk
    exact (show (k : ℕ∞) ≤ j by exact_mod_cast hkj).trans_lt h
  · intro h
    by_contra hn
    have hle : MeasureTheory.hittingAfter (fun k (_ : Unit) => S k) A n () ≤ (j : ℕ∞) :=
      le_of_not_gt hn
    obtain ⟨k, ⟨hnk, hkj⟩, hk⟩ :=
      (MeasureTheory.hittingAfter_le_iff
        (u := fun k (_ : Unit) => S k) (s := A) (n := n) (i := j) (ω := ())).mp hle
    exact h k hnk (by exact_mod_cast hkj) hk

/-- Before the first weak nonnegative return, every positive-time position is strictly negative. -/
theorem lt_firstNonnegative_iff (S : ℕ → ℝ) (j : ℕ) :
    (j : ℕ∞) < firstNonnegative S ↔ ∀ k, 1 ≤ k → k ≤ j → S k < 0 := by
  simpa [firstNonnegative] using coe_lt_hittingAfter_iff S (Set.Ici 0) 1 j

/-- The first strict-negative entrance, including time zero and returning `⊤` when every position
is nonnegative. This is the killing time, not the positive-time weak return above. -/
def firstNegative (S : ℕ → ℝ) : ℕ∞ :=
  MeasureTheory.hittingAfter (fun n (_ : Unit) => S n) (Set.Iio 0) 0 ()

/-- A finite prefix through time `n` stays nonnegative exactly before the first strict-negative
entrance. In particular, the equivalence tests the initial position at `n = 0`. -/
theorem nonnegative_prefix_iff_lt_firstNegative (S : ℕ → ℝ) (n : ℕ) :
    (∀ k ≤ n, 0 ≤ S k) ↔ (n : ℕ∞) < firstNegative S := by
  rw [firstNegative]
  constructor
  · intro h
    apply (coe_lt_hittingAfter_iff S (Set.Iio 0) 0 n).mpr
    intro k _ hkn
    exact not_lt_of_ge (h k hkn)
  · intro h k hkn
    exact le_of_not_gt ((coe_lt_hittingAfter_iff S (Set.Iio 0) 0 n).mp h k
      (Nat.zero_le k) hkn)

/-- Survival of a finite increment path is exactly survival of the corresponding infinite walk
through its final time. -/
theorem survivingPath_iff_lt_firstNegative (x : ℝ) (ξ : ℕ → ℝ) (n : ℕ) :
    SurvivingPath x (fun i : Fin n => ξ i) ↔
      (n : ℕ∞) < firstNegative (walkPositions x ξ) := by
  rw [← nonnegative_prefix_iff_lt_firstNegative]
  have hpos (k : Fin (n + 1)) :
      pathPositions x (fun i : Fin n => ξ i) k = walkPositions x ξ k.val := by
    induction k using Fin.induction with
    | zero => simp
    | succ k ih =>
      change pathPositions x (fun i : Fin n => ξ i) k.succ =
        walkPositions x ξ (k.val + 1)
      rw [walkPositions_succ]
      have ih' : x + Fin.partialSum (fun i : Fin n => ξ i) k.castSucc =
          walkPositions x ξ k.val := by
        simpa [pathPositions] using ih
      simp only [pathPositions, Fin.partialSum_succ]
      rw [← add_assoc, ih']
  constructor
  · intro h k hkn
    let i : Fin (n + 1) := ⟨k, Nat.lt_succ_of_le hkn⟩
    have hi := h i
    rwa [hpos i] at hi
  · intro h k
    have hk := h k.val (Nat.le_of_lt_succ k.isLt)
    rwa [hpos k]

/-- The stopped renewal function at barrier parameter `x`: integrate over iid steps under `ν`,
start at zero, count visits to `[-x, ∞)` at times strictly before the first positive-time weak
return to `[0, ∞)`. A missing return gives stopping time `⊤`, and the renewal value can still
be finite. The probability instance guards the domain of `Measure.infinitePi`, which returns
the zero measure outside that domain and would make the renewal integral spuriously zero.
For `x < 0`, every summand vanishes and the value is zero: positions before the return are
negative at positive times, while `-x > 0`. This total value has no renewal interpretation;
the source defines the renewal function only for `x ≥ 0`. -/
@[nolint unusedArguments]
def stoppedRenewal (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ ξ, ∑' j : ℕ,
    if (j : ℕ∞) < firstNonnegative (walkPositions 0 ξ) then
      Set.indicator (Set.Ici (-x)) (fun _ => (1 : ℝ≥0∞)) (walkPositions 0 ξ j)
    else 0
    ∂Measure.infinitePi (fun _ : ℕ => ν)

/-- At zero barrier the stopped renewal is one for every probability step law: the initial visit
contributes once and every later nonnegative position is at or after the first weak return.
This covers deterministic drifts and walks with no return. -/
theorem stoppedRenewal_zero (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    stoppedRenewal ν 0 = 1 := by
  rw [stoppedRenewal]
  have hsum (ξ : ℕ → ℝ) : ∑' j : ℕ,
      (if (j : ℕ∞) < firstNonnegative (walkPositions 0 ξ) then
        Set.indicator (Set.Ici (-(0 : ℝ))) (fun _ => (1 : ℝ≥0∞)) (walkPositions 0 ξ j)
      else 0) = 1 := by
    rw [tsum_eq_single 0]
    · have h0 : (0 : ℕ∞) < firstNonnegative (walkPositions 0 ξ) := by
        have hle := MeasureTheory.le_hittingAfter
          (u := fun n (_ : Unit) => walkPositions 0 ξ n) (s := Set.Ici 0) (n := 1) ()
        exact lt_of_lt_of_le (by exact zero_lt_one) hle
      simp [h0]
    · intro j hj
      have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
      by_cases hlt : (j : ℕ∞) < firstNonnegative (walkPositions 0 ξ)
      · simp only [firstNonnegative] at hlt
        have hneg : walkPositions 0 ξ j < 0 := by
          have hnot := MeasureTheory.notMem_of_lt_hittingAfter
            (u := fun n (_ : Unit) => walkPositions 0 ξ n) (s := Set.Ici 0)
            (n := 1) (ω := ()) hlt hj1
          simpa using hnot
        simp [hneg.not_ge]
      · simp [hlt]
  simp_rw [hsum]
  simp

/-! ## Concrete critical step law -/

private theorem exponentialPDF_kernel (a u : ℝ) (ha : 0 < a) :
    (∫⁻ z, exponentialPDF a (u + z) * exponentialPDF a z ∂volume) =
      ENNReal.ofReal (a / 2 * Real.exp (-a * |u|)) := by
  let c := max 0 (-u)
  have hc0 : 0 ≤ c := le_max_left _ _
  have hcu : -u ≤ c := le_max_right _ _
  have hpoint (z : ℝ) : exponentialPDF a (u + z) * exponentialPDF a z =
      (Set.Ici c).indicator
        (fun z => ENNReal.ofReal ((a ^ 2 * Real.exp (-a * u)) *
          Real.exp ((-2 * a) * z))) z := by
    by_cases hz : z ∈ Set.Ici c
    · have hz0 : 0 ≤ z := hc0.trans hz
      have hzc : c ≤ z := hz
      have huz : 0 ≤ u + z := by linarith
      have hreal : (a * Real.exp (-(a * (u + z)))) * (a * Real.exp (-(a * z))) =
          (a ^ 2 * Real.exp (-a * u)) * Real.exp ((-2 * a) * z) := by
        calc
          _ = a ^ 2 * Real.exp (-(a * (u + z)) + -(a * z)) := by
            rw [Real.exp_add]
            ring
          _ = (a ^ 2 * Real.exp (-a * u)) *
              Real.exp ((-2 * a) * z) := by
            rw [show -(a * (u + z)) + -(a * z) = -a * u + (-2 * a) * z by ring,
              Real.exp_add]
            ring
      simp only [Set.indicator_of_mem hz]
      rw [exponentialPDF_of_nonneg huz, exponentialPDF_of_nonneg hz0,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ a * Real.exp (-(a * (u + z)))), hreal]
    · have hz0 : z < 0 ∨ u + z < 0 := by
        by_contra h
        push Not at h
        have hc_le : c ≤ z := max_le h.1 (by linarith [h.2])
        exact hz hc_le
      simp only [Set.indicator_of_notMem hz]
      rcases hz0 with hz0 | huz
      · rw [exponentialPDF_of_neg hz0, mul_zero]
      · rw [exponentialPDF_of_neg huz, zero_mul]
  calc
    _ = ∫⁻ z, (Set.Ici c).indicator
        (fun z => ENNReal.ofReal ((a ^ 2 * Real.exp (-a * u)) *
          Real.exp ((-2 * a) * z))) z ∂volume := lintegral_congr hpoint
    _ = ∫⁻ z in Set.Ici c, ENNReal.ofReal ((a ^ 2 * Real.exp (-a * u)) *
        Real.exp ((-2 * a) * z)) ∂volume := lintegral_indicator measurableSet_Ici _
    _ = ∫⁻ z in Set.Ioi c, ENNReal.ofReal ((a ^ 2 * Real.exp (-a * u)) *
        Real.exp ((-2 * a) * z)) ∂volume := setLIntegral_congr Ioi_ae_eq_Ici.symm
    _ = ENNReal.ofReal (∫ z in Set.Ioi c, (a ^ 2 * Real.exp (-a * u)) *
        Real.exp ((-2 * a) * z)) := by
      rw [ofReal_integral_eq_lintegral_ofReal]
      · exact (integrableOn_exp_mul_Ioi (by linarith : -2 * a < 0) c).const_mul _
      · exact ae_of_all _ fun z => by positivity
    _ = ENNReal.ofReal ((a ^ 2 * Real.exp (-a * u)) *
        (-Real.exp ((-2 * a) * c) / (-2 * a))) := by
      rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -2 * a < 0)]
    _ = ENNReal.ofReal (a / 2 * Real.exp (-a * |u|)) := by
      congr 1
      calc
        _ = a / 2 * (Real.exp (-a * u) * Real.exp ((-2 * a) * c)) := by
          field_simp [ha.ne']
        _ = a / 2 * Real.exp (-a * u + (-2 * a) * c) := by rw [Real.exp_add]
        _ = _ := by
          congr 2
          by_cases hu : 0 ≤ u
          · rw [abs_of_nonneg hu]
            dsimp [c]
            rw [max_eq_left (by linarith)]
            ring
          · have hu' : u < 0 := lt_of_not_ge hu
            rw [abs_of_neg hu']
            dsimp [c]
            rw [max_eq_right (by linarith)]
            ring

private theorem map_sub_expMeasure_self (a : ℝ) (ha : 0 < a) :
    ((expMeasure a).prod (expMeasure a)).map (fun p => p.1 - p.2) =
      volume.withDensity (fun u => ENNReal.ofReal (a / 2 * Real.exp (-a * |u|))) := by
  let _ : IsProbabilityMeasure (expMeasure a) := isProbabilityMeasure_expMeasure ha
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map hg (by fun_prop)]
  calc
    _ = ∫⁻ e, ∫⁻ z, g (e - z) ∂expMeasure a ∂expMeasure a :=
      lintegral_prod _ (by fun_prop)
    _ = ∫⁻ e, exponentialPDF a e *
        (∫⁻ z, g (e - z) ∂volume.withDensity (exponentialPDF a)) ∂volume := by
      change (∫⁻ e, ∫⁻ z, g (e - z) ∂volume.withDensity (exponentialPDF a)
        ∂volume.withDensity (exponentialPDF a)) = _
      rw [lintegral_withDensity_eq_lintegral_mul _ (BGW.Probability.measurable_exponentialPDF a)
        (by fun_prop)]
      rfl
    _ = ∫⁻ e, (∫⁻ z, g (e - z) * exponentialPDF a z ∂volume) *
        exponentialPDF a e ∂volume := by
      apply lintegral_congr
      intro e
      rw [lintegral_withDensity_eq_lintegral_mul _ (BGW.Probability.measurable_exponentialPDF a)
        (show Measurable (fun z => g (e - z)) from
          hg.comp (measurable_const.sub measurable_id))]
      simp only [Pi.mul_apply]
      have hi : (∫⁻ z, exponentialPDF a z * g (e - z) ∂volume) =
          ∫⁻ z, g (e - z) * exponentialPDF a z ∂volume :=
        lintegral_congr fun z => mul_comm _ _
      rw [hi]
      exact mul_comm _ _
    _ = ∫⁻ e, ∫⁻ z, (g (e - z) * exponentialPDF a z) *
        exponentialPDF a e ∂volume ∂volume := by
      apply lintegral_congr
      intro e
      rw [lintegral_mul_const _ (show Measurable
        (fun z => g (e - z) * exponentialPDF a z) from
        (hg.comp (measurable_const.sub measurable_id)).mul
          (BGW.Probability.measurable_exponentialPDF a))]
    _ = ∫⁻ z, ∫⁻ e, (g (e - z) * exponentialPDF a z) *
        exponentialPDF a e ∂volume ∂volume := by
      apply lintegral_lintegral_swap
      exact (((hg.comp (measurable_fst.sub measurable_snd)).mul
        ((BGW.Probability.measurable_exponentialPDF a).comp measurable_snd)).mul
        ((BGW.Probability.measurable_exponentialPDF a).comp measurable_fst)).aemeasurable
    _ = ∫⁻ z, ∫⁻ u, (g u * exponentialPDF a z) *
        exponentialPDF a (u + z) ∂volume ∂volume := by
      apply lintegral_congr
      intro z
      simpa only [add_sub_cancel_right] using (lintegral_add_right_eq_self
        (fun e => (g (e - z) * exponentialPDF a z) * exponentialPDF a e) z).symm
    _ = ∫⁻ u, ∫⁻ z, (g u * exponentialPDF a z) *
        exponentialPDF a (u + z) ∂volume ∂volume := by
      apply lintegral_lintegral_swap
      exact (((hg.comp measurable_snd).mul
        ((BGW.Probability.measurable_exponentialPDF a).comp measurable_fst)).mul
        ((BGW.Probability.measurable_exponentialPDF a).comp
          (measurable_snd.add measurable_fst))).aemeasurable
    _ = ∫⁻ u, g u * ENNReal.ofReal (a / 2 * Real.exp (-a * |u|)) ∂volume := by
      apply lintegral_congr
      intro u
      simp_rw [mul_assoc]
      rw [lintegral_const_mul _ (show Measurable
        (fun z => exponentialPDF a z * exponentialPDF a (u + z)) from
        (BGW.Probability.measurable_exponentialPDF a).mul
          ((BGW.Probability.measurable_exponentialPDF a).comp
            (measurable_const.add measurable_id)))]
      congr 1
      simpa only [mul_comm] using exponentialPDF_kernel a u ha
    _ = ∫⁻ u, g u ∂volume.withDensity
        (fun u => ENNReal.ofReal (a / 2 * Real.exp (-a * |u|))) := by
      rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hg]
      apply lintegral_congr
      intro u
      exact mul_comm _ _

private theorem withDensity_map_sub_exp (μ ν : Measure ℝ) [SFinite ν]
    (t : ℝ) :
    ((μ.prod ν).map (fun p => p.1 - p.2)).withDensity
        (fun u => ENNReal.ofReal (Real.exp (t * u))) =
      (((μ.withDensity (fun e => ENNReal.ofReal (Real.exp (t * e)))).prod
        (ν.withDensity (fun z => ENNReal.ofReal (Real.exp (-(t * z)))))).map
          (fun p => p.1 - p.2)) := by
  rw [prod_withDensity (by fun_prop) (by fun_prop)]
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map hg (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hg,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
      (show Measurable (fun p : ℝ × ℝ => g (p.1 - p.2)) from
        hg.comp (measurable_fst.sub measurable_snd))]
  simp only [Pi.mul_apply]
  rw [lintegral_map (show Measurable
    (fun u => ENNReal.ofReal (Real.exp (t * u)) * g u) from
    (by fun_prop : Measurable (fun u => ENNReal.ofReal (Real.exp (t * u)))).mul hg)
    (by fun_prop)]
  apply lintegral_congr
  intro p
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 2
  ring_nf

/-- At the critical shared-shift parameters, the tilted step law has double-exponential volume
density with prefactor `λ_c d / (1 + λ_c)` and decay rate `(1 + λ_c) / 2` in `|u|`.
The denominator `1 + λ_c` is the normalization forced by unit total mass. -/
theorem tiltedStepLaw_sharedShiftLaw_critical (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm : 1 < (offspringMean μ).toReal) :
    letI : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
      isProbabilityMeasure_expMeasure zero_lt_one
    letI : IsProbabilityMeasure
        (expMeasure (sharedShiftCriticalRate (offspringMean μ))) :=
      isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos hm)
    tiltedStepLaw
      (sharedShiftLaw μ (expMeasure 1)
        (expMeasure (sharedShiftCriticalRate (offspringMean μ))))
        (sharedShiftCriticalTilt (offspringMean μ)) =
        volume.withDensity (fun u => ENNReal.ofReal
          ((sharedShiftCriticalRate (offspringMean μ)) * (offspringMean μ).toReal /
            (1 + sharedShiftCriticalRate (offspringMean μ)) *
            Real.exp (-(1 + sharedShiftCriticalRate (offspringMean μ)) * |u| / 2))) := by
  let lam := sharedShiftCriticalRate (offspringMean μ)
  let t := sharedShiftCriticalTilt (offspringMean μ)
  let a := (1 + lam) / 2
  have hlam : 0 < lam := sharedShiftCriticalRate_pos hm
  have ht : -lam < t ∧ t < 1 :=
    ⟨neg_sharedShiftCriticalRate_lt_sharedShiftCriticalTilt hm,
      sharedShiftCriticalTilt_lt_one hm⟩
  have hteq : t = (1 - lam) / 2 := sharedShiftCriticalTilt_eq _
  have ha : 0 < a := by dsimp [a]; linarith
  have h1 : 1 - t = a := by rw [hteq]; dsimp [a]; ring
  have h2 : lam + t = a := by rw [hteq]; dsimp [a]; ring
  have hmfin : offspringMean μ ≠ ⊤ := by
    intro h
    rw [h] at hm
    norm_num at hm
  let _ : IsProbabilityMeasure (expMeasure a) := isProbabilityMeasure_expMeasure ha
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  have hw1 := BGW.Probability.exponential_weighted_law (a := 1) (b := -t)
    zero_lt_one (by linarith [ht.2])
  simp only [neg_mul, neg_neg, ← sub_eq_add_neg] at hw1
  have hw2 := BGW.Probability.exponential_weighted_law (a := lam) (b := t)
    hlam (by linarith [ht.1])
  have hexp (u : ℝ) : Real.exp (-a * |u|) = Real.exp (-(1 + lam) * |u| / 2) := by
    congr 1
    dsimp [a]
    ring
  have hc (u : ℝ) : offspringMean μ * ENNReal.ofReal (1 / a) * ENNReal.ofReal (lam / a) *
      ENNReal.ofReal (a / 2 * Real.exp (-a * |u|)) =
      ENNReal.ofReal (lam * (offspringMean μ).toReal / (1 + lam) *
        Real.exp (-(1 + lam) * |u| / 2)) := by
    calc
      _ = ENNReal.ofReal (offspringMean μ).toReal * ENNReal.ofReal (1 / a) *
          ENNReal.ofReal (lam / a) * ENNReal.ofReal (a / 2 * Real.exp (-a * |u|)) := by
        rw [ENNReal.ofReal_toReal hmfin]
      _ = ENNReal.ofReal ((offspringMean μ).toReal * (1 / a) * (lam / a) *
          (a / 2 * Real.exp (-a * |u|))) := by
        rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ (offspringMean μ).toReal * (1 / a)),
          ← ENNReal.ofReal_mul (by positivity :
            0 ≤ (offspringMean μ).toReal * (1 / a) * (lam / a))]
      _ = _ := by
        rw [← hexp u]
        congr 1
        field_simp [ha.ne', show 1 + lam ≠ 0 by linarith]
        ring
  rw [tiltedStepLaw_of_exponentialIntensity_eq_one _
    (exponentialIntensity_sharedShiftLaw_criticalTilt μ hm), weightedIntensity,
    intensity_sharedShiftLaw, withDensity_smul_measure, withDensity_map_sub_exp, hw1, hw2,
    h1, h2, Measure.prod_smul_left, Measure.prod_smul_right,
    Measure.map_smul _ (by fun_prop), Measure.map_smul _ (by fun_prop),
    map_sub_expMeasure_self a ha]
  simp only [smul_smul]
  rw [← withDensity_smul _ (by fun_prop)]
  congr 1
  funext u
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc (offspringMean μ) (ENNReal.ofReal (1 / a)) (ENNReal.ofReal (lam / a)), hc u]

end BGW.BranchingRandomWalk
