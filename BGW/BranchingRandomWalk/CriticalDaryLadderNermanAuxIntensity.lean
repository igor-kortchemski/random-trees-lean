/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.AddressedNermanRatioAuxConstruction
import BGW.BranchingRandomWalk.FirstNegativeLineExpectationAux
public import BGW.BranchingRandomWalk.CriticalDaryStoppedLine
public import BGW.BranchingRandomWalk.CriticalDaryDerivativeMartingaleAuxBK
import BGW.Probability.ExponentialRace
import BGW.Probability.ExponentialSums
import BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAuxShared
import Mathlib.Probability.Moments.IntegrableExpMul

/-! # Intensity calculations for the critical `d`-ary ladder -/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory BGW.LocallyFinite BGW.Probability
open scoped ENNReal BigOperators

namespace BGW.BranchingRandomWalk
open AddressedNermanRatio
open AddressedNermanRatio.BranchingProcess
namespace CriticalDaryLadderNermanAux

/-- The tilt-one strict-undershoot law. -/
@[expose] def daryLadderAgeLaw (d : ℕ) (hd : 2 ≤ d) : Measure ℝ :=
  (Measure.infinitePi (fun _ : ℕ => criticalDaryStepLaw d hd)).map (fun ξ =>
    sharedShiftCriticalTilt d * firstNegativeUndershoot (walkPositions 0 ξ))

/-- The undiscounted tilt-one strict-descending intensity. -/
@[expose] def daryLadderIntensityMeasure (d : ℕ) (hd : 2 ≤ d) : Measure ℝ :=
  (daryLadderAgeLaw d hd).withDensity (fun u => ENNReal.ofReal (Real.exp u))

private theorem measurable_daryAge (d : ℕ) :
    Measurable (fun ξ : ℕ → ℝ =>
      sharedShiftCriticalTilt d * firstNegativeUndershoot (walkPositions 0 ξ)) :=
  measurable_const.mul (measurable_firstNegativeUndershoot_walkPositions 0)

private theorem daryLadderAgeLaw_probability (d : ℕ) (hd : 2 ≤ d) :
    IsProbabilityMeasure (daryLadderAgeLaw d hd) := by
  let _ : IsProbabilityMeasure (criticalDaryStepLaw d hd) :=
    criticalDaryStepLaw_probability d hd
  exact Measure.isProbabilityMeasure_map_iff
    (measurable_daryAge d).aemeasurable |>.2 inferInstance

private theorem daryLadderAgeLaw_eq (d : ℕ) (hd : 2 ≤ d) :
    daryLadderAgeLaw d hd = (expMeasure (1 - sharedShiftCriticalTilt d)).map
      (fun x => sharedShiftCriticalTilt d * x) := by
  rw [← criticalDaryStepLaw_map_undershoot d hd, Measure.map_map (by fun_prop)
    (measurable_firstNegativeUndershoot_walkPositions 0)]
  rfl

private theorem daryLadderAgeLaw_pos (d : ℕ) (hd : 2 ≤ d) :
    ∀ᵐ u ∂daryLadderAgeLaw d hd, 0 < u := by
  have hr : 0 < 1 - sharedShiftCriticalTilt d :=
    CriticalDaryDerivativeMartingaleAux.laplaceRate_pos hd
  let _ : IsProbabilityMeasure (expMeasure (1 - sharedShiftCriticalTilt d)) :=
    isProbabilityMeasure_expMeasure hr
  have h : ∀ᵐ x ∂expMeasure (1 - sharedShiftCriticalTilt d), x ∈ Set.Ioi (0 : ℝ) :=
    (mem_ae_iff_prob_eq_one measurableSet_Ioi).2 <| by
      rw [expMeasure_Ioi_of_nonneg hr le_rfl]
      simp
  rw [daryLadderAgeLaw_eq d hd, ae_map_iff (show Measurable
    (fun x : ℝ => sharedShiftCriticalTilt d * x) by fun_prop).aemeasurable measurableSet_Ioi]
  exact h.mono fun x hx => mul_pos (CriticalDaryDerivativeMartingaleAux.tilt_pos hd) hx

/-- The exponential moment of the strict undershoot gives finite expected litter size. -/
theorem daryLadderIntensityMeasure_finite (d : ℕ) (hd : 2 ≤ d) :
    daryLadderIntensityMeasure d hd Set.univ ≠ ⊤ := by
  have h := integrable_criticalDaryHighStartExpUndershoot d hd
  rw [daryLadderIntensityMeasure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, daryLadderAgeLaw, lintegral_map (by fun_prop)
      (measurable_daryAge d)]
  exact h.lintegral_lt_top.ne

/-- No countable set carries the intensity, since scaling preserves the absence of atoms. -/
theorem daryLadderIntensityMeasure_nonLattice (d : ℕ) (hd : 2 ≤ d) :
    ∀ h : ℝ, 0 < h → daryLadderIntensityMeasure d hd
      ((Set.range (fun n : ℕ => (n : ℝ) * h))ᶜ) ≠ 0 := by
  intro h _
  let L := Set.range (fun n : ℕ => (n : ℝ) * h)
  have hL : L.Countable := Set.countable_range _
  let _ : NullSingletonClass (expMeasure (1 - sharedShiftCriticalTilt d)) :=
    nullSingletonClass_withDensity _
  have hm : Measurable fun x : ℝ => sharedShiftCriticalTilt d * x := by fun_prop
  have hi : Function.Injective fun x : ℝ => sharedShiftCriticalTilt d * x :=
    mul_right_injective₀ (CriticalDaryDerivativeMartingaleAux.tilt_pos hd).ne'
  have hzero : daryLadderAgeLaw d hd L = 0 := by
    rw [daryLadderAgeLaw_eq d hd, Measure.map_apply hm hL.measurableSet]
    exact (hL.preimage hi).measure_zero _
  intro hz
  have hz' : daryLadderAgeLaw d hd Lᶜ = 0 := by
    rw [← withDensity_exp_neg_cancel (daryLadderAgeLaw d hd)]
    exact withDensity_absolutelyContinuous _ _ hz
  let _ : IsProbabilityMeasure (daryLadderAgeLaw d hd) := daryLadderAgeLaw_probability d hd
  exact zero_ne_one (hzero.symm.trans
    ((prob_compl_eq_zero_iff hL.measurableSet).mp hz'))

/-- Discounting the reproduction daryLadderIntensityMeasure d hd cancels its exponential density. -/
theorem daryLadderDiscountedIntegral (d : ℕ) (hd : 2 ≤ d) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ u, f u * ENNReal.ofReal (Real.exp (-u)) ∂daryLadderIntensityMeasure d hd) = ∫⁻ u, f u
      ∂daryLadderAgeLaw d hd := by
  rw [← withDensity_exp_neg_cancel (daryLadderAgeLaw d hd),
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
  exact lintegral_congr fun x => mul_comm _ _

/-- The discounted mean age is positive and finite. -/
theorem daryLadderIntensityMeasure_meanAge (d : ℕ) (hd : 2 ≤ d) :
    (∫⁻ u, ENNReal.ofReal u * ENNReal.ofReal (Real.exp (-u)) ∂daryLadderIntensityMeasure d hd) ≠ ⊤ ∧
      0 < ∫⁻ u, ENNReal.ofReal u * ENNReal.ofReal (Real.exp (-u)) ∂daryLadderIntensityMeasure d hd
        := by
  rw [daryLadderDiscountedIntegral d hd _ (by fun_prop)]
  let _ : IsProbabilityMeasure (daryLadderAgeLaw d hd) := daryLadderAgeLaw_probability d hd
  constructor
  · have hbound : ∀ u : ℝ, ENNReal.ofReal u ≤ ENNReal.ofReal (Real.exp u) :=
      fun u => ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp u])
    have hfinite := daryLadderIntensityMeasure_finite d hd
    rw [daryLadderIntensityMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      at hfinite
    exact ne_top_of_le_ne_top hfinite (lintegral_mono hbound)
  · rw [lintegral_pos_iff_support (by fun_prop)]
    have h := (daryLadderAgeLaw_pos d hd).mono fun u hu => show u ∈ Function.support ENNReal.ofReal
      from
      (ENNReal.ofReal_pos.mpr hu).ne'
    rw [(mem_ae_iff_prob_eq_one (measurableSet_support (by fun_prop))).mp h]
    exact zero_lt_one

/-- The second discounted moment is strictly below one because ages are positive. -/
theorem daryLadderIntensityMeasure_secondMoment_lt_one (d : ℕ) (hd : 2 ≤ d) :
    (∫⁻ u, ENNReal.ofReal (Real.exp (-2 * u)) ∂daryLadderIntensityMeasure d hd) < 1 := by
  have he : (fun u : ℝ => ENNReal.ofReal (Real.exp (-2 * u))) =
      fun u => ENNReal.ofReal (Real.exp (-u)) * ENNReal.ofReal (Real.exp (-u)) := by
    funext u
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2
    ring
  rw [he, daryLadderDiscountedIntegral d hd _ (by fun_prop)]
  let _ : IsProbabilityMeasure (daryLadderAgeLaw d hd) := daryLadderAgeLaw_probability d hd
  have hs : ∀ᵐ u ∂daryLadderAgeLaw d hd, ENNReal.ofReal (Real.exp (-u)) < 1 :=
    (daryLadderAgeLaw_pos d hd).mono fun u hu => by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2
        (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hu))
  calc
    _ < ∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂daryLadderAgeLaw d hd :=
      lintegral_strict_mono (NeZero.ne (daryLadderAgeLaw d hd)) (by fun_prop)
        (ne_top_of_le_ne_top (by simp) (lintegral_mono_ae (ae_le_of_ae_lt hs))) hs
    _ = 1 := by simp


private theorem dary_integral_expMeasure_eq_integral_Ioi {r : ℝ} (hr : 0 < r) (g : ℝ → ℝ) :
    (∫ x, g x ∂expMeasure r) = ∫ x in Set.Ioi 0, r * Real.exp (-(r * x)) * g x := by
  change (∫ x, g x ∂volume.withDensity (exponentialPDF r)) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    (show Measurable (exponentialPDF r) from (measurable_exponentialPDFReal r).ennreal_ofReal)
    (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  calc
    (∫ x, (exponentialPDF r x).toReal • g x) =
        ∫ x in Set.Ici 0, r * Real.exp (-(r * x)) * g x := by
      conv_rhs => rw [← integral_indicator measurableSet_Ici]
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : 0 ≤ x
      · rw [Set.indicator_of_mem (show x ∈ Set.Ici 0 from hx)]
        simp only [smul_eq_mul]
        rw [exponentialPDF_of_nonneg hx,
          ENNReal.toReal_ofReal (mul_nonneg hr.le (Real.exp_pos _).le)]
      · rw [exponentialPDF_of_neg (lt_of_not_ge hx)]
        simp [Set.indicator_of_notMem (show x ∉ Set.Ici 0 from ‹_›)]
    _ = _ := integral_Ici_eq_integral_Ioi

private theorem dary_memLp_id_expMeasure {r : ℝ} (hr : 0 < r) :
    MemLp id 2 (expMeasure r) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  exact integrable_pow_of_integrable_exp_mul (X := id) (t := r / 2) (by positivity)
    (by simpa using (BGW.Probability.integral_exp_mul_expMeasure hr
      (by linarith : r / 2 < r)).1)
    (by simpa using (BGW.Probability.integral_exp_mul_expMeasure hr
      (by linarith : -(r / 2) < r)).1) 2

private theorem dary_integral_id_expMeasure {r : ℝ} (hr : 0 < r) :
    (∫ x, x ∂expMeasure r) = 1 / r := by
  rw [show (∫ x, x ∂expMeasure r) = ∫ x, id x ∂expMeasure r from rfl,
    dary_integral_expMeasure_eq_integral_Ioi hr]
  calc
    (∫ x in Set.Ioi 0, r * Real.exp (-(r * x)) * id x) =
        r * ∫ x in Set.Ioi 0, x ^ ((2 : ℝ) - 1) * Real.exp (-(r * x)) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      simp only [id_eq]
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
      ring
    _ = r * ((1 / r) ^ (2 : ℝ) * Real.Gamma 2) := by
      rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hr]
    _ = 1 / r := by
      rw [show Real.Gamma 2 = 1 by norm_num [Real.Gamma_add_one, Real.Gamma_one]]
      rw [Real.rpow_two]
      field_simp

private theorem dary_lintegral_id_expMeasure {r : ℝ} (hr : 0 < r) :
    (∫⁻ x, ENNReal.ofReal x ∂expMeasure r) = ENNReal.ofReal (1 / r) := by
  let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hpos : ∀ᵐ x ∂expMeasure r, 0 ≤ x := by
    have h : ∀ᵐ x ∂expMeasure r, x ∈ Set.Ioi (0 : ℝ) :=
      (mem_ae_iff_prob_eq_one measurableSet_Ioi).2 <| by
        rw [expMeasure_Ioi_of_nonneg hr le_rfl]
        simp
    exact h.mono fun x hx => hx.le
  change (∫⁻ x, ENNReal.ofReal (id x) ∂expMeasure r) = _
  rw [← ofReal_integral_eq_lintegral_ofReal
      ((dary_memLp_id_expMeasure hr).integrable (by norm_num)) hpos]
  change ENNReal.ofReal (∫ x, x ∂expMeasure r) = _
  rw [dary_integral_id_expMeasure hr]

/-- The exact total mass of the d-ary reproduction intensity. -/
theorem daryLadderIntensityMeasure_mass (d : ℕ) (hd : 2 ≤ d) :
    daryLadderIntensityMeasure d hd Set.univ =
      ENNReal.ofReal ((1 - sharedShiftCriticalTilt d) /
        ((1 - sharedShiftCriticalTilt d) - sharedShiftCriticalTilt d)) := by
  have ha : 0 < 1 - sharedShiftCriticalTilt d :=
    CriticalDaryDerivativeMartingaleAux.laplaceRate_pos hd
  have hp := CriticalDaryProgenyEstimatesAux.criticalDaryLaw_params d hd
  have hlt : sharedShiftCriticalTilt d < 1 - sharedShiftCriticalTilt d := by
    rw [← hp.a_eq]
    exact hp.rho_lt_a
  rw [daryLadderIntensityMeasure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, daryLadderAgeLaw_eq d hd, lintegral_map (by fun_prop) (by fun_prop)]
  exact BGW.Probability.lintegral_exp_mul_expMeasure ha hlt

/-- The exact positive discounted mean age. -/
theorem daryLadderIntensityMeasure_discountedMean (d : ℕ) (hd : 2 ≤ d) :
    (∫⁻ u, ENNReal.ofReal u * ENNReal.ofReal (Real.exp (-u))
      ∂daryLadderIntensityMeasure d hd) =
      ENNReal.ofReal (sharedShiftCriticalTilt d / (1 - sharedShiftCriticalTilt d)) := by
  have hρ : 0 < sharedShiftCriticalTilt d :=
    CriticalDaryDerivativeMartingaleAux.tilt_pos hd
  have ha : 0 < 1 - sharedShiftCriticalTilt d :=
    CriticalDaryDerivativeMartingaleAux.laplaceRate_pos hd
  rw [daryLadderDiscountedIntegral d hd _ (by fun_prop), daryLadderAgeLaw_eq d hd,
    lintegral_map ENNReal.measurable_ofReal (by fun_prop)]
  have he : (fun x : ℝ => ENNReal.ofReal (sharedShiftCriticalTilt d * x)) =
      fun x => ENNReal.ofReal (sharedShiftCriticalTilt d) * ENNReal.ofReal x := by
    funext x
    rw [ENNReal.ofReal_mul hρ.le]
  rw [he, lintegral_const_mul, dary_lintegral_id_expMeasure ha,
    ← ENNReal.ofReal_mul hρ.le]
  congr 1
  field_simp
  all_goals exact ENNReal.measurable_ofReal

/-- The exact second discounted moment of the d-ary reproduction intensity. -/
theorem daryLadderIntensityMeasure_secondMoment (d : ℕ) (hd : 2 ≤ d) :
    (∫⁻ u, ENNReal.ofReal (Real.exp (-2 * u)) ∂daryLadderIntensityMeasure d hd) =
      ENNReal.ofReal ((1 - sharedShiftCriticalTilt d) /
        ((1 - sharedShiftCriticalTilt d) + sharedShiftCriticalTilt d)) := by
  have hρ : 0 < sharedShiftCriticalTilt d :=
    CriticalDaryDerivativeMartingaleAux.tilt_pos hd
  have ha : 0 < 1 - sharedShiftCriticalTilt d :=
    CriticalDaryDerivativeMartingaleAux.laplaceRate_pos hd
  have he : (fun u : ℝ => ENNReal.ofReal (Real.exp (-2 * u))) =
      fun u => ENNReal.ofReal (Real.exp (-u)) * ENNReal.ofReal (Real.exp (-u)) := by
    funext u
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2
    ring
  rw [he, daryLadderDiscountedIntegral d hd _ (by fun_prop), daryLadderAgeLaw_eq d hd,
    lintegral_map (by fun_prop) (by fun_prop)]
  simpa only [neg_mul, sub_neg_eq_add] using
    BGW.Probability.lintegral_exp_mul_expMeasure ha
      (show -sharedShiftCriticalTilt d < 1 - sharedShiftCriticalTilt d by linarith)

/-- The d-ary intensity of strict lower exits is the unweighted undershoot expectation. -/
theorem daryLadderIntensityMeasure_apply_eq_line (d : ℕ) (hd : 2 ≤ d)
    (A : Set ℝ) (hA : MeasurableSet A) :
    daryLadderIntensityMeasure d hd A = ∫⁻ ω, ∑' u : BGW.LocallyFinite.Address,
      (criticalStoppedLine 0 ω).indicator
        (fun v => A.indicator (fun _ => (1 : ℝ≥0∞))
          (-(sharedShiftCriticalTilt d * position 0 ω v))) u
      ∂fieldLaw (sharedShiftCriticalDaryLaw d hd) := by
  classical
  let f : ℝ → ℝ := fun x => if x < 0 ∧ -(sharedShiftCriticalTilt d * x) ∈ A then 1 else 0
  let W : (ℕ → ℝ) → ℝ := fun ξ =>
    Real.exp (sharedShiftCriticalTilt d * firstNegativeUndershoot (walkPositions 0 ξ))
  have hm : Measurable f := measurable_const.ite
    ((measurableSet_lt measurable_id measurable_const).inter (hA.preimage (by fun_prop)))
    measurable_const
  have h0 : f 0 = 0 := by simp [f]
  have hnonneg : ∀ x, 0 ≤ f x := by intro x; unfold f; split <;> positivity
  have hbound : ∀ x, f x ≤ 1 := by intro x; unfold f; split <;> norm_num
  let P := Measure.infinitePi (fun _ : ℕ => criticalDaryStepLaw d hd)
  have hw : Measurable W :=
    (measurable_const.mul (measurable_firstNegativeUndershoot_walkPositions 0)).exp
  have hWfinite := daryLadderIntensityMeasure_finite d hd
  rw [daryLadderIntensityMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    daryLadderAgeLaw, lintegral_map (by fun_prop) (measurable_daryAge d)] at hWfinite
  have hW : Integrable W P :=
    (lintegral_ofReal_ne_top_iff_integrable hw.aestronglyMeasurable
      (.of_forall fun _ => (Real.exp_pos _).le)).mp hWfinite
  let G : (ℕ → ℝ) → ℝ := fun ξ =>
    f (-firstNegativeUndershoot (walkPositions 0 ξ)) * W ξ
  have hG : Integrable G P := by
    refine hW.mono' ((hm.comp (measurable_firstNegativeUndershoot_walkPositions 0).neg).mul
      hw).aestronglyMeasurable (.of_forall fun ξ => ?_)
    have hpos : 0 ≤ G ξ := mul_nonneg (hnonneg _) (Real.exp_pos _).le
    rw [Real.norm_of_nonneg hpos]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (hbound _)
  have hi : exponentialIntensity (sharedShiftCriticalDaryLaw d hd)
      (sharedShiftCriticalTilt d) = 1 :=
    CriticalDaryDerivativeMartingaleAux.unitIntensity hd
  obtain ⟨hI, hEq⟩ := NermanRatiosAux.integral_firstNegativeLine_aux
    (sharedShiftCriticalDaryLaw d hd) (sharedShiftCriticalTilt d) hi (criticalStoppedLine 0)
    (by intro ω; simp [criticalStoppedLine]) f hm h0 hnonneg hG
  let H : ReproductionField → ℝ := fun ω => ∑' u : BGW.LocallyFinite.Address,
    (criticalStoppedLine 0 ω).indicator (fun u => f (position 0 ω u)) u
  have hHnonneg : ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd), 0 ≤ H ω :=
    .of_forall fun ω => tsum_nonneg fun u => by
      by_cases hu : u ∈ criticalStoppedLine 0 ω <;> simp [hu, hnonneg]
  have hGnonneg : ∀ᵐ ξ ∂P, 0 ≤ G ξ :=
    .of_forall fun ξ => mul_nonneg (hnonneg _) (Real.exp_pos _).le
  change (∫ ω, H ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd)) = ∫ ξ, G ξ ∂P at hEq
  have hEq' := congrArg ENNReal.ofReal hEq
  rw [ofReal_integral_eq_lintegral_ofReal hI hHnonneg,
    ofReal_integral_eq_lintegral_ofReal hG hGnonneg] at hEq'
  rw [daryLadderIntensityMeasure, withDensity_apply _ hA, ← lintegral_indicator hA,
    daryLadderAgeLaw, lintegral_map (by fun_prop) (measurable_daryAge d)]
  calc
    _ = ∫⁻ ξ, ENNReal.ofReal (G ξ) ∂P := by
      have hage := daryLadderAgeLaw_pos d hd
      rw [daryLadderAgeLaw, ae_map_iff (measurable_daryAge d).aemeasurable measurableSet_Ioi]
        at hage
      apply lintegral_congr_ae
      filter_upwards [hage] with ξ hξ
      have hU : 0 < firstNegativeUndershoot (walkPositions 0 ξ) :=
        pos_of_mul_pos_right hξ (CriticalDaryDerivativeMartingaleAux.tilt_pos hd).le
      by_cases ha : sharedShiftCriticalTilt d * firstNegativeUndershoot (walkPositions 0 ξ) ∈ A
      all_goals simp [G, f, W, mul_neg, hU, ha]
    _ = ∫⁻ ω, ENNReal.ofReal (H ω) ∂fieldLaw (sharedShiftCriticalDaryLaw d hd) := hEq'.symm
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [(ae_criticalDaryStoppedLine_finite d hd)] with ω hω
      have hsupp : (Function.support (fun u : BGW.LocallyFinite.Address =>
          (criticalStoppedLine 0 ω).indicator (fun u => f (position 0 ω u)) u)).Finite :=
        (hω 0).subset Set.support_indicator_subset
      rw [show H ω = _ from rfl, ENNReal.ofReal_tsum_of_nonneg
        (fun u => by by_cases hu : u ∈ criticalStoppedLine 0 ω <;> simp [hu, hnonneg])
        (summable_of_ne_finset_zero (s := hsupp.toFinset) fun u hu => by
          exact Function.notMem_support.mp (fun h => hu (hsupp.mem_toFinset.mpr h)))]
      apply tsum_congr
      intro u
      by_cases hu : u ∈ criticalStoppedLine 0 ω
      · have hp : position 0 ω u < 0 := by simpa [criticalStoppedLine] using hu.2.2
        by_cases ha : -(sharedShiftCriticalTilt d * position 0 ω u) ∈ A <;> simp [f, hu, hp, ha]
      · simp [hu]

end CriticalDaryLadderNermanAux
end BGW.BranchingRandomWalk
