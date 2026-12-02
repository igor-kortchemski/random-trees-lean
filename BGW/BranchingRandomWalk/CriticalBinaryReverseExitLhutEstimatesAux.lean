/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinarySpinalChange
public import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
Private exponential-transform and walk estimates for the `Lhut0` supplier.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Classical Topology

namespace BGW.BranchingRandomWalk.LhutAux

open BGW.LocallyFinite Set

private theorem lintegral_exp_criticalBinaryStep (t : ℝ) :
    (∫⁻ z, ENNReal.ofReal (Real.exp (t * z)) ∂criticalBinaryStepLaw) =
      exponentialIntensity sharedShiftCriticalBinaryLaw (criticalBinaryTilt + t) := by
  rw [criticalBinaryStepLaw, lintegral_tiltedStepLaw _ _ (by fun_prop)]
  have hcritical : exponentialIntensity sharedShiftCriticalBinaryLaw criticalBinaryTilt = 1 := by
    have hm : 1 < (offspringMean (Measure.dirac (2 : ℕ))).toReal := by
      simp [offspringMean]
    simpa [sharedShiftCriticalBinaryLaw, criticalBinaryTilt, offspringMean] using
      exponentialIntensity_sharedShiftLaw_criticalTilt (Measure.dirac 2) hm
  change (exponentialIntensity sharedShiftCriticalBinaryLaw criticalBinaryTilt)⁻¹ * _ = _
  rw [hcritical]
  simp only [inv_one, one_mul]
  unfold exponentialIntensity
  rw [lintegral_intensity _ (by fun_prop)]
  apply lintegral_congr
  intro r
  apply Finset.sum_congr rfl
  intro i hi
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 2
  unfold criticalBinaryTilt
  ring

/-- The bilateral Laplace transform of the critical step, inside its strip. -/
theorem lintegral_exp_criticalBinaryStep_eq {t : ℝ}
    (ht : |t| < 1 - criticalBinaryTilt) :
    (∫⁻ z, ENNReal.ofReal (Real.exp (t * z)) ∂criticalBinaryStepLaw) =
      ENNReal.ofReal ((1 - criticalBinaryTilt) ^ 2 /
        ((1 - criticalBinaryTilt) ^ 2 - t ^ 2)) := by
  rw [lintegral_exp_criticalBinaryStep]
  have hlam : 0 < sharedShiftCriticalRate 2 := sharedShiftCriticalRate_pos (by norm_num)
  have hrho : criticalBinaryTilt = (1 - sharedShiftCriticalRate 2) / 2 :=
    sharedShiftCriticalTilt_eq 2
  have hlt : |t| < (1 + sharedShiftCriticalRate 2) / 2 := by
    rw [hrho] at ht
    convert ht using 1; ring
  have hdomain : -sharedShiftCriticalRate 2 < criticalBinaryTilt + t ∧
      criticalBinaryTilt + t < 1 := by
    have habs := abs_lt.mp hlt
    rw [hrho]
    constructor <;> linarith [habs.1, habs.2]
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate
      (offspringMean (Measure.dirac (2 : ℕ))))) :=
    isProbabilityMeasure_expMeasure (by simpa [offspringMean] using hlam)
  have hformula := exponentialIntensity_sharedShiftLaw_exp (Measure.dirac (2 : ℕ))
    hlam hdomain
  rw [show exponentialIntensity sharedShiftCriticalBinaryLaw (criticalBinaryTilt + t) =
      (2 : ℝ≥0∞) * ENNReal.ofReal (sharedShiftCriticalRate 2 /
        ((1 - (criticalBinaryTilt + t)) *
          (sharedShiftCriticalRate 2 + (criticalBinaryTilt + t)))) from by
    simpa [sharedShiftCriticalBinaryLaw, offspringMean] using hformula]
  have htwo (r : ℝ) : (2 : ℝ≥0∞) * ENNReal.ofReal r =
      ENNReal.ofReal (2 * r) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [htwo]
  apply congrArg ENNReal.ofReal
  have hd : (1 - (criticalBinaryTilt + t)) *
      (sharedShiftCriticalRate 2 + (criticalBinaryTilt + t)) =
      (1 - criticalBinaryTilt) ^ 2 - t ^ 2 := by rw [hrho]; ring
  rw [hd]
  have hcrit : (1 - criticalBinaryTilt) ^ 2 = 2 * sharedShiftCriticalRate 2 := by
    rw [hrho]
    unfold sharedShiftCriticalRate
    norm_num
    nlinarith [Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)]
  calc
    2 * (sharedShiftCriticalRate 2 / ((1 - criticalBinaryTilt) ^ 2 - t ^ 2)) =
        (2 * sharedShiftCriticalRate 2) / ((1 - criticalBinaryTilt) ^ 2 - t ^ 2) := by ring
    _ = (1 - criticalBinaryTilt) ^ 2 / ((1 - criticalBinaryTilt) ^ 2 - t ^ 2) := by
      rw [← hcrit]

private theorem criticalTail_eq {r : ℝ} (hr : 0 ≤ r) :
    criticalBinaryStepLaw (Set.Ioi r) =
      ENNReal.ofReal (Real.exp (-(1 - criticalBinaryTilt) * r) / 2):= by
  let lam := sharedShiftCriticalRate 2
  let a := (1 + lam) / 2
  let c := lam * (2 : ℝ) / (1 + lam)
  have hlam : 0 < lam := sharedShiftCriticalRate_pos (by norm_num)
  have ha : 0 < a := by dsimp [a]; positivity
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate
      (offspringMean (Measure.dirac (2 : ℕ))))) :=
    isProbabilityMeasure_expMeasure (by simpa [offspringMean] using hlam)
  have hraw := tiltedStepLaw_sharedShiftLaw_critical (Measure.dirac (2 : ℕ))
    (by simp [offspringMean])
  have hlaw0 : criticalBinaryStepLaw = volume.withDensity
      (fun u => ENNReal.ofReal (c * Real.exp (-(1 + lam) * |u| / 2))) := by
    simpa [criticalBinaryStepLaw, sharedShiftCriticalBinaryLaw, offspringMean, lam, c] using hraw
  have hlaw : criticalBinaryStepLaw = volume.withDensity
      (fun u => ENNReal.ofReal (c * Real.exp (-a * |u|))) := by
    rw [hlaw0]
    congr 1
    funext u
    congr 3
    dsimp [a]
    ring
  rw [hlaw, withDensity_apply _ measurableSet_Ioi]
  have hrestrict : (∫⁻ u in Ioi r, ENNReal.ofReal (c * Real.exp (-a * |u|)) ∂volume) =
      ∫⁻ u in Ioi r, ENNReal.ofReal (c * Real.exp (-a * u)) ∂volume := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro u hu
    change ENNReal.ofReal (c * Real.exp (-a * |u|)) =
      ENNReal.ofReal (c * Real.exp (-a * u))
    rw [abs_of_pos (lt_of_le_of_lt hr hu)]
  rw [hrestrict]
  have hint : IntegrableOn (fun u : ℝ => c * Real.exp ((-a) * u)) (Ioi r) volume := by
    apply Integrable.const_mul
    exact integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) r
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · have heq : (∫ u in Ioi r, c * Real.exp ((-a) * u) ∂volume) =
        c * Real.exp (-a * r) / a := by
      rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr ha)]
      ring
    rw [heq]
    congr 1
    have ha_eq : a = 1 - criticalBinaryTilt := by
      change a = 1 - sharedShiftCriticalTilt 2
      rw [sharedShiftCriticalTilt_eq]
      dsimp [a, lam]
      ring
    rw [← ha_eq]
    have hc_eq : c = a / 2 := by
      dsimp [c, a, lam]
      have hcrit : (1 + sharedShiftCriticalRate 2) ^ 2 =
          8 * sharedShiftCriticalRate 2 := by
        unfold sharedShiftCriticalRate
        norm_num
        nlinarith [Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)]
      apply (div_eq_div_iff (by positivity) (by positivity)).2
      nlinarith
    rw [hc_eq]
    field_simp [ha.ne']
  · exact ae_of_all _ fun u => by positivity

/-- The one-step upper-tail event has mass strictly below one. -/
theorem walk_survival_eq {r : ℝ} (hr : 0 ≤ r) :
    letI : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
    (Measure.infinitePi fun _ : ℕ => criticalBinaryStepLaw)
      {ξ | ∀ n ≤ 1, walkPositions 0 ξ n ≤ r} =
    1 - ENNReal.ofReal (Real.exp (-(1 - criticalBinaryTilt) * r) / 2) := by
  let _ : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => criticalBinaryStepLaw
  have hset : {ξ : ℕ → ℝ | ∀ n ≤ 1, walkPositions 0 ξ n ≤ r} =
      {ξ | walkPositions 0 ξ 1 ≤ r} := by
    ext ξ
    simp only [Set.mem_ofPred_eq]
    constructor
    · exact fun h => h 1 le_rfl
    · intro h n hn
      interval_cases n
      · simp [hr]
      · exact h
  change P _ = _
  rw [hset]
  have hmap : P.map (fun ξ => walkPositions 0 ξ 1) = criticalBinaryStepLaw := by
    have he : (fun ξ : ℕ → ℝ => walkPositions 0 ξ 1) = fun ξ => ξ 0 := by
      funext ξ
      simp
    rw [he]
    exact Measure.infinitePi_map_eval (fun _ : ℕ => criticalBinaryStepLaw) 0
  have htail : P {ξ | r < walkPositions 0 ξ 1} =
      ENNReal.ofReal (Real.exp (-(1 - criticalBinaryTilt) * r) / 2) := by
    rw [show {ξ : ℕ → ℝ | r < walkPositions 0 ξ 1} =
      (fun ξ => walkPositions 0 ξ 1) ⁻¹' Set.Ioi r from rfl,
      ← Measure.map_apply (measurable_walkPositions 0 1) measurableSet_Ioi, hmap]
    simpa using criticalTail_eq hr
  have hcompl : P {ξ | r < walkPositions 0 ξ 1} =
      1 - P {ξ | walkPositions 0 ξ 1 ≤ r} := by
    have hm := measure_compl
      (measurableSet_le (measurable_walkPositions 0 1) measurable_const)
      (measure_ne_top P {ξ | walkPositions 0 ξ 1 ≤ r})
    rw [measure_univ] at hm
    rw [← hm]
    congr 1
    ext ξ
    simp [not_le]
  rw [hcompl] at htail
  have hadd : P {ξ | walkPositions 0 ξ 1 ≤ r} +
      ENNReal.ofReal (Real.exp (-(1 - criticalBinaryTilt) * r) / 2) = 1 := by
    rw [← htail]
    apply add_tsub_cancel_of_le
    calc
      P {ξ | walkPositions 0 ξ 1 ≤ r} ≤ P Set.univ :=
        measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  exact ENNReal.eq_sub_of_add_eq (by finiteness) hadd

/-- The one-step ordinary-walk survival probability, specialized to barrier `1`. -/
theorem walk_survival_one_eq :
    letI : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
    (Measure.infinitePi fun _ : ℕ => criticalBinaryStepLaw)
      {ξ | ∀ n ≤ 1, walkPositions 0 ξ n ≤ 1} =
    1 - ENNReal.ofReal (Real.exp (-(1 - criticalBinaryTilt)) / 2) := by
  simpa using walk_survival_eq zero_le_one

/-- Restart's one-step survival estimate, not merely the coarser probability bound. -/
theorem one_le_two_mul_walk_survival {r : ℝ} (hr : 0 < r) :
    (1 : ℝ≥0∞) ≤ 2 * (Measure.infinitePi fun _ : ℕ => criticalBinaryStepLaw)
      {ξ | ∀ n ≤ 1, walkPositions 0 ξ n ≤ r} := by
  rw [walk_survival_eq hr.le]
  let T : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(1 - criticalBinaryTilt) * r) / 2)
  change 1 ≤ 2 * (1 - T)
  have ha : 0 < 1 - criticalBinaryTilt :=
    sub_pos.mpr (sharedShiftCriticalTilt_lt_one (by norm_num))
  have he : Real.exp (-(1 - criticalBinaryTilt) * r) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hr.le
  have htail : T ≤ 1 / 2 := by
    calc
      T ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal (by
        linarith)
      _ = 1 / 2 := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
        norm_num
  have htwo : T + T ≤ 1 := by
    rw [← two_mul]
    calc
      2 * T ≤ 2 * (1 / 2 : ℝ≥0∞) := mul_le_mul_right htail _
      _ = 1 := by
        rw [one_div]
        exact ENNReal.mul_inv_cancel (a := 2) (by norm_num) (by norm_num)
  have hadd : (1 - T) + T = 1 := tsub_add_cancel_of_le (htail.trans (by norm_num))
  have hle : T ≤ 1 - T := by
    apply (ENNReal.add_le_add_iff_left (a := T) (by finiteness)).mp
    calc
      T + T ≤ 1 := htwo
      _ = (1 - T) + T := hadd.symm
      _ = T + (1 - T) := add_comm _ _
  calc
    1 = (1 - T) + T := hadd.symm
    _ ≤ (1 - T) + (1 - T) := add_le_add (le_refl _) hle
    _ = 2 * (1 - T) := (two_mul _).symm


/-- The one-step survival bound at radius one. -/
theorem one_le_two_mul_walk_survival_one :
    (1 : ℝ≥0∞) ≤ 2 * (Measure.infinitePi fun _ : ℕ => criticalBinaryStepLaw)
      {ξ | ∀ n ≤ 1, walkPositions 0 ξ n ≤ 1} := by
  simpa using one_le_two_mul_walk_survival (r := 1) zero_lt_one

end BGW.BranchingRandomWalk.LhutAux
