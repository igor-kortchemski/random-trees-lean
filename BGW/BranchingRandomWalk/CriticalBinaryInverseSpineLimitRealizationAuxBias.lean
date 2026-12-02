/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitReverseCoordinates
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Inverse-mass bias normalization -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace BGW.BranchingRandomWalk.CriticalBinaryInverseSpineRealization

private theorem inverseMass_integrable_and_pos (Q : Measure CriticalHighBarrierInverseSpineSample)
    [IsProbabilityMeasure Q] (hQ : ∀ᵐ p ∂Q, 1 ≤ p.2) :
    Integrable (fun p => p.2⁻¹) Q ∧ 0 < ∫ p, p.2⁻¹ ∂Q := by
  have hp : ∀ᵐ p ∂Q, 0 < p.2⁻¹ := hQ.mono fun _ h => inv_pos.mpr (zero_lt_one.trans_le h)
  have hI : Integrable (fun p => p.2⁻¹) Q := by
    apply Integrable.of_bound measurable_snd.inv.aestronglyMeasurable 1
    filter_upwards [hQ, hp] with p h hp
    change ‖p.2⁻¹‖ ≤ 1
    rw [Real.norm_of_nonneg hp.le]
    exact inv_le_one_of_one_le₀ h
  refine ⟨hI, (integral_pos_iff_support_of_nonneg_ae (hp.mono fun _ h => h.le) hI).mpr ?_⟩
  have h : ∀ᵐ p ∂Q, p ∈ Function.support (fun p : CriticalHighBarrierInverseSpineSample =>
      p.2⁻¹) := hp.mono fun _ h => h.ne'
  have hm : MeasurableSet (Function.support
      (fun p : CriticalHighBarrierInverseSpineSample => p.2⁻¹)) :=
    (measurableSet_singleton (0 : ℝ)).compl.preimage measurable_snd.inv
  rw [(mem_ae_iff_prob_eq_one hm).mp h]
  exact zero_lt_one

private theorem integral_criticalBiasedLaw (Q : Measure CriticalHighBarrierInverseSpineSample)
    (hQ : ∀ᵐ p ∂Q, 1 ≤ p.2) (hA : 0 < criticalHighBarrierInverseMassNormalizer)
    (g : CriticalHighBarrierInverseSpineSample → ℝ) :
    (∫ p, g p ∂criticalHighBarrierInverseSpineBiasedLaw Q) =
      (∫ p, g p * p.2⁻¹ ∂Q) / criticalHighBarrierInverseMassNormalizer := by
  have hm : Measurable (fun p : CriticalHighBarrierInverseSpineSample =>
      ENNReal.ofReal (criticalHighBarrierInverseMassNormalizer⁻¹ * p.2⁻¹)) :=
    (measurable_snd.inv.const_mul _).ennreal_ofReal
  rw [criticalHighBarrierInverseSpineBiasedLaw,
    integral_withDensity_eq_integral_toReal_smul hm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [div_eq_inv_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hQ] with p hp
  rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hA.le)
    (inv_nonneg.mpr (zero_le_one.trans hp))), smul_eq_mul]
  ring

private theorem isProbabilityMeasure_criticalBiasedLaw
    (Q : Measure CriticalHighBarrierInverseSpineSample) [IsProbabilityMeasure Q]
    (hQ : ∀ᵐ p ∂Q, 1 ≤ p.2)
    (hA : criticalHighBarrierInverseMassNormalizer = ∫ p, p.2⁻¹ ∂Q) :
    IsProbabilityMeasure (criticalHighBarrierInverseSpineBiasedLaw Q) := by
  obtain ⟨hI, hp⟩ := inverseMass_integrable_and_pos Q hQ
  have hpos : 0 < criticalHighBarrierInverseMassNormalizer := hA ▸ hp
  constructor
  rw [criticalHighBarrierInverseSpineBiasedLaw, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal (hI.const_mul _)]
  · rw [integral_const_mul, ← hA, inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]
  · filter_upwards [hQ] with p hp
    exact mul_nonneg (inv_nonneg.mpr hpos.le) (inv_nonneg.mpr (zero_le_one.trans hp))

private theorem criticalBiasedLaw_integral_mass
    (Q : Measure CriticalHighBarrierInverseSpineSample) [IsProbabilityMeasure Q]
    (hQ : ∀ᵐ p ∂Q, 1 ≤ p.2)
    (hA : criticalHighBarrierInverseMassNormalizer = ∫ p, p.2⁻¹ ∂Q) :
    criticalHighBarrierInverseMassNormalizer *
      (∫ p, p.2 ∂criticalHighBarrierInverseSpineBiasedLaw Q) = 1 := by
  obtain ⟨_, hp⟩ := inverseMass_integrable_and_pos Q hQ
  have hpos : 0 < criticalHighBarrierInverseMassNormalizer := hA ▸ hp
  rw [integral_criticalBiasedLaw Q hQ hpos Prod.snd]
  have h : (fun p : CriticalHighBarrierInverseSpineSample => p.2 * p.2⁻¹) =ᵐ[Q]
      fun _ => 1 := by
    filter_upwards [hQ] with p hp
    exact mul_inv_cancel₀ (zero_lt_one.trans_le hp).ne'
  rw [integral_congr_ae h, integral_const, probReal_univ, one_smul, div_eq_mul_inv,
    one_mul,
    mul_inv_cancel₀ hpos.ne']

private theorem criticalHighBarrierCR_pos : 0 < criticalHighBarrierCR := by
  have h := sharedShiftCriticalRate_pos (d := 2) (by norm_num)
  unfold criticalHighBarrierCR
  positivity

private theorem criticalHighBarrierLaplace_eq_of_jointLimit
    (Q : Measure CriticalHighBarrierInverseSpineSample) (f : ℝ → ℝ)
    (h : Tendsto (fun L : ℝ =>
      (L * Real.exp (sharedShiftCriticalTilt 2 * L)) * criticalHighBarrierJointLaplace L 0 f)
      atTop (𝓝 ((∫ p, Real.exp (-∫ y, f y ∂p.1.1) * p.2⁻¹ ∂Q) /
        criticalHighBarrierCR))) :
    criticalHighBarrierLaplace f =
      (∫ p, Real.exp (-∫ y, f y ∂p.1.1) * p.2⁻¹ ∂Q) / criticalHighBarrierCR :=
  h.limUnder_eq

private theorem normalizer_eq_of_jointLimit_zero
    (Q : Measure CriticalHighBarrierInverseSpineSample)
    (h : Tendsto (fun L : ℝ =>
      (L * Real.exp (sharedShiftCriticalTilt 2 * L)) *
        criticalHighBarrierJointLaplace L 0 (0 : ℝ → ℝ))
      atTop (𝓝 ((∫ p, p.2⁻¹ ∂Q) / criticalHighBarrierCR))) :
    criticalHighBarrierInverseMassNormalizer = ∫ p, p.2⁻¹ ∂Q := by
  have hr : criticalHighBarrierLaplace (0 : ℝ → ℝ) =
      (∫ p, p.2⁻¹ ∂Q) / criticalHighBarrierCR := h.limUnder_eq
  rw [criticalHighBarrierInverseMassNormalizer, hr,
    mul_div_cancel₀ _ criticalHighBarrierCR_pos.ne']

private theorem tendsto_conditional_of_scaled_joint {x : ℝ} (hx : 0 ≤ x)
    (Q : Measure CriticalHighBarrierInverseSpineSample) [IsProbabilityMeasure Q]
    (hQ : ∀ᵐ p ∂Q, 1 ≤ p.2)
    (hA : criticalHighBarrierInverseMassNormalizer = ∫ p, p.2⁻¹ ∂Q)
    (joint : ℝ → ℝ) (g : CriticalHighBarrierInverseSpineSample → ℝ)
    (hJoint : Tendsto (fun L : ℝ =>
      (L * Real.exp (sharedShiftCriticalTilt 2 * L)) * joint L) atTop
      (𝓝 (criticalHighBarrierStartWeight x *
        ((∫ p, g p * p.2⁻¹ ∂Q) / criticalHighBarrierCR))))
    (hHit : Tendsto (fun L : ℝ => (L * Real.exp (sharedShiftCriticalTilt 2 * L)) *
      criticalHighBarrierHittingProbability L x) atTop
      (𝓝 (criticalHighBarrierStartWeight x *
        ((∫ p, p.2⁻¹ ∂Q) / criticalHighBarrierCR)))) :
    Tendsto (fun L : ℝ => joint L / criticalHighBarrierHittingProbability L x) atTop
      (𝓝 (∫ p, g p ∂criticalHighBarrierInverseSpineBiasedLaw Q)) := by
  obtain ⟨_, ha⟩ := inverseMass_integrable_and_pos Q hQ
  have hw := criticalHighBarrierStartWeight_pos hx
  have hlim := hJoint.div hHit (mul_ne_zero hw.ne'
    (div_ne_zero ha.ne' criticalHighBarrierCR_pos.ne'))
  rw [mul_div_mul_left _ _ hw.ne',
    div_div_div_cancel_right₀ criticalHighBarrierCR_pos.ne'] at hlim
  rw [integral_criticalBiasedLaw Q hQ (hA ▸ ha), hA]
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  exact mul_div_mul_left _ _ (mul_ne_zero hL.ne' (Real.exp_pos _).ne')

end BGW.BranchingRandomWalk.CriticalBinaryInverseSpineRealization
