/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitReverseCoordinates
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxParameters

/-! # Inverse-mass bias normalization -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace BGW.BranchingRandomWalk.CriticalDaryInverseSpineRealization

private theorem inverseMass_integrable_and_pos (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (Q : Measure
  CriticalHighBarrierInverseSpineSample)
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

private theorem integral_criticalBiasedLaw (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (Q : Measure
  CriticalHighBarrierInverseSpineSample)
    (hQ : ∀ᵐ p ∂Q, 1 ≤ p.2) (hA : 0 < criticalDaryHighBarrierInverseMassNormalizer _d₀ _hd₀)
    (g : CriticalHighBarrierInverseSpineSample → ℝ) :
    (∫ p, g p ∂criticalDaryHighBarrierInverseSpineBiasedLaw _d₀ _hd₀ Q) =
      (∫ p, g p * p.2⁻¹ ∂Q) / criticalDaryHighBarrierInverseMassNormalizer _d₀ _hd₀ := by
  have hm : Measurable (fun p : CriticalHighBarrierInverseSpineSample =>
      ENNReal.ofReal ((criticalDaryHighBarrierInverseMassNormalizer _d₀ _hd₀)⁻¹ * p.2⁻¹)) :=
    (measurable_snd.inv.const_mul
      (criticalDaryHighBarrierInverseMassNormalizer _d₀ _hd₀)⁻¹).ennreal_ofReal
  rw [criticalDaryHighBarrierInverseSpineBiasedLaw,
    integral_withDensity_eq_integral_toReal_smul hm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [div_eq_inv_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hQ] with p hp
  rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hA.le)
    (inv_nonneg.mpr (zero_le_one.trans hp))), smul_eq_mul]
  ring

private theorem isProbabilityMeasure_criticalBiasedLaw (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀)
    (Q : Measure CriticalHighBarrierInverseSpineSample) [IsProbabilityMeasure Q]
    (hQ : ∀ᵐ p ∂Q, 1 ≤ p.2)
    (hA : criticalDaryHighBarrierInverseMassNormalizer _d₀ _hd₀ = ∫ p, p.2⁻¹ ∂Q) :
    IsProbabilityMeasure (criticalDaryHighBarrierInverseSpineBiasedLaw _d₀ _hd₀ Q) := by
  obtain ⟨hI, hp⟩ := inverseMass_integrable_and_pos _d₀ _hd₀ Q hQ
  have hpos : 0 < criticalDaryHighBarrierInverseMassNormalizer _d₀ _hd₀ := hA ▸ hp
  constructor
  rw [criticalDaryHighBarrierInverseSpineBiasedLaw, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal (hI.const_mul _)]
  · rw [integral_const_mul, ← hA, inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]
  · filter_upwards [hQ] with p hp
    exact mul_nonneg (inv_nonneg.mpr hpos.le) (inv_nonneg.mpr (zero_le_one.trans hp))

private theorem criticalBiasedLaw_integral_mass (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀)
    (Q : Measure CriticalHighBarrierInverseSpineSample) [IsProbabilityMeasure Q]
    (hQ : ∀ᵐ p ∂Q, 1 ≤ p.2)
    (hA : criticalDaryHighBarrierInverseMassNormalizer _d₀ _hd₀ = ∫ p, p.2⁻¹ ∂Q) :
    criticalDaryHighBarrierInverseMassNormalizer _d₀ _hd₀ *
      (∫ p, p.2 ∂criticalDaryHighBarrierInverseSpineBiasedLaw _d₀ _hd₀ Q) = 1 := by
  obtain ⟨_, hp⟩ := inverseMass_integrable_and_pos _d₀ _hd₀ Q hQ
  have hpos : 0 < criticalDaryHighBarrierInverseMassNormalizer _d₀ _hd₀ := hA ▸ hp
  rw [integral_criticalBiasedLaw _d₀ _hd₀ Q hQ hpos Prod.snd]
  have h : (fun p : CriticalHighBarrierInverseSpineSample => p.2 * p.2⁻¹) =ᵐ[Q]
      fun _ => 1 := by
    filter_upwards [hQ] with p hp
    exact mul_inv_cancel₀ (zero_lt_one.trans_le hp).ne'
  rw [integral_congr_ae h, integral_const, probReal_univ, one_smul, div_eq_mul_inv,
    one_mul,
    mul_inv_cancel₀ hpos.ne']

private theorem criticalHighBarrierLaplace_eq_of_jointLimit (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀)
    (Q : Measure CriticalHighBarrierInverseSpineSample) (f : ℝ → ℝ)
    (h : Tendsto (fun L : ℝ =>
      (L * Real.exp (sharedShiftCriticalTilt _d₀ * L)) * criticalDaryHighBarrierJointLaplace _d₀
        _hd₀
        L 0 f)
      atTop (𝓝 ((∫ p, Real.exp (-∫ y, f y ∂p.1.1) * p.2⁻¹ ∂Q) /
        criticalDaryHighBarrierCR _d₀))) :
    criticalDaryHighBarrierLaplace _d₀ _hd₀ f =
      (∫ p, Real.exp (-∫ y, f y ∂p.1.1) * p.2⁻¹ ∂Q) / criticalDaryHighBarrierCR _d₀ :=
  h.limUnder_eq

private theorem normalizer_eq_of_jointLimit_zero (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀)
    (Q : Measure CriticalHighBarrierInverseSpineSample)
    (h : Tendsto (fun L : ℝ =>
      (L * Real.exp (sharedShiftCriticalTilt _d₀ * L)) *
        criticalDaryHighBarrierJointLaplace _d₀ _hd₀ L 0 (0 : ℝ → ℝ))
      atTop (𝓝 ((∫ p, p.2⁻¹ ∂Q) / criticalDaryHighBarrierCR _d₀))) :
    criticalDaryHighBarrierInverseMassNormalizer _d₀ _hd₀ = ∫ p, p.2⁻¹ ∂Q := by
  have hr : criticalDaryHighBarrierLaplace _d₀ _hd₀ (0 : ℝ → ℝ) =
      (∫ p, p.2⁻¹ ∂Q) / criticalDaryHighBarrierCR _d₀ := h.limUnder_eq
  rw [criticalDaryHighBarrierInverseMassNormalizer, hr,
    mul_div_cancel₀ _ (criticalDaryHighBarrierCR_pos _d₀ _hd₀).ne']

private theorem tendsto_conditional_of_scaled_joint (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {x : ℝ} (hx : 0 ≤ x)
    (Q : Measure CriticalHighBarrierInverseSpineSample) [IsProbabilityMeasure Q]
    (hQ : ∀ᵐ p ∂Q, 1 ≤ p.2)
    (hA : criticalDaryHighBarrierInverseMassNormalizer _d₀ _hd₀ = ∫ p, p.2⁻¹ ∂Q)
    (joint : ℝ → ℝ) (g : CriticalHighBarrierInverseSpineSample → ℝ)
    (hJoint : Tendsto (fun L : ℝ =>
      (L * Real.exp (sharedShiftCriticalTilt _d₀ * L)) * joint L) atTop
      (𝓝 (criticalDaryHighBarrierStartWeight _d₀ _hd₀ x *
        ((∫ p, g p * p.2⁻¹ ∂Q) / criticalDaryHighBarrierCR _d₀))))
    (hHit : Tendsto (fun L : ℝ => (L * Real.exp (sharedShiftCriticalTilt _d₀ * L)) *
      criticalDaryHighBarrierHittingProbability _d₀ _hd₀ L x) atTop
      (𝓝 (criticalDaryHighBarrierStartWeight _d₀ _hd₀ x *
        ((∫ p, p.2⁻¹ ∂Q) / criticalDaryHighBarrierCR _d₀)))) :
    Tendsto (fun L : ℝ => joint L / criticalDaryHighBarrierHittingProbability _d₀ _hd₀ L x) atTop
      (𝓝 (∫ p, g p ∂criticalDaryHighBarrierInverseSpineBiasedLaw _d₀ _hd₀ Q)) := by
  obtain ⟨_, ha⟩ := inverseMass_integrable_and_pos _d₀ _hd₀ Q hQ
  have hw := startWeight_pos _d₀ _hd₀ hx
  have hlim := hJoint.div hHit (mul_ne_zero hw.ne'
    (div_ne_zero ha.ne' (criticalDaryHighBarrierCR_pos _d₀ _hd₀).ne'))
  rw [mul_div_mul_left _ _ hw.ne',
    div_div_div_cancel_right₀ (criticalDaryHighBarrierCR_pos _d₀ _hd₀).ne'] at hlim
  rw [integral_criticalBiasedLaw _d₀ _hd₀ Q hQ (hA ▸ ha), hA]
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  exact mul_div_mul_left _ _ (mul_ne_zero hL.ne' (Real.exp_pos _).ne')

end BGW.BranchingRandomWalk.CriticalDaryInverseSpineRealization
