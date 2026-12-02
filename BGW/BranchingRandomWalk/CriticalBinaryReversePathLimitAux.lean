/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalBinaryReversePathLimitAuxJoint
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Integration of the ordinary reverse-exit residual -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Interval Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

local instance : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
private theorem criticalFirstLadderHeightMean_eq_inv_rate :
    criticalFirstLadderHeightMean = ((1 + sharedShiftCriticalRate 2) / 2)⁻¹ := by
  let a : ℝ := (1 + sharedShiftCriticalRate 2) / 2
  have hrate := sharedShiftCriticalRate_pos (d := (2 : ℝ≥0∞)) (by norm_num)
  have ha : 0 < a := by dsimp [a]; positivity
  let H := fun ξ => criticalAscendingHeight 1 ξ - criticalAscendingHeight 0 ξ
  have hH : Measurable H :=
    (measurable_criticalAscendingHeight 1).sub (measurable_criticalAscendingHeight 0)
  have hint : Integrable H criticalBinaryPathLaw :=
    (integrable_criticalAscendingHeight 1).sub (integrable_criticalAscendingHeight 0)
  have hnonneg : ∀ᵐ ξ ∂criticalBinaryPathLaw, 0 ≤ H ξ := by
    filter_upwards [ae_criticalBinary_unbounded_records] with ξ hξ
    exact sub_nonneg.mpr (criticalAscendingHeight_strictMono hξ (Nat.zero_lt_succ 0)).le
  have hmean : criticalFirstLadderHeightMean = ∫ ξ, H ξ ∂criticalBinaryPathLaw := by
    rw [← integral_criticalLastNewMinimumHeight]
    have hm : Measurable (Prod.snd : (Fin 0 → ℝ) × ℝ → ℝ) := measurable_snd
    calc
      _ = ∫ z : (Fin 0 → ℝ) × ℝ, z.2 ∂criticalZeroStartPositivePathLaw.map (positiveJoint 0) :=
        (integral_map (measurable_positiveJoint 0).aemeasurable hm.aestronglyMeasurable).symm
      _ = _ := by
        rw [← criticalAscendingJoint_law (r := 0) (K := 0) le_rfl]
        exact integral_map (measurable_ascendingJoint 0 0).aemeasurable hm.aestronglyMeasurable
  rw [hmean, hint.integral_eq_integral_meas_lt hnonneg]
  calc
    _ = ∫ s in Set.Ioi (0 : ℝ), Real.exp (-a * s) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s hs
      change (criticalBinaryPathLaw (H ⁻¹' Set.Ioi s)).toReal = _
      have hlaw : criticalBinaryPathLaw.map H = expMeasure a :=
        criticalAscendingHeight_increment_law 0
      rw [← Measure.map_apply hH measurableSet_Ioi, hlaw,
        BGW.Probability.expMeasure_Ioi_of_nonneg ha hs.le,
        ENNReal.toReal_ofReal (Real.exp_pos _).le]
      simp only [neg_mul]
    _ = _ := by
      rw [integral_exp_mul_Ioi (neg_lt_zero.mpr ha)]
      change -Real.exp (-a * 0) / -a = a⁻¹
      simp [div_eq_mul_inv]

private def unitIntervalMeasure : Measure ℝ := volume.restrict (Set.Ioo 0 1)

local instance : IsProbabilityMeasure unitIntervalMeasure := by
  rw [isProbabilityMeasure_iff, unitIntervalMeasure, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter]
  simp
private theorem restrict_positive_Ico_eq_Ioc {l u : ℝ} (hl : 0 ≤ l) :
    (volume.restrict (Set.Ioi (0 : ℝ))).restrict (Set.Ico l u) =
      volume.restrict (Set.Ioc l u) := by
  have hsubset : Set.Ioo l u ⊆ Set.Ioi 0 := fun _ hx => hl.trans_lt hx.1
  rw [← restrict_Ioo_eq_restrict_Ico, Measure.restrict_restrict measurableSet_Ioo,
    Set.inter_eq_left.mpr hsubset, restrict_Ioo_eq_restrict_Ioc]
private theorem integral_crossing_interval {K : ℕ} (F : ℝ × (Fin K → ℝ) → ℝ)
    (z : Fin K → ℝ) {l h : ℝ} (hlh : l < h) :
    (∫ s in Set.Ioc l h, F (h - s, z)) =
      (h - l) * ∫ u, F (u * (h - l), z) ∂unitIntervalMeasure := by
  let f := fun x => F (x, z)
  change (∫ s in Set.Ioc l h, f (h - s)) = (h - l) * ∫ u, f (u * (h - l)) ∂_
  rw [← intervalIntegral.integral_of_le hlh.le,
    intervalIntegral.integral_comp_sub_left f h, sub_self]
  have hunit (g : ℝ → ℝ) : (∫ u, g u ∂unitIntervalMeasure) = ∫ u in (0 : ℝ)..1, g u := by
    rw [intervalIntegral.integral_of_le zero_le_one, unitIntervalMeasure,
      restrict_Ioo_eq_restrict_Ioc]
  rw [hunit, ← smul_eq_mul, intervalIntegral.smul_integral_comp_mul_right, zero_mul, one_mul]

private def integrateReverseWindow {K : ℕ} (F : ℝ × (Fin K → ℝ) → ℝ)
    (p : (Fin K → ℝ) × ℝ) : ℝ :=
  ∫ u, F (u * p.2, p.1) ∂unitIntervalMeasure
private theorem measurable_integrateReverseWindow {K : ℕ} {F : ℝ × (Fin K → ℝ) → ℝ}
    (hF : Measurable F) : Measurable (integrateReverseWindow F) := by
  have hm : Measurable (fun p : ((Fin K → ℝ) × ℝ) × ℝ => F (p.2 * p.1.2, p.1.1)) :=
    hF.comp ((measurable_snd.mul (measurable_snd.comp measurable_fst)).prodMk
      (measurable_fst.comp measurable_fst))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := unitIntervalMeasure)).measurable

/-- Fubini and the linear overshoot substitution produce the last-increment weight. -/
private theorem integral_criticalAscendingResidual_joint {r K : ℕ}
    {F : ℝ × (Fin K → ℝ) → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ p, |F p| ≤ C) :
    (∫ s in Set.Ioi 0, criticalAscendingResidual r K F s) =
      ∫ ξ, (ascendingJoint r K ξ).2 * integrateReverseWindow F (ascendingJoint r K ξ)
        ∂criticalBinaryPathLaw := by
  let P := criticalBinaryPathLaw
  let ν := volume.restrict (Set.Ioi (0 : ℝ))
  let l := criticalAscendingHeight r
  let h := criticalAscendingHeight (r + 1)
  let w := criticalAscendingWindow (r + 1) K
  let G : ℝ × (ℕ → ℝ) → ℝ :=
    {p | l p.2 ≤ p.1 ∧ p.1 < h p.2}.indicator fun p => F (h p.2 - p.1, w p.2)
  have hl := (measurable_criticalAscendingHeight r).comp
    (measurable_snd : Measurable (Prod.snd : ℝ × (ℕ → ℝ) → (ℕ → ℝ)))
  have hh := (measurable_criticalAscendingHeight (r + 1)).comp
    (measurable_snd : Measurable (Prod.snd : ℝ × (ℕ → ℝ) → (ℕ → ℝ)))
  have hG : Measurable G :=
    (hF.comp ((hh.sub measurable_fst).prodMk
      ((measurable_criticalAscendingWindow (r + 1) K).comp measurable_snd))).indicator
      ((measurableSet_le hl measurable_fst).inter (measurableSet_lt measurable_fst hh))
  have hGξ (ξ : ℕ → ℝ) : (fun s => G (s, ξ)) =
      (Set.Ico (l ξ) (h ξ)).indicator (fun s => F (h ξ - s, w ξ)) := by
    funext s
    rfl
  have hstrip : ∀ᵐ ξ ∂P, 0 ≤ l ξ ∧ l ξ < h ξ := by
    filter_upwards [criticalAscendingHeight_ae_nonneg r, ae_criticalBinary_unbounded_records]
      with ξ hξ hunbounded
    exact ⟨hξ, criticalAscendingHeight_strictMono hunbounded (Nat.lt_succ_self r)⟩
  have hint : Integrable G (ν.prod P) := by
    refine (integrable_prod_iff' hG.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [hstrip] with ξ hξ
      rw [hGξ, integrable_indicator_iff measurableSet_Ico]
      change Integrable _ (ν.restrict (Set.Ico (l ξ) (h ξ)))
      rw [show ν.restrict _ = volume.restrict (Set.Ioc (l ξ) (h ξ)) from
        restrict_positive_Ico_eq_Ioc hξ.1]
      exact IntegrableOn.of_bound (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
        (hF.comp ((measurable_const.sub measurable_id).prodMk
          measurable_const)).aestronglyMeasurable C
        (Filter.Eventually.of_forall fun s => by simpa only [Real.norm_eq_abs] using hC _)
    · have hmajor := ((integrable_criticalAscendingHeight (r + 1)).sub
        (integrable_criticalAscendingHeight r)).const_mul C
      apply hmajor.mono' (hG.norm.stronglyMeasurable.integral_prod_left'
        (μ := ν)).aestronglyMeasurable
      filter_upwards [hstrip] with ξ hξ
      simp_rw [congrFun (hGξ ξ), norm_indicator_eq_indicator_norm]
      rw [integral_indicator measurableSet_Ico,
        show ν.restrict _ = volume.restrict (Set.Ioc (l ξ) (h ξ)) from
          restrict_positive_Ico_eq_Ioc hξ.1]
      have hb := norm_setIntegral_le_of_norm_le_const
        (μ := volume) (s := Set.Ioc (l ξ) (h ξ))
        (f := fun s => ‖F (h ξ - s, w ξ)‖)
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
        (fun s _ => by simpa only [Real.norm_eq_abs, abs_abs] using hC (h ξ - s, w ξ))
      rw [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hξ.2.le)] at hb
      exact hb
  calc
    _ = ∫ s, ∫ ξ, G (s, ξ) ∂P ∂ν := by
      apply integral_congr_ae
      refine ae_of_all _ fun s => ?_
      have hA : MeasurableSet {ξ | l ξ ≤ s ∧ s < h ξ} :=
        (measurableSet_le (measurable_criticalAscendingHeight r) measurable_const).inter
          (measurableSet_lt measurable_const (measurable_criticalAscendingHeight (r + 1)))
      exact (integral_indicator (μ := P) (f := fun ξ => F (h ξ - s, w ξ)) hA).symm
    _ = ∫ ξ, ∫ s, G (s, ξ) ∂ν ∂P :=
      (integral_prod _ hint).symm.trans (integral_prod_symm _ hint)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hstrip] with ξ hξ
      rw [hGξ, integral_indicator measurableSet_Ico,
        show ν.restrict _ = volume.restrict (Set.Ioc (l ξ) (h ξ)) from
          restrict_positive_Ico_eq_Ioc hξ.1,
        integral_crossing_interval F (w ξ) hξ.2]
      rfl
private theorem criticalAscendingResidual_eq_biased_integral {r K : ℕ} (hK : K ≤ r)
    {F : ℝ × (Fin K → ℝ) → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ p, |F p| ≤ C) :
    ((1 + sharedShiftCriticalRate 2) / 2) *
      (∫ s in Set.Ioi 0, criticalAscendingResidual r K F s) =
        ∫ p, F (reverseExitLimitObservation K p)
          ∂unitIntervalMeasure.prod criticalRenewalBiasedPathLaw := by
  let G := fun p : (Fin K → ℝ) × ℝ => p.2 * integrateReverseWindow F p
  let J := fun S => integrateReverseWindow F (positiveJoint K S)
  have hG : Measurable G := measurable_snd.mul (measurable_integrateReverseWindow hF)
  have hJ : Measurable J := (measurable_integrateReverseWindow hF).comp
    (measurable_positiveJoint K)
  have hJbound (S : ℕ → ℝ) : |J S| ≤ C := by
    change |∫ u, F (u * criticalLastNewMinimumHeight S, fun j => S (j.val + 1))
      ∂unitIntervalMeasure| ≤ C
    rw [← Real.norm_eq_abs]
    simpa only [Measure.real, measure_univ, ENNReal.toReal_one, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := unitIntervalMeasure)
        (f := fun u => F (u * criticalLastNewMinimumHeight S, fun j => S (j.val + 1)))
        (C := C) (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hC _))
  let _ := criticalRenewalBiasedPathLaw_probability
  have htest := hF.comp (measurable_reverseExitLimitObservation K)
  have hint : Integrable (fun p => F (reverseExitLimitObservation K p))
      (unitIntervalMeasure.prod criticalRenewalBiasedPathLaw) :=
    Integrable.of_bound htest.aestronglyMeasurable C
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hC _)
  rw [integral_criticalAscendingResidual_joint hF hC,
    ← integral_map (measurable_ascendingJoint r K).aemeasurable hG.aestronglyMeasurable,
    criticalAscendingJoint_law hK,
    integral_map (measurable_positiveJoint K).aemeasurable hG.aestronglyMeasurable,
    integral_prod_symm _ hint]
  have heq (S : ℕ → ℝ) :
      (∫ u, F (reverseExitLimitObservation K (u, S)) ∂unitIntervalMeasure) = J S := by
    simp_rw [reverseExitLimitObservation_eq_height]
    rfl
  simp_rw [heq]
  rw [integral_criticalRenewalBiasedPathLaw hJ ⟨C, hJbound⟩,
    criticalFirstLadderHeightMean_eq_inv_rate, div_inv_eq_mul]
  exact mul_comm _ _
private theorem tendsto_criticalBinaryReverseExit_ordinary_window (K : ℕ)
    (F : ℝ × (Fin K → ℝ) → ℝ) (hF : ReverseExitTest K F) :
    Tendsto (fun L : ℝ => strictAboveReverseExitConditionalExpectation criticalBinaryPathLaw
      L 0 K F) atTop (𝓝 (∫ p, F (reverseExitLimitObservation K p)
        ∂unitIntervalMeasure.prod criticalRenewalBiasedPathLaw)) := by
  obtain ⟨hmF, ⟨C, hC⟩, _⟩ := (reverseExitTest_iff K F).mp hF
  rw [← criticalAscendingResidual_eq_biased_integral (r := K) le_rfl hmF hC]
  exact tendsto_criticalOrdinary_residual_integral le_rfl hmF hC

private theorem real_reverseOvershoot_tail {L x b : ℝ} (hxL : x ≤ L) (hb : 0 ≤ b) :
    criticalBinaryPathLaw.real {ξ | b < reverseOvershoot L x ξ} =
      Real.exp (-reverseRate * b) := by
  change (criticalBinaryPathLaw ((reverseOvershoot L x) ⁻¹' Set.Ioi b)).toReal = _
  rw [← Measure.map_apply (measurable_reverseOvershoot L x) measurableSet_Ioi,
    reverseOvershoot_law hxL, BGW.Probability.expMeasure_Ioi_of_nonneg reverseRate_pos hb,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, neg_mul]

private theorem reverseExitWeight_mass_identity {L x : ℝ} (hx : 0 ≤ x) (hxL : x < L) :
    criticalPositiveWalkWeight L * criticalBinaryPathLaw.real (killedUpperEvent L x) +
      reverseRate * (∫ ξ in killedUpperEvent L x, reverseOvershoot L x ξ
        ∂criticalBinaryPathLaw) = criticalPositiveWalkWeight x := by
  have hw : criticalPositiveWalkWeight x ≠ 0 := reverseWeight_pos hx |>.ne'
  have h := reverseExitWeight_normalized hx hxL
  change (∫ ξ in killedUpperEvent L x,
    (criticalPositiveWalkWeight L + reverseRate * reverseOvershoot L x ξ) /
      criticalPositiveWalkWeight x ∂criticalBinaryPathLaw) = 1 at h
  rw [integral_div, integral_add (integrable_const _)
    ((integrable_reverseOvershoot hxL.le).const_mul _).integrableOn,
    setIntegral_const, smul_eq_mul, integral_const_mul, div_eq_iff hw, one_mul] at h
  simpa only [mul_comm (criticalBinaryPathLaw.real (killedUpperEvent L x))
    (criticalPositiveWalkWeight L)] using h

private theorem killedUpperEvent_mass_le {L x : ℝ} (hx : 0 ≤ x) (hxL : x < L) :
    criticalBinaryPathLaw.real (killedUpperEvent L x) ≤
      criticalPositiveWalkWeight x / criticalPositiveWalkWeight L := by
  have hL := reverseWeight_pos (hx.trans hxL.le)
  apply (le_div_iff₀ hL).2
  have hO : 0 ≤ ∫ ξ in killedUpperEvent L x, reverseOvershoot L x ξ
      ∂criticalBinaryPathLaw :=
    integral_nonneg_of_ae (ae_mono Measure.restrict_le_self (ae_reverseOvershoot_nonneg hxL.le))
  linarith [reverseExitWeight_mass_identity hx hxL, mul_nonneg reverseRate_pos.le hO]

private theorem reverseOvershoot_tail_integral_tendsto :
    Tendsto (fun b : ℝ => ∫ z in Set.Ioi b, z ∂expMeasure reverseRate) atTop (𝓝 0) := by
  apply (binaryReverseExit_integrable_id_expMeasure reverseRate_pos).tendsto_setIntegral_nhds_zero
  have he : Tendsto (fun b : ℝ => Real.exp (-reverseRate * b)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr reverseRate_pos))
  have ht : Tendsto (fun b : ℝ => ENNReal.ofReal (Real.exp (-reverseRate * b))) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp he)
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
  simp only [Function.comp_apply, BGW.Probability.expMeasure_Ioi_of_nonneg reverseRate_pos hb,
    neg_mul]

private theorem reverseOvershoot_integral_le {L x b : ℝ} (hxL : x ≤ L) (hb : 0 ≤ b)
    {A : Set (ℕ → ℝ)} (hA : MeasurableSet A) :
    (∫ ξ in A, reverseOvershoot L x ξ ∂criticalBinaryPathLaw) ≤
      b * criticalBinaryPathLaw.real A + ∫ z in Set.Ioi b, z ∂expMeasure reverseRate := by
  let O := reverseOvershoot L x
  have hO : Measurable O := measurable_reverseOvershoot L x
  have hI : Integrable O criticalBinaryPathLaw := integrable_reverseOvershoot hxL
  let B := O ⁻¹' Set.Ioi b
  have hB : MeasurableSet B := hO measurableSet_Ioi
  have htail : (∫ ξ in B, O ξ ∂criticalBinaryPathLaw) =
      ∫ z in Set.Ioi b, z ∂expMeasure reverseRate := by
    rw [← reverseOvershoot_law hxL]
    exact (setIntegral_map measurableSet_Ioi
      (measurable_id.aestronglyMeasurable : AEStronglyMeasurable (fun z : ℝ => z) _)
      hO.aemeasurable).symm
  rw [← htail, ← integral_indicator hB, ← integral_indicator hA]
  have hconst : ∫ ξ, A.indicator (fun _ => b) ξ ∂criticalBinaryPathLaw =
      b * criticalBinaryPathLaw.real A := by
    rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_comm]
  rw [← hconst, ← integral_add ((integrable_const b).indicator hA) (hI.indicator hB)]
  apply integral_mono_ae (hI.indicator hA) ((integrable_const b).indicator hA |>.add
    (hI.indicator hB))
  filter_upwards [ae_reverseOvershoot_nonneg hxL] with ξ hξ
  by_cases ha : ξ ∈ A <;> by_cases hb' : ξ ∈ B
  · simp [ha, hb', hb]
  · have hle : O ξ ≤ b := le_of_not_gt hb'
    simpa [ha, hb'] using hle
  · simp [ha, hb', show 0 ≤ O ξ from hξ]
  · simp [ha, hb']

private theorem killedUpperEvent_mass_tendsto_zero {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun L : ℝ => criticalBinaryPathLaw.real (killedUpperEvent L x)) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
  · filter_upwards [eventually_gt_atTop x] with L hL using killedUpperEvent_mass_le hx hL
  · have hR : Tendsto (fun L : ℝ => criticalPositiveWalkWeight L) atTop atTop := by
      have ht : Tendsto (fun L : ℝ => 1 + reverseRate * L) atTop atTop :=
        tendsto_const_nhds.add_atTop ((tendsto_const_mul_atTop_of_pos reverseRate_pos).2 tendsto_id)
      apply ht.congr'
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
      exact (criticalPositiveWeight_affine hL).symm
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hR).const_mul
      (criticalPositiveWalkWeight x)

private theorem killedUpperEvent_overshoot_tendsto_zero {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun L : ℝ => ∫ ξ in killedUpperEvent L x, reverseOvershoot L x ξ
      ∂criticalBinaryPathLaw) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨b, hB⟩ := eventually_atTop.1 ((eventually_ge_atTop (0 : ℝ)).and
    ((tendsto_order.1 reverseOvershoot_tail_integral_tendsto).2 (ε / 2) (by positivity)))
  obtain ⟨hb, htail⟩ := hB b le_rfl
  have hmass := (tendsto_order.1 ((killedUpperEvent_mass_tendsto_zero hx).const_mul b)).2
    (ε / 2) (by simp [hε])
  filter_upwards [eventually_gt_atTop x, hmass] with L hL hM
  have hnonneg : 0 ≤ ∫ ξ in killedUpperEvent L x, reverseOvershoot L x ξ
      ∂criticalBinaryPathLaw :=
    integral_nonneg_of_ae (ae_mono Measure.restrict_le_self (ae_reverseOvershoot_nonneg hL.le))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  linarith [reverseOvershoot_integral_le hL.le hb (measurableSet_killedUpperEvent L x)]
private theorem killedUpperEvent_scaled_mass_tendsto_one {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun L : ℝ => criticalPositiveWalkWeight L / criticalPositiveWalkWeight x *
      criticalBinaryPathLaw.real (killedUpperEvent L x)) atTop (𝓝 1) := by
  have hw := (reverseWeight_pos hx).ne'
  have h := (killedUpperEvent_overshoot_tendsto_zero hx).const_mul
    (reverseRate / criticalPositiveWalkWeight x)
  have h' := tendsto_const_nhds (x := (1 : ℝ)) |>.sub h
  simp only [mul_zero, sub_zero] at h'
  apply h'.congr'
  filter_upwards [eventually_gt_atTop x] with L hL
  have hid := reverseExitWeight_mass_identity hx hL
  have he : criticalPositiveWalkWeight x -
      reverseRate * (∫ ξ in killedUpperEvent L x, reverseOvershoot L x ξ
        ∂criticalBinaryPathLaw) =
        criticalPositiveWalkWeight L * criticalBinaryPathLaw.real (killedUpperEvent L x) :=
    sub_eq_iff_eq_add.mpr hid.symm
  calc
    _ = (criticalPositiveWalkWeight x -
      reverseRate * (∫ ξ in killedUpperEvent L x, reverseOvershoot L x ξ
        ∂criticalBinaryPathLaw)) / criticalPositiveWalkWeight x := by field_simp
    _ = _ := by rw [he]; ring
private theorem reverseOvershoot_integral {L x : ℝ} (hxL : x ≤ L) :
    (∫ ξ, reverseOvershoot L x ξ ∂criticalBinaryPathLaw) =
      ∫ z, z ∂expMeasure reverseRate := by
  rw [← reverseOvershoot_law hxL]
  exact (integral_map (measurable_reverseOvershoot L x).aemeasurable
    (measurable_id.aestronglyMeasurable : AEStronglyMeasurable (fun z : ℝ => z) _)).symm
private theorem killedUpperEvent_compl_mass_le {L y : ℝ} (hy : 0 ≤ y) (hyL : y < L) :
    criticalBinaryPathLaw.real (killedUpperEvent L y)ᶜ ≤
      reverseRate * (L - y + ∫ z, z ∂expMeasure reverseRate) /
        criticalPositiveWalkWeight L := by
  have hpos := reverseWeight_pos (hy.trans hyL.le)
  have hO := setIntegral_le_integral (s := killedUpperEvent L y)
    (integrable_reverseOvershoot hyL.le) (ae_reverseOvershoot_nonneg hyL.le)
  rw [reverseOvershoot_integral hyL.le] at hO
  have hid := reverseExitWeight_mass_identity hy hyL
  rw [measureReal_compl (measurableSet_killedUpperEvent L y), probReal_univ]
  apply (le_div_iff₀ hpos).2
  have hR : criticalPositiveWalkWeight L - criticalPositiveWalkWeight y =
      reverseRate * (L - y) := by
    rw [criticalPositiveWeight_affine (hy.trans hyL.le), criticalPositiveWeight_affine hy]
    unfold reverseRate
    ring
  linarith [mul_le_mul_of_nonneg_left hO reverseRate_pos.le,
    mul_sub (criticalPositiveWalkWeight L) 1 (criticalBinaryPathLaw.real (killedUpperEvent L y))]
private theorem reverseEarlyExit_le {L y b : ℝ} (hb : b ≤ L - y) (K : ℕ) :
    criticalBinaryPathLaw.real {ξ | firstStrictAbove L (walkPositions y ξ) ≤ (K : ℕ∞)} ≤
      criticalBinaryPathLaw.real (strictAboveHistoryEvent b 0 K)ᶜ := by
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ξ hξ
  rw [strictAboveHistoryEvent_zero_eq]
  change ¬ (K : ℕ∞) < firstStrictAbove b (walkPositions 0 ξ)
  apply not_lt_of_ge
  rw [firstStrictAbove_eq_hittingAfter]
  change firstStrictAbove L (walkPositions y ξ) ≤ (K : ℕ∞) at hξ
  rw [firstStrictAbove_eq_hittingAfter] at hξ
  obtain ⟨n, ⟨hn0, hnK⟩, hn⟩ := MeasureTheory.hittingAfter_le_iff.mp hξ
  refine (MeasureTheory.hittingAfter_le_iff).mpr ⟨n, ⟨hn0, hnK⟩, ?_⟩
  change L < walkPositions y ξ n at hn
  change b < walkPositions 0 ξ n
  rw [reverseWalk_translate y] at hn
  linarith
private theorem reverseEarlyExit_bound_tendsto_zero (K : ℕ) :
    Tendsto (fun b : ℝ => criticalBinaryPathLaw.real (strictAboveHistoryEvent b 0 K)ᶜ)
      atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_strictAboveHistoryMass_ordinary le_rfl K)
  simp only [sub_self] at h
  apply h.congr'
  filter_upwards with b
  rw [measureReal_compl (measurableSet_strictAboveHistoryEvent b 0 K), probReal_univ]
  rfl
/-! ## The intermediate barrier -/
private def reverseRestartBarrier (L : ℝ) : ℝ := L - 2 * √L
private theorem tendsto_reverseRestartBarrier : Tendsto reverseRestartBarrier atTop atTop := by
  have h : Tendsto (fun L : ℝ => L / 2) atTop atTop := by
    simpa only [div_eq_mul_inv, id_eq] using
      tendsto_id.atTop_mul_const (by norm_num : 0 < (2 : ℝ)⁻¹)
  apply tendsto_atTop_mono' _ ?_ h
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    (tendsto_atTop.1 Real.tendsto_sqrt_atTop 4)] with L hL hs
  have hs' := Real.sq_sqrt hL
  have hprod := mul_nonneg (sub_nonneg.mpr hs) (Real.sqrt_nonneg L)
  unfold reverseRestartBarrier
  nlinarith
private theorem tendsto_reverseWeight_div_barrier :
    Tendsto (fun L : ℝ => criticalPositiveWalkWeight L / L) atTop (𝓝 reverseRate) := by
  have h := tendsto_inv_atTop_zero.add (tendsto_const_nhds (x := reverseRate))
  simp only [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  rw [criticalPositiveWeight_affine hL.le]
  change L⁻¹ + reverseRate = (1 + reverseRate * L) / L
  field_simp
private theorem tendsto_reverseRestartBarrier_div :
    Tendsto (fun L : ℝ => reverseRestartBarrier L / L) atTop (𝓝 1) := by
  have ht := (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul 2
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub ht
  simp only [mul_zero, sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  have hs := Real.sqrt_pos.2 hL
  have hsq := Real.sq_sqrt hL.le
  unfold reverseRestartBarrier
  simp only [Function.comp_apply]
  field_simp
  nlinarith
private theorem tendsto_reverseWeight_restart_ratio :
    Tendsto (fun L : ℝ => criticalPositiveWalkWeight L /
      criticalPositiveWalkWeight (reverseRestartBarrier L)) atTop (𝓝 1) := by
  have hs :
      Tendsto (fun L : ℝ => criticalPositiveWalkWeight (reverseRestartBarrier L) / L)
        atTop (𝓝 reverseRate) := by
    have h := (tendsto_reverseWeight_div_barrier.comp tendsto_reverseRestartBarrier).mul
      tendsto_reverseRestartBarrier_div
    simp only [mul_one] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      tendsto_atTop.1 tendsto_reverseRestartBarrier 1] with L hL hS
    have hh : reverseRestartBarrier L ≠ 0 := ne_of_gt (zero_lt_one.trans_le hS)
    simp only [Function.comp_apply]
    field_simp
  have ht := tendsto_reverseWeight_div_barrier.div hs reverseRate_pos.ne'
  rw [div_self reverseRate_pos.ne'] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    tendsto_atTop.1 tendsto_reverseRestartBarrier 0] with L hL hS
  have hR := (reverseWeight_pos hS).ne'
  change (criticalPositiveWalkWeight L / L) /
    (criticalPositiveWalkWeight (reverseRestartBarrier L) / L) = _
  field_simp
private theorem tendsto_reverseRestart_untrimmed_mass {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun L : ℝ => criticalPositiveWalkWeight L / criticalPositiveWalkWeight x *
      criticalBinaryPathLaw.real (killedUpperEvent (reverseRestartBarrier L) x))
        atTop (𝓝 1) := by
  have h := tendsto_reverseWeight_restart_ratio.mul
    ((killedUpperEvent_scaled_mass_tendsto_one hx).comp tendsto_reverseRestartBarrier)
  simp only [mul_one] at h
  apply h.congr'
  filter_upwards [tendsto_atTop.1 tendsto_reverseRestartBarrier 0] with L hS
  have hR := (reverseWeight_pos hS).ne'
  simp only [Function.comp_apply]
  field_simp
private theorem tendsto_reverseRestart_scaled_tail {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun L : ℝ => criticalPositiveWalkWeight L / criticalPositiveWalkWeight x *
      Real.exp (-reverseRate * √L)) atTop (𝓝 0) := by
  have hscaled := (tendsto_const_mul_atTop_of_pos reverseRate_pos).2 Real.tendsto_sqrt_atTop
  have hpow := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hscaled
  have hpow' : Tendsto (fun L : ℝ => L * Real.exp (-reverseRate * √L)) atTop (𝓝 0) := by
    have ht := hpow.const_mul (reverseRate ^ 2)⁻¹
    simp only [mul_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
    simp only [Function.comp_apply, neg_mul, mul_pow, Real.sq_sqrt hL]
    rw [mul_assoc (reverseRate ^ 2) L, ← mul_assoc ((reverseRate ^ 2)⁻¹) (reverseRate ^ 2),
      inv_mul_cancel₀ (pow_ne_zero _ reverseRate_pos.ne'), one_mul]
  have hexp : Tendsto (fun L : ℝ => Real.exp (-reverseRate * √L)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (Real.tendsto_sqrt_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr reverseRate_pos))
  have ht := (hexp.add (hpow'.const_mul reverseRate)).div_const (criticalPositiveWalkWeight x)
  simp only [mul_zero, add_zero, zero_div] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
  rw [criticalPositiveWeight_affine hL]
  change _ = (1 + reverseRate * L) / criticalPositiveWalkWeight x * _
  have hw := (reverseWeight_pos hx).ne'
  field_simp
private theorem tendsto_reverseRestart_good_mass {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun L : ℝ => criticalPositiveWalkWeight L / criticalPositiveWalkWeight x *
      criticalBinaryPathLaw.real (killedUpperEvent (reverseRestartBarrier L) x ∩
        {ξ | reverseOvershoot (reverseRestartBarrier L) x ξ ≤ √L})) atTop (𝓝 1) := by
  let d (L : ℝ) := killedUpperEvent (reverseRestartBarrier L) x ∩
    {ξ | √L < reverseOvershoot (reverseRestartBarrier L) x ξ}
  have hz : Tendsto (fun L : ℝ => criticalPositiveWalkWeight L / criticalPositiveWalkWeight x *
      criticalBinaryPathLaw.real (d L)) atTop (𝓝 0) := by
    apply squeeze_zero' ?_ ?_ (tendsto_reverseRestart_scaled_tail hx)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
      exact mul_nonneg (div_nonneg (reverseWeight_pos hL).le (reverseWeight_pos hx).le)
        ENNReal.toReal_nonneg
    · filter_upwards [eventually_ge_atTop (0 : ℝ),
        tendsto_atTop.1 tendsto_reverseRestartBarrier x] with L hL hxL
      have hb := real_reverseOvershoot_tail hxL (Real.sqrt_nonneg L)
      rw [← hb]
      exact mul_le_mul_of_nonneg_left (measureReal_mono Set.inter_subset_right)
        (div_nonneg (reverseWeight_pos hL).le (reverseWeight_pos hx).le)
  have ht := (tendsto_reverseRestart_untrimmed_mass hx).sub hz
  simp only [sub_zero] at ht
  apply ht.congr'
  filter_upwards with L
  have hsub : d L ⊆ killedUpperEvent (reverseRestartBarrier L) x := Set.inter_subset_left
  have hd : MeasurableSet (d L) := (measurableSet_killedUpperEvent _ _).inter
    ((measurable_reverseOvershoot _ _) measurableSet_Ioi)
  have heq : killedUpperEvent (reverseRestartBarrier L) x \ d L =
      killedUpperEvent (reverseRestartBarrier L) x ∩
        {ξ | reverseOvershoot (reverseRestartBarrier L) x ξ ≤ √L} := by
    ext ξ
    by_cases hξ : ξ ∈ killedUpperEvent (reverseRestartBarrier L) x <;>
      simp [d, hξ, not_lt]
  rw [← heq, measureReal_sdiff hsub hd, mul_sub]
private theorem reverseKilled_history_inter {L y : ℝ} {K : ℕ} {ξ : ℕ → ℝ} :
    ξ ∈ killedUpperHistory L y K ↔
      ξ ∈ killedUpperEvent L y ∧ ξ ∈ strictAboveHistoryEvent (L - y) 0 K := by
  rw [strictAboveHistoryEvent_eq]
  change ξ ∈ killedUpperHistory L y K ↔
    ξ ∈ killedUpperEvent L y ∧ (K : ℕ∞) < firstStrictAbove (L - y) (walkPositions 0 ξ)
  rw [← reverseHit_translate]
  constructor
  · intro h
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp h
    refine ⟨Set.mem_iUnion.mpr ⟨n, hn⟩, ?_⟩
    rw [(mem_upperExitCell_iff L y n ξ).mp hn.1, ENat.natCast_lt_natCast]
    exact n.property
  · rintro ⟨h, hK⟩
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp h
    rw [(mem_upperExitCell_iff L y n ξ).mp hn.1, ENat.natCast_lt_natCast] at hK
    exact Set.mem_iUnion.mpr ⟨⟨n, hK⟩, hn⟩
private theorem reverseContinuation_eq_indicator {K : ℕ} (L y : ℝ)
    (F : ℝ × (Fin K → ℝ) → ℝ) :
    (fun ξ => reverseContinuation L F (y, ξ)) =
      (killedUpperEvent L y ∩ strictAboveHistoryEvent (L - y) 0 K).indicator
        (fun ξ => F (strictAboveReverseExit (L - y) 0 K ξ)) := by
  funext ξ
  by_cases hξ : ξ ∈ killedUpperHistory L y K
  · have hm : ξ ∈ killedUpperEvent L y ∩ strictAboveHistoryEvent (L - y) 0 K :=
      reverseKilled_history_inter.mp hξ
    rw [reverseContinuation_apply hξ, Set.indicator_of_mem hm]
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hξ
    have ht := (mem_upperExitCell_iff L y n ξ).mp hn.1
    rw [strictAboveReverseExit_eq_of_hit _ _ _ _ _ ht n.property.le,
      strictAboveReverseExit_eq_of_hit _ _ _ _ _ ((reverseHit_translate L y ξ).symm.trans ht)
        n.property.le]
    congr 1
    apply Prod.ext
    · rw [reverseWalk_translate y]
      ring
    · funext j
      simp only [reverseWalk_translate y]
      ring
  · have hm : ξ ∉ killedUpperEvent L y ∩ strictAboveHistoryEvent (L - y) 0 K :=
      mt reverseKilled_history_inter.mpr hξ
    have he : (y, ξ) ∉ {p : ℝ × (ℕ → ℝ) | p.2 ∈ killedUpperHistory L p.1 K} := hξ
    rw [Set.indicator_of_notMem hm, reverseContinuation, Set.indicator_of_notMem he]
private theorem reverseContinuation_error {L y C : ℝ} {K : ℕ}
    {F : ℝ × (Fin K → ℝ) → ℝ} (hF : Measurable F) (hC : ∀ v, |F v| ≤ C) :
    |(∫ η, reverseContinuation L F (y, η) ∂criticalBinaryPathLaw) -
      (∫ η in strictAboveHistoryEvent (L - y) 0 K,
        F (strictAboveReverseExit (L - y) 0 K η) ∂criticalBinaryPathLaw)| ≤
      C * criticalBinaryPathLaw.real (killedUpperEvent L y)ᶜ := by
  let A := strictAboveHistoryEvent (L - y) 0 K
  let B := killedUpperEvent L y
  let f := fun ξ => F (strictAboveReverseExit (L - y) 0 K ξ)
  have hA := measurableSet_strictAboveHistoryEvent (L - y) 0 K
  have hB := measurableSet_killedUpperEvent L y
  have hI : Integrable f criticalBinaryPathLaw := reverseTest_integrable hF hC
  rw [reverseContinuation_eq_indicator, integral_indicator (hB.inter hA)]
  change |(∫ ξ in B ∩ A, f ξ ∂criticalBinaryPathLaw) -
    (∫ ξ in A, f ξ ∂criticalBinaryPathLaw)| ≤ _
  rw [abs_sub_comm, ← setIntegral_sdiff (hB.inter hA) hI.integrableOn
    Set.inter_subset_right]
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := C) (measure_lt_top _ _) ?_).trans ?_
  · intro ξ _
    rw [Real.norm_eq_abs]
    exact hC _
  · apply mul_le_mul_of_nonneg_left _ ((abs_nonneg (F 0)).trans (hC 0))
    exact measureReal_mono (fun ξ hξ hBξ => hξ.2 ⟨hBξ, hξ.1⟩) (measure_ne_top _ _)
private def reverseGoodPrefix (ell b x : ℝ) (n : ℕ) : Set (ℕ → ℝ) :=
  survivingUpperExit ell x n ∩ {ξ | walkPositions x ξ n ≤ ell + b}
private theorem measurableSet_reverseGoodPrefix (ell b x : ℝ) (n : ℕ) :
    MeasurableSet (reverseGoodPrefix ell b x n) :=
  (measurableSet_survivingUpperExit _ _ _).inter
    (measurableSet_le (measurable_walkPositions x n) measurable_const)
private def reverseGood (ell b x : ℝ) : Set (ℕ → ℝ) :=
  killedUpperEvent ell x ∩ {ξ | reverseOvershoot ell x ξ ≤ b}
private theorem reverseGood_eq_iUnion (ell b x : ℝ) :
    reverseGood ell b x = ⋃ n, reverseGoodPrefix ell b x n := by
  ext ξ
  change (ξ ∈ killedUpperEvent ell x ∧ reverseOvershoot ell x ξ ≤ b) ↔ _
  simp only [killedUpperEvent, Set.mem_iUnion, reverseGoodPrefix, Set.mem_inter_iff,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨n, hn⟩, hO⟩
    rw [reverseOvershoot_of_hit ((mem_upperExitCell_iff ell x n ξ).mp hn.1)] at hO
    exact ⟨n, hn, by linarith⟩
  · rintro ⟨n, hn, hO⟩
    refine ⟨⟨n, hn⟩, ?_⟩
    rw [reverseOvershoot_of_hit ((mem_upperExitCell_iff ell x n ξ).mp hn.1)]
    linarith
private def reverseRetainedCell (ell b L x : ℝ) (K n : ℕ) : Set (ℕ → ℝ) :=
  reverseGoodPrefix ell b x n ∩ {ξ | BGW.Probability.RealWalk.shift n ξ ∈
    killedUpperHistory L (walkPositions x ξ n) K}
private def reverseRetained (ell b L x : ℝ) (K : ℕ) : Set (ℕ → ℝ) :=
  ⋃ n, reverseRetainedCell ell b L x K n
private theorem measurableSet_reverseRetainedCell (ell b L x : ℝ) (K n : ℕ) :
    MeasurableSet (reverseRetainedCell ell b L x K n) :=
  (measurableSet_reverseGoodPrefix _ _ _ _).inter
    (((measurable_walkPositions x n).prodMk (BGW.Probability.RealWalk.measurable_shift n))
      (measurableSet_joint_killedUpperHistory L K))
private theorem reverseRetainedCell_exit {ell b L x : ℝ} (h : ell ≤ L)
    {K n : ℕ} {ξ : ℕ → ℝ} (hξ : ξ ∈ reverseRetainedCell ell b L x K n) :
    ξ ∈ killedUpperHistory L x K ∧
      strictAboveReverseExit L x K ξ =
        strictAboveReverseExit L (walkPositions x ξ n) K
          (BGW.Probability.RealWalk.shift n ξ) := by
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hξ.2
  have hn := (survivingUpperExit_restart_iff h hξ.1.1 m).mpr hm
  have hK : K < (m : ℕ) := m.property
  refine ⟨Set.mem_iUnion.mpr ⟨⟨n + (m : ℕ), by omega⟩, hn⟩, ?_⟩
  rw [strictAboveReverseExit_eq_of_hit _ _ _ _ _
      ((mem_upperExitCell_iff L x _ ξ).mp hn.1) (by omega),
    strictAboveReverseExit_eq_of_hit _ _ _ _ _ ((mem_upperExitCell_iff _ _ _ _).mp hm.1) hK.le]
  simp only [reverseWalk_restart]
  congr 1
  funext j
  have hj : j.val + 1 ≤ (m : ℕ) := by have := j.isLt; omega
  rw [Nat.add_sub_assoc hj]
private theorem integral_reverseGoodPrefix_restart {ell b x : ℝ} (n : ℕ)
    {G : ℝ × (ℕ → ℝ) → ℝ} (hG : Measurable G) {C : ℝ} (hC : ∀ p, |G p| ≤ C) :
    (∫ ξ in reverseGoodPrefix ell b x n,
      G (walkPositions x ξ n, BGW.Probability.RealWalk.shift n ξ) ∂criticalBinaryPathLaw) =
      ∫ ξ in reverseGoodPrefix ell b x n,
        (∫ η, G (walkPositions x ξ n, η) ∂criticalBinaryPathLaw) ∂criticalBinaryPathLaw := by
  let P := criticalBinaryPathLaw
  let ν : ProbabilityMeasure ℝ := ⟨criticalBinaryStepLaw, inferInstance⟩
  let px := BGW.Probability.RealWalk.prefixVec n
  let sh := BGW.Probability.RealWalk.shift n
  let e := extendPrefix n
  let D := reverseGoodPrefix ell b x n
  let H : (Fin n → ℝ) × (ℕ → ℝ) → ℝ :=
    (Prod.fst ⁻¹' (e ⁻¹' D)).indicator (fun p => G (walkPositions x (e p.1) n, p.2))
  have hD := measurableSet_reverseGoodPrefix ell b x n
  have hp := BGW.Probability.RealWalk.measurable_prefixVec n
  have hs := BGW.Probability.RealWalk.measurable_shift n
  have he := measurable_extendPrefix n
  have hH : Measurable H := (hG.comp
    ((((measurable_walkPositions x n).comp he).comp measurable_fst).prodMk measurable_snd))
      |>.indicator (measurable_fst (he hD))
  have hHbound (p) : |H p| ≤ C := by
    by_cases h : e p.1 ∈ D
    · simpa [H, h] using hC (walkPositions x (e p.1) n, p.2)
    · simpa [H, h] using (abs_nonneg (G (0, 0))).trans (hC (0, 0))
  have hpos (ξ : ℕ → ℝ) (j : ℕ) (hj : j ≤ n) :
      walkPositions x (e (px ξ)) j = walkPositions x ξ j := by
    simp only [reverseWalk_translate x, e, px]
    rw [walkPositions_eq_of_prefix (prefixVec_extendPrefix n _) j hj]
  have hmem (ξ : ℕ → ℝ) : e (px ξ) ∈ D ↔ ξ ∈ D := by
    simp only [D, reverseGoodPrefix, survivingUpperExit, Set.mem_inter_iff, Set.mem_ofPred_eq,
      mem_upperExitCell_iff, firstStrictAbove_eq_coe_iff]
    have hb : (∀ j < n, walkPositions x (e (px ξ)) j ≤ ell) ↔
        ∀ j < n, walkPositions x ξ j ≤ ell :=
      forall_congr' fun j => forall_congr' fun hj => by rw [hpos ξ j hj.le]
    have hs : (∀ j ≤ n, 0 ≤ walkPositions x (e (px ξ)) j) ↔
        ∀ j ≤ n, 0 ≤ walkPositions x ξ j :=
      forall_congr' fun j => forall_congr' fun hj => by rw [hpos ξ j hj]
    rw [hb, hs, hpos ξ n le_rfl]
  have hsec (ξ η : ℕ → ℝ) :
      H (px ξ, η) = D.indicator (fun ξ => G (walkPositions x ξ n, η)) ξ := by
    by_cases hξ : ξ ∈ D
    · have h := (hmem ξ).mpr hξ
      simp [H, h, hξ, hpos ξ n le_rfl]
    · have h := mt (hmem ξ).mp hξ
      simp [H, h, hξ]
  have hmap : P.map (fun ξ => (px ξ, sh ξ)) = (P.map px).prod P := by
    have hind : IndepFun px sh P := BGW.Probability.RealWalk.indepFun_prefix_shift ν n
    have hshift : P.map sh = P := BGW.Probability.RealWalk.iidLaw_map_shift ν n
    exact (hind.map_prod_eq_prod_map_map hp.aemeasurable hs.aemeasurable).trans
      (congrArg (fun μ => (P.map px).prod μ) hshift)
  have hi : Integrable H ((P.map px).prod P) := by
    let _ : IsProbabilityMeasure (P.map px) :=
      (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).2 inferInstance
    exact Integrable.of_bound hH.aestronglyMeasurable C
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hHbound p)
  rw [← integral_indicator hD]
  calc
    _ = ∫ ξ, H (px ξ, sh ξ) ∂P := by
      apply integral_congr_ae
      exact ae_of_all _ fun ξ => by
        change D.indicator (fun v => G (walkPositions x v n, sh v)) ξ = H (px ξ, sh ξ)
        rw [hsec ξ (sh ξ)]
        by_cases hξ : ξ ∈ D <;> simp [hξ]
    _ = ∫ p, H p ∂(P.map px).prod P := by
      rw [← hmap, integral_map (hp.prodMk hs).aemeasurable hH.aestronglyMeasurable]
    _ = _ := by
      rw [integral_prod H hi, integral_map hp.aemeasurable
        hH.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable, ← integral_indicator hD]
      apply integral_congr_ae
      refine ae_of_all _ fun ξ => ?_
      change (∫ η, H (px ξ, η) ∂P) =
        D.indicator (fun v => ∫ η, G (walkPositions x v n, η) ∂P) ξ
      simp_rw [hsec ξ]
      by_cases hξ : ξ ∈ D <;> simp [hξ]
private theorem integral_reverseRetained {ell b L x : ℝ} (h : ell ≤ L)
    {K : ℕ} {F : ℝ × (Fin K → ℝ) → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ v, |F v| ≤ C) :
    (∫ ξ in reverseRetained ell b L x K, F (strictAboveReverseExit L x K ξ)
      ∂criticalBinaryPathLaw) =
      ∫ ξ in reverseGood ell b x,
        (∫ η, reverseContinuation L F (ell + reverseOvershoot ell x ξ, η)
          ∂criticalBinaryPathLaw) ∂criticalBinaryPathLaw := by
  let P := criticalBinaryPathLaw
  let D n := reverseGoodPrefix ell b x n
  let A n := reverseRetainedCell ell b L x K n
  let G := reverseContinuation L F
  let f := fun ξ => F (strictAboveReverseExit L x K ξ)
  let g := fun ξ => ∫ η, G (ell + reverseOvershoot ell x ξ, η) ∂P
  have hG := measurable_reverseContinuation L hF
  have hg : AEStronglyMeasurable g P :=
    (hG.stronglyMeasurable.integral_prod_right'.comp_measurable
      (measurable_const.add (measurable_reverseOvershoot ell x))).aestronglyMeasurable
  have hgi : Integrable g P := Integrable.of_bound hg C (ae_of_all _ fun ξ => by
    simpa only [probReal_univ, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := P) (f := fun η =>
        G (ell + reverseOvershoot ell x ξ, η))
        (ae_of_all _ fun η => by rw [Real.norm_eq_abs]; exact reverseContinuation_bound hC _)))
  have hdisj : Pairwise (fun i j => Disjoint (D i) (D j)) :=
    (pairwiseDisjoint_survivingUpperExit ell x).mono fun _ _ h =>
      h.mono Set.inter_subset_left Set.inter_subset_left
  have hA n := measurableSet_reverseRetainedCell ell b L x K n
  have hD n := measurableSet_reverseGoodPrefix ell b x n
  change (∫ ξ in ⋃ n, A n, f ξ ∂P) = ∫ ξ in reverseGood ell b x, g ξ ∂P
  rw [reverseGood_eq_iUnion, integral_iUnion hD hdisj hgi.integrableOn,
    integral_iUnion hA (hdisj.mono fun _ _ h =>
      h.mono Set.inter_subset_left Set.inter_subset_left)
      (reverseTest_integrable hF hC).integrableOn]
  apply tsum_congr
  intro n
  calc
    _ = ∫ ξ in D n, G (walkPositions x ξ n, BGW.Probability.RealWalk.shift n ξ) ∂P := by
      rw [← integral_indicator (hA n), ← integral_indicator (hD n)]
      apply integral_congr_ae
      refine ae_of_all _ fun ξ => ?_
      by_cases hd : ξ ∈ D n
      · rw [Set.indicator_of_mem hd]
        by_cases ha : ξ ∈ A n
        · rw [Set.indicator_of_mem ha]
          dsimp only [f, G]
          rw [reverseContinuation_apply ha.2, (reverseRetainedCell_exit h ha).2]
        · rw [Set.indicator_of_notMem ha]
          dsimp only [G]
          have hb : (walkPositions x ξ n, BGW.Probability.RealWalk.shift n ξ) ∉
              {p : ℝ × (ℕ → ℝ) | p.2 ∈ killedUpperHistory L p.1 K} := fun he => ha ⟨hd, he⟩
          rw [reverseContinuation, Set.indicator_of_notMem hb]
      · rw [Set.indicator_of_notMem hd, Set.indicator_of_notMem (fun ha : ξ ∈ A n => hd ha.1)]
    _ = ∫ ξ in D n, (∫ η, G (walkPositions x ξ n, η) ∂P) ∂P :=
      integral_reverseGoodPrefix_restart n hG (reverseContinuation_bound hC)
    _ = _ := by
      apply setIntegral_congr_fun (hD n)
      intro ξ hξ
      have he := reverseOvershoot_of_hit ((mem_upperExitCell_iff ell x n ξ).mp hξ.1.1)
      have he' : ell + reverseOvershoot ell x ξ = walkPositions x ξ n := by rw [he]; ring
      simp only [g, he']
private theorem tendsto_reverse_restart_killing_bound :
    Tendsto (fun L : ℝ => reverseRate * (2 * √L + ∫ z, z ∂expMeasure reverseRate) /
      criticalPositiveWalkWeight L) atTop (𝓝 0) := by
  have h := ((tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul 2).add
    (tendsto_inv_atTop_zero.const_mul (∫ z, z ∂expMeasure reverseRate))
  simp only [mul_zero, zero_add] at h
  have ht := (h.const_mul reverseRate).div tendsto_reverseWeight_div_barrier reverseRate_pos.ne'
  simp only [mul_zero, zero_div] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  change reverseRate * (2 * (√L)⁻¹ + (∫ z, z ∂expMeasure reverseRate) * L⁻¹) /
    (criticalPositiveWalkWeight L / L) = _
  have hr : (√L)⁻¹ = √L / L := by
    field_simp [(Real.sqrt_pos.2 hL).ne', hL.ne']
    nlinarith [Real.sq_sqrt hL.le]
  rw [hr]
  field_simp [hL.ne', (reverseWeight_pos hL.le).ne']
private theorem reverseRetained_subset {ell b L x : ℝ} (h : ell ≤ L) (K : ℕ) :
    reverseRetained ell b L x K ⊆ killedUpperHistory L x K := by
  intro ξ hξ
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hξ
  exact (reverseRetainedCell_exit h hn).1
private theorem tendsto_reverseRetained_test {x : ℝ} (hx : 0 ≤ x) {K : ℕ}
    {F : ℝ × (Fin K → ℝ) → ℝ} (hF : Measurable F) {C z : ℝ} (hC : ∀ v, |F v| ≤ C)
    (hOrdinary : Tendsto (fun t : ℝ => ∫ ξ in strictAboveHistoryEvent t 0 K,
      F (strictAboveReverseExit t 0 K ξ) ∂criticalBinaryPathLaw) atTop (𝓝 z)) :
    Tendsto (fun L : ℝ => criticalPositiveWalkWeight L / criticalPositiveWalkWeight x *
      (∫ ξ in reverseRetained (reverseRestartBarrier L) (√L) L x K,
        F (strictAboveReverseExit L x K ξ) ∂criticalBinaryPathLaw)) atTop (𝓝 z) := by
  let P := criticalBinaryPathLaw
  let ell := reverseRestartBarrier
  let a := fun L => criticalPositiveWalkWeight L / criticalPositiveWalkWeight x
  let A := fun L => reverseGood (ell L) (√L) x
  let b := fun L : ℝ => C * (reverseRate * (2 * √L + ∫ z, z ∂expMeasure reverseRate) /
    criticalPositiveWalkWeight L)
  let J := fun L => ∫ ξ in reverseRetained (ell L) (√L) L x K,
    F (strictAboveReverseExit L x K ξ) ∂P
  have ha := tendsto_reverseRestart_good_mass hx
  have hb : Tendsto b atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_reverse_restart_killing_bound.const_mul C
  have hC0 := (abs_nonneg (F 0)).trans (hC 0)
  have hd : Tendsto (fun L => a L * J L - z * (a L * P.real (A L))) atTop (𝓝 0) := by
    apply Metric.tendsto_atTop.2
    intro ε hε
    obtain ⟨B, hB⟩ := Metric.tendsto_atTop.1 hOrdinary (ε / 4) (by positivity)
    apply eventually_atTop.1
    filter_upwards [eventually_gt_atTop (0 : ℝ), tendsto_atTop.1 Real.tendsto_sqrt_atTop B,
      tendsto_atTop.1 tendsto_reverseRestartBarrier 0,
      (tendsto_order.1 ha).2 2 (by norm_num), (tendsto_order.1 hb).2 (ε / 4) (by positivity)]
      with L hL hB' hell hmass hErr
    have hEll : ell L ≤ L := by dsimp [ell, reverseRestartBarrier]; linarith [Real.sqrt_nonneg L]
    rw [Real.dist_eq, sub_zero]
    change |a L * J L - z * (a L * P.real (A L))| < ε
    have hscale : 0 ≤ a L := div_nonneg (reverseWeight_pos hL.le).le (reverseWeight_pos hx).le
    rw [show a L * J L - z * (a L * P.real (A L)) =
      a L * (J L - P.real (A L) • z) by simp only [smul_eq_mul]; ring,
      abs_mul, abs_of_nonneg hscale]
    dsimp only [J]
    rw [integral_reverseRetained hEll hF hC, ← setIntegral_const, ← Real.norm_eq_abs]
    let g := fun ξ => ∫ η, reverseContinuation L F (ell L + reverseOvershoot (ell L) x ξ, η) ∂P
    have hgm : AEStronglyMeasurable g P :=
      ((measurable_reverseContinuation L hF).stronglyMeasurable.integral_prod_right'
        |>.comp_measurable (measurable_const.add (measurable_reverseOvershoot _ _)))
        |>.aestronglyMeasurable
    have hg : Integrable g P := Integrable.of_bound hgm C (ae_of_all _ fun ξ => by
      simpa only [mul_one, probReal_univ] using norm_integral_le_of_norm_le_const
        (μ := P) (f := fun η => reverseContinuation L F (ell L + reverseOvershoot (ell L) x ξ, η))
        (ae_of_all _ fun η => by rw [Real.norm_eq_abs]; exact reverseContinuation_bound hC _))
    change a L * ‖(∫ ξ in A L, g ξ ∂P) - (∫ ξ in A L, z ∂P)‖ < ε
    rw [← integral_sub hg.integrableOn (integrable_const z).integrableOn]
    have hbound : ‖∫ ξ in A L, g ξ - z ∂P‖ ≤ (ε / 4 + b L) * P.real (A L) := by
      apply norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
      intro ξ hξ
      let y := ell L + reverseOvershoot (ell L) x ξ
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hξ.1
      have hhit := (mem_upperExitCell_iff _ _ _ _).mp hn.1
      have hy₀ : ell L ≤ y := by
        dsimp [y]
        rw [reverseOvershoot_of_hit hhit]
        linarith [(firstStrictAbove_eq_coe_iff _ _ _).mp hhit |>.1]
      have hy₁ : y ≤ ell L + √L := add_le_add le_rfl hξ.2
      have hy : 0 ≤ y := hell.trans hy₀
      have hbds : √L ≤ L - y ∧ L - y ≤ 2 * √L := by
        dsimp [ell, reverseRestartBarrier] at hy₀ hy₁
        constructor <;> linarith
      have hyL : y < L := by linarith [Real.sqrt_pos.2 hL, hbds.1]
      have hord := hB (L - y) (hB'.trans hbds.1)
      rw [Real.dist_eq] at hord
      rw [Real.norm_eq_abs]
      let m := ∫ η in strictAboveHistoryEvent (L - y) 0 K,
        F (strictAboveReverseExit (L - y) 0 K η) ∂P
      refine (abs_sub_le (g ξ) m z).trans ?_
      have hkill := (reverseContinuation_error (L := L) (y := y) hF hC).trans
        (mul_le_mul_of_nonneg_left (killedUpperEvent_compl_mass_le hy hyL) hC0)
      have hle : C * (reverseRate * (L - y + ∫ z, z ∂expMeasure reverseRate) /
          criticalPositiveWalkWeight L) ≤ b L :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (add_le_add hbds.2 le_rfl) reverseRate_pos.le)
          (reverseWeight_pos hL.le).le) hC0
      exact (add_le_add (hkill.trans hle) hord.le).trans_eq (add_comm _ _)
    refine (mul_le_mul_of_nonneg_left hbound hscale).trans_lt ?_
    have hm₀ : 0 ≤ a L * P.real (A L) := mul_nonneg hscale measureReal_nonneg
    have hm₁ : a L * P.real (A L) < 2 := hmass
    calc
      a L * ((ε / 4 + b L) * P.real (A L)) =
          (ε / 4 + b L) * (a L * P.real (A L)) := by ring
      _ ≤ (ε / 2) * (a L * P.real (A L)) :=
        mul_le_mul_of_nonneg_right (by linarith) hm₀
      _ < ε := (mul_lt_mul_of_pos_left hm₁ (by positivity)).trans_eq (by ring)
  simpa only [sub_add_cancel, zero_add, mul_one] using hd.add
    (show Tendsto (fun L => z * (a L * P.real (A L))) atTop (𝓝 (z * 1)) from ha.const_mul z)
private theorem tendsto_criticalBinaryReverseExit_positive_window {x : ℝ} (hx : 0 ≤ x)
    (Q : Measure (ℕ → ℝ)) (hQ : IsCriticalPositiveWalkTransform Q x) (K : ℕ)
    (F : ℝ × (Fin K → ℝ) → ℝ) (hF : ReverseExitTest K F) :
    Tendsto (fun L : ℝ => strictAboveReverseExitConditionalExpectation Q L x K F) atTop
      (𝓝 (∫ p, F (reverseExitLimitObservation K p)
        ∂unitIntervalMeasure.prod criticalRenewalBiasedPathLaw)) := by
  obtain ⟨hm, ⟨C, hC⟩, _⟩ := (reverseExitTest_iff K F).mp hF
  let _ : IsProbabilityMeasure Q := hQ.1
  let P := criticalBinaryPathLaw
  let a := fun L => criticalPositiveWalkWeight L / criticalPositiveWalkWeight x
  let A := fun L => reverseRetained (reverseRestartBarrier L) (√L) L x K
  let B := fun L => killedUpperHistory L x K
  let D := fun L => killedUpperEvent L x
  let f := fun L ξ => F (strictAboveReverseExit L x K ξ)
  let z := ∫ p, F (reverseExitLimitObservation K p)
    ∂unitIntervalMeasure.prod criticalRenewalBiasedPathLaw
  have hI (L : ℝ) : Integrable (f L) P := reverseTest_integrable hm hC
  have hOrd : Tendsto (fun t : ℝ => ∫ ξ in strictAboveHistoryEvent t 0 K,
      F (strictAboveReverseExit t 0 K ξ) ∂P) atTop (𝓝 z) := by
    have h := (tendsto_criticalBinaryReverseExit_ordinary_window K F hF).mul
      (tendsto_strictAboveHistoryMass_ordinary le_rfl K)
    rw [mul_one] at h
    exact h.congr' (by
      filter_upwards [eventually_strictAboveHistoryMass_pos_ordinary le_rfl K] with t ht
      exact (integral_eq_strictAboveConditionalExpectation_mul ht (measure_ne_top _ _)
        (reverseTest_integrable hm hC).integrableOn).symm)
  have hret : Tendsto (fun L => a L * (∫ ξ in A L, f L ξ ∂P)) atTop (𝓝 z) :=
    tendsto_reverseRetained_test hx hm hC hOrd
  have hmass : Tendsto (fun L => a L * P.real (A L)) atTop (𝓝 1) := by
    have ht := tendsto_reverseRetained_test (K := K) hx (F := fun _ => (1 : ℝ))
      measurable_const (C := 1) (by simp) (by
        simpa only [setIntegral_const, smul_eq_mul, mul_one] using
          (show Tendsto (fun t => P.real (strictAboveHistoryEvent t 0 K)) atTop (𝓝 1) from
            tendsto_strictAboveHistoryMass_ordinary le_rfl K))
    simpa only [setIntegral_const, smul_eq_mul, mul_one] using ht
  have hsubA (L : ℝ) : A L ⊆ B L := reverseRetained_subset
    (by unfold reverseRestartBarrier; linarith [Real.sqrt_nonneg L]) K
  have hAm (L : ℝ) : MeasurableSet (A L) :=
    MeasurableSet.iUnion (measurableSet_reverseRetainedCell _ _ _ _ _)
  have hvan : Tendsto (fun L => a L * P.real (D L \ A L)) atTop (𝓝 0) := by
    have ht := (killedUpperEvent_scaled_mass_tendsto_one hx).sub hmass
    rw [sub_self] at ht
    apply ht.congr'
    filter_upwards with L
    rw [measureReal_sdiff ((hsubA L).trans (killedUpperHistory_subset L x K)) (hAm L), mul_sub]
  have hC0 := (abs_nonneg (F 0)).trans (hC 0)
  have herr : Tendsto (fun L => ‖a L * (∫ ξ in B L, f L ξ ∂P) -
      a L * (∫ ξ in A L, f L ξ ∂P)‖) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa only [mul_zero] using hvan.const_mul C)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
    rw [← mul_sub, ← setIntegral_sdiff (hAm L) (hI L).integrableOn (hsubA L), norm_mul,
      Real.norm_of_nonneg (div_nonneg (reverseWeight_pos hL).le (reverseWeight_pos hx).le)]
    refine (mul_le_mul_of_nonneg_left (norm_setIntegral_le_of_norm_le_const
      (measure_lt_top _ _) (fun ξ _ => by rw [Real.norm_eq_abs]; exact hC _))
      (div_nonneg (reverseWeight_pos hL).le (reverseWeight_pos hx).le)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (measureReal_mono fun _ h => ⟨killedUpperHistory_subset L x K h.1, h.2⟩)
      (div_nonneg (reverseWeight_pos hL).le (reverseWeight_pos hx).le)) hC0
  have hscale : Tendsto (fun L => a L * (∫ ξ in B L, f L ξ ∂P)) atTop (𝓝 z) := by
    have h := (tendsto_zero_iff_norm_tendsto_zero.2 herr).add hret
    simpa only [sub_add_cancel, zero_add] using h
  have hW : Tendsto (fun L => ‖(∫ ξ in B L, reverseExitWeight L x ξ * f L ξ ∂P) -
      a L * (∫ ξ in B L, f L ξ ∂P)‖) atTop (𝓝 0) := by
    let c := reverseRate / criticalPositiveWalkWeight x * C
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa only [mul_zero] using (killedUpperEvent_overshoot_tendsto_zero hx).const_mul c)
    filter_upwards [eventually_gt_atTop x] with L hL
    rw [Real.norm_eq_abs]
    exact reverseExitWeight_test_error hx hL (killedUpperHistory_subset L x K)
      (hm.comp (measurable_strictAboveReverseExit L x K)) fun ξ => hC _
  have hN : Tendsto (fun L => ∫ ξ in strictAboveHistoryEvent L x K, f L ξ ∂Q) atTop (𝓝 z) := by
    have ht := (tendsto_zero_iff_norm_tendsto_zero.2 hW).add hscale
    simp only [sub_add_cancel, zero_add] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop x] with L hL
    exact (setIntegral_upperExit_test_transform hx hL hQ hm hC).symm
  have hM := tendsto_strictAboveHistoryMass_positive hx Q hQ K
  have ht := hN.div hM one_ne_zero
  rw [div_one] at ht
  apply ht.congr'
  filter_upwards [eventually_strictAboveHistoryMass_pos_positive hx Q hQ K] with L hL
  change (∫ ξ in strictAboveHistoryEvent L x K, F (strictAboveReverseExit L x K ξ) ∂Q) /
    (Q (strictAboveHistoryEvent L x K)).toReal = _
  rw [integral_eq_strictAboveConditionalExpectation_mul hL (measure_ne_top _ _)
    (reverseTest_integrable hm hC).integrableOn, mul_div_cancel_right₀ _ hL.ne']
private def criticalReverseExitProductLaw : Measure (ℝ × (ℕ → ℝ)) :=
  (volume.restrict (Set.Ioo (0 : ℝ) 1)).prod criticalRenewalBiasedPathLaw
private theorem criticalReverseExitProductLaw_spec :
    IsProbabilityMeasure criticalReverseExitProductLaw ∧
      criticalReverseExitProductLaw.map Prod.fst = volume.restrict (Set.Ioo (0 : ℝ) 1) ∧
      IndepFun Prod.fst Prod.snd criticalReverseExitProductLaw ∧
      criticalReverseExitProductLaw.map Prod.snd = criticalRenewalBiasedPathLaw ∧
      (∀ᵐ p ∂criticalReverseExitProductLaw,
        0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2 0 = 0 ∧ Tendsto p.2 atTop atTop ∧
        1 ≤ lastNewMinimumTime p.2 ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ lastNewMinimumTime p.2 →
          p.2 (lastNewMinimumTime p.2) ≤ p.2 i) ∧
        (∀ n : ℕ, lastNewMinimumTime p.2 < n →
          p.2 (lastNewMinimumTime p.2) < p.2 n) ∧
        0 < p.2 (lastNewMinimumTime p.2) ∧ ∀ n : ℕ, 0 < p.2 (n + 1)) := by
  let μ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let _ : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Ioo]⟩
  let _ : IsProbabilityMeasure criticalRenewalBiasedPathLaw :=
    criticalRenewalBiasedPathLaw_probability
  have hU : ∀ᵐ u ∂μ, u ∈ Set.Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  refine ⟨(inferInstance : IsProbabilityMeasure (μ.prod criticalRenewalBiasedPathLaw)),
    (measurePreserving_fst (μ := μ)).map_eq, ?_,
    (measurePreserving_snd (ν := criticalRenewalBiasedPathLaw)).map_eq, ?_⟩
  · exact indepFun_prod (X := id) (Y := id) measurable_id measurable_id
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hU,
      Measure.quasiMeasurePreserving_snd.ae ae_criticalRenewalBiased_records] with p hU hp
    exact ⟨hU.1.le, hU.2.le, hp⟩
end BGW.BranchingRandomWalk
