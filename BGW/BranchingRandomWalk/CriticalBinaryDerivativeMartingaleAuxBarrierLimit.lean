/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalBinaryDerivativeMartingaleAuxOffSpine
import all BGW.BranchingRandomWalk.CriticalBinaryDerivativeMartingaleAuxSpineEstimate
import Mathlib.Probability.Martingale.Convergence

/-!
# Uniform integrability of the strict upper-barrier martingale

The killed-walk drift pays for the second moment of the off-spine branching term.
A uniform second-moment bound then preserves the barrier mean in the limit.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace BGW.BranchingRandomWalk

local notation "μ" => (fieldLaw sharedShiftCriticalBinaryLaw)

private theorem criticalBinaryDerivative_gapWeight_square_bound (c ρ b : ℝ)
    (hc : 0 ≤ c) (hb : b < ρ) :
    ∃ A > (0 : ℝ), ∀ x > (0 : ℝ),
      ((1 + c * x) * Real.exp (-ρ * x)) ^ 2 ≤ A * Real.exp (-ρ * x) * Real.exp (-b * x) := by
  let k := (ρ - b) / 2
  let D := 1 + c / k
  have hk : 0 < k := by dsimp [k]; linarith
  have hD : 0 ≤ c / k := div_nonneg hc hk.le
  refine ⟨D ^ 2, sq_pos_of_pos (by dsimp [D]; linarith), fun x hx => ?_⟩
  have hlin : 1 + c * x ≤ D * (1 + k * x) := by
    calc
      _ ≤ D + k * x + c * x := by dsimp [D]; linarith [mul_nonneg hk.le hx.le]
      _ = _ := by
        rw [show D = 1 + c / k from rfl]
        field_simp [hk.ne']
        ring
  have hexp : 1 + c * x ≤ D * Real.exp (k * x) :=
    hlin.trans (mul_le_mul_of_nonneg_left
      (by simpa only [add_comm] using Real.add_one_le_exp (k * x))
      (by dsimp [D]; positivity))
  have hsq := pow_le_pow_left₀ (show 0 ≤ (1 + c * x) * Real.exp (-ρ * x) by positivity)
    (mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le) 2
  refine hsq.trans_eq ?_
  rw [mul_assoc D, ← Real.exp_add, mul_pow, ← Real.exp_nat_mul]
  simp only [Nat.cast_ofNat]
  rw [show (2 : ℝ) * (k * x + -ρ * x) = -ρ * x + -b * x by dsimp [k]; ring,
    Real.exp_add]
  ring

private theorem criticalBinaryDerivative_gapSecondMoment_majorant :
    ∃ H : ℝ → ℝ≥0∞, Measurable H ∧ (∀ x, H x ≠ ⊤) ∧
      ∀ x > 0,
        (∫⁻ z, H (x - z) ∂intensity sharedShiftCriticalBinaryLaw) +
          (criticalBinaryDerivativeGapWeight x ^ 2 + criticalBinaryDerivativeGapWeight x ^ 2) ≤ H x := by
  let ρ := criticalBinaryTilt
  let c := (1 + sharedShiftCriticalRate 2) / 2
  let d := sharedShiftCriticalRate 2 * 2 / (1 + sharedShiftCriticalRate 2)
  let b := min c ρ / 2
  have hρ : 0 < ρ := sharedShiftCriticalTilt_pos (by norm_num)
  have hrate := sharedShiftCriticalRate_pos (d := 2) (by norm_num)
  have hc : 0 < c := by dsimp [c]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have hb : 0 < b := half_pos (lt_min hc hρ)
  have hbc : b < c := (half_lt_self (lt_min hc hρ)).trans_le (min_le_left _ _)
  have hbρ : b < ρ := (half_lt_self (lt_min hc hρ)).trans_le (min_le_right _ _)
  let _ := criticalBinaryStepLaw_probability
  obtain ⟨δ, hδ, hdrift⟩ := criticalBinaryDerivative_spinePotential_drift (ν := criticalBinaryStepLaw)
    hd criticalBinaryDerivative_stepDensity hb hbc
  obtain ⟨A, hA, hbound⟩ := criticalBinaryDerivative_gapWeight_square_bound c ρ b hc.le hbρ
  let C := (A + A) / δ
  have hC : 0 < C := div_pos (add_pos hA hA) hδ
  let g (x : ℝ) := ENNReal.ofReal (criticalBinaryDerivativeSpinePotential c b x)
  let H (x : ℝ) := ENNReal.ofReal (C * Real.exp (-ρ * x)) * g x
  have hg : Measurable g := by
    unfold g criticalBinaryDerivativeSpinePotential
    exact (Measurable.ite (measurableSet_lt measurable_const measurable_id)
      (by fun_prop) measurable_const).ennreal_ofReal
  have hH : Measurable H := (by fun_prop : Measurable
    (fun x : ℝ => ENNReal.ofReal (C * Real.exp (-ρ * x)))).mul hg
  refine ⟨H, hH, fun x => ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    fun x hx => ?_⟩
  let w := ENNReal.ofReal (C * Real.exp (-ρ * x))
  have hshift : Measurable (fun z : ℝ => g (x - z)) :=
    hg.comp (measurable_const.sub measurable_id)
  have hweighted : Measurable (fun z : ℝ =>
      ENNReal.ofReal (Real.exp (ρ * z)) * g (x - z)) :=
    (by fun_prop : Measurable (fun z : ℝ => ENNReal.ofReal (Real.exp (ρ * z)))).mul hshift
  have htilt : (∫⁻ z, g (x - z) ∂criticalBinaryStepLaw) =
      ∫⁻ z, ENNReal.ofReal (Real.exp (ρ * z)) * g (x - z)
        ∂intensity sharedShiftCriticalBinaryLaw := by
    rw [criticalBinaryStepLaw, tiltedStepLaw_of_exponentialIntensity_eq_one
      sharedShiftCriticalBinaryLaw criticalBinaryDerivative_tiltIntensity, weightedIntensity,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hshift]
    rfl
  have honeStep : (∫⁻ z, H (x - z) ∂intensity sharedShiftCriticalBinaryLaw) =
      w * ∫⁻ z, g (x - z) ∂criticalBinaryStepLaw := by
    rw [htilt, ← lintegral_const_mul _ hweighted]
    apply lintegral_congr
    intro z
    have hex : C * Real.exp (-ρ * (x - z)) =
        (C * Real.exp (-ρ * x)) * Real.exp (ρ * z) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    unfold H w
    rw [hex, ENNReal.ofReal_mul (mul_nonneg hC.le (Real.exp_pos _).le), mul_assoc]
  have hcost : criticalBinaryDerivativeGapWeight x ^ 2 + criticalBinaryDerivativeGapWeight x ^ 2 ≤
      w * ENNReal.ofReal (δ * Real.exp (-b * x)) := by
    have hR : 0 ≤ (1 + c * x) * Real.exp (-ρ * x) := by positivity
    rw [criticalBinaryDerivativeGapWeight, ite_eq_left hx, criticalBinaryDerivativeBarrierRenewal,
      ← ENNReal.ofReal_pow hR, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ← ENNReal.ofReal_mul (mul_nonneg hC.le (Real.exp_pos _).le)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (A * Real.exp (-ρ * x) * Real.exp (-b * x)) +
          A * Real.exp (-ρ * x) * Real.exp (-b * x) := add_le_add (hbound x hx) (hbound x hx)
      _ = _ := by
        dsimp [w, C]
        field_simp [hδ.ne']
  rw [honeStep]
  exact (add_le_add_right hcost _).trans_eq (by rw [← mul_add, hdrift x hx])

private theorem criticalBinaryDerivative_gapSecondMoment_bounded :
    ∃ H : ℝ → ℝ≥0∞, (∀ x, H x ≠ ⊤) ∧
      ∀ n x, criticalBinaryDerivativeGapSecondMoment n x ≤ H x := by
  obtain ⟨H, _, hH, hstep⟩ := criticalBinaryDerivative_gapSecondMoment_majorant
  refine ⟨H, hH, fun n x => ?_⟩
  suffices h : ∀ n x, criticalBinaryDerivativeGapSecondMoment n x + criticalBinaryDerivativeGapWeight x ^ 2 ≤ H x by
    exact le_add_right le_rfl |>.trans (h n x)
  clear n x
  have hnonpos (n : ℕ) {x : ℝ} (hx : x ≤ 0) :
      criticalBinaryDerivativeGapSecondMoment n x + criticalBinaryDerivativeGapWeight x ^ 2 ≤ H x := by
    simp [criticalBinaryDerivativeGapSecondMoment, criticalBinaryDerivative_gapSum_of_nonpos hx, criticalBinaryDerivativeGapWeight, not_lt.mpr hx]
  intro n
  induction n with
  | zero =>
    intro x
    by_cases hx : 0 < x
    · simp only [criticalBinaryDerivativeGapSecondMoment, criticalBinaryDerivative_gapSum_zero, lintegral_const,
        measure_univ, mul_one]
      exact (le_add_left le_rfl).trans (hstep x hx)
    · exact hnonpos 0 (le_of_not_gt hx)
  | succ n ih =>
    intro x
    by_cases hx : 0 < x
    · calc
        _ ≤ (∫⁻ z, H (x - z) ∂intensity sharedShiftCriticalBinaryLaw) +
            criticalBinaryDerivativeGapWeight x ^ 2 := by
          exact add_le_add_left ((criticalBinaryDerivative_gapSecondMoment_succ hx n).trans
            (lintegral_mono fun z => ih (x - z))) _
        _ ≤ _ := (add_le_add_right (le_add_right le_rfl) _).trans (hstep x hx)
    · exact hnonpos (n + 1) (le_of_not_gt hx)

private theorem criticalBinaryDerivative_upperDensity_square_bound {a : ℝ} (ha : 0 < a) :
    ∃ B : ℝ≥0, ∀ n, (∫⁻ ω, criticalBinaryDerivativeUpperDensity a n ω ^ 2 ∂μ) ≤ B := by
  obtain ⟨H, hfin, hH⟩ := criticalBinaryDerivative_gapSecondMoment_bounded
  let v := criticalBinaryDerivativeGapWeight a ^ 2
  have hv0 : v ≠ 0 := by
    unfold v criticalBinaryDerivativeGapWeight
    rw [ite_eq_left ha]
    exact pow_ne_zero _ (ENNReal.ofReal_pos.mpr
      (mul_pos (criticalBinaryDerivative_barrierRenewal_pos ha.le) (Real.exp_pos _))).ne'
  have hvf : v ≠ ⊤ := ENNReal.pow_ne_top (criticalBinaryDerivative_gapWeight_ne_top a)
  have hB : v⁻¹ * H a ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hv0) (hfin a)
  refine ⟨(v⁻¹ * H a).toNNReal, fun n => ?_⟩
  rw [ENNReal.coe_toNNReal hB]
  have h := hH n a
  simp_rw [criticalBinaryDerivativeGapSecondMoment, criticalBinaryDerivative_gapSum_eq_density ha, mul_pow] at h
  rw [lintegral_const_mul v (((criticalBinaryDerivative_measurable_upperDensity a n).mono
    (criticalGenerationMeasurableSpace_le n) le_rfl).pow_const _)] at h
  calc
    _ = v⁻¹ * (v * ∫⁻ ω, criticalBinaryDerivativeUpperDensity a n ω ^ 2 ∂μ) :=
      (ENNReal.inv_mul_cancel_left hv0 hvf).symm
    _ ≤ _ := by gcongr

private theorem criticalBinaryDerivative_upperDensity_uniformIntegrable {a : ℝ} (ha : 0 < a) :
    UniformIntegrable (fun n ω => (criticalBinaryDerivativeUpperDensity a n ω).toReal) 1 μ := by
  obtain ⟨B, hB⟩ := criticalBinaryDerivative_upperDensity_square_bound ha
  let d := criticalBinaryDerivativeUpperDensity a
  let f : ℕ → ReproductionField → ℝ := fun n ω => (d n ω).toReal
  have hd (n : ℕ) : Measurable (d n) := (criticalBinaryDerivative_measurable_upperDensity a n).mono
    (criticalGenerationMeasurableSpace_le n) le_rfl
  have hf (n : ℕ) : Measurable (f n) := (hd n).ennreal_toReal
  have hnorm (n : ℕ) (ω : ReproductionField) : ‖f n ω‖ₑ = d n ω := by
    rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal
      (by rw [show d n ω = criticalBinaryDerivativeUpperDensity a n ω from rfl, criticalBinaryDerivative_upperDensity_eq ha];
          exact ENNReal.ofReal_ne_top)]
  refine uniformIntegrable_of le_rfl ENNReal.one_ne_top
    (fun n => (hf n).aestronglyMeasurable) fun ε hε => ?_
  by_cases hεtop : ε = ⊤
  · exact ⟨0, fun _ => hεtop ▸ le_top⟩
  have hε' : ε.toNNReal ≠ 0 := by
    intro hzero
    have h := ENNReal.coe_toNNReal hεtop
    rw [hzero, ENNReal.coe_zero] at h
    exact hε.ne' h.symm
  let C : ℝ≥0 := 1 + B / ε.toNNReal
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_add_right le_rfl)
  have hC0 : (C : ℝ≥0∞) ≠ 0 := by exact_mod_cast hC.ne'
  have hCtop : (C : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have hBε : B ≤ C * ε.toNNReal := by
    unfold C
    rw [add_mul, div_mul_cancel₀ _ hε']
    exact le_add_left le_rfl
  refine ⟨C, fun n => ?_⟩
  let S : Set ReproductionField := {ω | C ≤ ‖f n ω‖₊}
  have hS : MeasurableSet S := measurableSet_le measurable_const (hf n).nnnorm
  rw [eLpNorm_one_eq_lintegral_enorm ((hf n).indicator hS).aestronglyMeasurable]
  calc
    _ ≤ ∫⁻ ω, (C : ℝ≥0∞)⁻¹ * d n ω ^ 2 ∂μ := by
      apply lintegral_mono
      intro ω
      change ‖S.indicator (f n) ω‖ₑ ≤ (C : ℝ≥0∞)⁻¹ * d n ω ^ 2
      by_cases hω : ω ∈ S
      · rw [Set.indicator_of_mem hω, hnorm]
        have hω' : (C : ℝ≥0∞) ≤ d n ω := by
          rw [← hnorm, enorm_eq_nnnorm]
          exact ENNReal.coe_le_coe.mpr hω
        calc
          d n ω = (C : ℝ≥0∞)⁻¹ * ((C : ℝ≥0∞) * d n ω) :=
            (ENNReal.inv_mul_cancel_left hC0 hCtop).symm
          _ ≤ _ := by rw [pow_two]; gcongr
      · simp [Set.indicator_of_notMem hω]
    _ ≤ (C : ℝ≥0∞)⁻¹ * (C * ε.toNNReal : ℝ≥0) := by
      have hbound : (∫⁻ ω, d n ω ^ 2 ∂μ) ≤ (C * ε.toNNReal : ℝ≥0) :=
        (hB n).trans (ENNReal.coe_le_coe.mpr hBε)
      have hd2 : Measurable (fun ω => d n ω ^ 2) := (hd n).pow_const _
      rw [lintegral_const_mul _ hd2]
      gcongr
    _ = ε := by
      rw [ENNReal.coe_mul, ENNReal.inv_mul_cancel_left hC0 hCtop, ENNReal.coe_toNNReal hεtop]

private theorem criticalBinaryDerivative_upperTruncated_limit_mean {a : ℝ} (ha : 0 < a) :
    ∃ Y : ReproductionField → ℝ, Integrable Y μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => criticalBinaryDerivativeUpperTruncated criticalBinaryTilt
        ((1 + sharedShiftCriticalRate 2) / 2) a n ω) atTop (𝓝 (Y ω))) ∧
      (∫ ω, Y ω ∂μ) = criticalBinaryDerivativeBarrierRenewal a := by
  obtain ⟨Q, hQ, hden⟩ := criticalBinaryDerivative_upperDensity_law ha
  let _ := hQ
  let f : ℕ → ReproductionField → ℝ := fun n ω => (criticalBinaryDerivativeUpperDensity a n ω).toReal
  let Y := criticalBinaryDerivativeGenerationFiltration.limitProcess f μ
  have hM : Martingale f criticalBinaryDerivativeGenerationFiltration μ :=
    criticalBinaryDerivative_density_martingale (criticalBinaryDerivative_measurable_upperDensity a) hden
  have hUI := criticalBinaryDerivative_upperDensity_uniformIntegrable ha
  have hlim := hM.submartingale.ae_tendsto_limitProcess_of_uniformIntegrable hUI
  have hYi : Integrable Y μ := hUI.integrable_of_ae_tendsto hlim
  have hmean (n : ℕ) : (∫ ω, f n ω ∂μ) = 1 := by
    have hm := (criticalBinaryDerivative_measurable_upperDensity a n).mono
      (criticalGenerationMeasurableSpace_le n) le_rfl
    have hl := criticalBinaryDerivative_density_lintegral (criticalBinaryDerivative_measurable_upperDensity a) hden n
    have ht : ∀ᵐ ω ∂μ, criticalBinaryDerivativeUpperDensity a n ω < ⊤ := by
      filter_upwards with ω
      rw [criticalBinaryDerivative_upperDensity_eq ha]
      exact ENNReal.ofReal_lt_top
    change ∫ ω, (criticalBinaryDerivativeUpperDensity a n ω).toReal ∂μ = _
    rw [integral_toReal hm.aemeasurable ht, hl, ENNReal.toReal_one]
  have hYmean : (∫ ω, Y ω ∂μ) = 1 :=
    (integral_condExp (f := Y) (criticalBinaryDerivativeGenerationFiltration.le 0)).symm.trans
      ((integral_congr_ae (hM.ae_eq_condExp_limitProcess hUI 0).symm).trans (hmean 0))
  refine ⟨fun ω => criticalBinaryDerivativeBarrierRenewal a * Y ω,
    hYi.const_mul _, ?_, by rw [integral_const_mul, hYmean, mul_one]⟩
  have hpos := criticalBinaryDerivative_barrierRenewal_pos ha.le
  filter_upwards [hlim] with ω hω
  have ht : Tendsto (fun n => criticalBinaryDerivativeBarrierRenewal a * f n ω) atTop
      (𝓝 (criticalBinaryDerivativeBarrierRenewal a * Y ω)) := hω.const_mul (criticalBinaryDerivativeBarrierRenewal a)
  refine ht.congr fun n => ?_
  dsimp only [f]
  rw [criticalBinaryDerivative_upperDensity_eq ha, ENNReal.toReal_ofReal
    (div_nonneg (criticalBinaryDerivative_upperTruncated_nonneg a n ω) hpos.le),
    ← mul_div_assoc, mul_div_cancel_left₀ _ hpos.ne']

end BGW.BranchingRandomWalk
