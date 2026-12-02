/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.KeyRenewal
public import Mathlib.Probability.Distributions.Exponential

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Narrow test for the key renewal theorem

Deterministic calculations for the rate-one exponential step law.
-/

@[expose] public section

open Set Filter MeasureTheory Topology
open scoped ENNReal MeasureTheory

namespace BGWTest.KeyRenewalNarrow

open BGW.Probability
open ProbabilityTheory

/-- The rate-one exponential step law. -/
private noncomputable def rateOneStepLaw : Measure ℝ :=
  expMeasure 1

/-- The indicator of `(0, 1]`, as a real-valued test function. -/
private noncomputable def unitIntervalIndicator : ℝ → ℝ :=
  (Ioc 0 1).indicator (fun _ => 1)

/-- The indicator of the whole positive half-line, whose upper mesh sums diverge. -/
private noncomputable def halfLineOne : ℝ → ℝ :=
  (Ioi 0).indicator (fun _ => 1)

private theorem rateOneStepLaw_eq_withDensity :
    rateOneStepLaw = volume.withDensity
      (fun x => ENNReal.ofReal (if 0 ≤ x then Real.exp (-x) else 0)) := by
  rw [rateOneStepLaw, expMeasure, gammaMeasure]
  congr 1
  funext x
  change exponentialPDF 1 x = _
  rw [exponentialPDF_eq]
  norm_num

private theorem rateOneStepLaw_density_measurable :
    Measurable (fun x : ℝ => ENNReal.ofReal (if 0 ≤ x then Real.exp (-x) else 0)) :=
  (Measurable.ite measurableSet_Ici (by fun_prop) measurable_const).ennreal_ofReal

private theorem rateOneStepLaw_integrableOn_id :
    IntegrableOn id (Ioi (0 : ℝ)) rateOneStepLaw := by
  rw [rateOneStepLaw_eq_withDensity]
  change Integrable id ((volume.withDensity _).restrict (Ioi 0))
  rw [restrict_withDensity measurableSet_Ioi,
    integrable_withDensity_iff rateOneStepLaw_density_measurable (by simp)]
  apply (Real.GammaIntegral_convergent (s := 2) (by norm_num)).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  simp only [id_eq, ite_eq_left hx.le]
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  ring

/-- The exponential fixture satisfies every step-law hypothesis and has mean one. -/
private theorem rateOneStepLaw_spec :
    IsProbabilityMeasure rateOneStepLaw ∧
      rateOneStepLaw (Ioi 0)ᶜ = 0 ∧
        IsNonLattice rateOneStepLaw ∧
          Integrable id rateOneStepLaw ∧
            ∫ u, u ∂rateOneStepLaw = 1 := by
  let _ : IsProbabilityMeasure rateOneStepLaw := isProbabilityMeasure_expMeasure zero_lt_one
  have hIic : rateOneStepLaw (Iic 0) = 0 := by
    rw [← ofReal_cdf, rateOneStepLaw, cdf_expMeasure_eq zero_lt_one]
    norm_num
  have hpos : ∀ᵐ x ∂rateOneStepLaw, x ∈ Ioi (0 : ℝ) := by
    show Ioi (0 : ℝ) ∈ ae rateOneStepLaw
    rw [mem_ae_iff, compl_Ioi]
    exact hIic
  refine ⟨inferInstance, by simpa only [compl_Ioi] using hIic, ?_, ?_, ?_⟩
  · intro h hh
    have hnull : rateOneStepLaw (scaledNats h) = 0 := by
      apply withDensity_absolutelyContinuous volume (gammaPDF 1 1)
      exact (Set.countable_range _).measure_zero volume
    have hgrid : MeasurableSet (scaledNats h) := (Set.countable_range _).measurableSet
    rw [prob_compl_eq_one_sub hgrid, hnull]
    simp
  · have hAE : Ioi (0 : ℝ) =ᵐ[rateOneStepLaw] Set.univ :=
      ae_eq_univ.mpr (by simpa only [compl_Ioi] using hIic)
    rw [← Measure.restrict_univ (μ := rateOneStepLaw), Measure.restrict_congr_set hAE.symm]
    exact rateOneStepLaw_integrableOn_id
  · calc
      ∫ u, u ∂rateOneStepLaw = ∫ u in Ioi 0, u ∂rateOneStepLaw :=
        integral_eq_setIntegral hpos id
      _ = ∫ u in Ioi 0, u * Real.exp (-u) := by
        rw [rateOneStepLaw_eq_withDensity, restrict_withDensity measurableSet_Ioi,
          integral_withDensity_eq_integral_toReal_smul
            rateOneStepLaw_density_measurable (by simp)]
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        simp [hx.le, (Real.exp_pos _).le, mul_comm]
      _ = ∫ u in Ioi 0, u ^ ((2 : ℝ) - 1) * Real.exp (-(1 * u)) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        dsimp only
        rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
        ring_nf
      _ = 1 := by
        rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 2)
          (by norm_num : (0 : ℝ) < 1)]
        norm_num [Real.Gamma_nat_eq_factorial]

private noncomputable def erlangPDF (k : ℕ) (x : ℝ) : ℝ :=
  if 0 ≤ x then x ^ k / k.factorial * Real.exp (-x) else 0

private theorem erlangPDF_nonneg (k : ℕ) (x : ℝ) : 0 ≤ erlangPDF k x := by
  by_cases hx : 0 ≤ x
  · simp only [erlangPDF, hx, ite_true]
    positivity
  · simp [erlangPDF, hx]

private theorem erlangPDF_measurable (k : ℕ) :
    Measurable (fun x => ENNReal.ofReal (erlangPDF k x)) := by
  apply Measurable.ennreal_ofReal
  exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const

private theorem rateOneStepLaw_eq_erlang_zero :
    rateOneStepLaw = volume.withDensity (fun x => ENNReal.ofReal (erlangPDF 0 x)) := by
  rw [rateOneStepLaw_eq_withDensity]
  congr 1
  funext x
  simp [erlangPDF]

private theorem erlangPDF_mul_exponential (k : ℕ) {x y : ℝ} (hy : 0 ≤ y)
    (hyx : y ≤ x) :
    erlangPDF k y * erlangPDF 0 (x - y) =
      (Real.exp (-x) / k.factorial) * y ^ k := by
  simp only [erlangPDF, hy, sub_nonneg.mpr hyx, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, one_mul, ite_true]
  calc
    y ^ k / ↑k.factorial * Real.exp (-y) * Real.exp (-(x - y)) =
        y ^ k / ↑k.factorial * (Real.exp (-y) * Real.exp (-(x - y))) := by ring
    _ = y ^ k / ↑k.factorial * Real.exp (-y + -(x - y)) := by rw [Real.exp_add]
    _ = Real.exp (-x) / ↑k.factorial * y ^ k := by
      rw [show -y + -(x - y) = -x by ring]
      ring

private theorem integrable_erlangPDF_mul_exponential (k : ℕ) (x : ℝ) :
    Integrable (fun y => erlangPDF k y * erlangPDF 0 (x - y)) := by
  by_cases hx : 0 ≤ x
  · rw [← integrableOn_univ, ← union_compl_self (Icc 0 x), integrableOn_union]
    constructor
    · apply (by fun_prop : Continuous (fun y : ℝ =>
          (Real.exp (-x) / k.factorial) * y ^ k)).integrableOn_Icc.congr
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      exact (erlangPDF_mul_exponential k hy.1 hy.2).symm
    · apply integrableOn_zero.congr
      filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with y hy
      simp only [mem_compl_iff, mem_Icc, not_and, not_le] at hy
      by_cases hy0 : y < 0
      · simp [erlangPDF, not_le_of_gt hy0]
      · have hyx : x < y := hy (not_lt.mp hy0)
        have hxy : ¬ 0 ≤ x - y := by linarith
        simp [erlangPDF, hxy]
  · have hfirst : ∀ y, erlangPDF k y * erlangPDF 0 (x - y) = 0 := by
      intro y
      by_cases hy : 0 ≤ y
      · have hxy : ¬ 0 ≤ x - y := by linarith
        simp [erlangPDF, hxy]
      · simp [erlangPDF, hy]
    simp_rw [hfirst]
    exact integrable_zero _ _ _

private theorem integral_erlangPDF_mul_exponential (k : ℕ) (x : ℝ) :
    (∫ y, erlangPDF k y * erlangPDF 0 (x - y)) = erlangPDF (k + 1) x := by
  by_cases hx : 0 ≤ x
  · calc
      (∫ y, erlangPDF k y * erlangPDF 0 (x - y)) =
          ∫ y in Icc 0 x, erlangPDF k y * erlangPDF 0 (x - y) := by
        rw [← setIntegral_univ, ← union_compl_self (Icc 0 x)]
        apply integral_union_eq_left_of_forall measurableSet_Icc.compl
        intro y hy
        simp only [mem_compl_iff, mem_Icc, not_and, not_le] at hy
        by_cases hy0 : y < 0
        · simp [erlangPDF, not_le_of_gt hy0]
        · have hyx : x < y := hy (not_lt.mp hy0)
          have hxy : ¬ 0 ≤ x - y := by linarith
          simp [erlangPDF, hxy]
      _ = ∫ y in Icc 0 x, (Real.exp (-x) / k.factorial) * y ^ k := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro y hy
        exact erlangPDF_mul_exponential k hy.1 hy.2
      _ = (Real.exp (-x) / k.factorial) * (x ^ (k + 1) / (k + 1)) := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx,
          intervalIntegral.integral_const_mul, integral_pow]
        simp
      _ = erlangPDF (k + 1) x := by
        simp only [erlangPDF, hx, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
          Nat.cast_one, ite_true]
        field_simp
  · have hleft : (∫ y, erlangPDF k y * erlangPDF 0 (x - y)) = 0 := by
      rw [integral_eq_zero_iff_of_nonneg_ae]
      · exact Eventually.of_forall fun y => by
          by_cases hy : 0 ≤ y
          · have hxy : ¬ 0 ≤ x - y := by linarith
            simp [erlangPDF, hxy]
          · simp [erlangPDF, hy]
      · exact Eventually.of_forall fun y => mul_nonneg (erlangPDF_nonneg _ _)
          (erlangPDF_nonneg _ _)
      · exact integrable_erlangPDF_mul_exponential k x
    rw [hleft]
    simp [erlangPDF, hx]

private theorem erlangPDF_lconvolution (k : ℕ) (x : ℝ) :
    ((fun x => ENNReal.ofReal (erlangPDF k x)) ⋆ₗ
      (fun x => ENNReal.ofReal (erlangPDF 0 x))) x = ENNReal.ofReal (erlangPDF (k + 1) x) := by
  rw [MeasureTheory.lconvolution_def]
  simp_rw [show ∀ y : ℝ, -y + x = x - y by intro y; ring]
  simp_rw [← ENNReal.ofReal_mul (erlangPDF_nonneg _ _)]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_erlangPDF_mul_exponential k x)
    (Eventually.of_forall fun y => mul_nonneg (erlangPDF_nonneg _ _) (erlangPDF_nonneg _ _)),
    integral_erlangPDF_mul_exponential]

private theorem convPow_rateOneStepLaw_succ (k : ℕ) :
    BGW.Probability.convPow rateOneStepLaw (k + 1) =
      volume.withDensity (fun x => ENNReal.ofReal (erlangPDF k x)) := by
  let _ : IsProbabilityMeasure rateOneStepLaw := isProbabilityMeasure_expMeasure zero_lt_one
  induction k with
  | zero => simpa [BGW.Probability.convPow_succ, BGW.Probability.convPow_zero,
      Measure.dirac_zero_conv] using
      rateOneStepLaw_eq_erlang_zero
  | succ k ih =>
      rw [BGW.Probability.convPow_succ, ih, rateOneStepLaw_eq_erlang_zero,
        MeasureTheory.conv_withDensity_eq_lconvolution (erlangPDF_measurable k)
          (erlangPDF_measurable 0)]
      apply withDensity_congr_ae
      exact Eventually.of_forall (erlangPDF_lconvolution k)

private theorem erlangPDF_tsum (x : ℝ) (hx : x ≠ 0) :
    (∑' k : ℕ, ENNReal.ofReal (erlangPDF k x)) = (Ioi (0 : ℝ)).indicator 1 x := by
  change (∑' k : ℕ, ENNReal.ofReal (erlangPDF k x)) = if 0 < x then 1 else 0
  split_ifs with hxpos
  · have hnonneg (k : ℕ) : 0 ≤ x ^ k / k.factorial * Real.exp (-x) := by positivity
    have hs : Summable (fun k : ℕ => x ^ k / k.factorial * Real.exp (-x)) :=
      (NormedSpace.expSeries_div_summable x).mul_right (Real.exp (-x))
    have hexp : Real.exp x = ∑' k : ℕ, x ^ k / k.factorial := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    have hreal : (∑' k : ℕ, x ^ k / k.factorial * Real.exp (-x)) = 1 := by
      calc
        (∑' k : ℕ, x ^ k / k.factorial * Real.exp (-x)) =
            (∑' k : ℕ, x ^ k / k.factorial) * Real.exp (-x) := tsum_mul_right
        _ = Real.exp x * Real.exp (-x) := by rw [← hexp]
        _ = 1 := by rw [← Real.exp_add]; simp
    simp only [erlangPDF, hxpos.le, ite_true]
    rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hs, hreal, ENNReal.ofReal_one]
  · have hxneg : x < 0 := lt_of_le_of_ne (le_of_not_gt hxpos) hx
    simp [erlangPDF, not_le_of_gt hxneg]

private theorem rateOneStepLaw_positiveRenewal :
    Measure.sum (fun k : ℕ => BGW.Probability.convPow rateOneStepLaw (k + 1)) =
      volume.restrict (Ioi (0 : ℝ)) := by
  calc
    Measure.sum (fun k : ℕ => BGW.Probability.convPow rateOneStepLaw (k + 1)) =
        Measure.sum (fun k : ℕ =>
          volume.withDensity (fun x => ENNReal.ofReal (erlangPDF k x))) :=
      Measure.sum_congr convPow_rateOneStepLaw_succ
    _ = volume.withDensity (∑' k : ℕ, fun x => ENNReal.ofReal (erlangPDF k x)) :=
      (withDensity_tsum erlangPDF_measurable).symm
    _ = volume.withDensity ((Ioi (0 : ℝ)).indicator 1) := by
      apply withDensity_congr_ae
      filter_upwards [volume.ae_ne 0] with x hx
      rw [ENNReal.tsum_apply]
      exact erlangPDF_tsum x hx
    _ = volume.restrict (Ioi (0 : ℝ)) := by
      rw [withDensity_indicator measurableSet_Ioi, withDensity_one]

/-- At rate one the renewal density on `(0, ∞)` is one, in addition to the atom at zero. -/
private theorem rateOneStepLaw_renewalMeasure :
    renewalMeasure rateOneStepLaw =
      Measure.dirac 0 + volume.restrict (Ioi (0 : ℝ)) := by
  rw [renewalMeasure_eq_dirac_add_sum, rateOneStepLaw_positiveRenewal]

private noncomputable def unitUpperCoeff (h : ℝ) (k : ℕ) : ℝ≥0∞ :=
  ⨆ x ∈ Ico ((k : ℝ) * h) (((k : ℝ) + 1) * h),
    ENNReal.ofReal (unitIntervalIndicator x)

private noncomputable def unitLowerCoeff (h : ℝ) (k : ℕ) : ℝ≥0∞ :=
  ⨅ x ∈ Ico ((k : ℝ) * h) (((k : ℝ) + 1) * h),
    ENNReal.ofReal (unitIntervalIndicator x)

private theorem unitUpperCoeff_eq (h : ℝ) (hh : 0 < h) (k : ℕ) :
    unitUpperCoeff h k = if (k : ℝ) * h ≤ 1 then 1 else 0 := by
  have hk0 : 0 ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh.le
  split_ifs with hk
  · apply le_antisymm
    · refine iSup_le fun x => iSup_le fun _ => ?_
      by_cases hx : x ∈ Ioc (0 : ℝ) 1 <;> simp [unitIntervalIndicator, hx]
    · let x := min 1 ((k : ℝ) * h + h / 2)
      have hxmesh : x ∈ Ico ((k : ℝ) * h) (((k : ℝ) + 1) * h) := by
        constructor
        · exact le_min hk (by nlinarith)
        · exact lt_of_le_of_lt (min_le_right _ _) (by nlinarith)
      have hxI : x ∈ Ioc (0 : ℝ) 1 := by
        refine ⟨?_, min_le_left _ _⟩
        exact lt_min zero_lt_one (by positivity)
      calc
        1 = ENNReal.ofReal (unitIntervalIndicator x) := by simp [unitIntervalIndicator, hxI]
        _ ≤ unitUpperCoeff h k :=
          le_iSup_of_le x (le_iSup_of_le hxmesh (le_refl _))
  · apply le_antisymm ?_ bot_le
    refine iSup_le fun x => iSup_le fun hxmesh => ?_
    have hxI : x ∉ Ioc (0 : ℝ) 1 := by
      intro hx
      have h1k : 1 < (k : ℝ) * h := lt_of_not_ge hk
      have h1x : 1 < x := h1k.trans_le hxmesh.1
      exact (not_le_of_gt h1x) hx.2
    simp [unitIntervalIndicator, hxI]

private theorem unitLowerCoeff_eq (h : ℝ) (hh : 0 < h) (k : ℕ) :
    unitLowerCoeff h k =
      if 0 < (k : ℝ) * h ∧ ((k : ℝ) + 1) * h ≤ 1 then 1 else 0 := by
  have hk0 : 0 ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh.le
  have hkright : (k : ℝ) * h < ((k : ℝ) + 1) * h := by nlinarith
  split_ifs with hk
  · apply le_antisymm
    · have hxmesh : (k : ℝ) * h ∈ Ico ((k : ℝ) * h) (((k : ℝ) + 1) * h) :=
        ⟨le_rfl, hkright⟩
      have hxI : (k : ℝ) * h ∈ Ioc (0 : ℝ) 1 :=
        ⟨hk.1, (lt_of_lt_of_le hkright hk.2).le⟩
      calc
        unitLowerCoeff h k ≤ ENNReal.ofReal (unitIntervalIndicator ((k : ℝ) * h)) :=
          iInf_le_of_le _ (iInf_le_of_le hxmesh le_rfl)
        _ = 1 := by simp [unitIntervalIndicator, hxI]
    · refine le_iInf fun x => le_iInf fun hxmesh => ?_
      have hxI : x ∈ Ioc (0 : ℝ) 1 :=
        ⟨lt_of_lt_of_le hk.1 hxmesh.1, (lt_of_lt_of_le hxmesh.2 hk.2).le⟩
      simp [unitIntervalIndicator, hxI]
  · apply le_antisymm ?_ bot_le
    by_cases hkpos : 0 < (k : ℝ) * h
    · have hr : 1 < ((k : ℝ) + 1) * h := by
        exact lt_of_not_ge fun hr => hk ⟨hkpos, hr⟩
      let x := (max ((k : ℝ) * h) 1 + ((k : ℝ) + 1) * h) / 2
      have hmax : max ((k : ℝ) * h) 1 < ((k : ℝ) + 1) * h := max_lt hkright hr
      have hxmesh : x ∈ Ico ((k : ℝ) * h) (((k : ℝ) + 1) * h) := by
        have hleft := le_max_left ((k : ℝ) * h) 1
        dsimp [x]
        constructor <;> nlinarith
      have hxI : x ∉ Ioc (0 : ℝ) 1 := by
        have hx1 : 1 < x := by
          have hm := le_max_right ((k : ℝ) * h) 1
          dsimp [x]
          nlinarith
        exact fun hx => (not_le_of_gt hx1) hx.2
      calc
        unitLowerCoeff h k ≤ ENNReal.ofReal (unitIntervalIndicator x) :=
          iInf_le_of_le x (iInf_le_of_le hxmesh le_rfl)
        _ = 0 := by simp [unitIntervalIndicator, hxI]
    · have hkz : (k : ℝ) * h = 0 := le_antisymm (le_of_not_gt hkpos) hk0
      have hxmesh : (k : ℝ) * h ∈ Ico ((k : ℝ) * h) (((k : ℝ) + 1) * h) :=
        ⟨le_rfl, hkright⟩
      have hxI : (k : ℝ) * h ∉ Ioc (0 : ℝ) 1 := fun hx => hkpos hx.1
      calc
        unitLowerCoeff h k ≤ ENNReal.ofReal (unitIntervalIndicator ((k : ℝ) * h)) :=
          iInf_le_of_le _ (iInf_le_of_le hxmesh le_rfl)
        _ = 0 := by simp [unitIntervalIndicator, hxI]

private theorem unitUpperCoeff_tsum (h : ℝ) (hh : 0 < h) :
    ∑' k : ℕ, unitUpperCoeff h k = (⌊1 / h⌋₊ + 1 : ℕ) := by
  let N := ⌊1 / h⌋₊
  rw [tsum_eq_sum (s := Finset.range (N + 1))]
  · trans ∑ k ∈ Finset.range (N + 1), (1 : ℝ≥0∞)
    · apply Finset.sum_congr rfl
      intro k hk
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [unitUpperCoeff_eq h hh]
      have hiff : (k : ℝ) * h ≤ 1 ↔ k ≤ N := by
        dsimp [N]
        rw [Nat.le_floor_iff (by positivity), le_div_iff₀ hh]
      simp [hiff.mpr hkN]
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · intro k hk
    have hkN : ¬ k ≤ N := by
      rw [Finset.mem_range, Nat.not_lt] at hk
      omega
    rw [unitUpperCoeff_eq h hh]
    have hiff : (k : ℝ) * h ≤ 1 ↔ k ≤ N := by
      dsimp [N]
      rw [Nat.le_floor_iff (by positivity), le_div_iff₀ hh]
    simp [hiff, hkN]

private theorem sum_range_if_zero (N : ℕ) :
    (∑ k ∈ Finset.range N, if k = 0 then (0 : ℝ≥0∞) else 1) = (N - 1 : ℕ) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ]
      by_cases hN : N = 0
      · subst N
        simp
      · simp only [ite_eq_right hN]
        rw [ih]
        norm_cast
        omega

private theorem unitLowerCoeff_tsum (h : ℝ) (hh : 0 < h) :
    ∑' k : ℕ, unitLowerCoeff h k = (⌊1 / h⌋₊ - 1 : ℕ) := by
  let N := ⌊1 / h⌋₊
  rw [tsum_eq_sum (s := Finset.range N)]
  · trans ∑ k ∈ Finset.range N, if k = 0 then (0 : ℝ≥0∞) else 1
    · apply Finset.sum_congr rfl
      intro k hk
      rw [unitLowerCoeff_eq h hh]
      have hpos : 0 < (k : ℝ) * h ↔ k ≠ 0 := by
        constructor
        · intro hkpos hkz
          subst k
          simp at hkpos
        · intro hkz
          exact mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hkz)) hh
      have hright : ((k : ℝ) + 1) * h ≤ 1 ↔ k + 1 ≤ N := by
        dsimp [N]
        rw [Nat.le_floor_iff (by positivity : (0 : ℝ) ≤ 1 / h), le_div_iff₀ hh]
        simp only [Nat.cast_add, Nat.cast_one]
      have hkN : k + 1 ≤ N := by
        rw [Finset.mem_range] at hk
        omega
      by_cases hkz : k = 0
      · simp [hkz]
      · simp [hpos, hright, hkz, hkN]
    · exact sum_range_if_zero N
  · intro k hk
    rw [unitLowerCoeff_eq h hh]
    have hright : ((k : ℝ) + 1) * h ≤ 1 ↔ k + 1 ≤ N := by
      dsimp [N]
      rw [Nat.le_floor_iff (by positivity : (0 : ℝ) ≤ 1 / h), le_div_iff₀ hh]
      simp only [Nat.cast_add, Nat.cast_one]
    have hkN : ¬ k + 1 ≤ N := by
      rw [Finset.mem_range, Nat.not_lt] at hk
      omega
    simp [hright, hkN]

private theorem unitIntervalIndicator_upperMeshSum (h : ℝ) (hh : 0 < h) :
    upperMeshSum unitIntervalIndicator h =
      ENNReal.ofReal h * (⌊1 / h⌋₊ + 1 : ℕ) := by
  rw [upperMeshSum]
  change ENNReal.ofReal h * ∑' k : ℕ, unitUpperCoeff h k = _
  rw [unitUpperCoeff_tsum h hh]

private theorem unitIntervalIndicator_lowerMeshSum (h : ℝ) (hh : 0 < h) :
    lowerMeshSum unitIntervalIndicator h =
      ENNReal.ofReal h * (⌊1 / h⌋₊ - 1 : ℕ) := by
  rw [lowerMeshSum]
  change ENNReal.ofReal h * ∑' k : ℕ, unitLowerCoeff h k = _
  rw [unitLowerCoeff_tsum h hh]

private theorem unitIntervalIndicator_integral :
    ∫ x in Ioi 0, unitIntervalIndicator x = 1 := by
  rw [unitIntervalIndicator, integral_indicator measurableSet_Ioc]
  rw [Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self]
  simp [Measure.real, Real.volume_Ioc]

private theorem unitIntervalIndicator_upperMeshSum_toReal (h : ℝ) (hh : 0 < h) :
    (upperMeshSum unitIntervalIndicator h).toReal = h * ((⌊1 / h⌋₊ : ℝ) + 1) := by
  rw [unitIntervalIndicator_upperMeshSum h hh, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hh.le, Nat.cast_add, Nat.cast_one,
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

private theorem unitIntervalIndicator_lowerMeshSum_toReal (h : ℝ) (hh : 0 < h)
    (hh1 : h ≤ 1) :
    (lowerMeshSum unitIntervalIndicator h).toReal = h * ((⌊1 / h⌋₊ : ℝ) - 1) := by
  have hN : 1 ≤ ⌊1 / h⌋₊ := by
    apply Nat.le_floor
    exact (le_div_iff₀ hh).mpr (by simpa using hh1)
  rw [unitIntervalIndicator_lowerMeshSum h hh, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hh.le, ENNReal.toReal_natCast, Nat.cast_sub hN, Nat.cast_one]

private theorem unitIntervalIndicator_dri : DirectlyRiemannIntegrable unitIntervalIndicator := by
  have hid : Tendsto (fun h : ℝ => h) (𝓝[Ioi 0] 0) (𝓝 0) := by
    change Tendsto id (𝓝[Ioi 0] 0) (𝓝 0)
    exact tendsto_id.mono_left nhdsWithin_le_nhds
  have hh1ev : ∀ᶠ h : ℝ in 𝓝[Ioi 0] 0, h ≤ 1 :=
    (eventually_le_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
  have hAdd : Tendsto (fun h : ℝ => 1 + h) (𝓝[Ioi 0] 0) (𝓝 1) := by
    simpa using tendsto_const_nhds.add hid
  have hSub : Tendsto (fun h : ℝ => 1 - 2 * h) (𝓝[Ioi 0] 0) (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hid)
  have hupper : Tendsto (fun h : ℝ => (upperMeshSum unitIntervalIndicator h).toReal)
      (𝓝[Ioi 0] 0) (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hAdd
    · filter_upwards [self_mem_nhdsWithin] with h hh
      rw [unitIntervalIndicator_upperMeshSum_toReal h hh]
      have hfloor : ((⌊1 / h⌋₊ : ℝ) + 1) > 1 / h := by
        exact_mod_cast Nat.lt_floor_add_one (1 / h)
      have hm := (div_lt_iff₀ hh).mp hfloor
      nlinarith
    · filter_upwards [self_mem_nhdsWithin] with h hh
      rw [unitIntervalIndicator_upperMeshSum_toReal h hh]
      have hfloor : (⌊1 / h⌋₊ : ℝ) ≤ 1 / h := Nat.floor_le (div_nonneg zero_le_one hh.le)
      have hm := (le_div_iff₀ hh).mp hfloor
      nlinarith
  have hlower : Tendsto (fun h : ℝ => (lowerMeshSum unitIntervalIndicator h).toReal)
      (𝓝[Ioi 0] 0) (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hSub tendsto_const_nhds
    · filter_upwards [self_mem_nhdsWithin, hh1ev] with h hh hh1
      rw [unitIntervalIndicator_lowerMeshSum_toReal h hh hh1]
      have hfloor : ((⌊1 / h⌋₊ : ℝ) + 1) > 1 / h := by
        exact_mod_cast Nat.lt_floor_add_one (1 / h)
      have hm := (div_lt_iff₀ hh).mp hfloor
      nlinarith
    · filter_upwards [self_mem_nhdsWithin, hh1ev] with h hh hh1
      rw [unitIntervalIndicator_lowerMeshSum_toReal h hh hh1]
      have hfloor : (⌊1 / h⌋₊ : ℝ) ≤ 1 / h := Nat.floor_le (div_nonneg zero_le_one hh.le)
      have hm := (le_div_iff₀ hh).mp hfloor
      have hhpos : 0 < h := hh
      calc
        h * ((⌊1 / h⌋₊ : ℝ) - 1) = (⌊1 / h⌋₊ : ℝ) * h - h := by ring
        _ ≤ (⌊1 / h⌋₊ : ℝ) * h := by linarith
        _ ≤ 1 := hm
  refine ⟨1, ?_, hupper, hlower⟩
  intro h hh
  rw [unitIntervalIndicator_upperMeshSum h hh]
  finiteness

/-- The compactly supported indicator satisfies every test-function hypothesis and has
half-line integral one. -/
private theorem unitIntervalIndicator_spec :
    Measurable unitIntervalIndicator ∧
      (∀ x, 0 ≤ unitIntervalIndicator x) ∧
        (∀ x < 0, unitIntervalIndicator x = 0) ∧
          DirectlyRiemannIntegrable unitIntervalIndicator ∧
            ∫ x in Ioi 0, unitIntervalIndicator x = 1 := by
  refine ⟨?_, ?_, ?_, unitIntervalIndicator_dri, unitIntervalIndicator_integral⟩
  · exact measurable_const.indicator measurableSet_Ioc
  · intro x
    by_cases hx : x ∈ Ioc (0 : ℝ) 1 <;> simp [unitIntervalIndicator, hx]
  · intro x hx
    have hout : x ∉ Ioc (0 : ℝ) 1 := fun hxI => (not_lt_of_ge hxI.1.le) hx
    simp [unitIntervalIndicator, hout]

/-- Every positive-mesh upper sum of the half-line indicator is infinite. -/
private theorem halfLineOne_upperMeshSum (h : ℝ) (hh : 0 < h) :
    upperMeshSum halfLineOne h = ⊤ := by
  have hcoeff (k : ℕ) :
      (⨆ x ∈ Ico ((k : ℝ) * h) (((k : ℝ) + 1) * h),
        ENNReal.ofReal (halfLineOne x)) = 1 := by
    apply le_antisymm
    · refine iSup_le fun x => iSup_le fun _ => ?_
      by_cases hx : 0 < x
      · simp [halfLineOne, hx]
      · simp [halfLineOne, hx]
    · let x := (k : ℝ) * h + h / 2
      have hx : x ∈ Ico ((k : ℝ) * h) (((k : ℝ) + 1) * h) := by
        dsimp [x]
        constructor <;> nlinarith
      have hxpos : 0 < x := by
        dsimp [x]
        positivity
      calc
        1 = ENNReal.ofReal (halfLineOne x) := by simp [halfLineOne, hxpos]
        _ ≤ ⨆ x ∈ Ico ((k : ℝ) * h) (((k : ℝ) + 1) * h),
            ENNReal.ofReal (halfLineOne x) :=
          le_iSup_of_le x (le_iSup_of_le hx (le_refl _))
  rw [upperMeshSum]
  simp_rw [hcoeff]
  have h0 : ENNReal.ofReal h ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hh)
  simp [h0]

/-- The half-line constant detects the finite-upper-sum requirement rather than being accepted
through `ENNReal.toReal ⊤ = 0`. -/
private theorem halfLineOne_not_directlyRiemannIntegrable :
    ¬ DirectlyRiemannIntegrable halfLineOne := by
  rintro ⟨l, hfinite, _⟩
  have h := hfinite 1 zero_lt_one
  rw [halfLineOne_upperMeshSum 1 zero_lt_one] at h
  exact h rfl

private noncomputable def unitShiftSupport (t : ℝ) : Set ℝ := Ico (t - 1) t

private theorem unitIntervalIndicator_shift (t : ℝ) :
    (fun u => unitIntervalIndicator (t - u)) = (unitShiftSupport t).indicator 1 := by
  funext u
  classical
  change unitIntervalIndicator (t - u) = if u ∈ unitShiftSupport t then (1 : ℝ) else 0
  by_cases hu : u ∈ unitShiftSupport t
  · have hmem : t - u ∈ Ioc (0 : ℝ) 1 := by
      simp only [unitShiftSupport, mem_Ico] at hu
      constructor <;> linarith
    simp [unitIntervalIndicator, hu, hmem]
  · have hmem : t - u ∉ Ioc (0 : ℝ) 1 := by
      intro h
      apply hu
      simp only [unitShiftSupport, mem_Ico]
      simp only [mem_Ioc] at h
      constructor <;> linarith
    simp [unitIntervalIndicator, hu, hmem]

private theorem unitIntervalIndicator_shift_integrable (t : ℝ) :
    Integrable (fun u => unitIntervalIndicator (t - u)) volume := by
  rw [unitIntervalIndicator_shift]
  exact (integrable_indicator_iff (measurableSet_Ico : MeasurableSet (unitShiftSupport t))).2
    (integrableOn_const (hs := by
      change volume (Ico (t - 1) t) ≠ ∞
      rw [Real.volume_Ico]
      finiteness))

private theorem unitIntervalIndicator_convolution (t : ℝ) :
    (∫ u, unitIntervalIndicator (t - u) ∂renewalMeasure rateOneStepLaw) =
      unitIntervalIndicator t + volume.real (Ico (max 0 (t - 1)) t) := by
  have hs : MeasurableSet (unitShiftSupport t) := measurableSet_Ico
  rw [rateOneStepLaw_renewalMeasure,
    integral_add_measure (integrable_dirac (by finiteness))
      (unitIntervalIndicator_shift_integrable t).integrableOn]
  rw [integral_dirac, sub_zero, unitIntervalIndicator_shift, integral_indicator hs]
  simp only [Pi.one_apply, integral_const, smul_eq_mul, mul_one]
  congr 1
  rw [Measure.restrict_restrict hs]
  simp only [measureReal_def, Measure.restrict_apply MeasurableSet.univ]
  simp only [Set.univ_inter]
  by_cases ht1 : 1 < t
  · have hset : unitShiftSupport t ∩ Ioi (0 : ℝ) = Ico (t - 1) t := by
      ext u
      simp only [unitShiftSupport, mem_inter_iff, mem_Ico, mem_Ioi]
      constructor
      · exact fun h => h.1
      · intro h
        exact ⟨h, lt_of_lt_of_le (sub_pos.mpr ht1) h.1⟩
    rw [hset, max_eq_right (by linarith : (0 : ℝ) ≤ t - 1)]
  · by_cases ht0 : t ≤ 0
    · have hset : unitShiftSupport t ∩ Ioi (0 : ℝ) = ∅ := by
        ext u
        simp only [unitShiftSupport, mem_inter_iff, mem_Ico, mem_Ioi, mem_empty_iff_false,
          iff_false]
        rintro ⟨⟨_, hut⟩, hu⟩
        linarith
      have htarget : Ico (max 0 (t - 1)) t = ∅ := by
        ext u
        simp only [mem_Ico, mem_empty_iff_false, iff_false, not_and, max_le_iff]
        intro hu
        have hu0 : 0 ≤ u := hu.1
        linarith
      rw [hset, htarget]
    · have htpos : 0 < t := lt_of_not_ge ht0
      have htLe : t ≤ 1 := le_of_not_gt ht1
      have hset : unitShiftSupport t ∩ Ioi (0 : ℝ) = Ioo 0 t := by
        ext u
        simp only [unitShiftSupport, mem_inter_iff, mem_Ico, mem_Ioi, mem_Ioo]
        constructor
        · exact fun h => ⟨h.2, h.1.2⟩
        · rintro ⟨hu, hut⟩
          exact ⟨⟨by linarith, hut⟩, hu⟩
      rw [hset, max_eq_left (by linarith : t - 1 ≤ (0 : ℝ)), Real.volume_Ioo,
        Real.volume_Ico]

/-- Exact finite-time evaluations (at `t = 1/2` and `t = 2`) of the exponential renewal
fixture make it non-vacuous. -/
private theorem rateOneStepLaw_unitInterval_convolution_values :
    (∫ u, unitIntervalIndicator ((1 / 2 : ℝ) - u) ∂renewalMeasure rateOneStepLaw) = 3 / 2 ∧
      (∫ u, unitIntervalIndicator (2 - u) ∂renewalMeasure rateOneStepLaw) = 1 := by
  constructor
  · rw [unitIntervalIndicator_convolution]
    norm_num [unitIntervalIndicator, Real.volume_real_Ico]
  · rw [unitIntervalIndicator_convolution]
    norm_num [unitIntervalIndicator, Real.volume_real_Ico]

/-- Narrow specialization of `keyRenewal`: the exponential--indicator limit is one. -/
private theorem rateOneStepLaw_unitInterval_limit :
    Tendsto
      (fun t : ℝ => ∫ u, unitIntervalIndicator (t - u) ∂renewalMeasure rateOneStepLaw)
      atTop (𝓝 1) := by
  let _ : IsProbabilityMeasure rateOneStepLaw := rateOneStepLaw_spec.1
  have hm : 0 < ∫ u, u ∂rateOneStepLaw := by
    rw [rateOneStepLaw_spec.2.2.2.2]
    norm_num
  have hlimit := keyRenewal rateOneStepLaw
    rateOneStepLaw_spec.2.1 rateOneStepLaw_spec.2.2.1
    rateOneStepLaw_spec.2.2.2.1 hm unitIntervalIndicator
    unitIntervalIndicator_spec.1 unitIntervalIndicator_spec.2.1
    unitIntervalIndicator_spec.2.2.1 unitIntervalIndicator_spec.2.2.2.1
  simpa [rateOneStepLaw_spec.2.2.2.2, unitIntervalIndicator_spec.2.2.2.2] using hlimit

end BGWTest.KeyRenewalNarrow
