/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import all BGW.Looptrees.ParameterTwoRecordPrefixAuxSplit
import all BGW.Looptrees.ParameterTwoRecordPrefixAuxLimit

/-!
# Integrals of truncated record marks

This module identifies finite-window record-mark integrals with finite weighted counts and computes
their first two moments.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators ProbabilityTheory MeasureTheory
open BGW.Skorokhod BGW.StableTrees BGW.Probability

namespace BGW.Looptrees.LooptreeBrownianLimit.RecordPrefixAux

private noncomputable def recordMarkSet (δ b : ℝ) : Set (ℝ × ℝ) := Ioc δ b ×ˢ Icc 0 1

private noncomputable def recordMarkFunction (δ b : ℝ) (z : ℝ × ℝ) : ℝ :=
  (recordMarkSet δ b).indicator (fun z => z.1 * centeredSplit z.2) z

private theorem measurableSet_recordMarkSet (δ b : ℝ) : MeasurableSet (recordMarkSet δ b) :=
  measurableSet_Ioc.prod measurableSet_Icc

private theorem measurable_centeredSplit : Measurable centeredSplit := by
  unfold centeredSplit
  fun_prop

private theorem norm_centeredSplit_le {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    ‖centeredSplit r‖ ≤ 1 / 2 := by
  rw [Real.norm_eq_abs, centeredSplit]
  have hmin0 : 0 ≤ min r (1 - r) := le_min hr.1 (sub_nonneg.mpr hr.2)
  have hminr : min r (1 - r) ≤ r := min_le_left _ _
  have hr0 := hr.1
  have hr1 := hr.2
  exact abs_le.2 ⟨by linarith, by linarith⟩

private theorem measurable_recordMarkFunction (δ b : ℝ) : Measurable (recordMarkFunction δ b) := by
  apply Measurable.indicator _ (measurableSet_recordMarkSet δ b)
  exact measurable_fst.mul (measurable_centeredSplit.comp measurable_snd)

private theorem recordMarkFunction_zero {δ b : ℝ} {z : ℝ × ℝ} (hz : z ∉ recordMarkSet δ b) :
    recordMarkFunction δ b z = 0 := Set.indicator_of_notMem hz _

private theorem norm_recordMarkFunction_le {δ b : ℝ} (hδ : 0 < δ) (hδb : δ ≤ b)
    (z : ℝ × ℝ) : ‖recordMarkFunction δ b z‖ ≤ b / 2 := by
  by_cases hz : z ∈ recordMarkSet δ b
  · rw [recordMarkFunction, Set.indicator_of_mem hz, Real.norm_eq_abs, abs_mul]
    have hx : 0 ≤ z.1 := (hδ.trans hz.1.1).le
    have hr : ‖centeredSplit z.2‖ ≤ 1 / 2 := norm_centeredSplit_le hz.2
    calc
      |z.1| * |centeredSplit z.2| = z.1 * ‖centeredSplit z.2‖ := by
        rw [abs_of_nonneg hx, Real.norm_eq_abs]
      _ ≤ b * (1 / 2) := mul_le_mul hz.1.2 hr (norm_nonneg _) (by linarith)
      _ = b / 2 := by ring
  · rw [recordMarkFunction_zero hz, norm_zero]
    exact div_nonneg (hδ.trans_le hδb).le (by norm_num)

private theorem stableLevyMeasure_Ioc_lt_top {θ δ b : ℝ} (hθ : 1 < θ ∧ θ < 2)
    (hδ : 0 < δ) : stableLevyMeasure θ (Ioc δ b) < ⊤ := by
  apply (measure_mono Ioc_subset_Ioi_self).trans_lt
  rw [stableLevyMeasure_Ioi hθ hδ]
  exact ENNReal.ofReal_lt_top

private theorem ladderMeasure_recordMarkSet_lt_top {θ δ b : ℝ} (hθ : 1 < θ ∧ θ < 2)
    (hδ : 0 < δ) : ladderMarkMeasure θ (recordMarkSet δ b) < ⊤ := by
  let A := recordMarkSet δ b
  let mu := (stableLevyMeasure θ).prod (volume.restrict (Icc (0 : ℝ) 1))
  have hA : MeasurableSet A := measurableSet_recordMarkSet δ b
  have hbox : (stableLevyMeasure θ (Ioc δ b)) *
      (volume.restrict (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) < ⊤ := by
    apply ENNReal.mul_lt_top (stableLevyMeasure_Ioc_lt_top hθ hδ)
    simp [Real.volume_Icc]
  have hmu : mu A < ⊤ := by simpa only [mu, A, recordMarkSet, Measure.prod_prod] using hbox
  change ladderMarkMeasure θ A < ⊤
  rw [ladderMarkMeasure, withDensity_apply _ hA]
  calc
    _ ≤ ∫⁻ _p in A, ENNReal.ofReal b ∂mu := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hA] with p hp
      exact ENNReal.ofReal_le_ofReal hp.1.2
    _ = ENNReal.ofReal b * mu A := by rw [lintegral_const, Measure.restrict_apply_univ]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmu

private theorem integral_ladder_recordMarkSet {θ δ b : ℝ} (hθ : 1 < θ ∧ θ < 2)
    (hδ : 0 < δ) (hδb : δ ≤ b) {n : ℕ} (φ : ℝ → ℝ) (hφ : Measurable φ) {c : ℝ}
    (hφc : ∀ r ∈ Icc (0 : ℝ) 1, ‖φ r‖ ≤ c) :
    (∫ z, (recordMarkSet δ b).indicator (fun z => z.1 ^ n * φ z.2) z
        ∂ladderMarkMeasure θ) =
      (∫ x in Ioc δ b, x ^ (n + 1) ∂stableLevyMeasure θ) *
        ∫ r in Icc (0 : ℝ) 1, φ r := by
  let A := recordMarkSet δ b
  let ν := stableLevyMeasure θ
  let ρ := volume.restrict (Icc (0 : ℝ) 1)
  let mu := ν.prod ρ
  let F := fun z : ℝ × ℝ => z.1 ^ (n + 1) * φ z.2
  have hA : MeasurableSet A := measurableSet_recordMarkSet δ b
  have hF : Measurable F := (measurable_fst.pow_const _).mul (hφ.comp measurable_snd)
  have hν : ν (Ioc δ b) < ⊤ := stableLevyMeasure_Ioc_lt_top hθ hδ
  have hmu : mu A < ⊤ := by
    dsimp only [mu, A, recordMarkSet]
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top hν (by simp [ρ, Real.volume_Icc])
  have hb : 0 ≤ b := (hδ.trans_le hδb).le
  have hc : 0 ≤ c := (norm_nonneg (φ 0)).trans
    (hφc 0 ⟨le_rfl, by norm_num⟩)
  have hint : IntegrableOn F A mu := by
    apply IntegrableOn.of_bound hmu hF.aestronglyMeasurable.restrict
      (b ^ (n + 1) * c)
    filter_upwards [ae_restrict_mem hA] with z hz
    have hx0 : 0 ≤ z.1 := (hδ.trans hz.1.1).le
    calc
      ‖F z‖ = z.1 ^ (n + 1) * ‖φ z.2‖ := by
        rw [norm_mul,(Real.norm_eq_abs), abs_pow, abs_of_nonneg hx0]
      _ ≤ b ^ (n + 1) * c := mul_le_mul (pow_le_pow_left₀ hx0 hz.1.2 _)
        (hφc z.2 hz.2) (norm_nonneg _) (by positivity)
  rw [integral_indicator hA, ladderMarkMeasure]
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul measurable_fst.ennreal_ofReal
    (by simp) _ hA]
  have heq : (∫ z in A, (ENNReal.ofReal z.1).toReal • (z.1 ^ n * φ z.2) ∂mu) =
      ∫ z in A, F z ∂mu := by
    apply setIntegral_congr_fun hA
    intro z hz
    dsimp only
    rw [ENNReal.toReal_ofReal (hδ.trans hz.1.1).le, smul_eq_mul]
    dsimp only [F]
    rw [pow_succ]
    ring
  rw [heq]
  dsimp only [A, mu, recordMarkSet] at hint ⊢
  have : SFinite ν := by
    dsimp only [ν, stableLevyMeasure]
    infer_instance
  have hint' : Integrable F ((ν.restrict (Ioc δ b)).prod (ρ.restrict (Icc 0 1))) := by
    rw [Measure.prod_restrict]
    exact hint
  rw [← Measure.prod_restrict, integral_prod _ hint']
  dsimp only [ν, ρ, F] at *
  simp only [Measure.restrict_restrict_of_subset (μ := volume) (s := Icc (0 : ℝ) 1)
    (t := Icc (0 : ℝ) 1) Subset.rfl]
  simp_rw [integral_const_mul]
  rw [integral_mul_const]

private theorem integral_recordMarkFunction {θ δ b : ℝ} (hθ : 1 < θ ∧ θ < 2)
    (hδ : 0 < δ) (hδb : δ ≤ b) : (∫ z, recordMarkFunction δ b z ∂ladderMarkMeasure θ) = 0 := by
  have h := integral_ladder_recordMarkSet hθ hδ hδb (b := b) (c := 1 / 2) (n := 1) centeredSplit
    measurable_centeredSplit (fun r hr => norm_centeredSplit_le hr)
  have heq : recordMarkFunction δ b =
      (recordMarkSet δ b).indicator (fun z => z.1 ^ 1 * centeredSplit z.2) := by
    funext z
    simp [recordMarkFunction]
  rw [heq, h]
  have hs : (∫ r in Icc (0 : ℝ) 1, centeredSplit r) = 0 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact integral_centeredSplit
  rw [hs, mul_zero]

private theorem integral_stableLevy_power_le {θ δ b : ℝ} (hθ : 1 < θ ∧ θ < 2)
    (hδ : 0 < δ) (hδb : δ ≤ b) (n : ℕ) (hn : θ < n) :
    (∫ x in Ioc δ b, x ^ n ∂stableLevyMeasure θ) ≤
      BGW.Probability.Stable.levyConst θ * b ^ ((n : ℝ) - θ) / ((n : ℝ) - θ) := by
  rw [stableLevyMeasure]
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul
    (by fun_prop) (by simp) _ measurableSet_Ioc]
  change (∫ x, (ENNReal.ofReal (BGW.Probability.Stable.levyConst θ *
    x ^ (-1 - θ))).toReal • x ^ n ∂(volume.restrict (Ioi 0)).restrict (Ioc δ b)) ≤ _
  rw [Measure.restrict_restrict_of_subset (μ := volume) (s := Ioc δ b)
    (t := Ioi (0 : ℝ)) (fun x hx => hδ.trans hx.1)]
  have heq : (∫ x in Ioc δ b,
      (ENNReal.ofReal (BGW.Probability.Stable.levyConst θ * x ^ (-1 - θ))).toReal • x ^ n) =
      BGW.Probability.Stable.levyConst θ * ∫ x in Ioc δ b, x ^ ((n : ℝ) - 1 - θ) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    dsimp only
    have hx0 : 0 < x := hδ.trans hx.1
    have hd : 0 ≤ BGW.Probability.Stable.levyConst θ * x ^ (-1 - θ) :=
      mul_nonneg (BGW.Probability.Stable.levyConst_pos hθ.1 hθ.2).le
        (Real.rpow_nonneg hx0.le _)
    rw [ENNReal.toReal_ofReal hd, smul_eq_mul, ← Real.rpow_natCast, mul_assoc,
      ← Real.rpow_add hx0]
    ring_nf
  rw [heq]
  have hr : -1 < (n : ℝ) - 1 - θ := by linarith
  have hi : (∫ x in Ioc δ b, x ^ ((n : ℝ) - 1 - θ)) =
      (b ^ ((n : ℝ) - θ) - δ ^ ((n : ℝ) - θ)) / ((n : ℝ) - θ) := by
    rw [← intervalIntegral.integral_of_le hδb]
    simpa only [show (n : ℝ) - 1 - θ + 1 = n - θ by ring] using
      (integral_rpow (a := δ) (b := b) (r := (n : ℝ) - 1 - θ) (Or.inl hr))
  rw [hi]
  have hden : 0 < (n : ℝ) - θ := sub_pos.mpr hn
  have hδpow : 0 ≤ δ ^ ((n : ℝ) - θ) := Real.rpow_nonneg hδ.le _
  have hle : (b ^ ((n : ℝ) - θ) - δ ^ ((n : ℝ) - θ)) / ((n : ℝ) - θ) ≤
      b ^ ((n : ℝ) - θ) / ((n : ℝ) - θ) :=
    div_le_div_of_nonneg_right (by linarith) hden.le
  have hc := (BGW.Probability.Stable.levyConst_pos hθ.1 hθ.2).le
  calc
    _ ≤ BGW.Probability.Stable.levyConst θ * (b ^ ((n : ℝ) - θ) / ((n : ℝ) - θ)) :=
      mul_le_mul_of_nonneg_left hle hc
    _ = _ := by ring

private theorem integral_recordMarkFunction_sq_le {θ δ b : ℝ} (hθ : 1 < θ ∧ θ < 2)
    (hδ : 0 < δ) (hδb : δ ≤ b) :
    (∫ z, (recordMarkFunction δ b z) ^ 2 ∂ladderMarkMeasure θ) ≤
      BGW.Probability.Stable.levyConst θ * b ^ (3 - θ) / (3 - θ) := by
  have h := integral_ladder_recordMarkSet hθ hδ hδb (b := b) (c := (1 / 2 : ℝ) ^ 2) (n := 2)
    (fun r => (centeredSplit r) ^ 2) (measurable_centeredSplit.pow_const 2)
    (fun r hr => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_centeredSplit_le hr) 2)
  have heq : (fun z => (recordMarkFunction δ b z) ^ 2) =
      (recordMarkSet δ b).indicator (fun z => z.1 ^ 2 * (centeredSplit z.2) ^ 2) := by
    funext z
    by_cases hz : z ∈ recordMarkSet δ b
    · simp only [recordMarkFunction, Set.indicator_of_mem hz]
      ring
    · simp [recordMarkFunction, hz]
  rw [heq, h]
  have hs : (∫ r in Icc (0 : ℝ) 1, (centeredSplit r) ^ 2) = 1 / 24 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact integral_centeredSplit_sq
  rw [hs]
  have hbound : (∫ x in Ioc δ b, x ^ 3 ∂stableLevyMeasure θ) ≤
      BGW.Probability.Stable.levyConst θ * b ^ (3 - θ) / (3 - θ) := by
    simpa using integral_stableLevy_power_le hθ hδ hδb 3 (by norm_num; linarith [hθ.2])
  have hC : 0 ≤ BGW.Probability.Stable.levyConst θ * b ^ (3 - θ) / (3 - θ) := by
    have hc := (BGW.Probability.Stable.levyConst_pos hθ.1 hθ.2).le
    have hden : 0 < 3 - θ := by linarith [hθ.2]
    exact div_nonneg (mul_nonneg hc (Real.rpow_nonneg (hδ.trans_le hδb).le _)) hden.le
  calc
    _ ≤ (BGW.Probability.Stable.levyConst θ * b ^ (3 - θ) / (3 - θ)) * (1 / 24) :=
      mul_le_mul_of_nonneg_right hbound (by norm_num)
    _ ≤ _ := by nlinarith

private theorem integral_norm_recordMarkFunction_le {θ δ b : ℝ} (hθ : 1 < θ ∧ θ < 2)
    (hδ : 0 < δ) (hδb : δ ≤ b) :
    (∫ z, ‖recordMarkFunction δ b z‖ ∂ladderMarkMeasure θ) ≤
      BGW.Probability.Stable.levyConst θ * b ^ (2 - θ) / (2 - θ) := by
  have h := integral_ladder_recordMarkSet hθ hδ hδb (b := b) (c := 1 / 2) (n := 1)
    (fun r => ‖centeredSplit r‖) measurable_centeredSplit.norm
    (fun r hr => by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using
      norm_centeredSplit_le hr)
  have heq : (fun z => ‖recordMarkFunction δ b z‖) =
      (recordMarkSet δ b).indicator (fun z => z.1 ^ 1 * ‖centeredSplit z.2‖) := by
    funext z
    by_cases hz : z ∈ recordMarkSet δ b
    · rw [recordMarkFunction, Set.indicator_of_mem hz, Set.indicator_of_mem hz,
        norm_mul, Real.norm_of_nonneg (hδ.trans hz.1.1).le, pow_one]
    · simp [recordMarkFunction, hz]
  rw [heq, h]
  have hr : (∫ r in Icc (0 : ℝ) 1, ‖centeredSplit r‖) ≤ 1 := by
    calc
      _ ≤ ∫ _r in Icc (0 : ℝ) 1, (1 / 2 : ℝ) :=
        setIntegral_mono_on (IntegrableOn.of_bound (by simp [Real.volume_Icc])
          measurable_centeredSplit.norm.aestronglyMeasurable.restrict (1 / 2)
          (by filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
              simpa only [Real.norm_of_nonneg (norm_nonneg _)] using norm_centeredSplit_le hr))
          (integrableOn_const (by simp [Real.volume_Icc])) measurableSet_Icc
          (fun r hr => norm_centeredSplit_le hr)
      _ ≤ 1 := by norm_num [Real.volume_Icc, measureReal_def]
  have hx : 0 ≤ ∫ x in Ioc δ b, x ^ (1 + 1 : ℕ) ∂stableLevyMeasure θ := by
    apply setIntegral_nonneg measurableSet_Ioc
    intro x hx
    exact pow_nonneg (hδ.trans hx.1).le _
  calc
    _ ≤ (∫ x in Ioc δ b, x ^ (1 + 1 : ℕ) ∂stableLevyMeasure θ) * 1 :=
      mul_le_mul_of_nonneg_left hr hx
    _ ≤ _ := by
      simpa only [mul_one, Nat.cast_ofNat] using
        integral_stableLevy_power_le hθ hδ hδb 2 (by simpa using hθ.2)

private noncomputable def pointRecordMark (δ b : ℝ) (p : ℝ≥0 × (ℝ × ℝ)) : ℝ :=
  recordMarkFunction δ b p.2

private theorem measurable_pointRecordMark (δ b : ℝ) : Measurable (pointRecordMark δ b) :=
  (measurable_recordMarkFunction δ b).comp measurable_snd

private theorem recordMarkCutoffs (b : ℝ) (hb : 0 < b) :
    ∃ d : ℕ → ℝ, Antitone d ∧ (∀ n, 0 < d n ∧ d n ≤ b) ∧
      Tendsto d atTop (𝓝 0) := by
  refine ⟨fun n => b / ((n : ℝ) + 1), ?_, ?_, ?_⟩
  · intro i j hij
    exact div_le_div_of_nonneg_left hb.le (by positivity)
      (add_le_add_left (Nat.cast_le.2 hij) 1)
  · intro n
    exact ⟨by positivity, div_le_self hb.le (le_add_of_nonneg_left (Nat.cast_nonneg n))⟩
  · simpa only [mul_one_div, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul b

private theorem lintegral_recordMarkCutoff {d : ℕ → ℝ} (hd : Antitone d)
    (hd0 : ∀ n, 0 < d n) (hdlim : Tendsto d atTop (𝓝 0)) (b : ℝ)
    (μ : Measure (ℝ≥0 × (ℝ × ℝ))) (g : ℝ → ℝ≥0∞) (hg : Measurable g)
    (hg0 : g 0 = 0) :
    Monotone (fun n => ∫⁻ p, g (pointRecordMark (d n) b p) ∂μ) ∧
      Tendsto (fun n => ∫⁻ p, g (pointRecordMark (d n) b p) ∂μ)
        atTop (𝓝 (∫⁻ p, g (pointRecordMark 0 b p) ∂μ)) := by
  have hm (p : ℝ≥0 × (ℝ × ℝ)) :
      Monotone fun n => g (pointRecordMark (d n) b p) := by
    intro i j hij
    by_cases hp : p.2 ∈ Ioc (d i) b ×ˢ Icc 0 1
    · have hp' : p.2 ∈ Ioc (d j) b ×ˢ Icc 0 1 :=
        ⟨⟨(hd hij).trans_lt hp.1.1, hp.1.2⟩, hp.2⟩
      simp only [pointRecordMark, recordMarkFunction, recordMarkSet,
        Set.indicator_of_mem hp, Set.indicator_of_mem hp',
        le_refl]
    · simp only [pointRecordMark, recordMarkFunction, recordMarkSet,
        Set.indicator_of_notMem hp, hg0, zero_le]
  refine ⟨fun i j hij => lintegral_mono fun p => hm p hij, ?_⟩
  apply lintegral_tendsto_of_tendsto_of_monotone
    (fun n => (hg.comp (measurable_pointRecordMark (d n) b)).aemeasurable)
    (Eventually.of_forall hm)
  filter_upwards [] with p
  apply tendsto_const_nhds.congr'
  by_cases hp : p.2 ∈ Ioc (0 : ℝ) b ×ˢ Icc 0 1
  · filter_upwards [hdlim.eventually_lt_const hp.1.1] with n hn
    have hp' : p.2 ∈ Ioc (d n) b ×ˢ Icc 0 1 := ⟨⟨hn, hp.1.2⟩, hp.2⟩
    simp only [Function.comp_apply, pointRecordMark,
      recordMarkFunction, recordMarkSet, Set.indicator_of_mem hp, Set.indicator_of_mem hp']
  · filter_upwards [] with n
    have hp' : p.2 ∉ Ioc (d n) b ×ˢ Icc 0 1 :=
      fun hn => hp ⟨⟨(hd0 n).trans hn.1.1, hn.1.2⟩, hn.2⟩
    simp only [Function.comp_apply, pointRecordMark,
      recordMarkFunction, recordMarkSet, Set.indicator_of_notMem hp, Set.indicator_of_notMem hp']

private theorem recordMark_absCutoff_second {θ δ b : ℝ} (hθ : 1 < θ ∧ θ < 2)
    {s t : ℝ≥0} (hst : s ≤ t) (hδ : 0 < δ) (hδb : δ ≤ b) :
    let A := fun f => ∫⁻ p, ENNReal.ofReal ‖pointRecordMark δ b p‖
      ∂(BGW.Probability.windowRestrict s t (supremumJumpPointMeasure θ f))
    let C := BGW.Probability.Stable.levyConst θ
    let ℓ := ((t - s : ℝ≥0) : ℝ)
    (∫⁻ f, (A f) ^ 2 ∂(stableLocalLaw θ : Measure DLoc)) ≤
      ENNReal.ofReal (ℓ * (C * b ^ (3 - θ) / (3 - θ)) +
        (ℓ * (C * b ^ (2 - θ) / (2 - θ))) ^ 2) := by
  dsimp only
  let μ := fun f => BGW.Probability.windowRestrict s t (supremumJumpPointMeasure θ f)
  let G := fun z => ‖recordMarkFunction δ b z‖
  let Y := simpleWindowScore θ s t G
  let P := (stableLocalLaw θ : Measure DLoc)
  let B := recordMarkSet δ b
  have hG : Measurable G := (measurable_recordMarkFunction δ b).norm
  have hGB (z : ℝ × ℝ) (hz : z ∉ B) : G z = 0 := by
    simp [G, recordMarkFunction_zero hz]
  have hG0 (z : ℝ × ℝ) : 0 ≤ G z := norm_nonneg _
  have hGc (z : ℝ × ℝ) : ‖G z‖ ≤ b / 2 := by
    rw [Real.norm_of_nonneg (hG0 z)]
    exact norm_recordMarkFunction_le hδ hδb z
  have hB := measurableSet_recordMarkSet δ b
  have hfin := ladderMeasure_recordMarkSet_lt_top hθ hδ (b := b)
  have hc : 0 ≤ b / 2 := by linarith
  have hsecond : (∫ z, (G z) ^ 2 ∂ladderMarkMeasure θ) ≤
      BGW.Probability.Stable.levyConst θ * b ^ (3 - θ) / (3 - θ) := by
    simpa only [G, Real.norm_eq_abs, sq_abs] using
      integral_recordMarkFunction_sq_le hθ hδ hδb
  have hm := simpleWindowScore_limit_moments hθ hst G hG B hB hGB
    hc hGc hfin (∫ z, G z ∂ladderMarkMeasure θ) rfl hsecond
  have hY0 : 0 ≤ᵐ[P] Y := by
    filter_upwards [integrable_window_mark hθ B hB hfin G hG hGB hGc hst]
      with f hf
    exact (integratedMark_eq_integral hf).trans_ge
      (integral_nonneg fun p => hG0 p.2)
  have hAY : (fun f => ∫⁻ p, ENNReal.ofReal ‖pointRecordMark δ b p‖ ∂μ f)
      =ᵐ[P] fun f => ENNReal.ofReal (Y f) := by
    filter_upwards [integrable_window_mark hθ B hB hfin G hG hGB hGc hst]
      with f hf
    change (∫⁻ p, ENNReal.ofReal (G p.2) ∂μ f) = _
    rw [← ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall fun p => hG0 p.2)]
    rw [show Y f = ∫ p, G p.2 ∂μ f from integratedMark_eq_integral hf]
  rw [lintegral_congr_ae (hAY.mono fun f hf => congrArg (fun a : ℝ≥0∞ => a ^ 2) hf)]
  rw [lintegral_congr_ae (hY0.mono fun f hf => (ENNReal.ofReal_pow hf 2).symm)]
  rw [← ofReal_integral_eq_lintegral_ofReal hm.1.integrable_sq
    (Eventually.of_forall fun f => sq_nonneg (Y f))]
  apply ENNReal.ofReal_le_ofReal
  have hmean := integral_norm_recordMarkFunction_le hθ hδ hδb
  have hmean0 : 0 ≤ ∫ z, G z ∂ladderMarkMeasure θ := integral_nonneg hG0
  have hsq := pow_le_pow_left₀ (mul_nonneg (by positivity) hmean0)
    (mul_le_mul_of_nonneg_left hmean (show 0 ≤ ((t - s : ℝ≥0) : ℝ) by positivity)) 2
  have hv := hm.2.2
  rw [variance_eq_sub hm.1, hm.2.1] at hv
  change (∫ f, (Y f) ^ 2 ∂P) - _ ≤ _ at hv
  linarith only [hv, hsq]

private theorem recordMark_absWindow {θ b : ℝ} (hθ : 1 < θ ∧ θ < 2) (hb : 0 < b)
    {s t : ℝ≥0} (hst : s ≤ t) :
    let A := fun f => ∫⁻ p, ENNReal.ofReal ‖pointRecordMark 0 b p‖
      ∂(BGW.Probability.windowRestrict s t (supremumJumpPointMeasure θ f))
    (∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), A f < ⊤) ∧
      MemLp (fun f => (A f).toReal) 2 (stableLocalLaw θ : Measure DLoc) := by
  dsimp only
  obtain ⟨d, hda, hd, hdl⟩ := recordMarkCutoffs b hb
  let P := (stableLocalLaw θ : Measure DLoc)
  let μ := fun f => BGW.Probability.windowRestrict s t (supremumJumpPointMeasure θ f)
  let A := fun δ f => ∫⁻ p, ENNReal.ofReal ‖pointRecordMark δ b p‖ ∂μ f
  have hA (δ : ℝ) : Measurable (A δ) :=
    (Measure.measurable_lintegral (measurable_pointRecordMark δ b).norm.ennreal_ofReal).comp
      (BGW.Probability.measurable_windowRestrict
        (isTimeSimpleLevy_supremumJumpPointMeasure hθ).measurable s t)
  have hlim := fun f => lintegral_recordMarkCutoff hda (fun n => (hd n).1) hdl b (μ f)
    (fun x => ENNReal.ofReal ‖x‖) measurable_norm.ennreal_ofReal (by simp)
  have hi : (∫⁻ f, (A 0 f) ^ 2 ∂P) < ⊤ := by
    have heq : (∫⁻ f, (A 0 f) ^ 2 ∂P) = ⨆ n, ∫⁻ f, (A (d n) f) ^ 2 ∂P := by
      rw [← lintegral_iSup (fun n => (hA (d n)).pow_const _) (fun i j hij f =>
        pow_le_pow_left' ((hlim f).1 hij) _)]
      congr 1 with f
      exact tendsto_nhds_unique (ENNReal.Tendsto.pow (n := 2) (hlim f).2)
        (tendsto_atTop_iSup fun i j hij => pow_le_pow_left' ((hlim f).1 hij) _)
    rw [heq]
    exact (iSup_le fun n => recordMark_absCutoff_second hθ hst (hd n).1 (hd n).2).trans_lt
      ENNReal.ofReal_lt_top
  have hfin : ∀ᵐ f ∂P, A 0 f < ⊤ := by
    filter_upwards [ae_lt_top ((hA 0).pow_const 2) hi.ne] with f hf
    by_contra! ht
    simp [show A 0 f = ⊤ from top_le_iff.mp ht] at hf
  refine ⟨hfin, (memLp_two_iff_integrable_sq (hA 0).ennreal_toReal.aestronglyMeasurable).2 ?_⟩
  refine ⟨((hA 0).ennreal_toReal.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  refine (le_of_eq (lintegral_congr_ae ?_)).trans_lt hi
  filter_upwards [hfin] with f hf
  rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow
    ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hf.ne]

private theorem integrable_recordMark_window {θ b : ℝ} {f : DLoc} {L : ℝ≥0}
    (hf : (∫⁻ p, ENNReal.ofReal ‖pointRecordMark 0 b p‖
      ∂(BGW.Probability.windowRestrict 0 L (supremumJumpPointMeasure θ f))) < ⊤)
    {s t : ℝ≥0} (ht : t ≤ L) :
    Integrable (pointRecordMark 0 b)
      (BGW.Probability.windowRestrict s t (supremumJumpPointMeasure θ f)) := by
  refine ⟨(measurable_pointRecordMark 0 b).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have he (p : ℝ≥0 × (ℝ × ℝ)) :
      ‖pointRecordMark 0 b p‖ₑ = ENNReal.ofReal ‖pointRecordMark 0 b p‖ := by
    rw [Real.enorm_eq_ofReal_abs, Real.norm_eq_abs]
  simp_rw [he]
  apply (lintegral_mono' ?_ le_rfl).trans_lt hf
  unfold BGW.Probability.windowRestrict
  apply Measure.restrict_mono _ le_rfl
  intro p hp
  exact ⟨⟨(zero_le : 0 ≤ s).trans_lt hp.1.1, hp.1.2.trans ht⟩, hp.2⟩

private theorem add_recordWindowScore {θ b : ℝ} {f : DLoc} {L s t : ℝ≥0}
    (hf : (∫⁻ p, ENNReal.ofReal ‖pointRecordMark 0 b p‖
      ∂(BGW.Probability.windowRestrict 0 L (supremumJumpPointMeasure θ f))) < ⊤)
    (hst : s ≤ t) (ht : t ≤ L) :
    simpleWindowScore θ 0 s (recordMarkFunction 0 b) f +
      simpleWindowScore θ s t (recordMarkFunction 0 b) f =
      simpleWindowScore θ 0 t (recordMarkFunction 0 b) f := by
  simp only [simpleWindowScore]
  rw [integratedMark_eq_integral (integrable_recordMark_window hf (hst.trans ht)),
    integratedMark_eq_integral (integrable_recordMark_window hf ht),
    integratedMark_eq_integral (integrable_recordMark_window hf ht)]
  have he : (Ioc (0 : ℝ≥0) s ×ˢ (univ : Set (ℝ × ℝ))) ∪ (Ioc s t ×ˢ univ) =
      Ioc 0 t ×ˢ univ := by
    rw [← union_prod, Ioc_union_Ioc_eq_Ioc (zero_le : 0 ≤ s) hst]
  unfold BGW.Probability.windowRestrict
  change (∫ p in Ioc 0 s ×ˢ univ, pointRecordMark 0 b p ∂supremumJumpPointMeasure θ f) +
    (∫ p in Ioc s t ×ˢ univ, pointRecordMark 0 b p ∂supremumJumpPointMeasure θ f) =
      ∫ p in Ioc 0 t ×ˢ univ, pointRecordMark 0 b p ∂supremumJumpPointMeasure θ f
  rw [← he, setIntegral_union ((Ioc_disjoint_Ioc_of_le le_rfl).set_prod_left _ _)
    (measurableSet_Ioc.prod MeasurableSet.univ)
    (integrable_recordMark_window hf (hst.trans ht)) (integrable_recordMark_window hf ht)]

private theorem recordWindowScore_right {θ b : ℝ} {L v : ℝ≥0} (hv : v ≤ L) {f : DLoc}
    (hf : (∫⁻ p, ENNReal.ofReal ‖pointRecordMark 0 b p‖
      ∂(BGW.Probability.windowRestrict 0 L (supremumJumpPointMeasure θ f))) < ⊤) :
    ContinuousWithinAt (fun t => simpleWindowScore θ 0 t (recordMarkFunction 0 b) f)
      (Icc v L) v := by
  let μ := BGW.Probability.windowRestrict 0 L (supremumJumpPointMeasure θ f)
  let G := pointRecordMark 0 b
  let H (t : ℝ≥0) := (Iic t ×ˢ (univ : Set (ℝ × ℝ))).indicator G
  have hint : Integrable G μ := integrable_recordMark_window hf le_rfl
  have he (t : ℝ≥0) (ht : t ≤ L) :
      simpleWindowScore θ 0 t (recordMarkFunction 0 b) f = ∫ p, H t p ∂μ := by
    rw [simpleWindowScore,
      integratedMark_eq_integral (integrable_recordMark_window hf ht)]
    dsimp only [H]
    rw [integral_indicator (measurableSet_Iic.prod MeasurableSet.univ)]
    unfold μ BGW.Probability.windowRestrict
    rw [Measure.restrict_restrict (measurableSet_Iic.prod MeasurableSet.univ)]
    congr 2
    ext p
    simp only [mem_inter_iff, mem_prod, mem_Iic, mem_Ioc, mem_univ, and_true]
    constructor
    · exact fun h => ⟨h.2, h.1, h.2.trans ht⟩
    · exact fun h => ⟨h.2.1, h.1⟩
  unfold ContinuousWithinAt
  change Tendsto _ _ (𝓝 (simpleWindowScore θ 0 v (recordMarkFunction 0 b) f))
  rw [he v hv]
  refine (tendsto_integral_filter_of_dominated_convergence (F := H) (f := H v)
    (l := 𝓝[Icc v L] v) (fun p => ‖G p‖)
    (Eventually.of_forall fun t => ((measurable_pointRecordMark 0 b).indicator
      (measurableSet_Iic.prod MeasurableSet.univ)).aestronglyMeasurable)
    (Eventually.of_forall fun t => Eventually.of_forall fun p => ?_) hint.norm ?_).congr' ?_
  · by_cases hp : p ∈ Iic t ×ˢ (univ : Set (ℝ × ℝ))
    · dsimp only [H]
      rw [Set.indicator_of_mem hp]
    · dsimp only [H]
      rw [Set.indicator_of_notMem hp, norm_zero]
      exact norm_nonneg _
  · filter_upwards [] with p
    apply tendsto_const_nhds.congr'
    by_cases hp : p.1 ≤ v
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have hpt : p.1 ≤ t := hp.trans ht.1
      simp [H, hp, hpt]
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_of_not_ge hp))]
        with t ht
      have hpt : ¬p.1 ≤ t := not_le_of_gt ht
      simp [H, hp, hpt]
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (he t ht.2).symm

private theorem recordLabel_atoms {θ : ℝ} {f : DLoc}
    (hzero : supremumJumpPointMeasure θ f ({0} ×ˢ univ) = 0)
    (hsimple : ∀ v, supremumJumpPointMeasure θ f ({v} ×ˢ univ) ≤ 1) :
    let l := fun s : recordJumpSet f => (supLocalTime θ f s).toNNReal
    (∀ s, 0 < l s) ∧ Function.Injective l := by
  dsimp only
  let l := fun s : recordJumpSet f => (supLocalTime θ f s).toNNReal
  let k (v : ℝ≥0) (s : recordJumpSet f) : ℝ≥0∞ := if l s = v then 1 else 0
  have he (v : ℝ≥0) : supremumJumpPointMeasure θ f ({v} ×ˢ univ) = ∑' s, k v s := by
    rw [supremumJumpPointMeasure_apply θ f ((measurableSet_singleton v).prod MeasurableSet.univ)]
    apply tsum_congr
    intro s
    simp [k, l, Set.indicator]
  refine ⟨fun s => pos_iff_ne_zero.mpr fun hs => ?_, fun s t hst => ?_⟩
  · have hz := ENNReal.tsum_eq_zero.mp ((he 0).symm.trans hzero) s
    simp [k, show l s = 0 from hs] at hz
  · by_contra hne
    classical
    have h := ENNReal.sum_le_tsum ({s, t} : Finset (recordJumpSet f))
      (f := k (l t))
    have hle := h.trans ((he (l t)) ▸ hsimple (l t))
    change l s = l t at hst
    norm_num [Finset.sum_pair hne, k, hst] at hle

private theorem recordWindowScore_tsum {θ b : ℝ} {f : DLoc} (v : ℝ≥0)
    (hi : Integrable (pointRecordMark 0 b)
      (BGW.Probability.windowRestrict 0 v (supremumJumpPointMeasure θ f))) :
    let M (s : recordJumpSet f) := ((supLocalTime θ f s).toNNReal, supremumJumpMark f s)
    let F (s : recordJumpSet f) := if (M s).1 ∈ Ioc (0 : ℝ≥0) v then
      pointRecordMark 0 b (M s) else 0
    (simpleWindowScore θ 0 v (recordMarkFunction 0 b) f = ∑' s, F s) ∧
      Summable (fun s => ‖F s‖) := by
  classical
  dsimp only
  let C : Set (ℝ≥0 × (ℝ × ℝ)) := Ioc 0 v ×ˢ univ
  let M (s : recordJumpSet f) := ((supLocalTime θ f s).toNNReal, supremumJumpMark f s)
  let ν (s : recordJumpSet f) := (Measure.dirac (M s)).restrict C
  have hν : BGW.Probability.windowRestrict 0 v (supremumJumpPointMeasure θ f) = Measure.sum ν := by
    unfold BGW.Probability.windowRestrict
    rw [supremumJumpPointMeasure, ite_eq_left (countable_recordJumpSet f),
      Measure.restrict_sum _ (measurableSet_Ioc.prod MeasurableSet.univ)]
  have hsub (g : (ℝ≥0 × (ℝ × ℝ)) → ℝ) (s : recordJumpSet f) :
      (∫ a, g a ∂ν s) = if (M s).1 ∈ Ioc (0 : ℝ≥0) v then g (M s) else 0 := by
    simpa only [ν, C, Set.mem_prod, Set.mem_univ, and_true] using setIntegral_dirac g (M s) C
  rw [simpleWindowScore, integratedMark_eq_integral hi]
  rw [hν] at hi ⊢
  refine ⟨(integral_sum_measure hi).trans (tsum_congr
    (hsub _)), ?_⟩
  refine hi.summable_integral.congr fun s => ?_
  rw [hsub _]
  change _ = ‖if (M s).1 ∈ Ioc (0 : ℝ≥0) v then pointRecordMark 0 b (M s) else 0‖
  split_ifs <;> simp

end BGW.Looptrees.LooptreeBrownianLimit.RecordPrefixAux
