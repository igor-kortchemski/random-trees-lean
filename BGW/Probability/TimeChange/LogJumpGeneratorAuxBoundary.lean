/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.TimeChange.LogJumpGeneratorAuxCompactTests
import all BGW.Probability.TimeChange.LogJumpGeneratorAuxTail
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Boundary estimates for the [BertoinKortchemski2016] compensation interval

Continuous majorants of strips around the two endpoints let A1 control the mass of those
strips even if the approximating jump laws charge the endpoints themselves.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace BGW.Probability.TimeChange

private noncomputable def clipUnit (s : ℝ) : ℝ := max 0 (min 1 s)

private theorem continuous_clipUnit : Continuous clipUnit :=
  continuous_const.max (continuous_const.min continuous_id)

private theorem clipUnit_nonneg (s : ℝ) : 0 ≤ clipUnit s := le_max_left _ _

private theorem clipUnit_le_one (s : ℝ) : clipUnit s ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private theorem clipUnit_of_nonpos {s : ℝ} (hs : s ≤ 0) : clipUnit s = 0 :=
  max_eq_left ((min_le_right _ _).trans hs)

private theorem clipUnit_of_one_le {s : ℝ} (hs : 1 ≤ s) : clipUnit s = 1 := by
  rw [clipUnit, min_eq_left hs, max_eq_right zero_le_one]

private def compensationStrip (δ : ℝ) : Set ℝ := {y | |(|y| - 1)| ≤ δ}

private theorem measurableSet_compensationStrip (δ : ℝ) :
    MeasurableSet (compensationStrip δ) := by
  exact measurableSet_le
    ((continuous_abs.sub (continuous_const : Continuous fun _ : ℝ => (1 : ℝ))).abs.measurable)
    measurable_const

private noncomputable def compensationBump (δ : ℝ) (y : ℝ) : ℝ :=
  clipUnit (2 - |(|y| - 1)| / δ)

private theorem continuous_compensationBump (δ : ℝ) : Continuous (compensationBump δ) :=
  continuous_clipUnit.comp
    (continuous_const.sub ((continuous_abs.sub continuous_const).abs.div_const δ))

private theorem compensationBump_one {δ y : ℝ} (hδ : 0 < δ)
    (hy : y ∈ compensationStrip δ) : compensationBump δ y = 1 := by
  apply clipUnit_of_one_le
  change |(|y| - 1)| ≤ δ at hy
  have h := (div_le_iff₀ hδ).2 (show |(|y| - 1)| ≤ 1 * δ by rwa [one_mul])
  linarith

private theorem compensationBump_zero {δ y : ℝ} (hδ : 0 < δ)
    (hy : 2 * δ ≤ |(|y| - 1)|) : compensationBump δ y = 0 := by
  apply clipUnit_of_nonpos
  linarith [(le_div_iff₀ hδ).2 hy]

private theorem compensationBump_zero_near {δ y : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4)
    (hy : |y| ≤ 1 / 2) : compensationBump δ y = 0 := by
  apply compensationBump_zero hδ
  have h := neg_le_abs (|y| - 1)
  linarith

private theorem hasCompactSupport_compensationBump {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ ≤ 1 / 4) : HasCompactSupport (compensationBump δ) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -2) (b := 2))
  intro y hy
  by_contra hout
  have ha : 2 < |y| := lt_of_not_ge (fun hh => hout (abs_le.mp hh))
  exact hy (compensationBump_zero hδ (by linarith [le_abs_self (|y| - 1)]))

private theorem compensationBump_le_moment {δ y : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) :
    compensationBump δ y ≤ 4 * min 1 (y ^ 2) := by
  by_cases hy : |y| ≤ 1 / 2
  · rw [compensationBump_zero_near hδ hδ' hy]
    positivity
  · have ha : (1 / 2 : ℝ) ≤ |y| := le_of_lt (lt_of_not_ge hy)
    have hsq : (1 / 2 : ℝ) ^ 2 ≤ y ^ 2 := by
      rw [← sq_abs y]
      exact pow_le_pow_left₀ (by norm_num) ha 2
    apply (clipUnit_le_one _).trans
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4)]
    exact le_min (by norm_num) (by linarith)

private theorem exists_small_compensationBump (data : LogJumpGeneratorData)
    (hdata : validLevyData data) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧ (∫ y, compensationBump δ y ∂data.Pi) < ε := by
  let d : ℕ → ℝ := fun k => (1 / 4) * (1 / ((k : ℝ) + 1))
  have hd (k : ℕ) : 0 < d k := by dsimp [d]; positivity
  have hd' (k : ℕ) : d k ≤ 1 / 4 := by
    have h : 1 / ((k : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).2 (le_add_of_nonneg_left (Nat.cast_nonneg k))
    dsimp [d]
    linarith
  have hd0 : Tendsto d atTop (𝓝 0) := by
    simpa only [d, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 4)
  have hnull : data.Pi ({-1} ∪ {1} : Set ℝ) = 0 := by
    exact measure_union_null hdata.2.1 hdata.2.2.1
  have hlim : Tendsto (fun k => ∫ y, compensationBump (d k) y ∂data.Pi) atTop (𝓝 0) := by
    simpa only [integral_zero] using (tendsto_integral_of_dominated_convergence
      (μ := data.Pi) (f := fun _ => (0 : ℝ)) (fun y => 4 * min 1 (y ^ 2))
      (fun k => (continuous_compensationBump (d k)).aestronglyMeasurable)
      (hdata.2.2.2.const_mul 4)
      (fun k => Eventually.of_forall fun y => by
        have hnonneg : 0 ≤ compensationBump (d k) y := clipUnit_nonneg _
        rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
        exact compensationBump_le_moment (hd k) (hd' k)) (by
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with y hy
        have hy' : 0 < |(|y| - 1)| := by
          apply abs_pos.mpr
          intro h
          have h1 : |y| = 1 := sub_eq_zero.mp h
          rcases (abs_eq (zero_le_one : (0 : ℝ) ≤ 1)).mp h1 with h2 | h2
          · exact hy (by simp [h2])
          · exact hy (by simp [h2])
        have hev : ∀ᶠ k in atTop, compensationBump (d k) y = 0 := by
          filter_upwards [(tendsto_order.1 hd0).2 _ (half_pos hy')] with k hk
          exact compensationBump_zero (hd k) (by linarith)
        exact tendsto_const_nhds.congr' (hev.mono fun _ hk => hk.symm)))
  obtain ⟨k, hk⟩ := ((tendsto_order.1 hlim).2 ε hε).exists
  exact ⟨d k, hd k, hd' k, hk⟩

private theorem compensationStrip_indicator_le {δ : ℝ} (hδ : 0 < δ) :
    (compensationStrip δ).indicator (fun _ => (1 : ℝ)) ≤ compensationBump δ := by
  intro y
  by_cases hy : y ∈ compensationStrip δ
  · rw [indicator_of_mem hy, compensationBump_one hδ hy]
  · rw [indicator_of_notMem hy]
    exact clipUnit_nonneg _

private theorem exists_eventually_small_compensationBump (data : LogJumpGeneratorData)
    (hdata : data.Valid) (hA1 : scaledJumpRatioVagueConvergence data) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧
      (∫ y, compensationBump δ y ∂data.Pi) < ε ∧
      ∀ᶠ j in atTop, (∫ y, compensationBump δ y ∂scaledJumpLaw data j) < ε := by
  obtain ⟨δ, hδ, hδ', hsmall⟩ := exists_small_compensationBump data hdata.2.2.2.2 hε
  have hconv := tendsto_integral_of_compactSupport data hA1 (compensationBump δ)
    (continuous_compensationBump δ) (hasCompactSupport_compensationBump hδ hδ')
    ⟨1 / 2, by norm_num, fun _ => compensationBump_zero_near hδ hδ'⟩
  simp_rw [← integral_scaledJumpLaw data hdata] at hconv
  exact ⟨δ, hδ, hδ', hsmall, (tendsto_order.1 hconv).2 _ hsmall⟩

end BGW.Probability.TimeChange
