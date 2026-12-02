/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Spine.SurvivedGenerationTailAux
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Auxiliary small-ball estimates

Private dyadic and measure-theoretic conversions for normalized generation sizes.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Topology

namespace BGW.Spine.SurvivedGenerationTailBounds

private theorem integral_inverse_le_of_smallBall {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {Y : Ω → ℝ} (hY : Measurable Y)
    (hY0 : ∀ ω, 0 ≤ Y ω) {C β x : ℝ} (hC : 0 < C) (hβ : 1 < β) (hx : 0 < x)
    (hprob : ∀ y : ℝ, 0 ≤ y → ν.real {ω | Y ω ≤ y} ≤ C * y ^ β) :
    (∫ ω, Set.indicator {ω | Y ω ≤ x} (fun U => (Y U)⁻¹) ω ∂ν) ≤
      (2 * C / (1 - 2 ^ (1 - β))) * x ^ (β - 1) := by
  let r : ℝ := 2 ^ (1 - β)
  let K : ℝ := 2 * C / (1 - r)
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : r < 1 := by
    apply Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    linarith
  have hK : 0 < K := div_pos (by positivity) (by linarith)
  have hterm (k : ℕ) :
      ((2 : ℝ) ^ (k + 1) / x) * (C * (x / (2 : ℝ) ^ k) ^ β) =
        (2 * C * x ^ (β - 1)) * r ^ k := by
    have h2k : (0 : ℝ) ≤ 2 ^ k := by positivity
    have hxpow : (x ^ β) / x = x ^ (β - 1) + 0 := by
      rw [← Real.rpow_sub_one hx.ne']
      simp
    have h2pow : (2 : ℝ) ^ (k + 1) / 2 ^ ((k : ℝ) * β) =
        2 * (2 ^ (1 - β)) ^ k := by
      calc
        _ = 2 * ((2 : ℝ) ^ k / 2 ^ ((k : ℝ) * β)) := by rw [pow_succ]; ring
        _ = 2 * 2 ^ ((k : ℝ) - (k : ℝ) * β) := by
          rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
        _ = _ := by
          rw [← Real.rpow_natCast (2 ^ (1 - β) : ℝ) k,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          congr 3
          ring
    dsimp [r]
    rw [Real.div_rpow hx.le h2k,
      ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2) k β]
    calc
      _ = ((x ^ β) / x) * ((2 : ℝ) ^ (k + 1) / 2 ^ ((k : ℝ) * β)) * C := by ring
      _ = x ^ (β - 1) * (2 * (2 ^ (1 - β)) ^ k) * C := by rw [hxpow, h2pow]; simp
      _ = _ := by ring
  have hsummable : Summable (fun k : ℕ =>
      ((2 : ℝ) ^ (k + 1) / x) * (C * (x / (2 : ℝ) ^ k) ^ β)) := by
    simp_rw [hterm]
    exact (summable_geometric_of_lt_one hr0.le hr1).mul_left _
  have hA (k : ℕ) : MeasurableSet {ω | Y ω ≤ x / (2 : ℝ) ^ k} :=
    hY measurableSet_Iic
  have hpoint (ω : Ω) :
      ENNReal.ofReal (Set.indicator {ω | Y ω ≤ x} (fun U => (Y U)⁻¹) ω) ≤
        ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (k + 1) / x) *
          {ω | Y ω ≤ x / (2 : ℝ) ^ k}.indicator (1 : Ω → ℝ≥0∞) ω := by
    by_cases hω : Y ω ≤ x
    · rw [Set.indicator_of_mem (show ω ∈ {ω | Y ω ≤ x} from hω)]
      by_cases hy : Y ω = 0
      · simp [hy]
      have hypos : 0 < Y ω := lt_of_le_of_ne (hY0 ω) (Ne.symm hy)
      have hratio : 1 ≤ x / Y ω := (le_div_iff₀ hypos).2 (by simpa using hω)
      obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near hratio (by norm_num : (1 : ℝ) < 2)
      have hy_le : Y ω ≤ x / (2 : ℝ) ^ k := by
        apply (le_div_iff₀ (by positivity)).2
        simpa only [mul_comm] using (le_div_iff₀ hypos).1 hk
      have hinv : (Y ω)⁻¹ ≤ (2 : ℝ) ^ (k + 1) / x := by
        rw [inv_eq_one_div]
        apply (div_le_div_iff₀ hypos hx).2
        have hk'' := (div_lt_iff₀ hypos).1 hk'
        nlinarith
      apply le_trans (ENNReal.ofReal_le_ofReal hinv)
      have hsingle : ENNReal.ofReal ((2 : ℝ) ^ (k + 1) / x) *
          {ω | Y ω ≤ x / (2 : ℝ) ^ k}.indicator (1 : Ω → ℝ≥0∞) ω =
            ENNReal.ofReal ((2 : ℝ) ^ (k + 1) / x) := by
        rw [Set.indicator_of_mem
          (show ω ∈ {ω | Y ω ≤ x / (2 : ℝ) ^ k} from hy_le), Pi.one_apply, mul_one]
      rw [← hsingle]
      exact ENNReal.le_tsum
        (f := fun k : ℕ => ENNReal.ofReal ((2 : ℝ) ^ (k + 1) / x) *
          {ω | Y ω ≤ x / (2 : ℝ) ^ k}.indicator (1 : Ω → ℝ≥0∞) ω) k
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | Y ω ≤ x} from hω)]
      simp
  have hprobEN (k : ℕ) : ν {ω | Y ω ≤ x / (2 : ℝ) ^ k} ≤
      ENNReal.ofReal (C * (x / (2 : ℝ) ^ k) ^ β) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν _)]
    exact ENNReal.ofReal_le_ofReal (hprob _ (by positivity))
  have hlin :
      (∫⁻ ω, ENNReal.ofReal (Set.indicator {ω | Y ω ≤ x}
        (fun U => (Y U)⁻¹) ω) ∂ν) ≤ ENNReal.ofReal (K * x ^ (β - 1)) := by
    calc
      _ ≤ ∫⁻ ω, ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (k + 1) / x) *
          {ω | Y ω ≤ x / (2 : ℝ) ^ k}.indicator (1 : Ω → ℝ≥0∞) ω ∂ν :=
        lintegral_mono hpoint
      _ = ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (k + 1) / x) *
          ν {ω | Y ω ≤ x / (2 : ℝ) ^ k} := by
        rw [lintegral_tsum]
        · apply tsum_congr
          intro k
          rw [lintegral_const_mul]
          · congr 1
            simpa only [Pi.one_apply] using lintegral_indicator_one (μ := ν) (hA k)
          · exact measurable_const.indicator (hA k)
        · intro k
          exact (Measurable.const_mul (measurable_const.indicator (hA k)) _).aemeasurable
      _ ≤ ∑' k : ℕ, ENNReal.ofReal
          (((2 : ℝ) ^ (k + 1) / x) * (C * (x / (2 : ℝ) ^ k) ^ β)) := by
        apply ENNReal.tsum_le_tsum
        intro k
        rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1) / x)]
        gcongr
        exact hprobEN k
      _ = ENNReal.ofReal (∑' k : ℕ,
          ((2 : ℝ) ^ (k + 1) / x) * (C * (x / (2 : ℝ) ^ k) ^ β)) := by
        symm
        apply ENNReal.ofReal_tsum_of_nonneg _ hsummable
        intro k
        positivity
      _ = ENNReal.ofReal (K * x ^ (β - 1)) := by
        congr 1
        simp_rw [hterm]
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr0.le hr1]
        dsimp [K]
        ring
  have hmeas : AEMeasurable (fun ω => ENNReal.ofReal
      (Set.indicator {ω | Y ω ≤ x} (fun U => (Y U)⁻¹) ω)) ν :=
    (hY.inv.indicator (hY measurableSet_Iic)).ennreal_ofReal.aemeasurable
  have hconv := integral_toReal hmeas
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
  have hnonneg : 0 ≤ Set.indicator {ω | Y ω ≤ x} (fun U => (Y U)⁻¹) := by
    intro ω
    exact Set.indicator_nonneg (fun U _ => inv_nonneg.mpr (hY0 U)) ω
  simp_rw [ENNReal.toReal_ofReal (hnonneg _)] at hconv
  rw [hconv]
  have hle := (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlin)
    ENNReal.ofReal_ne_top).2 hlin
  simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ K * x ^ (β - 1))] using hle

end BGW.Spine.SurvivedGenerationTailBounds
