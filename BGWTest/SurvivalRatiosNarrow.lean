/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.SubcriticalSurvival
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Narrow survival-ratio checks

The nondegenerate law supported on `{0,2}` checks the generic positive-survival, ratio,
geometric-bound, and logarithmic-rate theorems at the concrete mean `1/2`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal MeasureTheory

namespace BGW.LocallyFinite

/-- The nondegenerate offspring law with masses `3/4` at zero and `1/4` at two. -/
private noncomputable def zeroTwoPMF : PMF ℕ :=
  (PMF.ofFintype (fun b : Bool => cond b ((4 : ℝ≥0∞)⁻¹) ((3 : ℝ≥0∞) / 4)) (by
    simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false, ENNReal.div_eq_inv_mul]
    calc
      (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ * 3 = (4 : ℝ≥0∞)⁻¹ * (1 + 3) := by
        rw [mul_add, mul_one]
      _ = 1 := by
        norm_num
        exact ENNReal.inv_mul_cancel (a := (4 : ℝ≥0∞)) (by norm_num) (by norm_num))).map
    (fun b => cond b 2 0)

private theorem zeroTwoPMF_apply (k : ℕ) :
    zeroTwoPMF k = (if k = 2 then (4 : ℝ≥0∞)⁻¹ else 0) +
      if k = 0 then (3 : ℝ≥0∞) / 4 else 0 := by
  simp [zeroTwoPMF, PMF.map_apply]

/-- The zero atom has mass `3/4`. -/
private theorem zeroTwoPMF_zero : zeroTwoPMF 0 = (3 : ℝ≥0∞) / 4 := by
  simp [zeroTwoPMF_apply]

/-- The two atom has mass `1/4`. -/
private theorem zeroTwoPMF_two : zeroTwoPMF 2 = (4 : ℝ≥0∞)⁻¹ := by
  simp [zeroTwoPMF_apply]

private theorem zeroTwoPMF_offspringGF (s : ℝ≥0∞) :
    BGW.offspringGF zeroTwoPMF.toMeasure s =
      (3 : ℝ≥0∞) / 4 + (4 : ℝ≥0∞)⁻¹ * s ^ 2 := by
  rw [BGW.offspringGF]
  calc
    (∑' k : ℕ, zeroTwoPMF.toMeasure {k} * s ^ k) =
        ∑ k ∈ Finset.range 3, zeroTwoPMF.toMeasure {k} * s ^ k := by
      apply HasSum.tsum_eq
      apply hasSum_sum_of_ne_finset_zero
      intro k hk
      have hk2 : k ≠ 2 := by simp only [Finset.mem_range, not_lt] at hk; omega
      have hk0 : k ≠ 0 := by simp only [Finset.mem_range, not_lt] at hk; omega
      rw [PMF.toMeasure_apply_singleton zeroTwoPMF k (measurableSet_singleton k),
        zeroTwoPMF_apply]
      simp [hk0, hk2]
    _ = (3 : ℝ≥0∞) / 4 + (4 : ℝ≥0∞)⁻¹ * s ^ 2 := by
      simp [Finset.sum_range_succ, zeroTwoPMF_apply,
        PMF.toMeasure_apply_singleton]

/-- The `{0,2}` law has extended mean `1/2`. -/
private theorem offspringMean_zeroTwoPMF :
    offspringMean zeroTwoPMF.toMeasure = (2 : ℝ≥0∞)⁻¹ := by
  rw [offspringMean_toMeasure, tsum_eq_single 2]
  · rw [zeroTwoPMF_two]
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_inv]
  · intro k hk
    by_cases hk0 : k = 0
    · simp [hk0]
    · rw [zeroTwoPMF_apply]
      simp [hk, hk0]

/-- The `{0,2}` law is strictly subcritical with positive mean. -/
private theorem zeroTwoPMF_mean_mem :
    0 < offspringMean zeroTwoPMF.toMeasure ∧ offspringMean zeroTwoPMF.toMeasure < 1 := by
  rw [offspringMean_zeroTwoPMF]
  constructor <;> norm_num

/-- Hand check at generation one: exactly one quarter of the trees survive. -/
private theorem zeroTwoPMF_heightTail_one :
    heightTail zeroTwoPMF.toMeasure 1 = (4 : ℝ≥0∞)⁻¹ := by
  rw [heightTail_succ, heightTail_zero, tsub_self, BGW.offspringGF_zero,
    PMF.toMeasure_apply_singleton zeroTwoPMF 0 (measurableSet_singleton 0), zeroTwoPMF_zero]
  have h34 : (3 : ℝ≥0∞) / 4 ≤ 1 := by
    rw [ENNReal.div_eq_inv_mul]
    calc
      (4 : ℝ≥0∞)⁻¹ * 3 ≤ (4 : ℝ≥0∞)⁻¹ * 4 := by gcongr; norm_num
      _ = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_sub_of_le h34 ENNReal.one_ne_top]
  norm_num [ENNReal.toReal_inv]

/-- Hand check at generation two: the height tail is `7/64`. -/
private theorem zeroTwoPMF_heightTail_two :
    heightTail zeroTwoPMF.toMeasure 2 = (7 : ℝ≥0∞) / 64 := by
  rw [show 2 = 1 + 1 by omega, heightTail_succ, zeroTwoPMF_heightTail_one,
    zeroTwoPMF_offspringGF]
  have hle : (3 : ℝ≥0∞) / 4 + (4 : ℝ≥0∞)⁻¹ * (1 - (4 : ℝ≥0∞)⁻¹) ^ 2 ≤ 1 := by
    have hgf : BGW.offspringGF zeroTwoPMF.toMeasure (1 - (4 : ℝ≥0∞)⁻¹) ≤ 1 :=
      (BGW.offspringGF_mono zeroTwoPMF.toMeasure tsub_le_self).trans_eq
        (BGW.offspringGF_one zeroTwoPMF.toMeasure)
    rwa [zeroTwoPMF_offspringGF] at hgf
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_sub_of_le (by norm_num) ENNReal.one_ne_top,
    ENNReal.toReal_div, ENNReal.toReal_inv]
  norm_num

/-- Test: the concrete law has positive survival at every generation. -/
private theorem zeroTwoPMF_heightTail_pos (n : ℕ) :
    0 < heightTail zeroTwoPMF.toMeasure n := by
  exact heightTail_pos zeroTwoPMF.toMeasure zeroTwoPMF_mean_mem.1 n

/-- Test: the concrete successive survival ratios tend to `1/2`. -/
private theorem zeroTwoPMF_survival_ratio_tendsto :
    Tendsto
      (fun n => (heightTail zeroTwoPMF.toMeasure (n + 1)).toReal /
        (heightTail zeroTwoPMF.toMeasure n).toReal)
      atTop (𝓝 (1 / 2 : ℝ)) := by
  have h := survival_ratio_tendsto zeroTwoPMF.toMeasure zeroTwoPMF_mean_mem.1
    zeroTwoPMF_mean_mem.2
  rw [offspringMean_zeroTwoPMF] at h
  simpa [ENNReal.toReal_inv] using h

/-- Test: the concrete tail is globally at most `(1/2)^n`, and for every
`0 < η < 1/2`, eventually at least `(1/2 - η)^n`. -/
private theorem zeroTwoPMF_survival_geometric_bounds :
    (∀ n, (heightTail zeroTwoPMF.toMeasure n).toReal ≤ (1 / 2 : ℝ) ^ n) ∧
      ∀ η : ℝ, 0 < η → η < (1 / 2 : ℝ) →
        ∀ᶠ n in atTop,
          ((1 / 2 : ℝ) - η) ^ n ≤ (heightTail zeroTwoPMF.toMeasure n).toReal := by
  have h := survival_geometric_bounds zeroTwoPMF.toMeasure zeroTwoPMF_mean_mem.1
    zeroTwoPMF_mean_mem.2
  rw [offspringMean_zeroTwoPMF] at h
  simpa [ENNReal.toReal_inv] using h

/-- Test: the concrete logarithmic height-tail rate is `log (1/2)`. -/
private theorem zeroTwoPMF_survival_log_div_nat_tendsto :
    Tendsto (fun n => Real.log (heightTail zeroTwoPMF.toMeasure n).toReal / (n : ℝ)) atTop
      (𝓝 (Real.log (1 / 2 : ℝ))) := by
  have h := survival_log_div_nat_tendsto zeroTwoPMF.toMeasure zeroTwoPMF_mean_mem.1
    zeroTwoPMF_mean_mem.2
  rw [offspringMean_zeroTwoPMF] at h
  simpa [ENNReal.toReal_inv] using h

private theorem zeroTwoPMF_realGF_bridge {s : ℝ} (hs : 0 ≤ s) :
    BGW.StableTrees.Survival.realGF zeroTwoPMF s = pgfReal zeroTwoPMF.toMeasure s :=
  BGW.StableTrees.Survival.realGF_eq_pgfReal zeroTwoPMF hs

private theorem zeroTwoPMF_heightTail_toReal_bridge (n : ℕ) :
    (heightTail zeroTwoPMF.toMeasure n).toReal =
      BGW.StableTrees.Survival.survivalProb zeroTwoPMF n :=
  heightTail_toReal zeroTwoPMF n

end BGW.LocallyFinite
