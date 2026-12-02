/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.NongenericLocation
public import BGW.LocallyFinite.SubcriticalSurvivalCriterion
public import BGW.LocallyFinite.NongenericAttachedIndependence
import BGW.Analysis.RegularVariation.SlowVariation
import Mathlib.Analysis.PSeries

/-! Survival and prefix-maximum estimates for tree heights. -/

@[expose] public section

namespace BGW.LocallyFinite.NongenericHeight

open MeasureTheory Filter BGW.Analysis.RegularVariation BGW.PlaneTree
open scoped Topology ENNReal

variable {μ : Measure ℕ} {θ : ℝ} {L : ℝ → ℝ}

lemma offspringMean_eq_of_nongeneric (h : IsNongenericLaw μ θ L) :
    offspringMean μ = ENNReal.ofReal (∫ k, (k : ℝ) ∂μ) := by
  have hi : Integrable (fun k : ℕ => (k : ℝ)) μ := by
    by_contra hn
    exact h.mean_pos.ne' (integral_undef hn)
  simpa only [offspringMean, ENNReal.ofReal_natCast] using
    (ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all μ fun k => Nat.cast_nonneg k)).symm

private lemma offspring_log_summable (h : IsNongenericLaw μ θ L) :
    Summable (fun k : ℕ => (k : ℝ) * Real.log k * (μ {k}).toReal) := by
  let δ := (θ - 1) / 3
  have hδ : 0 < δ := by dsimp [δ]; linarith [h.one_lt]
  have hlim := (SlowVariation.slow_rpow_neg_mul_tendsto_zero h.measurable
    (fun x hx => h.nonneg x hx.le) h.slowlyVarying hδ).comp tendsto_natCast_atTop_atTop
  apply ((Real.summable_nat_rpow.mpr (show -1 - δ < -1 by linarith)).mul_left
    (1 / δ)).of_norm_bounded_eventually_nat
  filter_upwards [hlim.eventually_le_const zero_lt_one, eventually_gt_atTop 0] with k hk hk0
  have hkR : 0 < (k : ℝ) := Nat.cast_pos.mpr hk0
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk0
  change (k : ℝ) ^ (-δ) * L k ≤ 1 at hk
  have hlog := Real.log_le_rpow_div hkR.le hδ
  have hn : 0 ≤ (k : ℝ) * Real.log k * (μ {k}).toReal :=
    mul_nonneg (mul_nonneg hkR.le (Real.log_nonneg hk1)) ENNReal.toReal_nonneg
  have hrew : (μ {k}).toReal = L k / (k : ℝ) ^ (1 + θ) := h.atom k hk0
  rw [Real.norm_of_nonneg hn]
  calc
    _ ≤ (k : ℝ) * ((k : ℝ) ^ δ / δ) * (μ {k}).toReal :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hkR.le) ENNReal.toReal_nonneg
    _ = (1 / δ) * ((k : ℝ) ^ (-1 - δ) * ((k : ℝ) ^ (-δ) * L k)) := by
      rw [hrew]
      have he : (k : ℝ) * (k : ℝ) ^ δ / (k : ℝ) ^ (1 + θ) =
          (k : ℝ) ^ (-1 - δ) * (k : ℝ) ^ (-δ) := by
        calc
          _ = (k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ δ / (k : ℝ) ^ (1 + θ) := by
            rw [Real.rpow_one]
          _ = _ := by
            rw [← Real.rpow_add hkR, ← Real.rpow_sub hkR, ← Real.rpow_add hkR]
            congr 1
            dsimp [δ]
            ring
      calc
        _ = (1 / δ) * (((k : ℝ) * (k : ℝ) ^ δ / (k : ℝ) ^ (1 + θ)) * L k) := by ring
        _ = _ := by rw [he]; ring
    _ ≤ (1 / δ) * (k : ℝ) ^ (-1 - δ) := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hk (Real.rpow_nonneg hkR.le _)) (by positivity)

variable [IsProbabilityMeasure μ]

lemma heightTail_geometric (h : IsNongenericLaw μ θ L) :
    let m := ∫ k, (k : ℝ) ∂μ
    ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ, c * m ^ j ≤ (heightTail μ j).toReal ∧
      (heightTail μ j).toReal ≤ m ^ j := by
  let m := ∫ k, (k : ℝ) ∂μ
  have hm : offspringMean μ = ENNReal.ofReal m := offspringMean_eq_of_nongeneric h
  have hmR : (offspringMean μ).toReal = m := by rw [hm, ENNReal.toReal_ofReal h.mean_pos.le]
  let c := ⨅ j : ℕ, (heightTail μ j).toReal / m ^ j
  have hc : 0 < c :=
    (survival_div_mean_pow_ciInf_pos_iff_real μ m hmR h.mean_pos h.mean_lt_one).2
      (offspring_log_summable h)
  refine ⟨c, hc, fun j => ⟨?_, ?_⟩⟩
  · apply (le_div_iff₀ (pow_pos h.mean_pos j)).1
    exact ciInf_le ⟨0, by rintro _ ⟨i, rfl⟩; positivity⟩ j
  · have hle := ENNReal.toReal_mono (by rw [hm]; finiteness) (survival_le_mean_pow μ j)
    simpa only [ENNReal.toReal_pow, hmR] using hle

end BGW.LocallyFinite.NongenericHeight
