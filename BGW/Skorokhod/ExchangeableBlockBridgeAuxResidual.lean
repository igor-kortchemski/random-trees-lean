/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Skorokhod.ExchangeableBlockBridgeAuxSubsets
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Residual squared mass after deleting a maximal coordinate

Either two centered increments are large, or the phase energy controls the squared mass
after deleting any coordinate that maximizes absolute value.
-/

public section

open MeasureTheory Set
open scoped BigOperators

namespace BGW.Skorokhod.ExchangeableBlockBridge

/-- Removing a coordinate of maximal absolute value excludes the cases where one retains
a large increment despite having a single marked block. -/
theorem measure_residual_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {n : ℕ} (x : Ω → Fin n → ℝ) (c : ℝ) :
    μ.real {ω | ∃ I : Fin n, (∀ i : Fin n, |x ω i| ≤ |x ω I|) ∧
        c ≤ ∑ i ∈ Finset.univ.erase I, x ω i ^ 2} ≤
      μ.real {ω | ∃ i j : Fin n, i ≠ j ∧ 1 / 2 < |x ω i| ∧ 1 / 2 < |x ω j|} +
        μ.real {ω | 16 * c ≤ ∑ i : Fin n, ‖phase (x ω i) - 1‖ ^ 2} := by
  classical
  refine (measureReal_mono (s₂ := _ ∪ _) ?_).trans (measureReal_union_le _ _)
  rintro ω ⟨I, hmax, hres⟩
  by_cases h : ∀ i ∈ Finset.univ.erase I, |x ω i| ≤ 1 / 2
  · right
    calc
      16 * c ≤ 16 * ∑ i ∈ Finset.univ.erase I, x ω i ^ 2 :=
        mul_le_mul_of_nonneg_left hres (by norm_num)
      _ ≤ ∑ i ∈ Finset.univ.erase I, ‖phase (x ω i) - 1‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi => ?_
        have hpow := pow_le_pow_left₀ (by positivity)
          (four_mul_abs_le_norm_phase_sub_one (h i hi)) 2
        simpa only [mul_pow, sq_abs, show (4 : ℝ) ^ 2 = 16 by norm_num] using hpow
      _ ≤ ∑ i : Fin n, ‖phase (x ω i) - 1‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => sq_nonneg _)
  · left
    push Not at h
    obtain ⟨i, hi, hlarge⟩ := h
    exact ⟨i, I, (Finset.mem_erase.mp hi).1, hlarge, hlarge.trans_le (hmax i)⟩

end BGW.Skorokhod.ExchangeableBlockBridge
