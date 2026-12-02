/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Analysis.SummableComparison
public import BGW.LocallyFinite.SurvivalBridges
public import BGW.LocallyFinite.SubcriticalSurvival

/-!
# Auxiliary tail identities for the subcritical survival criterion

This module proves the strict-tail and mass-series identities used by the `k log k` survival
criterion. They are adapted from `SubcriticalCauchy/BienaymeCorrection.lean` and
`SubcriticalCauchy/SurvivalCriterionAux.lean` in the read-only donor project
`arXiv-2503.07530v2`, revision `a406f0387164ec7ce22108a97aa634c129b6b8c8`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal MeasureTheory BigOperators

namespace BGW.LocallyFinite

open BGW.Analysis

/-- On natural offspring counts, the strict tail above `j` is its point-mass series. -/
theorem offspringTail_eq_tsum (μ : Measure ℕ) (j : ℕ) :
    μ (Set.Ioi j) = ∑' k : ℕ, if j < k then μ {k} else 0 := by
  classical
  have hset : Set.Ioi j = ⋃ k : ℕ, if j < k then ({k} : Set ℕ) else ∅ := by
    ext k
    simp only [Set.mem_Ioi, Set.mem_iUnion]
    constructor
    · intro hk
      exact ⟨k, by simp [hk]⟩
    · rintro ⟨i, hi⟩
      by_cases hji : j < i
      · simp only [ite_eq_left hji, Set.mem_singleton_iff] at hi
        simpa [hi] using hji
      · simp [hji] at hi
  have hd : Pairwise (fun a b : ℕ =>
      Disjoint (if j < a then ({a} : Set ℕ) else ∅)
        (if j < b then ({b} : Set ℕ) else ∅)) := by
    intro a b hab
    by_cases ha : j < a <;> by_cases hb : j < b <;>
      simp [ha, hb, hab]
  have hm (k : ℕ) : MeasurableSet (if j < k then ({k} : Set ℕ) else ∅) := by
    by_cases hk : j < k <;> simp [hk]
  rw [hset, measure_iUnion hd hm]
  apply tsum_congr
  intro k
  by_cases hk : j < k <;> simp [hk]

/-- Tonelli exchanges offspring masses and geometric finite sums. -/
theorem offspringSlopeENN_eq_tsum_tail (μ : Measure ℕ) (s : ℝ≥0∞) :
    (∑' k : ℕ, μ {k} * ∑ j ∈ Finset.range k, s ^ j) =
      ∑' j : ℕ, μ (Set.Ioi j) * s ^ j := by
  classical
  have hrow (k : ℕ) : μ {k} * ∑ j ∈ Finset.range k, s ^ j =
      ∑' j : ℕ, if j < k then μ {k} * s ^ j else 0 := by
    rw [Finset.mul_sum]
    symm
    rw [tsum_eq_sum (s := Finset.range k) (fun j hj => by
      have hj' : ¬ j < k := by simpa using hj
      simp [hj'])]
    exact Finset.sum_congr rfl (fun j hj => by simp [Finset.mem_range.mp hj])
  simp_rw [hrow]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro j
  rw [offspringTail_eq_tsum, ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro k
  by_cases hk : j < k <;> simp [hk]

/-- The extended offspring mean is the sum of its strict tails, including infinite means. -/
theorem offspringMean_eq_tsum_tail (μ : Measure ℕ) :
    offspringMean μ = ∑' j : ℕ, μ (Set.Ioi j) := by
  rw [offspringMean, lintegral_countable']
  simpa [mul_comm] using offspringSlopeENN_eq_tsum_tail μ 1

/-- The real strict offspring tail is its real point-mass series. -/
theorem offspringTail_toReal_eq_tsum (μ : Measure ℕ) [IsProbabilityMeasure μ] (j : ℕ) :
    (μ (Set.Ioi j)).toReal = ∑' k : ℕ, if j < k then (μ {k}).toReal else 0 := by
  rw [offspringTail_eq_tsum, ENNReal.tsum_toReal_eq]
  · apply tsum_congr
    intro k
    by_cases h : j < k <;> simp [h]
  · intro k
    by_cases h : j < k
    · simp only [h, ite_true]
      exact measure_ne_top μ {k}
    · simp [h]

/-- Tonelli turns the logarithmic strict-tail sum into a weighted finite logarithmic sum. -/
theorem summable_tail_log_iff_mass_logSum (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    Summable (fun j : ℕ => (μ (Set.Ioi j)).toReal * Real.log (j + 1)) ↔
      Summable (fun k : ℕ => (μ {k}).toReal *
        ∑ j ∈ Finset.range k, Real.log (j + 1)) := by
  let p : ℕ → ℝ := fun k => (μ {k}).toReal
  let f : ℕ → ℕ → ℝ := fun j k => (if j < k then p k else 0) * Real.log (j + 1)
  have hp : Summable p := by
    simpa only [p, one_pow, mul_one] using summable_pgfReal μ 1 zero_le_one le_rfl
  have hrow (j : ℕ) : Summable (f j) := by
    apply (hp.mul_right (Real.log (j + 1))).of_nonneg_of_le
    · intro k
      exact mul_nonneg (by positivity) (by simpa using Real.log_natCast_nonneg (j + 1))
    · intro k
      by_cases hjk : j < k
      · simp [f, hjk]
      · simp only [f, hjk, ite_false, zero_mul]
        exact mul_nonneg ENNReal.toReal_nonneg (by simpa using Real.log_natCast_nonneg (j + 1))
  have hcol (k : ℕ) : Summable (fun j => f j k) := by
    apply summable_of_ne_finset_zero (s := Finset.range k)
    intro j hj
    simp only [Finset.mem_range, Nat.not_lt] at hj
    simp [f, Nat.not_lt.mpr hj]
  have hton := summable_tsum_swap_iff_of_nonneg f (fun j k => mul_nonneg (by positivity)
    (by simpa using Real.log_natCast_nonneg (j + 1))) hrow hcol
  have hleft (j : ℕ) : (∑' k, f j k) = (μ (Set.Ioi j)).toReal * Real.log (j + 1) := by
    rw [show (∑' k, f j k) = (∑' k : ℕ, if j < k then p k else 0) * Real.log (j + 1) by
      apply tsum_mul_right]
    rw [← offspringTail_toReal_eq_tsum]
  have hright (k : ℕ) : (∑' j, f j k) = p k * ∑ j ∈ Finset.range k, Real.log (j + 1) := by
    rw [tsum_eq_sum (s := Finset.range k) (fun j hj => by
      simp only [Finset.mem_range, Nat.not_lt] at hj
      simp [f, Nat.not_lt.mpr hj])]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    simp [f, Finset.mem_range.mp hj]
  rw [show Summable (fun j : ℕ => (μ (Set.Ioi j)).toReal * Real.log (j + 1)) ↔
      Summable (fun j => ∑' k, f j k) from summable_congr (fun j => (hleft j).symm)]
  rw [hton]
  exact summable_congr hright

end BGW.LocallyFinite
