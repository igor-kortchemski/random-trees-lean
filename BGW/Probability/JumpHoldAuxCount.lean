/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Counting arrivals and departures before a fixed horizon
-/

open Filter Topology
open scoped ENNReal

namespace BGW.Probability.JumpHold

private theorem tsum_arrivals_le_departures {P : ℕ → Prop}
    (hP : ∀ ⦃m n : ℕ⦄, m ≤ n → P n → P m)
    (v : ℕ → ℝ≥0∞) (hv : ∀ n, v n ≤ 1) [DecidablePred P] :
    (∑' n, if P n then v (n + 1) else 0) ≤ (∑' n, if P n then v n else 0) + 1 := by
  classical
  rw [ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  intro N
  have hfilter : ∃ k, (Finset.range N).filter P = Finset.range k := by
    by_cases h : ∃ n, ¬P n
    · refine ⟨min N (Nat.find h), ?_⟩
      ext n
      have hn : P n ↔ n < Nat.find h := by
        constructor
        · intro hp
          by_contra! hle
          exact Nat.find_spec h (hP hle hp)
        · intro hlt
          exact not_not.mp (Nat.find_min h hlt)
      simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff, hn]
    · refine ⟨N, ?_⟩
      push Not at h
      simp [h]
  obtain ⟨k, hk⟩ := hfilter
  have hle : (∑ n ∈ Finset.range k, v (n + 1)) ≤ (∑ n ∈ Finset.range k, v n) + 1 := by
    calc
      _ ≤ (∑ n ∈ Finset.range k, v (n + 1)) + v 0 := le_add_of_nonneg_right zero_le
      _ = ∑ n ∈ Finset.range (k + 1), v n := (Finset.sum_range_succ' v k).symm
      _ ≤ _ := by rw [Finset.sum_range_succ]; exact add_le_add le_rfl (hv k)
  calc
    _ = ∑ n ∈ Finset.range k, v (n + 1) := by rw [← Finset.sum_filter, hk]
    _ ≤ (∑ n ∈ Finset.range k, v n) + 1 := hle
    _ = (∑ n ∈ Finset.range N, if P n then v n else 0) + 1 := by rw [← Finset.sum_filter, hk]
    _ ≤ _ := add_le_add (ENNReal.sum_le_tsum (Finset.range N)) le_rfl

open scoped Classical in
private theorem tendsto_jumpIncrementSums (J : ℕ → ℝ≥0∞) (hJ : Monotone J)
    (a : ℝ≥0∞) (v : ℕ → ℝ)
    (hv : (¬ ∃ k, a < J (k + 1)) → Tendsto v atTop (𝓝 0)) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, if J (n + 1) ≤ a then v (n + 1) - v n else 0)
      atTop (𝓝 ((if h : ∃ k, a < J (k + 1) then v (Nat.find h) else 0) - v 0)) := by
  classical
  by_cases h : ∃ k, a < J (k + 1)
  · rw [dite_eq_left h]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (Nat.find h)] with N hN
    have he : (Finset.range N).filter (fun n => J (n + 1) ≤ a) =
        Finset.range (Nat.find h) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨_, hk⟩
        by_contra! hkn
        exact (Nat.find_spec h).not_ge ((hJ (Nat.succ_le_succ hkn)).trans hk)
      · intro hk
        exact ⟨hk.trans_le hN, le_of_not_gt (Nat.find_min h hk)⟩
    rw [← Finset.sum_filter, he, Finset.sum_range_sub]
  · rw [dite_eq_right h]
    have hn (n : ℕ) : J (n + 1) ≤ a := le_of_not_gt fun hn => h ⟨n, hn⟩
    simpa only [hn, ite_true, Finset.sum_range_sub] using (hv h).sub tendsto_const_nhds

end BGW.Probability.JumpHold
