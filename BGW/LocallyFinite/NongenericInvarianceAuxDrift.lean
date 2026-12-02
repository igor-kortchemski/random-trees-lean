/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.OneLargeJump.RandomJumpBridgeAuxOneJump
public import BGW.Probability.BridgeConvergence.TiltedA2

/-!
# Drift and rounding for non-generic bridges

Subtracting a constant from every increment applies the discrete drift `⌊nt⌋/n`.  Its distance
from the continuous drift `t` is at most `1/n`, uniformly over the finite increment vector.
-/

@[expose] public section

namespace BGW.LocallyFinite.RandomJumpBridge

open scoped BigOperators Topology
open BGW.Probability.BridgeConvergence (driftPath)
open BGW.Probability.OneLargeJump
open BGW.Skorokhod

noncomputable section

private theorem driftPath_eval (γ : ℝ) (x : D 1 ℝ) (t : Set.Icc (0 : ℝ) 1) :
    driftPath γ x t = x t - γ * (t : ℝ) := rfl

/-- The uncentred step path differs from the continuously drifted centred path by at most
`|γ| / n` in the J1 metric. -/
private theorem dist_finStepPath_uncentered_driftPath_le (γ : ℝ) {n : ℕ} (hn : n ≠ 0)
    (c : Fin n → ℝ) :
    dist (finStepPath n n (fun i => c i - γ))
      (driftPath γ (finStepPath n n c)) ≤ |γ| / n := by
  classical
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  apply (dist_le_iSup_dist _ _).trans
  refine ciSup_le fun t => ?_
  let m := ⌊(n : ℝ) * (t : ℝ)⌋₊
  let S := Finset.univ.filter (fun i : Fin n => (i : ℕ) < m)
  have hmnR : (m : ℝ) ≤ n := by
    calc
      (m : ℝ) ≤ (n : ℝ) * (t : ℝ) :=
        Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) t.2.1)
      _ ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left t.2.2 hnR.le
      _ = n := mul_one _
  have hmn : m ≤ n := by exact_mod_cast hmnR
  have hcard : S.card = m := by
    rw [show S.card = min n m by simpa [S] using
      (Fin.card_filter_val_lt (n := n) (m := m))]
    exact min_eq_right hmn
  have hsum : (∑ i ∈ S, (c i - γ)) = (∑ i ∈ S, c i) - S.card * γ := by
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul]
  have hq_low : (S.card : ℝ) / n ≤ (t : ℝ) := by
    rw [hcard]
    have hfloor : (m : ℝ) ≤ (n : ℝ) * (t : ℝ) :=
      Nat.floor_le (mul_nonneg hnR.le t.2.1)
    apply (div_le_iff₀ hnR).2
    change (m : ℝ) ≤ (t : ℝ) * (n : ℝ)
    simpa only [mul_comm] using hfloor
  have hq_up : (t : ℝ) - 1 / n ≤ (S.card : ℝ) / n := by
    rw [hcard]
    have h := Nat.lt_floor_add_one ((n : ℝ) * (t : ℝ))
    apply (sub_le_iff_le_add).2
    rw [← add_div]
    simpa only [m, mul_div_cancel_left₀ _ hnR.ne'] using
      (div_le_div_of_nonneg_right h.le hnR.le)
  have ht_abs : |(t : ℝ) - (S.card : ℝ) / n| ≤ 1 / n := by
    rw [abs_le]
    constructor <;> nlinarith
  have herror : |γ * ((t : ℝ) - (S.card : ℝ) / n)| ≤ |γ| / n := by
    rw [abs_mul]
    calc
      |γ| * |(t : ℝ) - (S.card : ℝ) / n| ≤ |γ| * (1 / n) :=
        mul_le_mul_of_nonneg_left ht_abs (abs_nonneg γ)
      _ = |γ| / n := mul_one_div _ _
  rw [finStepPath_apply, driftPath_eval, finStepPath_apply, Real.dist_eq]
  change |(∑ i ∈ S, (c i - γ)) / (n : ℝ) -
    ((∑ i ∈ S, c i) / (n : ℝ) - γ * (t : ℝ))| ≤ _
  rw [hsum]
  convert herror using 1
  all_goals field_simp
  all_goals ring_nf

end

end BGW.LocallyFinite.RandomJumpBridge
