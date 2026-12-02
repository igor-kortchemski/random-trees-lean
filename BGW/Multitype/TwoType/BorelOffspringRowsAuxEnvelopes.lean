/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Multitype.TwoType.BorelOffspringRowsAuxScalar
import BGW.Multitype.TwoType.ExceptionalRootTransfer

/-!
Private exponential envelopes and successive-weight identities for [FerayKortchemski2018] rows.
-/

open Filter MeasureTheory ProbabilityTheory
open BGW.Probability.BridgeConvergence BGW.Probability.WeightedBridge
open scoped Topology NNReal ENNReal BigOperators BGW.Multitype.TwoType

namespace BGW.Multitype.TwoType.LongCycleFactorization

private theorem weights_pos {N A : ℕ} (hN : 0 < N) (hA : 0 < A) :
    ∀ c k, 0 < rows N A c k :=
  fun c k => row_pos (parameter_pos hN hA c) k

private theorem row_mean_parameter {N A : ℕ} (hN : 0 < N) (hA : 0 < A) :
    (∑' k : ℕ, (k : ℝ) * (rows N A .even k : ℝ)) = (A : ℝ) / N ∧
    (∑' k : ℕ, (k : ℝ) * (rows N A .odd k : ℝ)) = (N : ℝ) / A :=
  rows_mean hN hA

private theorem limitingParameter_lt_one {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (c : VertexType) : limitingParameter γ c < 1 := by
  change ((limitingParameter γ c : ℝ≥0) : ℝ) < 1
  cases c <;> simp [limitingParameter, hγ0.le, sub_nonneg.mpr hγ1.le] <;> linarith

private theorem row_envelope {p : ℕ → ℝ≥0} {q : ℝ≥0}
    (hp : ∀ j, p j < 1) (hq : q < 1) (h : Tendsto p atTop (𝓝 q)) :
    ∃ r : ℝ, 0 < r ∧ ∀ j k : ℕ,
      (row (p j) k : ℝ) ≤ Real.exp 1 * Real.exp (-r * k) := by
  classical
  let u := fun x : ℝ≥0 => tilt x * Real.exp 1
  have hu : Continuous u := continuous_tilt.mul continuous_const
  have hq0 : 0 ≤ u q := by unfold u tilt; positivity
  have hq1 : u q < 1 := tilt_exp_lt_one hq
  let d := (u q + 1) / 2
  have hd0 : 0 < d := by dsimp [d]; linarith
  have hd1 : d < 1 := by dsimp [d]; linarith
  obtain ⟨J, hJ⟩ := (((hu.tendsto q).comp h).eventually_le_const
    (show u q < d by dsimp [d]; linarith)).exists_forall_of_atTop
  let D := max d ((Finset.range (J + 1)).sup' ⟨0, by simp⟩ (fun j => u (p j)))
  have hD0 : 0 < D := hd0.trans_le (le_max_left _ _)
  have hD1 : D < 1 :=
    max_lt hd1 ((Finset.sup'_lt_iff _).2 fun j _ => tilt_exp_lt_one (hp j))
  have hb (j : ℕ) : u (p j) ≤ D := by
    by_cases hj : J ≤ j
    · exact (hJ j hj).trans (le_max_left _ _)
    · exact (Finset.le_sup' (f := fun j => u (p j)) (Finset.mem_range.mpr (by omega))).trans
        (le_max_right _ _)
  refine ⟨-Real.log D, neg_pos.mpr (Real.log_neg hD0 hD1), fun j k => ?_⟩
  rw [neg_neg, mul_comm (Real.log D), Real.exp_nat_mul, Real.exp_log hD0]
  apply (row_le_geom _ _).trans
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold u tilt; positivity) (hb j) _)
    (Real.exp_pos _).le

private theorem row_succ (p : ℝ≥0) (k : ℕ) :
    (row p (k + 1) : ℝ) = tilt p * (row p k : ℝ) *
      (1 + ((k : ℝ) + 1)⁻¹) ^ k := by
  rw [coe_row, coe_row]
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  have hbase : 1 + ((k : ℝ) + 1)⁻¹ = (((k : ℝ) + 1) + 1) / ((k : ℝ) + 1) := by
    field_simp
  rw [hbase, div_pow]
  simp only [tilt, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have hf : ((k + 1).factorial : ℝ) ≠ 0 := by positivity
  have hp : Real.exp (-(p : ℝ)) ≠ 0 := Real.exp_ne_zero _
  field_simp
  ring

end BGW.Multitype.TwoType.LongCycleFactorization
