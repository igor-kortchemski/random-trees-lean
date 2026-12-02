/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.BridgeConvergence.TriangularGaussianLLTAuxEstimates
public import BGW.Probability.BridgeConvergence.TriangularGaussianLLTAuxAperiodicity
public import BGW.Probability.RandomWalk.Defs
import all BGW.StableTrees.Attraction.BoundaryGaussianLLTAuxFourier
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Topology.Order.Compact

/-!
# Generating-function series for the boundary tilt

For a natural-valued law with masses `a k`, the unnormalized tilted moments
`Z p b = ∑ k ^ p a k b ^ k`, the remainder `R ε = G (1 - ε) - 1 + m ε`, the defect of the
derivative `D ε = m - G' (1 - ε)` and the second derivative `Q ε = G'' (1 - ε)` are compared
termwise. The tilted mean is monotone, the tilted variance has a two-atom lower bound, the third
moment is damped by one half of the distance to the radius, and the squared characteristic-function
defect of the tilt is monotone in the tilt and positive away from the origin at span one.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BigOperators

namespace BGW.Probability.BridgeConvergence

open BGW.Probability.RandomWalk

section Series

variable (μ : PMF ℕ)

private theorem bd_a_nonneg (k : ℕ) : 0 ≤ (μ k).toReal := ENNReal.toReal_nonneg

private theorem bd_a_le_one (k : ℕ) : (μ k).toReal ≤ 1 := by
  have h : (μ k).toReal ≤ (1 : ENNReal).toReal :=
    ENNReal.toReal_mono ENNReal.one_ne_top (μ.coe_le_one k)
  simpa using h

private theorem bd_summable_a : Summable (fun k : ℕ => (μ k).toReal) :=
  ENNReal.summable_toReal (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top)

private theorem bd_tsum_a : ∑' k : ℕ, (μ k).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun k => μ.apply_ne_top k), μ.tsum_coe, ENNReal.toReal_one]

private theorem bd_exists_support : ∃ k, μ k ≠ 0 := by
  by_contra h
  push Not at h
  have hone := μ.tsum_coe
  simp [h] at hone

private theorem bd_kk1_nonneg (k : ℕ) : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by
  rcases k with _ | k
  · simp
  · push_cast
    nlinarith

private theorem bd_summable_poly (p : ℕ) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    Summable (fun k : ℕ => (k : ℝ) ^ p * (μ k).toReal * b ^ k) := by
  have hg : Summable (fun k : ℕ => (k : ℝ) ^ p * b ^ k) :=
    summable_pow_mul_geometric_of_norm_lt_one p (by rwa [Real.norm_of_nonneg hb0])
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hg
  · have := bd_a_nonneg μ k
    positivity
  · have ha := bd_a_le_one μ k
    have h0 : 0 ≤ (k : ℝ) ^ p * b ^ k := by positivity
    nlinarith

/-- Unnormalized tilted moments `∑ k ^ p a k b ^ k`. -/
private noncomputable def bdZ (p : ℕ) (b : ℝ) : ℝ :=
  ∑' k : ℕ, (k : ℝ) ^ p * (μ k).toReal * b ^ k

/-- The remainder `G (1 - ε) - 1 + m ε`. -/
private noncomputable def bdR (ε : ℝ) : ℝ :=
  ∑' k : ℕ, (μ k).toReal * ((1 - ε) ^ k - 1 + k * ε)

/-- The derivative defect `m - G' (1 - ε)`. -/
private noncomputable def bdD (ε : ℝ) : ℝ :=
  ∑' k : ℕ, (k : ℝ) * (μ k).toReal * (1 - (1 - ε) ^ (k - 1))

/-- The second derivative `G'' (1 - ε)`. -/
private noncomputable def bdQ (ε : ℝ) : ℝ :=
  ∑' k : ℕ, (k : ℝ) * ((k : ℝ) - 1) * (μ k).toReal * (1 - ε) ^ (k - 2)

private theorem bd_pow_bounds {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (n : ℕ) :
    (n : ℝ) * x ^ (n - 1) * (y - x) ≤ y ^ n - x ^ n ∧
      y ^ n - x ^ n ≤ (n : ℝ) * y ^ (n - 1) * (y - x) := by
  have key := geom_sum₂_mul y x n
  have hy : 0 ≤ y := hx.trans hxy
  have hlo : ∀ i ∈ Finset.range n, x ^ (n - 1) ≤ y ^ i * x ^ (n - 1 - i) := by
    intro i hi
    have hi' : i + (n - 1 - i) = n - 1 := by
      have := Finset.mem_range.mp hi
      omega
    calc x ^ (n - 1) = x ^ i * x ^ (n - 1 - i) := by rw [← pow_add, hi']
      _ ≤ y ^ i * x ^ (n - 1 - i) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hxy i) (pow_nonneg hx _)
  have hhi : ∀ i ∈ Finset.range n, y ^ i * x ^ (n - 1 - i) ≤ y ^ (n - 1) := by
    intro i hi
    have hi' : i + (n - 1 - i) = n - 1 := by
      have := Finset.mem_range.mp hi
      omega
    calc y ^ i * x ^ (n - 1 - i) ≤ y ^ i * y ^ (n - 1 - i) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy _) (pow_nonneg hy _)
      _ = y ^ (n - 1) := by rw [← pow_add, hi']
  have hs1 := Finset.sum_le_sum hlo
  have hs2 := Finset.sum_le_sum hhi
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs1 hs2
  have hd : 0 ≤ y - x := sub_nonneg.mpr hxy
  rw [← key]
  exact ⟨mul_le_mul_of_nonneg_right hs1 hd, mul_le_mul_of_nonneg_right hs2 hd⟩

private theorem bd_pow_pred (x : ℝ) (k : ℕ) : (k : ℝ) * x ^ (k - 1) * x = k * x ^ k := by
  rcases k with _ | k
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]
    ring

private theorem bd_pow_pred2 (x : ℝ) (k : ℕ) :
    (k : ℝ) * ((k : ℝ) - 1) * x ^ (k - 2) * x ^ 2 = k * ((k : ℝ) - 1) * x ^ k := by
  rcases k with _ | _ | k
  · simp
  · simp
  · have hk : k + 1 + 1 - 2 = k := by omega
    rw [hk]
    ring

private theorem bd_cast_pred (k : ℕ) : (k : ℝ) * ((k - 1 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
  rcases k with _ | k
  · simp
  · rw [Nat.add_sub_cancel]
    push_cast
    ring

private theorem bd_R_term_bounds (k : ℕ) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    0 ≤ (1 - ε) ^ k - 1 + k * ε ∧ (1 - ε) ^ k - 1 + k * ε ≤ k * ε := by
  constructor
  · have hb := one_add_le_pow_of_two_add_nonneg (a := -ε) (by linarith) k
    rw [← sub_eq_add_neg] at hb
    linarith
  · have : (1 - ε) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    linarith

private theorem bd_summable_R (hm1 : Summable fun k : ℕ => (k : ℝ) * (μ k).toReal)
    {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    Summable (fun k : ℕ => (μ k).toReal * ((1 - ε) ^ k - 1 + k * ε)) := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (bd_a_nonneg μ k)
    (bd_R_term_bounds k h0 h1).1) (fun k => ?_) (hm1.mul_left ε)
  have hb := (bd_R_term_bounds k h0 h1).2
  have ha := bd_a_nonneg μ k
  calc (μ k).toReal * ((1 - ε) ^ k - 1 + k * ε) ≤ (μ k).toReal * (k * ε) :=
        mul_le_mul_of_nonneg_left hb ha
    _ = ε * ((k : ℝ) * (μ k).toReal) := by ring

private theorem bd_summable_D (hm1 : Summable fun k : ℕ => (k : ℝ) * (μ k).toReal)
    {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    Summable (fun k : ℕ => (k : ℝ) * (μ k).toReal * (1 - (1 - ε) ^ (k - 1))) := by
  have hp0 : ∀ k : ℕ, 0 ≤ (1 - ε) ^ (k - 1) := fun k => pow_nonneg (by linarith) _
  have hp1 : ∀ k : ℕ, (1 - ε) ^ (k - 1) ≤ 1 := fun k => pow_le_one₀ (by linarith) (by linarith)
  have hka : ∀ k : ℕ, 0 ≤ (k : ℝ) * (μ k).toReal :=
    fun k => mul_nonneg (Nat.cast_nonneg k) (bd_a_nonneg μ k)
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (hka k) (sub_nonneg.mpr (hp1 k)))
    (fun k => mul_le_of_le_one_right (hka k) (by linarith [hp0 k])) hm1

private theorem bd_summable_Q {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    Summable (fun k : ℕ => (k : ℝ) * ((k : ℝ) - 1) * (μ k).toReal * (1 - ε) ^ (k - 2)) := by
  have hx : 0 < 1 - ε := by linarith
  have hs := (bd_summable_poly μ 2 hx.le (by linarith)).div_const ((1 - ε) ^ 2)
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hs
  · exact mul_nonneg (mul_nonneg (bd_kk1_nonneg k) (bd_a_nonneg μ k)) (pow_nonneg hx.le _)
  · have h2 := bd_pow_pred2 (1 - ε) k
    have hx2 : 0 < (1 - ε) ^ 2 := by positivity
    have heq : (k : ℝ) * ((k : ℝ) - 1) * (μ k).toReal * (1 - ε) ^ (k - 2) =
        (k : ℝ) * ((k : ℝ) - 1) * (μ k).toReal * (1 - ε) ^ k / (1 - ε) ^ 2 := by
      rw [eq_div_iff hx2.ne']
      linear_combination (μ k).toReal * h2
    rw [heq]
    apply div_le_div_of_nonneg_right _ hx2.le
    have ha := bd_a_nonneg μ k
    have hp : 0 ≤ (1 - ε) ^ k := pow_nonneg hx.le k
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith [mul_nonneg (mul_nonneg ha hp) hk]

private theorem bd_R_nonneg {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : 0 ≤ bdR μ ε :=
  tsum_nonneg fun k => mul_nonneg (bd_a_nonneg μ k) (bd_R_term_bounds k h0 h1).1

private theorem bd_D_nonneg {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : 0 ≤ bdD μ ε := by
  refine tsum_nonneg fun k => mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (bd_a_nonneg μ k)) ?_
  exact sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith))

private theorem bd_Q_nonneg {ε : ℝ} (h1 : ε ≤ 1) : 0 ≤ bdQ μ ε :=
  tsum_nonneg fun k => mul_nonneg (mul_nonneg (bd_kk1_nonneg k) (bd_a_nonneg μ k))
    (pow_nonneg (by linarith) _)

private theorem bd_Z0_eq (hm1 : Summable fun k : ℕ => (k : ℝ) * (μ k).toReal)
    {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    bdZ μ 0 (1 - ε) = 1 - stepMean μ * ε + bdR μ ε := by
  have hR := bd_summable_R μ hm1 h0 h1
  have hA := bd_summable_a μ
  have hterm : ∀ k : ℕ, (k : ℝ) ^ 0 * (μ k).toReal * (1 - ε) ^ k =
      (μ k).toReal * ((1 - ε) ^ k - 1 + k * ε) + (μ k).toReal -
        ε * ((k : ℝ) * (μ k).toReal) := by
    intro k
    ring
  unfold bdZ bdR
  rw [tsum_congr hterm, Summable.tsum_sub (hR.add hA) (hm1.mul_left ε), Summable.tsum_add hR hA,
    tsum_mul_left, bd_tsum_a μ]
  unfold stepMean
  ring

private theorem bd_Z1_eq (hm1 : Summable fun k : ℕ => (k : ℝ) * (μ k).toReal)
    {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    bdZ μ 1 (1 - ε) = (1 - ε) * (stepMean μ - bdD μ ε) := by
  have hD := bd_summable_D μ hm1 h0 h1
  have hterm : ∀ k : ℕ, (k : ℝ) ^ 1 * (μ k).toReal * (1 - ε) ^ k =
      (1 - ε) * ((k : ℝ) * (μ k).toReal -
        (k : ℝ) * (μ k).toReal * (1 - (1 - ε) ^ (k - 1))) := by
    intro k
    have h := bd_pow_pred (1 - ε) k
    linear_combination (μ k).toReal * h.symm
  unfold bdZ bdD
  rw [tsum_congr hterm, tsum_mul_left, Summable.tsum_sub hm1 hD]
  rfl

private theorem bd_Z2_eq {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    bdZ μ 2 (1 - ε) = (1 - ε) ^ 2 * bdQ μ ε + bdZ μ 1 (1 - ε) := by
  have hQ := bd_summable_Q μ h0 h1
  have hZ1 := bd_summable_poly μ 1 (by linarith : (0 : ℝ) ≤ 1 - ε) (by linarith)
  have hterm : ∀ k : ℕ, (k : ℝ) ^ 2 * (μ k).toReal * (1 - ε) ^ k =
      (1 - ε) ^ 2 * ((k : ℝ) * ((k : ℝ) - 1) * (μ k).toReal * (1 - ε) ^ (k - 2)) +
        (k : ℝ) ^ 1 * (μ k).toReal * (1 - ε) ^ k := by
    intro k
    have h := bd_pow_pred2 (1 - ε) k
    linear_combination (-(μ k).toReal) * h
  unfold bdZ bdQ
  rw [tsum_congr hterm, Summable.tsum_add (hQ.mul_left _) hZ1, tsum_mul_left]

private theorem bd_Z0_pos {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) : 0 < bdZ μ 0 b := by
  obtain ⟨k, hk⟩ := bd_exists_support μ
  have hak : 0 < (μ k).toReal := ENNReal.toReal_pos hk (μ.apply_ne_top k)
  unfold bdZ
  refine Summable.tsum_pos (bd_summable_poly μ 0 hb0.le hb1) (fun j => ?_) k ?_
  · have := bd_a_nonneg μ j
    positivity
  · simp only [pow_zero, one_mul]
    positivity

private theorem bd_Z0_le_one {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) : bdZ μ 0 b ≤ 1 := by
  rw [← bd_tsum_a μ]
  unfold bdZ
  refine Summable.tsum_le_tsum (fun k => ?_) (bd_summable_poly μ 0 hb0 hb1) (bd_summable_a μ)
  simp only [pow_zero, one_mul]
  exact mul_le_of_le_one_right (bd_a_nonneg μ k) (pow_le_one₀ hb0 hb1.le)

private theorem bd_Z1_nonneg {b : ℝ} (hb0 : 0 ≤ b) : 0 ≤ bdZ μ 1 b :=
  tsum_nonneg fun k => by have := bd_a_nonneg μ k; positivity

private theorem bd_Z1_le (hm1 : Summable fun k : ℕ => (k : ℝ) * (μ k).toReal)
    {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) : bdZ μ 1 b ≤ stepMean μ := by
  unfold bdZ stepMean
  refine Summable.tsum_le_tsum (fun k => ?_) (bd_summable_poly μ 1 hb0 hb1) hm1
  rw [pow_one]
  exact mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg k) (bd_a_nonneg μ k))
    (pow_le_one₀ hb0 hb1.le)

private theorem bd_R_sandwich (hm1 : Summable fun k : ℕ => (k : ℝ) * (μ k).toReal)
    {ε d : ℝ} (hε : 0 < ε) (hd : 1 ≤ d) (hdε : d * ε ≤ 1) :
    (d - 1) * ε * bdD μ ε ≤ bdR μ (d * ε) - bdR μ ε ∧
      bdR μ (d * ε) - bdR μ ε ≤ (d - 1) * ε * bdD μ (d * ε) := by
  have hε1 : ε ≤ 1 := by nlinarith
  have hdε0 : 0 ≤ d * ε := by positivity
  have hR1 := bd_summable_R μ hm1 hε.le hε1
  have hR2 := bd_summable_R μ hm1 hdε0 hdε
  have hD1 := bd_summable_D μ hm1 hε.le hε1
  have hD2 := bd_summable_D μ hm1 hdε0 hdε
  have hx : 0 ≤ 1 - d * ε := by linarith
  have hxy : 1 - d * ε ≤ 1 - ε := by nlinarith
  have hyx : (1 - ε) - (1 - d * ε) = (d - 1) * ε := by ring
  unfold bdR bdD
  rw [← Summable.tsum_sub hR2 hR1, ← tsum_mul_left, ← tsum_mul_left]
  constructor
  · refine Summable.tsum_le_tsum (fun k => ?_) (hD1.mul_left _) (hR2.sub hR1)
    have hb := (bd_pow_bounds hx hxy k).2
    rw [hyx] at hb
    have ha := bd_a_nonneg μ k
    nlinarith [mul_le_mul_of_nonneg_left hb ha]
  · refine Summable.tsum_le_tsum (fun k => ?_) (hR2.sub hR1) (hD2.mul_left _)
    have hb := (bd_pow_bounds hx hxy k).1
    rw [hyx] at hb
    have ha := bd_a_nonneg μ k
    nlinarith [mul_le_mul_of_nonneg_left hb ha]

private theorem bd_D_sandwich (hm1 : Summable fun k : ℕ => (k : ℝ) * (μ k).toReal)
    {ε d : ℝ} (hε : 0 < ε) (hd : 1 ≤ d) (hdε : d * ε < 1) :
    (d - 1) * ε * bdQ μ (d * ε) ≤ bdD μ (d * ε) - bdD μ ε ∧
      bdD μ (d * ε) - bdD μ ε ≤ (d - 1) * ε * bdQ μ ε := by
  have hε1 : ε < 1 := by nlinarith
  have hdε0 : 0 < d * ε := by positivity
  have hD1 := bd_summable_D μ hm1 hε.le hε1.le
  have hD2 := bd_summable_D μ hm1 hdε0.le hdε.le
  have hQ1 := bd_summable_Q μ hε hε1
  have hQ2 := bd_summable_Q μ hdε0 hdε
  have hx : 0 ≤ 1 - d * ε := by linarith
  have hxy : 1 - d * ε ≤ 1 - ε := by nlinarith
  have hyx : (1 - ε) - (1 - d * ε) = (d - 1) * ε := by ring
  unfold bdD bdQ
  rw [← Summable.tsum_sub hD2 hD1, ← tsum_mul_left, ← tsum_mul_left]
  constructor
  · refine Summable.tsum_le_tsum (fun k => ?_) (hQ2.mul_left _) (hD2.sub hD1)
    have hb := (bd_pow_bounds hx hxy (k - 1)).1
    rw [hyx, show k - 1 - 1 = k - 2 by omega] at hb
    have ha := bd_a_nonneg μ k
    have hm := mul_le_mul_of_nonneg_left hb (mul_nonneg (Nat.cast_nonneg k) ha)
    have key : (d - 1) * ε * ((k : ℝ) * ((k : ℝ) - 1) * (μ k).toReal * (1 - d * ε) ^ (k - 2)) =
        (k : ℝ) * (μ k).toReal * (((k - 1 : ℕ) : ℝ) * (1 - d * ε) ^ (k - 2) * ((d - 1) * ε)) := by
      rw [← bd_cast_pred k]
      ring
    rw [key]
    linarith
  · refine Summable.tsum_le_tsum (fun k => ?_) (hD2.sub hD1) (hQ1.mul_left _)
    have hb := (bd_pow_bounds hx hxy (k - 1)).2
    rw [hyx, show k - 1 - 1 = k - 2 by omega] at hb
    have ha := bd_a_nonneg μ k
    have hm := mul_le_mul_of_nonneg_left hb (mul_nonneg (Nat.cast_nonneg k) ha)
    have key : (d - 1) * ε * ((k : ℝ) * ((k : ℝ) - 1) * (μ k).toReal * (1 - ε) ^ (k - 2)) =
        (k : ℝ) * (μ k).toReal * (((k - 1 : ℕ) : ℝ) * (1 - ε) ^ (k - 2) * ((d - 1) * ε)) := by
      rw [← bd_cast_pred k]
      ring
    rw [key]
    linarith

private theorem bd_R_le (hm1 : Summable fun k : ℕ => (k : ℝ) * (μ k).toReal)
    {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : bdR μ ε ≤ ε * bdD μ ε := by
  unfold bdR bdD
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun k => ?_) (bd_summable_R μ hm1 h0 h1)
    ((bd_summable_D μ hm1 h0 h1).mul_left _)
  have hb := (bd_pow_bounds (by linarith : (0 : ℝ) ≤ 1 - ε) (by linarith : 1 - ε ≤ 1) k).1
  rw [one_pow, show (1 : ℝ) - (1 - ε) = ε by ring] at hb
  have ha := bd_a_nonneg μ k
  nlinarith [mul_le_mul_of_nonneg_left hb ha]

private theorem bd_Q_le (hm1 : Summable fun k : ℕ => (k : ℝ) * (μ k).toReal)
    {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) : ε * bdQ μ ε ≤ bdD μ ε := by
  unfold bdQ bdD
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun k => ?_) ((bd_summable_Q μ h0 h1).mul_left _)
    (bd_summable_D μ hm1 h0.le h1.le)
  have hb := (bd_pow_bounds (by linarith : (0 : ℝ) ≤ 1 - ε) (by linarith : 1 - ε ≤ 1)
    (k - 1)).1
  rw [one_pow, show (1 : ℝ) - (1 - ε) = ε by ring, show k - 1 - 1 = k - 2 by omega] at hb
  have ha := bd_a_nonneg μ k
  have hm := mul_le_mul_of_nonneg_left hb (mul_nonneg (Nat.cast_nonneg k) ha)
  have key : ε * ((k : ℝ) * ((k : ℝ) - 1) * (μ k).toReal * (1 - ε) ^ (k - 2)) =
      (k : ℝ) * (μ k).toReal * (((k - 1 : ℕ) : ℝ) * (1 - ε) ^ (k - 2) * ε) := by
    rw [← bd_cast_pred k]
    ring
  rw [key]
  linarith

private theorem bd_D_mono (hm1 : Summable fun k : ℕ => (k : ℝ) * (μ k).toReal)
    {ε ε' : ℝ} (h0 : 0 ≤ ε) (hεε' : ε ≤ ε') (h1 : ε' ≤ 1) : bdD μ ε ≤ bdD μ ε' := by
  unfold bdD
  refine Summable.tsum_le_tsum (fun k => ?_) (bd_summable_D μ hm1 h0 (hεε'.trans h1))
    (bd_summable_D μ hm1 (h0.trans hεε') h1)
  have hp : (1 - ε') ^ (k - 1) ≤ (1 - ε) ^ (k - 1) :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (Nat.cast_nonneg k)
    (bd_a_nonneg μ k))

private theorem bd_Q_anti {ε ε' : ℝ} (h0 : 0 < ε) (hεε' : ε ≤ ε') (h1 : ε' < 1) :
    bdQ μ ε' ≤ bdQ μ ε := by
  unfold bdQ
  refine Summable.tsum_le_tsum (fun k => ?_) (bd_summable_Q μ (h0.trans_le hεε') h1)
    (bd_summable_Q μ h0 (hεε'.trans_lt h1))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) _)
    (mul_nonneg (bd_kk1_nonneg k) (bd_a_nonneg μ k))

private theorem bd_D_tendsto (hm1 : Summable fun k : ℕ => (k : ℝ) * (μ k).toReal) :
    Tendsto (bdD μ) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[>] (0 : ℝ))
    (f := fun (ε : ℝ) (k : ℕ) => (k : ℝ) * (μ k).toReal * (1 - (1 - ε) ^ (k - 1)))
    (g := fun (_ : ℕ) => (0 : ℝ)) (bound := fun k : ℕ => (k : ℝ) * (μ k).toReal) hm1 ?_ ?_
  · rw [show bdD μ = fun ε => ∑' k : ℕ, (k : ℝ) * (μ k).toReal * (1 - (1 - ε) ^ (k - 1))
      from rfl]
    simpa using h
  · intro k
    have hc : Tendsto (fun ε : ℝ => (k : ℝ) * (μ k).toReal * (1 - (1 - ε) ^ (k - 1))) (𝓝 0)
        (𝓝 ((k : ℝ) * (μ k).toReal * (1 - (1 - 0) ^ (k - 1)))) :=
      (by fun_prop : Continuous fun ε : ℝ =>
        (k : ℝ) * (μ k).toReal * (1 - (1 - ε) ^ (k - 1))).tendsto 0
    simp only [sub_zero, one_pow, sub_self, mul_zero] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε k
    have h0 : 0 ≤ (1 - ε) ^ (k - 1) := pow_nonneg (by linarith [hε.2]) _
    have h1 : (1 - ε) ^ (k - 1) ≤ 1 := pow_le_one₀ (by linarith [hε.2]) (by linarith [hε.1])
    have hka : 0 ≤ (k : ℝ) * (μ k).toReal := mul_nonneg (Nat.cast_nonneg k) (bd_a_nonneg μ k)
    rw [Real.norm_of_nonneg (mul_nonneg hka (by linarith))]
    exact mul_le_of_le_one_right hka (by linarith)

private theorem bd_Q_tendsto_atTop (hm1 : Summable fun k : ℕ => (k : ℝ) * (μ k).toReal)
    (hns : ¬ Summable (fun k : ℕ => (k : ℝ) ^ 2 * (μ k).toReal)) :
    Tendsto (bdQ μ) (𝓝[>] 0) atTop := by
  have hns' : ¬ Summable (fun k : ℕ => (k : ℝ) * ((k : ℝ) - 1) * (μ k).toReal) := by
    intro h
    exact hns ((h.add hm1).congr (fun k => by ring))
  have hnn : ∀ k : ℕ, 0 ≤ (k : ℝ) * ((k : ℝ) - 1) * (μ k).toReal :=
    fun k => mul_nonneg (bd_kk1_nonneg k) (bd_a_nonneg μ k)
  have hpart : Tendsto (fun N => ∑ k ∈ Finset.range N, (k : ℝ) * ((k : ℝ) - 1) * (μ k).toReal)
      atTop atTop := (not_summable_iff_tendsto_nat_atTop_of_nonneg hnn).mp hns'
  rw [tendsto_atTop]
  intro A
  obtain ⟨N, hN⟩ := (tendsto_atTop.mp hpart (A + 1)).exists
  have hcont : Tendsto (fun ε : ℝ => ∑ k ∈ Finset.range N,
      (k : ℝ) * ((k : ℝ) - 1) * (μ k).toReal * (1 - ε) ^ (k - 2)) (𝓝 0)
      (𝓝 (∑ k ∈ Finset.range N, (k : ℝ) * ((k : ℝ) - 1) * (μ k).toReal)) := by
    have hc := (continuous_finsetSum (Finset.range N) (fun k _ =>
      (by fun_prop : Continuous fun ε : ℝ =>
        (k : ℝ) * ((k : ℝ) - 1) * (μ k).toReal * (1 - ε) ^ (k - 2)))).tendsto 0
    simpa using hc
  have hev := (hcont.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).eventually
    (lt_mem_nhds (by linarith : A < ∑ k ∈ Finset.range N,
      (k : ℝ) * ((k : ℝ) - 1) * (μ k).toReal))
  filter_upwards [hev, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε hε01
  have hle := Summable.sum_le_tsum (Finset.range N) (fun k _ => mul_nonneg (mul_nonneg
    (bd_kk1_nonneg k) (bd_a_nonneg μ k)) (pow_nonneg (by linarith [hε01.2]) _))
    (bd_summable_Q μ hε01.1 hε01.2)
  unfold bdQ
  linarith

/-! ### Tilted laws -/

private theorem bd_exp_log_mul {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Real.exp (Real.log b * (k : ℝ)) = b ^ k := by
  rw [mul_comm, Real.exp_nat_mul, Real.exp_log hb]

private theorem bd_summable_tilt {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    Summable (fun k : ℕ => Real.exp (Real.log b * (k : ℝ)) * (μ k).toReal) := by
  refine (bd_summable_poly μ 0 hb0.le hb1).congr (fun k => ?_)
  rw [bd_exp_log_mul hb0]
  ring

private theorem bd_tiltMass {b : ℝ} (hb0 : 0 < b) : tiltMass μ (Real.log b) = bdZ μ 0 b := by
  unfold tiltMass bdZ
  exact tsum_congr fun k => by rw [bd_exp_log_mul hb0]; ring

private theorem bd_tilt_apply {b : ℝ} (hb0 : 0 < b)
    (hθ : Summable (fun k : ℕ => Real.exp (Real.log b * (k : ℝ)) * (μ k).toReal)) (k : ℕ) :
    (tiltedStepLaw μ (Real.log b) hθ k).toReal = (μ k).toReal * b ^ k / bdZ μ 0 b := by
  rw [tiltedStepLaw_apply_toReal, bd_exp_log_mul hb0, bd_tiltMass μ hb0, mul_comm (b ^ k)]

private theorem bd_tilt_rawMoment {b : ℝ} (hb0 : 0 < b)
    (hθ : Summable (fun k : ℕ => Real.exp (Real.log b * (k : ℝ)) * (μ k).toReal)) (p : ℕ) :
    stepRawMoment (tiltedStepLaw μ (Real.log b) hθ) p = bdZ μ p b / bdZ μ 0 b := by
  rw [stepRawMoment_tiltedStepLaw, bd_tiltMass μ hb0]
  congr 1
  unfold bdZ
  exact tsum_congr fun k => by rw [bd_exp_log_mul hb0]; ring

private theorem bd_tilt_mean {b : ℝ} (hb0 : 0 < b)
    (hθ : Summable (fun k : ℕ => Real.exp (Real.log b * (k : ℝ)) * (μ k).toReal)) :
    stepMean (tiltedStepLaw μ (Real.log b) hθ) = bdZ μ 1 b / bdZ μ 0 b := by
  rw [← stepRawMoment_one, bd_tilt_rawMoment μ hb0]

private theorem bd_tilt_var {b : ℝ} (hb0 : 0 < b)
    (hθ : Summable (fun k : ℕ => Real.exp (Real.log b * (k : ℝ)) * (μ k).toReal)) :
    stepVariance (tiltedStepLaw μ (Real.log b) hθ) =
      bdZ μ 2 b / bdZ μ 0 b - (bdZ μ 1 b / bdZ μ 0 b) ^ 2 := by
  rw [stepVariance, ← stepRawMoment_two, bd_tilt_rawMoment μ hb0, bd_tilt_mean μ hb0]

private theorem bd_tilt_integrable {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hθ : Summable (fun k : ℕ => Real.exp (Real.log b * (k : ℝ)) * (μ k).toReal)) (p : ℕ) :
    Integrable (fun j : ℕ => (j : ℝ) ^ p) (tiltedStepLaw μ (Real.log b) hθ).toMeasure := by
  rw [integrable_pmf_iff]
  have hZ := bd_Z0_pos μ hb0 hb1
  refine ((bd_summable_poly μ p hb0.le hb1).div_const (bdZ μ 0 b)).congr (fun j => ?_)
  have ha := bd_a_nonneg μ j
  rw [bd_tilt_apply μ hb0 hθ, Real.norm_of_nonneg (by positivity)]
  ring

/-- The tilted mean is monotone in the tilt (Chebyshev's association inequality). -/
private theorem bd_mean_mono {b b' : ℝ} (hb : 0 < b) (hbb' : b ≤ b') (hb' : b' < 1) :
    bdZ μ 1 b / bdZ μ 0 b ≤ bdZ μ 1 b' / bdZ μ 0 b' := by
  have hb1 : b < 1 := hbb'.trans_lt hb'
  have hZ0 : 0 < bdZ μ 0 b := bd_Z0_pos μ hb hb1
  have hZ0' : 0 < bdZ μ 0 b' := bd_Z0_pos μ (hb.trans_le hbb') hb'
  set M := bdZ μ 1 b / bdZ μ 0 b with hM
  set r : ℝ := b' / b with hr
  have hr1 : 1 ≤ r := (one_le_div hb).mpr hbb'
  set c : ℝ := r ^ ⌈M⌉₊ with hc
  have hS0 := bd_summable_poly μ 0 hb.le hb1
  have hS1 := bd_summable_poly μ 1 hb.le hb1
  have hT0 := bd_summable_poly μ 0 (hb.le.trans hbb') hb'
  have hT1 := bd_summable_poly μ 1 (hb.le.trans hbb') hb'
  have hterm : ∀ k : ℕ, (μ k).toReal * b ^ k * ((k : ℝ) - M) * c ≤
      (μ k).toReal * b' ^ k * ((k : ℝ) - M) := by
    intro k
    have hbk : b' ^ k = b ^ k * r ^ k := by
      rw [← mul_pow, hr, mul_div_cancel₀ _ hb.ne']
    rw [hbk]
    have hab : 0 ≤ (μ k).toReal * b ^ k := by
      have := bd_a_nonneg μ k
      positivity
    by_cases hk : M ≤ (k : ℝ)
    · have hck : c ≤ r ^ k := pow_le_pow_right₀ hr1 (Nat.ceil_le.mpr hk)
      have h := mul_le_mul_of_nonneg_left hck (mul_nonneg hab (sub_nonneg.mpr hk))
      linarith
    · push Not at hk
      have hck : r ^ k ≤ c := pow_le_pow_right₀ hr1 (Nat.lt_ceil.mpr hk).le
      have h := mul_le_mul_of_nonneg_left hck (mul_nonneg hab (sub_nonneg.mpr hk.le))
      linarith
  have hsumL : Summable (fun k : ℕ => (μ k).toReal * b ^ k * ((k : ℝ) - M) * c) :=
    ((hS1.sub (hS0.mul_left M)).mul_right c).congr (fun k => by ring)
  have hsumR : Summable (fun k : ℕ => (μ k).toReal * b' ^ k * ((k : ℝ) - M)) :=
    (hT1.sub (hT0.mul_left M)).congr (fun k => by ring)
  have hle := Summable.tsum_le_tsum hterm hsumL hsumR
  have hL : ∑' k : ℕ, (μ k).toReal * b ^ k * ((k : ℝ) - M) * c =
      (bdZ μ 1 b - M * bdZ μ 0 b) * c := by
    unfold bdZ
    rw [← tsum_mul_left, ← Summable.tsum_sub hS1 (hS0.mul_left M), ← tsum_mul_right]
    exact tsum_congr fun k => by ring
  have hR : ∑' k : ℕ, (μ k).toReal * b' ^ k * ((k : ℝ) - M) =
      bdZ μ 1 b' - M * bdZ μ 0 b' := by
    unfold bdZ
    rw [← tsum_mul_left, ← Summable.tsum_sub hT1 (hT0.mul_left M)]
    exact tsum_congr fun k => by ring
  have hMZ : M * bdZ μ 0 b = bdZ μ 1 b := by
    rw [hM]
    exact div_mul_cancel₀ _ hZ0.ne'
  rw [hL, hR, hMZ, sub_self, zero_mul] at hle
  rw [le_div_iff₀ hZ0']
  linarith

/-- Two distinct atoms bound the tilted variance from below. -/
private theorem bd_var_lower {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) {j k : ℕ} (hjk : j ≠ k) :
    min ((μ j).toReal * b ^ j) ((μ k).toReal * b ^ k) / 2 ≤
      bdZ μ 2 b / bdZ μ 0 b - (bdZ μ 1 b / bdZ μ 0 b) ^ 2 := by
  have hZ0 := bd_Z0_pos μ hb0 hb1
  have hZ01 := bd_Z0_le_one μ hb0.le hb1
  set M := bdZ μ 1 b / bdZ μ 0 b with hM
  have hS0 := bd_summable_poly μ 0 hb0.le hb1
  have hS1 := bd_summable_poly μ 1 hb0.le hb1
  have hS2 := bd_summable_poly μ 2 hb0.le hb1
  set f : ℕ → ℝ := fun i => (μ i).toReal * b ^ i * ((i : ℝ) - M) ^ 2 with hf
  have hfs : Summable f :=
    ((hS2.sub (hS1.mul_left (2 * M))).add (hS0.mul_left (M ^ 2))).congr
      (fun i => by simp only [hf]; ring)
  have hfnn : ∀ i, 0 ≤ f i := fun i => by
    have := bd_a_nonneg μ i
    simp only [hf]
    positivity
  have hsum : ∑' i, f i = bdZ μ 2 b - 2 * M * bdZ μ 1 b + M ^ 2 * bdZ μ 0 b := by
    unfold bdZ
    rw [← tsum_mul_left, ← tsum_mul_left, ← Summable.tsum_sub hS2 (hS1.mul_left _),
      ← Summable.tsum_add (hS2.sub (hS1.mul_left _)) (hS0.mul_left _)]
    exact tsum_congr fun i => by simp only [hf]; ring
  have hid : bdZ μ 2 b / bdZ μ 0 b - M ^ 2 = (∑' i, f i) / bdZ μ 0 b := by
    rw [hsum, hM]
    field_simp
    ring
  rw [hid]
  have htwo : f j + f k ≤ ∑' i, f i := by
    have h := Summable.sum_le_tsum {j, k} (fun i _ => hfnn i) hfs
    rwa [Finset.sum_pair hjk] at h
  have hjk' : (1 : ℝ) ≤ ((j : ℝ) - k) ^ 2 := by
    rcases lt_or_gt_of_ne hjk with h | h
    · have h' : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
      nlinarith
    · have h' : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
      nlinarith
  have hpair : ((j : ℝ) - k) ^ 2 ≤ 2 * (((j : ℝ) - M) ^ 2 + ((k : ℝ) - M) ^ 2) := by
    nlinarith [sq_nonneg ((j : ℝ) + k - 2 * M)]
  set w := min ((μ j).toReal * b ^ j) ((μ k).toReal * b ^ k) with hw
  have hw0 : 0 ≤ w := le_min (by have := bd_a_nonneg μ j; positivity)
    (by have := bd_a_nonneg μ k; positivity)
  have hfj : w * ((j : ℝ) - M) ^ 2 ≤ f j :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
  have hfk : w * ((k : ℝ) - M) ^ 2 ≤ f k :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  have hlow : w / 2 ≤ ∑' i, f i := by
    nlinarith [mul_le_mul_of_nonneg_left hpair hw0, mul_le_mul_of_nonneg_left hjk' hw0]
  have hS : 0 ≤ ∑' i, f i := tsum_nonneg hfnn
  calc w / 2 ≤ ∑' i, f i := hlow
    _ ≤ (∑' i, f i) / bdZ μ 0 b := by
      rw [le_div_iff₀ hZ0]
      nlinarith

private theorem bd_k_pow_le (k : ℕ) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    (k : ℝ) * (1 - δ) ^ k * δ ≤ 1 := by
  have hb := one_add_le_pow_of_two_add_nonneg (a := δ) (by linarith) k
  have hp : (1 - δ) ^ k * (1 + δ) ^ k ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have hq : 0 ≤ (1 - δ) ^ k := pow_nonneg (by linarith) k
  nlinarith [mul_le_mul_of_nonneg_left hb hq]

private theorem bd_damp (k : ℕ) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    (k : ℝ) * (1 - ε) ^ k ≤ 2 / ε * (1 - ε / 2) ^ k := by
  have hb1 : 0 ≤ 1 - ε := by linarith
  have hsq : 1 - ε ≤ (1 - ε / 2) * (1 - ε / 2) := by nlinarith
  have hpow : (1 - ε) ^ k ≤ (1 - ε / 2) ^ k * (1 - ε / 2) ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hb1 hsq k
  have hkey := bd_k_pow_le k (by positivity : (0 : ℝ) ≤ ε / 2) (by linarith)
  have hk2 : (k : ℝ) * (1 - ε / 2) ^ k ≤ 2 / ε := by
    rw [le_div_iff₀ h0]
    nlinarith [hkey]
  calc (k : ℝ) * (1 - ε) ^ k ≤ (k : ℝ) * ((1 - ε / 2) ^ k * (1 - ε / 2) ^ k) :=
        mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg k)
    _ = ((k : ℝ) * (1 - ε / 2) ^ k) * (1 - ε / 2) ^ k := by ring
    _ ≤ 2 / ε * (1 - ε / 2) ^ k :=
        mul_le_mul_of_nonneg_right hk2 (pow_nonneg (by linarith) k)

/-- The third tilted moment is damped by half of the distance to the radius. -/
private theorem bd_Z3_le {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    bdZ μ 3 (1 - ε) ≤ 2 / ε * bdZ μ 2 (1 - ε / 2) := by
  unfold bdZ
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun k => ?_) (bd_summable_poly μ 3 (by linarith) (by linarith))
    ((bd_summable_poly μ 2 (by linarith) (by linarith)).mul_left _)
  have hd := bd_damp k h0 h1.le
  have hc : 0 ≤ (k : ℝ) ^ 2 * (μ k).toReal := by
    have := bd_a_nonneg μ k
    positivity
  calc (k : ℝ) ^ 3 * (μ k).toReal * (1 - ε) ^ k =
        ((k : ℝ) ^ 2 * (μ k).toReal) * ((k : ℝ) * (1 - ε) ^ k) := by ring
    _ ≤ ((k : ℝ) ^ 2 * (μ k).toReal) * (2 / ε * (1 - ε / 2) ^ k) :=
        mul_le_mul_of_nonneg_left hd hc
    _ = 2 / ε * ((k : ℝ) ^ 2 * (μ k).toReal * (1 - ε / 2) ^ k) := by ring

/-! ### The squared characteristic-function defect -/

/-- The unnormalized squared characteristic-function defect of the tilt at `b`. -/
private noncomputable def bdW (b t : ℝ) : ℝ :=
  ∑' p : ℕ × ℕ, (μ p.1).toReal * b ^ p.1 * ((μ p.2).toReal * b ^ p.2) *
    (1 - Real.cos (t * ((p.1 : ℝ) - p.2)))

private theorem bd_summable_p {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    Summable (fun k : ℕ => ‖(μ k).toReal * b ^ k‖) := by
  refine (bd_summable_poly μ 0 hb0 hb1).congr (fun k => ?_)
  have := bd_a_nonneg μ k
  rw [Real.norm_of_nonneg (by positivity)]
  ring

private theorem bd_summable_W_terms {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (t : ℝ) :
    Summable (fun p : ℕ × ℕ => (μ p.1).toReal * b ^ p.1 * ((μ p.2).toReal * b ^ p.2) *
      (1 - Real.cos (t * ((p.1 : ℝ) - p.2)))) := by
  have hn := bd_summable_p μ hb0 hb1
  have hprod := summable_mul_of_summable_norm hn hn
  refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) (hprod.mul_right 2)
  · have h1 := bd_a_nonneg μ p.1
    have h2 := bd_a_nonneg μ p.2
    have hc := Real.cos_le_one (t * ((p.1 : ℝ) - p.2))
    have hc' : 0 ≤ 1 - Real.cos (t * ((p.1 : ℝ) - p.2)) := by linarith
    positivity
  · have h1 := bd_a_nonneg μ p.1
    have h2 := bd_a_nonneg μ p.2
    have hc := Real.neg_one_le_cos (t * ((p.1 : ℝ) - p.2))
    have hx : 0 ≤ (μ p.1).toReal * b ^ p.1 * ((μ p.2).toReal * b ^ p.2) := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) hx

private theorem bd_W_mono {b b' : ℝ} (hb0 : 0 ≤ b) (hbb' : b ≤ b') (hb' : b' < 1) (t : ℝ) :
    bdW μ b t ≤ bdW μ b' t := by
  unfold bdW
  refine Summable.tsum_le_tsum (fun p => ?_) (bd_summable_W_terms μ hb0 (hbb'.trans_lt hb') t)
    (bd_summable_W_terms μ (hb0.trans hbb') hb' t)
  have hc : 0 ≤ 1 - Real.cos (t * ((p.1 : ℝ) - p.2)) := by
    linarith [Real.cos_le_one (t * ((p.1 : ℝ) - p.2))]
  have h1 : b ^ p.1 ≤ b' ^ p.1 := pow_le_pow_left₀ hb0 hbb' _
  have h2 : b ^ p.2 ≤ b' ^ p.2 := pow_le_pow_left₀ hb0 hbb' _
  have ha1 := bd_a_nonneg μ p.1
  have ha2 := bd_a_nonneg μ p.2
  have hb0' : 0 ≤ b' := hb0.trans hbb'
  apply mul_le_mul_of_nonneg_right _ hc
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 ha1) (mul_le_mul_of_nonneg_left h2 ha2)
    (by positivity) (by positivity)

private theorem bd_W_eq {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hθ : Summable (fun k : ℕ => Real.exp (Real.log b * (k : ℝ)) * (μ k).toReal)) (t : ℝ) :
    bdZ μ 0 b ^ 2 * (1 - ‖stepCharFun (tiltedStepLaw μ (Real.log b) hθ) t‖ ^ 2) =
      bdW μ b t := by
  set ν := tiltedStepLaw μ (Real.log b) hθ with hν
  have hZ : 0 < bdZ μ 0 b := bd_Z0_pos μ hb0 hb1
  set Z := bdZ μ 0 b with hZdef
  set p : ℕ → ℝ := fun k => (μ k).toReal * b ^ k with hp
  have hpn : Summable (fun k => ‖p k‖) := bd_summable_p μ hb0.le hb1
  have hps : Summable p := hpn.of_norm
  have hZp : Z = ∑' k, p k := by
    rw [hZdef]
    unfold bdZ
    exact tsum_congr fun k => by simp only [hp]; ring
  have hcn : Summable (fun k : ℕ => ‖p k * Real.cos (t * k)‖) := by
    refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_) hpn
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (by
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hsn : Summable (fun k : ℕ => ‖p k * Real.sin (t * k)‖) := by
    refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_) hpn
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (by
      rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
  set C := ∑' k, p k * Real.cos (t * k) with hC
  set S := ∑' k, p k * Real.sin (t * k) with hS
  have hcx : Summable (fun j : ℕ => (ν j).toReal * Complex.exp (t * (j : ℝ) * Complex.I)) := by
    apply Summable.of_norm
    refine (ENNReal.summable_toReal (by rw [ν.tsum_coe]; exact ENNReal.one_ne_top)).congr
      (fun j => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    have he : ‖Complex.exp (t * (j : ℝ) * Complex.I)‖ = 1 := by
      rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
    rw [he, mul_one]
  have hφ : stepCharFun ν t = ∑' j : ℕ, (ν j).toReal * Complex.exp (t * (j : ℝ) * Complex.I) :=
    stepCharFun_apply_tsum ν t
  have hre : (stepCharFun ν t).re = C / Z := by
    rw [hφ, Complex.re_tsum hcx, hC, ← tsum_div_const]
    refine tsum_congr fun j => ?_
    rw [Complex.re_ofReal_mul, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re,
      bd_tilt_apply μ hb0 hθ]
    simp only [hp]
    ring
  have him : (stepCharFun ν t).im = S / Z := by
    rw [hφ, Complex.im_tsum hcx, hS, ← tsum_div_const]
    refine tsum_congr fun j => ?_
    rw [Complex.im_ofReal_mul, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_im,
      bd_tilt_apply μ hb0 hθ]
    simp only [hp]
    ring
  have hnorm : ‖stepCharFun ν t‖ ^ 2 = (C / Z) ^ 2 + (S / Z) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    ring
  have hZZ : Z * Z = ∑' q : ℕ × ℕ, p q.1 * p q.2 := by
    rw [hZp]
    exact tsum_mul_tsum_of_summable_norm hpn hpn
  have hCC : C * C = ∑' q : ℕ × ℕ, (p q.1 * Real.cos (t * q.1)) * (p q.2 * Real.cos (t * q.2)) :=
    tsum_mul_tsum_of_summable_norm hcn hcn
  have hSS : S * S = ∑' q : ℕ × ℕ, (p q.1 * Real.sin (t * q.1)) * (p q.2 * Real.sin (t * q.2)) :=
    tsum_mul_tsum_of_summable_norm hsn hsn
  have hs1 := summable_mul_of_summable_norm hpn hpn
  have hs2 := summable_mul_of_summable_norm hcn hcn
  have hs3 := summable_mul_of_summable_norm hsn hsn
  have hW : bdW μ b t = Z * Z - C * C - S * S := by
    rw [hZZ, hCC, hSS, ← Summable.tsum_sub hs1 hs2, ← Summable.tsum_sub (hs1.sub hs2) hs3]
    unfold bdW
    refine tsum_congr fun q => ?_
    simp only [hp]
    rw [show t * ((q.1 : ℝ) - q.2) = t * q.1 - t * q.2 by ring, Real.cos_sub]
    ring
  rw [hW, hnorm]
  field_simp
  ring

private theorem bd_ae_step (P : ℤ → Prop) (h : ∀ k : ℕ, μ k ≠ 0 → P k) :
    ∀ᵐ z ∂(stepIntegerMeasure μ), P z := by
  rw [stepIntegerMeasure, ae_map_iff (measurable_of_countable _).aemeasurable
    (MeasurableSet.of_discrete)]
  rw [ae_iff_of_countable]
  intro k hk
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k)] at hk
  exact h k hk

/-- At span one the squared defect is positive away from the origin. -/
private theorem bd_W_pos (hspan : HasSpan (stepIntegerMeasure μ) 1) {b : ℝ} (hb0 : 0 < b)
    (hb1 : b < 1) {t : ℝ} (ht0 : t ≠ 0) (htπ : |t| ≤ Real.pi) : 0 < bdW μ b t := by
  have hs := bd_summable_W_terms μ hb0.le hb1 t
  have hnn : ∀ q : ℕ × ℕ, 0 ≤ (μ q.1).toReal * b ^ q.1 * ((μ q.2).toReal * b ^ q.2) *
      (1 - Real.cos (t * ((q.1 : ℝ) - q.2))) := by
    intro q
    have h1 := bd_a_nonneg μ q.1
    have h2 := bd_a_nonneg μ q.2
    have hc : 0 ≤ 1 - Real.cos (t * ((q.1 : ℝ) - q.2)) := by
      linarith [Real.cos_le_one (t * ((q.1 : ℝ) - q.2))]
    positivity
  rcases (tsum_nonneg hnn).lt_or_eq with h | h
  · exact h
  exfalso
  have hzero := (hasSum_zero_iff_of_nonneg hnn).mp (h ▸ hs.hasSum)
  obtain ⟨k₀, hk₀⟩ := bd_exists_support μ
  set τ : ℝ := t / (2 * Real.pi) with hτ
  have hrel : ∀ k : ℕ, μ k ≠ 0 → ∃ n : ℤ, (((k : ℤ) - k₀ : ℤ) : ℝ) * τ = n := by
    intro k hk
    have hq := congrFun hzero (k, k₀)
    simp only [Pi.zero_apply] at hq
    have hpos : 0 < (μ k).toReal * b ^ k * ((μ k₀).toReal * b ^ k₀) := by
      have := ENNReal.toReal_pos hk (μ.apply_ne_top k)
      have := ENNReal.toReal_pos hk₀ (μ.apply_ne_top k₀)
      positivity
    have hcos : Real.cos (t * ((k : ℝ) - k₀)) = 1 := by
      have := (mul_eq_zero.mp hq).resolve_left hpos.ne'
      linarith
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp hcos
    refine ⟨n, ?_⟩
    push_cast
    rw [hτ]
    field_simp
    linarith
  let H : AddSubgroup ℤ :=
    { carrier := {d | ∃ n : ℤ, (d : ℝ) * τ = n}
      add_mem' := by
        rintro a c ⟨n1, h1⟩ ⟨n2, h2⟩
        exact ⟨n1 + n2, by push_cast; rw [add_mul, h1, h2]⟩
      zero_mem' := ⟨0, by simp⟩
      neg_mem' := by
        rintro a ⟨n, hn⟩
        exact ⟨-n, by push_cast; rw [neg_mul, hn]⟩ }
  have : IsAddCyclic H := H.isAddCyclic
  obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := H)
  have hdiv : ∀ k : ℕ, μ k ≠ 0 → (g : ℤ) ∣ (k : ℤ) - k₀ := by
    intro k hk
    obtain ⟨n, hn⟩ := hrel k hk
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg ⟨(k : ℤ) - k₀, n, hn⟩)
    have hv := congrArg Subtype.val hm
    simp only [AddSubgroup.coe_zsmul, zsmul_eq_mul, Int.cast_id] at hv
    exact ⟨m, by rw [← hv]; ring⟩
  have hspan' := hspan.2.2 (g : ℤ).natAbs ⟨(k₀ : ℤ), bd_ae_step μ _ (fun k hk =>
    Int.natAbs_dvd.mpr (hdiv k hk))⟩
  have hg1 : (g : ℤ).natAbs = 1 := Nat.dvd_one.mp hspan'
  have h1mem : (1 : ℤ) ∈ H := by
    rcases Int.natAbs_eq (g : ℤ) with hg' | hg'
    · rw [hg1] at hg'
      have hgv : (g : ℤ) = 1 := by simpa using hg'
      rw [← hgv]
      exact g.2
    · rw [hg1] at hg'
      have hgv : (g : ℤ) = -1 := by simpa using hg'
      have hneg := H.neg_mem g.2
      rw [hgv, neg_neg] at hneg
      exact hneg
  obtain ⟨n, hn⟩ := h1mem
  push_cast at hn
  rw [one_mul] at hn
  have hτ0 : τ ≠ 0 := by
    rw [hτ]
    exact div_ne_zero ht0 (by positivity)
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hτ0 (by simpa using hn)
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
  have h2 : |τ| ≤ 1 / 2 := by
    rw [hτ, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
      div_le_iff₀ (by positivity)]
    linarith
  rw [hn] at h2
  linarith

/-- A uniform characteristic-function gap away from the origin for all tilts above `b₀`. -/
private theorem bd_far_bound (hspan : HasSpan (stepIntegerMeasure μ) 1) {b₀ δ : ℝ}
    (hb₀0 : 0 < b₀) (hb₀1 : b₀ < 1) (hδ : 0 < δ) (hδπ : δ ≤ Real.pi) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ b : ℝ, b₀ ≤ b → b < 1 →
      ∀ hθ : Summable (fun k : ℕ => Real.exp (Real.log b * (k : ℝ)) * (μ k).toReal),
      ∀ t : ℝ, δ ≤ |t| → |t| ≤ Real.pi →
        ‖stepCharFun (tiltedStepLaw μ (Real.log b) hθ) t‖ ≤ q := by
  set K : Set ℝ := {t | δ ≤ |t| ∧ |t| ≤ Real.pi} with hK
  have hKc : IsCompact K := by
    apply Metric.isCompact_of_isClosed_isBounded
    · exact (isClosed_le continuous_const continuous_abs).inter
        (isClosed_le continuous_abs continuous_const)
    · refine (Metric.isBounded_Icc (-Real.pi) Real.pi).subset (fun t ht => ?_)
      exact abs_le.mp ht.2
  have hKne : K.Nonempty := ⟨Real.pi, by
    simp only [hK, Set.mem_ofPred_eq, abs_of_pos Real.pi_pos]
    exact ⟨hδπ, le_rfl⟩⟩
  have hθ₀ := bd_summable_tilt μ hb₀0 hb₀1
  have hint : Integrable (fun j : ℕ => (j : ℝ)) (tiltedStepLaw μ (Real.log b₀) hθ₀).toMeasure := by
    simpa using bd_tilt_integrable μ hb₀0 hb₀1 hθ₀ 1
  have hcont : Continuous (fun t => bdW μ b₀ t) := by
    have hc := (lipschitz_stepCharFun _ hint).continuous
    have heq : (fun t => bdW μ b₀ t) = fun t => bdZ μ 0 b₀ ^ 2 *
        (1 - ‖stepCharFun (tiltedStepLaw μ (Real.log b₀) hθ₀) t‖ ^ 2) := by
      funext t
      exact (bd_W_eq μ hb₀0 hb₀1 hθ₀ t).symm
    rw [heq]
    fun_prop
  obtain ⟨t₀, ht₀K, ht₀min⟩ := hKc.exists_isMinOn hKne hcont.continuousOn
  set w := bdW μ b₀ t₀ with hw
  have ht₀0 : t₀ ≠ 0 := by
    intro h0
    have := ht₀K.1
    rw [h0, abs_zero] at this
    linarith
  have hwpos : 0 < w := bd_W_pos μ hspan hb₀0 hb₀1 ht₀0 ht₀K.2
  refine ⟨Real.sqrt (1 - w), Real.sqrt_nonneg _, ?_, ?_⟩
  · rw [Real.sqrt_lt' one_pos]
    linarith
  · intro b hb₀b hb1 hθ t ht1 ht2
    have hb0 : 0 < b := hb₀0.trans_le hb₀b
    have hWb := bd_W_eq μ hb0 hb1 hθ t
    have hmono := bd_W_mono μ hb₀0.le hb₀b hb1 t
    have hmin : w ≤ bdW μ b₀ t := ht₀min ⟨ht1, ht2⟩
    have hZ := bd_Z0_pos μ hb0 hb1
    have hZ1 := bd_Z0_le_one μ hb0.le hb1
    have hZ2 : bdZ μ 0 b ^ 2 ≤ 1 := by nlinarith
    have hφ1 : ‖stepCharFun (tiltedStepLaw μ (Real.log b) hθ) t‖ ≤ 1 := by
      rw [← norm_centeredStepCharFun]
      exact norm_centeredStepCharFun_le _ _
    have hφsq : ‖stepCharFun (tiltedStepLaw μ (Real.log b) hθ) t‖ ^ 2 ≤ 1 - w := by
      have hd : 0 ≤ 1 - ‖stepCharFun (tiltedStepLaw μ (Real.log b) hθ) t‖ ^ 2 := by
        nlinarith [norm_nonneg (stepCharFun (tiltedStepLaw μ (Real.log b) hθ) t)]
      nlinarith [mul_le_mul_of_nonneg_right hZ2 hd]
    exact Real.le_sqrt_of_sq_le hφsq

/-- A Gaussian upper bound for the characteristic function from the third absolute central
moment. -/
private theorem bd_edge (ν : PMF ℕ)
    (h1 : Integrable (fun j : ℕ => (j : ℝ) ^ 1) ν.toMeasure)
    (h2 : Integrable (fun j : ℕ => (j : ℝ) ^ 2) ν.toMeasure)
    (h3 : Integrable (fun j : ℕ => (j : ℝ) ^ 3) ν.toMeasure) {t : ℝ}
    (hvt : stepVariance ν * t ^ 2 ≤ 2)
    (hκ : |t| * stepThirdCentralMoment ν ≤ stepVariance ν / 4) :
    ‖stepCharFun ν t‖ ≤ 1 - stepVariance ν * t ^ 2 / 4 := by
  rw [← norm_centeredStepCharFun]
  have htay := bd_charFun_sub_variance ν h1 h2 h3 t
  have hv0 : 0 ≤ 1 - stepVariance ν * t ^ 2 / 2 := by linarith
  have hn1 : ‖((1 - stepVariance ν * t ^ 2 / 2 : ℝ) : ℂ)‖ = 1 - stepVariance ν * t ^ 2 / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hv0]
  have hcube : |t| ^ 3 * stepThirdCentralMoment ν ≤ t ^ 2 * (stepVariance ν / 4) := by
    have h3' : |t| ^ 3 = t ^ 2 * |t| := by
      rw [← sq_abs t]
      ring
    rw [h3', mul_assoc]
    exact mul_le_mul_of_nonneg_left hκ (sq_nonneg t)
  have hsub := norm_sub_norm_le (centeredStepCharFun ν t)
    (((1 - stepVariance ν * t ^ 2 / 2 : ℝ)) : ℂ)
  rw [hn1] at hsub
  linarith

end Series

end BGW.Probability.BridgeConvergence
