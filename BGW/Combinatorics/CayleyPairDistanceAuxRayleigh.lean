/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# A falling-factorial limit

With `N = n + 2` and `M = ⌊x √N⌋₊`, the ratio `n.descFactorial M / N ^ M` is the probability that
two distinct fixed labels of a uniform Cayley tree on `N` vertices are at distance larger than
`M`. It
converges to `exp (-x ^ 2 / 2)`; the proof compares `∏ t < M, (1 - (t + 2) / N)` with
exponentials.
-/

public section

namespace BGW.Combinatorics.CayleyPairDistanceAux

open Filter Finset
open scoped Topology

private lemma exp_le_one_sub {a : ℝ} (h1 : a ≤ 1 / 2) :
    Real.exp (-a - 2 * a ^ 2) ≤ 1 - a := by
  have hpos : 0 < 1 - a := by linarith
  have hinv : (1 - a)⁻¹ ≤ 1 + a + 2 * a ^ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ hpos]
    nlinarith [mul_nonneg (sq_nonneg a) (by linarith : (0 : ℝ) ≤ 1 - 2 * a)]
  have hlog := Real.one_sub_inv_le_log_of_pos hpos
  calc
    Real.exp (-a - 2 * a ^ 2) ≤ Real.exp (Real.log (1 - a)) :=
      Real.exp_le_exp.mpr (by linarith)
    _ = 1 - a := Real.exp_log hpos

private lemma prod_le_exp (m : ℕ) (a : ℕ → ℝ) (ha : ∀ t ∈ range m, a t ≤ 1) :
    ∏ t ∈ range m, (1 - a t) ≤ Real.exp (-∑ t ∈ range m, a t) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun t ht => by linarith [ha t ht])
    (fun t _ => by linarith [Real.add_one_le_exp (-a t)])

private lemma exp_le_prod (m : ℕ) (a : ℕ → ℝ) (h1 : ∀ t ∈ range m, a t ≤ 1 / 2) :
    Real.exp (-∑ t ∈ range m, a t - 2 * ∑ t ∈ range m, a t ^ 2) ≤ ∏ t ∈ range m, (1 - a t) := by
  have hsum : -∑ t ∈ range m, a t - 2 * ∑ t ∈ range m, a t ^ 2 =
      ∑ t ∈ range m, (-a t - 2 * a t ^ 2) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.mul_sum]
  rw [hsum, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun t _ => (Real.exp_pos _).le)
    (fun t ht => exp_le_one_sub (h1 t ht))

private lemma sum_range_add_two (m : ℕ) :
    ∑ t ∈ range m, ((t : ℝ) + 2) = ((m : ℝ) ^ 2 + 3 * m) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma descFactorial_div_pow_eq_prod (n m : ℕ) (hm : m ≤ n) :
    ((n.descFactorial m : ℕ) : ℝ) / ((n : ℝ) + 2) ^ m =
      ∏ t ∈ range m, (1 - ((t : ℝ) + 2) / ((n : ℝ) + 2)) := by
  have hN : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  have h1 : ∀ t ∈ range m, (1 - ((t : ℝ) + 2) / ((n : ℝ) + 2)) =
      ((n - t : ℕ) : ℝ) / ((n : ℝ) + 2) := by
    intro t ht
    rw [Finset.mem_range] at ht
    rw [Nat.cast_sub (by omega), eq_div_iff hN.ne', sub_mul, div_mul_cancel₀ _ hN.ne']
    ring
  rw [Finset.prod_congr rfl h1, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]

/-- Exponential bounds for the falling-factorial ratio when `m + 1 ≤ (n + 2) / 2`. -/
private lemma descFactorial_div_pow_bounds (n m : ℕ) (hm : (m : ℝ) + 1 ≤ ((n : ℝ) + 2) / 2) :
    Real.exp (-(((m : ℝ) ^ 2 + 3 * m) / (2 * ((n : ℝ) + 2))) -
        2 * ((m : ℝ) * ((m : ℝ) + 1) ^ 2 / ((n : ℝ) + 2) ^ 2)) ≤
      ((n.descFactorial m : ℕ) : ℝ) / ((n : ℝ) + 2) ^ m ∧
    ((n.descFactorial m : ℕ) : ℝ) / ((n : ℝ) + 2) ^ m ≤
      Real.exp (-(((m : ℝ) ^ 2 + 3 * m) / (2 * ((n : ℝ) + 2)))) := by
  have hN : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hmn : m ≤ n := by
    have : (m : ℝ) ≤ n := by linarith
    exact_mod_cast this
  rw [descFactorial_div_pow_eq_prod n m hmn]
  set a : ℕ → ℝ := fun t => ((t : ℝ) + 2) / ((n : ℝ) + 2) with ha
  have ha0 : ∀ t ∈ range m, 0 ≤ a t := fun t _ => by positivity
  have haM : ∀ t ∈ range m, a t ≤ ((m : ℝ) + 1) / ((n : ℝ) + 2) := by
    intro t ht
    rw [Finset.mem_range] at ht
    have : (t : ℝ) + 2 ≤ (m : ℝ) + 1 := by
      have : (t : ℝ) + 1 ≤ m := by exact_mod_cast ht
      linarith
    exact div_le_div_of_nonneg_right this hN.le
  have ha12 : ∀ t ∈ range m, a t ≤ 1 / 2 := by
    intro t ht
    refine (haM t ht).trans ?_
    rw [div_le_iff₀ hN]
    linarith
  have hsum : ∑ t ∈ range m, a t = ((m : ℝ) ^ 2 + 3 * m) / (2 * ((n : ℝ) + 2)) := by
    rw [ha, ← Finset.sum_div, sum_range_add_two]
    field_simp
  have hsq : ∑ t ∈ range m, a t ^ 2 ≤ (m : ℝ) * ((m : ℝ) + 1) ^ 2 / ((n : ℝ) + 2) ^ 2 := by
    calc
      ∑ t ∈ range m, a t ^ 2 ≤ ∑ _t ∈ range m, (((m : ℝ) + 1) / ((n : ℝ) + 2)) ^ 2 :=
        Finset.sum_le_sum fun t ht => pow_le_pow_left₀ (ha0 t ht) (haM t ht) 2
      _ = (m : ℝ) * ((m : ℝ) + 1) ^ 2 / ((n : ℝ) + 2) ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, div_pow]
        ring
  constructor
  · refine le_trans ?_ (exp_le_prod m a ha12)
    rw [hsum]
    exact Real.exp_le_exp.mpr (by linarith)
  · rw [← hsum]
    exact prod_le_exp m a fun t ht => (ha12 t ht).trans (by norm_num)

/-- The scaled falling-factorial ratio converges to the Rayleigh survival function. -/
theorem tendsto_descFactorial_div_pow (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ => ((n.descFactorial ⌊x * Real.sqrt ((n : ℝ) + 2)⌋₊ : ℕ) : ℝ) /
      ((n : ℝ) + 2) ^ ⌊x * Real.sqrt ((n : ℝ) + 2)⌋₊) atTop (𝓝 (Real.exp (-x ^ 2 / 2))) := by
  let s : ℕ → ℝ := fun n => Real.sqrt ((n : ℝ) + 2)
  have hs_pos : ∀ n, 0 < s n := fun n => Real.sqrt_pos.mpr (by positivity)
  have hs_sq : ∀ n, s n ^ 2 = (n : ℝ) + 2 := fun n => Real.sq_sqrt (by positivity)
  have hs_top : Tendsto s atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have hw : Tendsto (fun n => (s n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hs_top
  let M : ℕ → ℕ := fun n => ⌊x * s n⌋₊
  have hM_le : ∀ n, (M n : ℝ) ≤ x * s n := fun n =>
    Nat.floor_le (mul_nonneg hx (hs_pos n).le)
  have hM_gt : ∀ n, x * s n < M n + 1 := fun n => Nat.lt_floor_add_one _
  let u : ℕ → ℝ := fun n => (M n : ℝ) / s n
  have hu : Tendsto u atTop (𝓝 x) := by
    have hlow : Tendsto (fun n => x - (s n)⁻¹) atTop (𝓝 x) := by
      simpa using (tendsto_const_nhds (x := x)).sub hw
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun n => ?_)
      (fun n => ?_)
    · change x - (s n)⁻¹ ≤ (M n : ℝ) / s n
      rw [le_div_iff₀ (hs_pos n), sub_mul, inv_mul_cancel₀ (hs_pos n).ne']
      linarith [hM_gt n]
    · change (M n : ℝ) / s n ≤ x
      rw [div_le_iff₀ (hs_pos n)]
      exact hM_le n
  let A : ℕ → ℝ := fun n => (u n ^ 2 + 3 * u n * (s n)⁻¹) / 2
  let B : ℕ → ℝ := fun n => u n * (u n + (s n)⁻¹) ^ 2 * (s n)⁻¹
  have hA : Tendsto A atTop (𝓝 (x ^ 2 / 2)) := by
    have := ((hu.pow 2).add ((tendsto_const_nhds (x := (3 : ℝ))).mul hu |>.mul hw)).div_const 2
    simpa using this
  have hB : Tendsto B atTop (𝓝 0) := by
    have := (hu.mul ((hu.add hw).pow 2)).mul hw
    simpa using this
  have hA_eq : ∀ n, A n = ((M n : ℝ) ^ 2 + 3 * M n) / (2 * ((n : ℝ) + 2)) := by
    intro n
    have hs0 := (hs_pos n).ne'
    simp only [A, u]
    rw [← hs_sq n]
    field_simp
  have hB_eq : ∀ n, B n = (M n : ℝ) * ((M n : ℝ) + 1) ^ 2 / ((n : ℝ) + 2) ^ 2 := by
    intro n
    have hs0 := (hs_pos n).ne'
    simp only [B, u]
    rw [← hs_sq n]
    field_simp
  have hlow : Tendsto (fun n => Real.exp (-A n - 2 * B n)) atTop
      (𝓝 (Real.exp (-x ^ 2 / 2))) := by
    have := (Real.continuous_exp.tendsto _).comp (hA.neg.sub (hB.const_mul 2))
    simpa [Function.comp_def, neg_div] using this
  have hupp : Tendsto (fun n => Real.exp (-A n)) atTop (𝓝 (Real.exp (-x ^ 2 / 2))) := by
    have := (Real.continuous_exp.tendsto _).comp hA.neg
    simpa [Function.comp_def, neg_div] using this
  have hev : ∀ᶠ n in atTop, 2 * (x + 1) ≤ s n ∧ 1 ≤ s n :=
    (hs_top.eventually_ge_atTop _).and (hs_top.eventually_ge_atTop 1)
  have hbounds : ∀ᶠ n in atTop, (M n : ℝ) + 1 ≤ ((n : ℝ) + 2) / 2 := by
    filter_upwards [hev] with n hn
    rw [← hs_sq n]
    nlinarith [hM_le n, hn.1, hn.2]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp ?_ ?_
  · filter_upwards [hbounds] with n hn
    rw [hA_eq, hB_eq]
    exact (descFactorial_div_pow_bounds n (M n) hn).1
  · filter_upwards [hbounds] with n hn
    rw [hA_eq]
    exact (descFactorial_div_pow_bounds n (M n) hn).2

end BGW.Combinatorics.CayleyPairDistanceAux
