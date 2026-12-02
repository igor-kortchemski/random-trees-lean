/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalProgenyMomentsAuxLaplace

/-!
# Combining the two-barrier bounds
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace BGW.BranchingRandomWalk.CriticalProgenyMoments

private theorem tail_upper_term {n u v ℓ E W : ℝ} (hn : 0 < n) (hu : 0 < u)
    (huv : u ≤ v) (hvℓ : v ≤ ℓ) (hE : 0 ≤ E) (hW : 0 ≤ W) :
    W * (E / (Real.exp 1 * n * v)) / ℓ ≤ W * E / (n * u ^ 2) := by
  have hv := hu.trans_le huv
  have hℓ := hv.trans_le hvℓ
  rw [mul_div_assoc, div_div, ← mul_div_assoc]
  apply div_le_div_of_nonneg_left (mul_nonneg hW hE) (by positivity)
  have h₁ : u ^ 2 ≤ v * ℓ := by
    rw [sq]
    gcongr
    exact huv.trans hvℓ
  have h₂ : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  calc
    n * u ^ 2 ≤ n * (v * ℓ) := by gcongr
    _ ≤ Real.exp 1 * (n * (v * ℓ)) := le_mul_of_one_le_left (by positivity) h₂
    _ = (Real.exp 1 * n * v) * ℓ := by ring

private theorem tail_bad_exp {u ℓ c : ℝ} (hu : 0 < u) (huℓ : u ≤ ℓ) (hc : 0 < c) :
    Real.exp (-c * ℓ) ≤ (4 / c ^ 2) / u ^ 2 := by
  have hh : c * u / 2 ≤ Real.exp (c * ℓ / 2) := by
    have h := Real.add_one_le_exp (c * ℓ / 2)
    linarith [mul_le_mul_of_nonneg_left huℓ hc.le]
  have hp := pow_le_pow_left₀ (show 0 ≤ c * u / 2 by positivity) hh 2
  rw [sq (Real.exp _), ← Real.exp_add, show c * ℓ / 2 + c * ℓ / 2 = c * ℓ by ring] at hp
  rw [neg_mul, Real.exp_neg]
  apply (inv_le_comm₀ (Real.exp_pos _) (by positivity)).mpr
  have h : ((4 / c ^ 2) / u ^ 2)⁻¹ = (c * u / 2) ^ 2 := by
    field_simp [hc.ne', hu.ne']
    ring
  rwa [h]

private theorem tail_good_term {n u v ℓ E W : ℝ} (hn : 0 < n) (hu : 0 < u)
    (huv : u ≤ v) (hvℓ : v ≤ ℓ) (hE : 0 ≤ E) (hW : 0 ≤ W) :
    W * (E * (Real.exp 1 * n * v)) / ℓ ^ 3 / (n / 2) ^ 2 ≤
      (4 * Real.exp 1) * (W * E / (n * u ^ 2)) := by
  have hv := hu.trans_le huv
  have hℓ := hv.trans_le hvℓ
  have h : v * u ^ 2 ≤ ℓ ^ 3 := by
    calc
      _ ≤ ℓ * ℓ ^ 2 := mul_le_mul hvℓ
        (pow_le_pow_left₀ hu.le (huv.trans hvℓ) 2) (sq_nonneg _) hℓ.le
      _ = _ := by ring
  have he₁ : W * (E * (Real.exp 1 * n * v)) / ℓ ^ 3 / (n / 2) ^ 2 =
      (4 * Real.exp 1) * (W * E / n) * (v / ℓ ^ 3) := by
    field_simp
    ring
  have he₂ : (4 * Real.exp 1) * (W * E / (n * u ^ 2)) =
      (4 * Real.exp 1) * (W * E / n) * (1 / u ^ 2) := by
    field_simp
  rw [he₁, he₂]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (div_le_div_iff₀ (pow_pos hℓ 3) (pow_pos hu 2)).mpr (by simpa only [one_mul] using h)

/-- A single barrier choice for every denominator with a positive logarithm. -/
private def tailLevel (n : ℕ) : ℝ := (1 + Real.log n + Real.log (1 + Real.log n)) / ρ

private theorem tailLevel_mul (n : ℕ) :
    ρ * tailLevel n = 1 + Real.log n + Real.log (1 + Real.log n) := by
  unfold tailLevel
  field_simp [rho_pos.ne']

private theorem log_nat_pos {n : ℕ} (hn : 2 ≤ n) : 0 < Real.log (n : ℝ) :=
  Real.log_pos (by exact_mod_cast (show 1 < n by omega))

private theorem exp_level {n : ℕ} (hn : 2 ≤ n) :
    Real.exp (ρ * tailLevel n) = Real.exp 1 * n * (1 + Real.log n) := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [tailLevel_mul, Real.exp_add, Real.exp_add, Real.exp_log hn0,
    Real.exp_log (by linarith [log_nat_pos hn])]

private theorem one_le_tailLevel_mul {n : ℕ} (hn : 2 ≤ n) : 1 ≤ ρ * tailLevel n := by
  rw [tailLevel_mul]
  have hu := log_nat_pos hn
  linarith [Real.log_nonneg (show 1 ≤ 1 + Real.log n by linarith)]

private theorem one_add_log_le {n : ℕ} (hn : 2 ≤ n) : 1 + Real.log n ≤ ρ * tailLevel n := by
  rw [tailLevel_mul]
  have hu := log_nat_pos hn
  exact le_add_of_nonneg_right (Real.log_nonneg (by linarith))

private theorem tail_bound_terms {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 2 ≤ n)
    {c : ℝ} (hc : 0 < c) :
    let ℓ := ρ * tailLevel n
    let W := (x + 1) * Real.exp (ρ * x) / (n * Real.log n ^ 2)
    (1 + ρ * x) * Real.exp (ρ * x - ℓ) / ℓ ≤ W ∧
      ((1 + ρ * x) * Real.exp (ρ * x) / ℓ ^ 2 + Real.exp (ρ * x - c * ℓ)) /
        ((n : ℝ) / 2) ≤ 2 * (1 + 4 / c ^ 2) * W ∧
      (1 + ρ * x) * Real.exp (ρ * x + ℓ) / ℓ ^ 3 / ((n : ℝ) / 2) ^ 2 ≤
        4 * Real.exp 1 * W := by
  dsimp only
  let ℓ := ρ * tailLevel n
  let u := Real.log n
  let E := Real.exp (ρ * x)
  have hu : 0 < u := log_nat_pos hn
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hvℓ : 1 + u ≤ ℓ := one_add_log_le hn
  have huℓ : u ≤ ℓ := by linarith
  have hℓ : 0 < ℓ := hu.trans_le huℓ
  have hW : 1 + ρ * x ≤ x + 1 := by
    have := mul_le_mul_of_nonneg_right (show ρ ≤ 1 by linarith [rho_lt_half]) hx
    linarith
  have hW0 : 0 ≤ 1 + ρ * x := by have := rho_pos; positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.exp_sub, exp_level hn]
    refine (tail_upper_term hn0 hu (by linarith) hvℓ (Real.exp_nonneg _) hW0).trans ?_
    gcongr
  · rw [sub_eq_add_neg, Real.exp_add]
    change ((1 + ρ * x) * E / ℓ ^ 2 + E * Real.exp (-(c * ℓ))) / ((n : ℝ) / 2) ≤ _
    rw [← neg_mul]
    have hb₁ : (1 + ρ * x) * E / ℓ ^ 2 ≤ (x + 1) * E / u ^ 2 := by
      gcongr
    have hb₂ : E * Real.exp (-c * ℓ) ≤ (4 / c ^ 2) * ((x + 1) * E / u ^ 2) := by
      have h := mul_le_mul_of_nonneg_left (tail_bad_exp hu huℓ hc) (show 0 ≤ E by positivity)
      refine h.trans ?_
      calc
        E * (4 / c ^ 2 / u ^ 2) = (4 / c ^ 2) * (E / u ^ 2) := by ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply div_le_div_of_nonneg_right _ (sq_nonneg u)
          exact le_mul_of_one_le_left (by positivity) (by linarith)
    calc
      _ ≤ ((x + 1) * E / u ^ 2 + (4 / c ^ 2) * ((x + 1) * E / u ^ 2)) /
          ((n : ℝ) / 2) := by gcongr
      _ = _ := by dsimp [E, u]; field_simp
  · rw [Real.exp_add, exp_level hn]
    refine (tail_good_term hn0 hu (by linarith) hvℓ (Real.exp_nonneg _) hW0).trans ?_
    gcongr

private theorem one_le_tail_bound_of_level_lt {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : tailLevel n < x) :
    1 ≤ (x + 1) * Real.exp (ρ * x) / (n * Real.log n ^ 2) := by
  have hu := log_nat_pos hn
  have hx0 : 0 < x := by
    have hL : 0 < tailLevel n := by
      by_contra! hh
      linarith [one_le_tailLevel_mul hn, mul_nonpos_of_nonneg_of_nonpos rho_pos.le hh]
    exact hL.trans hx
  have h₁ : Real.log n ≤ x + 1 := by
    have hℓ := one_add_log_le hn
    have hlt := mul_lt_mul_of_pos_left hx rho_pos
    have hρx := mul_le_mul_of_nonneg_right (show ρ ≤ 1 by linarith [rho_lt_half]) hx0.le
    linarith
  have h₂ : Real.exp 1 * (n : ℝ) * (1 + Real.log n) ≤ Real.exp (ρ * x) := by
    rw [← exp_level hn]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.le rho_pos.le)
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  apply (le_div_iff₀ (by positivity)).2
  rw [one_mul, sq]
  calc
    (n : ℝ) * (Real.log n * Real.log n) ≤ (x + 1) * (n * (1 + Real.log n)) := by
      rw [mul_left_comm]
      gcongr
      linarith
    _ ≤ (x + 1) * Real.exp (ρ * x) := by
      gcongr
      calc
        (n : ℝ) * (1 + Real.log n) ≤ Real.exp 1 * (n * (1 + Real.log n)) := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right
            (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)) (by positivity)
        _ ≤ _ := by rw [← mul_assoc]; exact h₂

end BGW.BranchingRandomWalk.CriticalProgenyMoments
