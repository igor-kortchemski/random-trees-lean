/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

/-!
# Generating functions for simple-boundary triangulation enumeration

Krikun's parametrization `g² = 1 + 8 t g³` of the inner-vertex generating series, built as the
`X`-adic fixed point `v = X (1 + 4v)³ - 2v²` with `g = 1 + 4v`, and the boundary coefficients
`W_p = c_{p-2} g^{2p-3} - c_{p-1} t g^{2p}` (`W_1 = -2v + 3 t g²`). They satisfy the root-edge
recursion `W_p = t W_{p+1} + ∑_{a+b=p+1} W_a W_b + [p = 2]`.
-/

noncomputable section

open PowerSeries Finset

namespace BGW.RandomMaps

/-! ## The fixed point `v` -/

/-- One step of the fixed-point iteration for `v = X (1 + 4 v)^3 - 2 v^2`. -/
private def innerVertexFixedPointStep (u : ℤ⟦X⟧) : ℤ⟦X⟧ := X * (1 + 4 * u)^3 - 2 * u^2

private def innerVertexFixedPointIter : ℕ → ℤ⟦X⟧
  | 0 => 0
  | n + 1 => innerVertexFixedPointStep (innerVertexFixedPointIter n)

private theorem simpleBoundary_step_sub (u w : ℤ⟦X⟧) :
    innerVertexFixedPointStep u - innerVertexFixedPointStep w = (u - w) * (X * (4 * ((1 + 4 * u)^2 +
      (1 + 4 * u) * (1 + 4 * w) + (1 + 4 * w)^2)) - 2 * (u + w)) := by
  unfold innerVertexFixedPointStep
  ring

private theorem simpleBoundary_X_dvd_step {u : ℤ⟦X⟧} (hu : X ∣ u) : X ∣ innerVertexFixedPointStep u := by
  unfold innerVertexFixedPointStep
  exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right (dvd_pow hu two_ne_zero) _)

private theorem simpleBoundary_X_dvd_iter (n : ℕ) : X ∣ innerVertexFixedPointIter n := by
  induction n with
  | zero => exact dvd_zero _
  | succ n ih => exact simpleBoundary_X_dvd_step ih

private theorem simpleBoundary_step_contract {u w : ℤ⟦X⟧} {n : ℕ} (hu : X ∣ u) (hw : X ∣ w)
    (h : X^n ∣ u - w) : X^(n + 1) ∣ innerVertexFixedPointStep u - innerVertexFixedPointStep w := by
  rw [simpleBoundary_step_sub, pow_succ]
  exact mul_dvd_mul h (dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right (dvd_add hu hw) _))

private theorem simpleBoundary_iter_succ_sub (n : ℕ) : X^n ∣ innerVertexFixedPointIter (n + 1) - innerVertexFixedPointIter n := by
  induction n with
  | zero => simp
  | succ n ih => exact simpleBoundary_step_contract (simpleBoundary_X_dvd_iter _) (simpleBoundary_X_dvd_iter _) ih

private theorem simpleBoundary_iter_sub_of_le {n m : ℕ} (h : n ≤ m) :
    X^n ∣ innerVertexFixedPointIter m - innerVertexFixedPointIter n := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m hnm ih =>
    have h1 : X^n ∣ innerVertexFixedPointIter (m + 1) - innerVertexFixedPointIter m :=
      (pow_dvd_pow X hnm).trans (simpleBoundary_iter_succ_sub m)
    have h2 := dvd_add h1 ih
    rwa [sub_add_sub_cancel] at h2

/-- The `X`-adic limit of the iteration. -/
private def innerVertexFixedPoint : ℤ⟦X⟧ := mk fun k => coeff k (innerVertexFixedPointIter (k + 1))

private theorem simpleBoundary_innerVertexFixedPoint_sub_iter (n : ℕ) : X^n ∣ innerVertexFixedPoint - innerVertexFixedPointIter n := by
  rw [X_pow_dvd_iff]
  intro i hi
  have h := (X_pow_dvd_iff.mp (simpleBoundary_iter_sub_of_le (show i + 1 ≤ n by omega))) i (by omega)
  rw [map_sub] at h ⊢
  rw [innerVertexFixedPoint, coeff_mk]
  linarith

private theorem simpleBoundary_X_dvd_innerVertexFixedPoint : X ∣ innerVertexFixedPoint := by
  have h := dvd_add (pow_one (X : ℤ⟦X⟧) ▸ simpleBoundary_innerVertexFixedPoint_sub_iter 1) (simpleBoundary_X_dvd_iter 1)
  rwa [sub_add_cancel] at h

private theorem simpleBoundary_step_innerVertexFixedPoint : innerVertexFixedPointStep innerVertexFixedPoint = innerVertexFixedPoint := by
  rw [← sub_eq_zero]
  ext n
  rw [map_zero]
  have h1 : X^(n + 1) ∣ innerVertexFixedPointStep innerVertexFixedPoint - innerVertexFixedPointStep (innerVertexFixedPointIter n) :=
    simpleBoundary_step_contract simpleBoundary_X_dvd_innerVertexFixedPoint (simpleBoundary_X_dvd_iter n) (simpleBoundary_innerVertexFixedPoint_sub_iter n)
  have h3 := dvd_sub h1 (simpleBoundary_innerVertexFixedPoint_sub_iter (n + 1))
  have h4 : innerVertexFixedPointStep innerVertexFixedPoint - innerVertexFixedPointStep (innerVertexFixedPointIter n) - (innerVertexFixedPoint - innerVertexFixedPointIter (n + 1)) =
      innerVertexFixedPointStep innerVertexFixedPoint - innerVertexFixedPoint := by
    rw [show innerVertexFixedPointIter (n + 1) = innerVertexFixedPointStep (innerVertexFixedPointIter n) from rfl]
    ring
  rw [h4] at h3
  exact X_pow_dvd_iff.mp h3 n (Nat.lt_succ_self n)

/-! ## The series `g` -/

/-- Krikun's series `g = h / x`, with `g² = 1 + 8 t g³`. -/
private def innerVertexSeries : ℤ⟦X⟧ := 1 + 4 * innerVertexFixedPoint

private theorem simpleBoundary_innerVertexFixedPoint_eq : innerVertexFixedPoint = X * (1 + 4 * innerVertexFixedPoint)^3 - 2 * innerVertexFixedPoint^2 := by
  have h := simpleBoundary_step_innerVertexFixedPoint
  unfold innerVertexFixedPointStep at h
  exact h.symm

private theorem simpleBoundary_innerVertexSeries_sq : innerVertexSeries^2 = 1 + 8 * X * innerVertexSeries^3 := by
  have h := simpleBoundary_innerVertexFixedPoint_eq
  simp only [innerVertexSeries]
  linear_combination 8 * h

private theorem simpleBoundary_constantCoeff_innerVertexFixedPoint : constantCoeff innerVertexFixedPoint = 0 := by
  obtain ⟨c, hc⟩ := simpleBoundary_X_dvd_innerVertexFixedPoint
  rw [hc, map_mul, constantCoeff_X, zero_mul]

private theorem simpleBoundary_constantCoeff_innerVertexSeries : constantCoeff innerVertexSeries = 1 := by
  simp [innerVertexSeries, simpleBoundary_constantCoeff_innerVertexFixedPoint]

private theorem simpleBoundary_coeff_zero_innerVertexSeries_pow (m : ℕ) : coeff 0 (innerVertexSeries^m) = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply, map_pow, simpleBoundary_constantCoeff_innerVertexSeries, one_pow]

private theorem simpleBoundary_innerVertexSeries_ne_zero : innerVertexSeries ≠ 0 := fun h => by
  have h1 := congrArg constantCoeff h
  rw [simpleBoundary_constantCoeff_innerVertexSeries, map_zero] at h1
  exact one_ne_zero h1

private theorem simpleBoundary_two_ne_zero : (2 : ℤ⟦X⟧) ≠ 0 := fun h => by
  have h1 := congrArg constantCoeff h
  rw [map_ofNat, map_zero] at h1
  exact two_ne_zero h1

/-- The differential equation `g' (1 - 4 t g³) = 4 g⁴`. -/
private theorem simpleBoundary_deriv_innerVertexSeries :
    d⁄dX innerVertexSeries * (1 - 4 * X * innerVertexSeries^3) = 4 * innerVertexSeries^4 := by
  have h8 : d⁄dX (8 : ℤ⟦X⟧) = 0 := by rw [← map_ofNat C 8, derivative_C]
  have h := congrArg (d⁄dX) simpleBoundary_innerVertexSeries_sq
  simp only [derivative_pow, map_add, Derivation.leibniz, derivative_X,
    derivative_one, smul_eq_mul, h8] at h
  push_cast at h
  have h2 : innerVertexSeries * (2 * (d⁄dX innerVertexSeries * (1 - 12 * X * innerVertexSeries) - 4 * innerVertexSeries^2)) = 0 := by
    linear_combination h
  have h4 := (mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left simpleBoundary_innerVertexSeries_ne_zero)).resolve_left
    simpleBoundary_two_ne_zero
  linear_combination innerVertexSeries^2 * h4 - d⁄dX innerVertexSeries * simpleBoundary_innerVertexSeries_sq

/-- The power differential equation behind the coefficient recursion. -/
private theorem simpleBoundary_deriv_innerVertexSeries_pow (m : ℕ) :
    C ((m : ℤ) + 3) * d⁄dX (innerVertexSeries^m) =
      C (4 * (m : ℤ)) * (X * d⁄dX (innerVertexSeries^(m + 3)) + C ((m : ℤ) + 3) * innerVertexSeries^(m + 3)) := by
  rw [derivative_pow, derivative_pow]
  simp only [map_add, map_mul, map_natCast, map_ofNat]
  rcases m with _ | n
  · simp
  · simp only [Nat.add_sub_cancel, show n + 1 + 3 - 1 = n + 3 by omega]
    push_cast
    linear_combination ((n : ℤ⟦X⟧) + 4) * ((n : ℤ⟦X⟧) + 1) * innerVertexSeries^n * simpleBoundary_deriv_innerVertexSeries

/-- Coefficients of the powers of `g`. -/
private def innerVertexSeriesPowCoeff (m k : ℕ) : ℤ := coeff k (innerVertexSeries^m)

private theorem innerVertexSeriesPowCoeff_zero (m : ℕ) : innerVertexSeriesPowCoeff m 0 = 1 := simpleBoundary_coeff_zero_innerVertexSeries_pow m

private theorem innerVertexSeriesPowCoeff_succ (m k : ℕ) :
    ((m : ℤ) + 3) * ((k : ℤ) + 1) * innerVertexSeriesPowCoeff m (k + 1) =
      4 * (m : ℤ) * ((m : ℤ) + k + 3) * innerVertexSeriesPowCoeff (m + 3) k := by
  have h := congrArg (coeff k) (simpleBoundary_deriv_innerVertexSeries_pow m)
  rw [coeff_C_mul, coeff_C_mul, map_add, coeff_C_mul, coeff_derivative] at h
  have hX : coeff k (X * d⁄dX (innerVertexSeries^(m + 3))) = (k : ℤ) * coeff k (innerVertexSeries^(m + 3)) := by
    rcases k with _ | k
    · simp
    · rw [coeff_succ_X_mul, coeff_derivative]
      push_cast
      ring
  rw [hX] at h
  unfold innerVertexSeriesPowCoeff
  linear_combination h

/-- Closed form of the coefficients: `a(m+1,k) k! (m+1+k)!! = (m+1) 4^k (m+3k-1)!!`. -/
private theorem innerVertexSeriesPowCoeff_closed (k : ℕ) : ∀ m : ℕ,
    innerVertexSeriesPowCoeff (m + 1) k * (k.factorial : ℤ) * ((m + 1 + k).doubleFactorial : ℤ) =
      ((m : ℤ) + 1) * 4^k * ((m + 3 * k - 1).doubleFactorial : ℤ) := by
  induction k with
  | zero =>
    intro m
    rw [innerVertexSeriesPowCoeff_zero]
    rcases m with _ | m
    · simp
    · rw [show m + 1 + 1 + 0 = m + 2 by omega, show m + 1 + 3 * 0 - 1 = m by omega,
        Nat.doubleFactorial_add_two, Nat.factorial_zero]
      push_cast
      ring
  | succ k ih =>
    intro m
    have hrec := innerVertexSeriesPowCoeff_succ (m + 1) k
    have hih := ih (m + 3)
    rw [show m + 3 + 1 = m + 1 + 3 by omega, show m + 3 + 1 + k = (m + k + 2) + 2 by omega,
      show m + 3 + 3 * k - 1 = m + 3 * (k + 1) - 1 by omega,
      Nat.doubleFactorial_add_two] at hih
    rw [show m + 1 + (k + 1) = m + k + 2 by omega, Nat.factorial_succ]
    have hpos : ((m : ℤ) + 4) * ((m : ℤ) + k + 4) ≠ 0 := by positivity
    apply mul_left_cancel₀ hpos
    push_cast at hrec hih ⊢
    linear_combination ((k.factorial : ℤ) * ((m + k + 2).doubleFactorial : ℤ) *
      ((m : ℤ) + k + 4)) * hrec + 4 * ((m : ℤ) + 1) * ((m : ℤ) + k + 4) * hih

private theorem innerVertexSeriesPowCoeff_pos (m k : ℕ) : 0 < innerVertexSeriesPowCoeff (m + 1) k := by
  have h := innerVertexSeriesPowCoeff_closed k m
  have hr : 0 < ((m : ℤ) + 1) * 4^k * ((m + 3 * k - 1).doubleFactorial : ℤ) := by
    have := Nat.doubleFactorial_pos (m + 3 * k - 1)
    positivity
  rw [← h] at hr
  have hf : (0 : ℤ) < (k.factorial : ℤ) * ((m + 1 + k).doubleFactorial : ℤ) := by
    have := Nat.factorial_pos k
    have := Nat.doubleFactorial_pos (m + 1 + k)
    positivity
  rw [mul_assoc] at hr
  exact pos_of_mul_pos_left hr hf.le

/-! ## Boundary coefficient series -/

/-- Krikun's boundary series `W_p(t) = ∑_j w_{j,p} t^j`. -/
private def boundarySeries : ℕ → ℤ⟦X⟧
  | 0 => 0
  | 1 => -2 * innerVertexFixedPoint + 3 * X * innerVertexSeries^2
  | q + 2 => (catalan q : ℤ⟦X⟧) * innerVertexSeries^(2 * q + 1) -
      (catalan (q + 1) : ℤ⟦X⟧) * X * innerVertexSeries^(2 * q + 4)

private theorem boundarySeries_one : boundarySeries 1 = -2 * innerVertexFixedPoint + 3 * X * innerVertexSeries^2 := rfl

private theorem boundarySeries_add_two (q : ℕ) : boundarySeries (q + 2) =
    (catalan q : ℤ⟦X⟧) * innerVertexSeries^(2 * q + 1) -
      (catalan (q + 1) : ℤ⟦X⟧) * X * innerVertexSeries^(2 * q + 4) := rfl

private theorem boundarySeries_two : boundarySeries 2 = innerVertexSeries - X * innerVertexSeries^4 := by
  rw [show boundarySeries 2 = boundarySeries (0 + 2) from rfl, boundarySeries_add_two]
  simp

private theorem boundarySeries_three : boundarySeries 3 = innerVertexSeries^3 - 2 * X * innerVertexSeries^6 := by
  rw [show boundarySeries 3 = boundarySeries (1 + 2) from rfl, boundarySeries_add_two]
  simp [catalan_two]

private theorem boundarySeries_add_three (n : ℕ) : boundarySeries (n + 3) =
    (catalan (n + 1) : ℤ⟦X⟧) * innerVertexSeries^(2 * n + 3) -
      (catalan (n + 2) : ℤ⟦X⟧) * X * innerVertexSeries^(2 * n + 6) := by
  rw [show boundarySeries (n + 3) = boundarySeries ((n + 1) + 2) from rfl, boundarySeries_add_two,
    show 2 * (n + 1) + 1 = 2 * n + 3 by ring, show 2 * (n + 1) + 4 = 2 * n + 6 by ring]

private theorem boundarySeries_add_four (n : ℕ) : boundarySeries (n + 4) =
    (catalan (n + 2) : ℤ⟦X⟧) * innerVertexSeries^(2 * n + 5) -
      (catalan (n + 3) : ℤ⟦X⟧) * X * innerVertexSeries^(2 * n + 8) := by
  rw [show boundarySeries (n + 4) = boundarySeries ((n + 2) + 2) from rfl, boundarySeries_add_two,
    show 2 * (n + 2) + 1 = 2 * n + 5 by ring, show 2 * (n + 2) + 4 = 2 * n + 8 by ring]

private theorem simpleBoundary_two_boundarySeries_one : 2 * boundarySeries 1 = 1 - innerVertexSeries + 6 * X * innerVertexSeries^2 := by
  simp only [boundarySeries_one, innerVertexSeries]
  ring

private theorem simpleBoundary_catalan_sum_right (n : ℕ) :
    (∑ x ∈ antidiagonal n, catalan x.1 * catalan (x.2 + 1)) + catalan (n + 1) =
      catalan (n + 2) := by
  rw [catalan_succ' (n + 1), Nat.sum_antidiagonal_succ']
  simp [catalan_zero, add_comm]

private theorem simpleBoundary_catalan_sum_left (n : ℕ) :
    (∑ x ∈ antidiagonal n, catalan (x.1 + 1) * catalan x.2) + catalan (n + 1) =
      catalan (n + 2) := by
  rw [catalan_succ' (n + 1), Nat.sum_antidiagonal_succ]
  simp [catalan_zero, add_comm]

private theorem simpleBoundary_catalan_sum_both (n : ℕ) :
    (∑ x ∈ antidiagonal n, catalan (x.1 + 1) * catalan (x.2 + 1)) + 2 * catalan (n + 2) =
      catalan (n + 3) := by
  rw [catalan_succ' (n + 2), Nat.sum_antidiagonal_succ, Nat.sum_antidiagonal_succ']
  simp only [catalan_zero, one_mul, mul_one]
  ring

private theorem boundarySeries_mid (n : ℕ) :
    ∑ x ∈ antidiagonal n, boundarySeries (x.1 + 2) * boundarySeries (x.2 + 2) =
      (catalan (n + 1) : ℤ⟦X⟧) * innerVertexSeries^(2 * n + 2) -
      2 * ((catalan (n + 2) : ℤ⟦X⟧) - (catalan (n + 1) : ℤ⟦X⟧)) * X * innerVertexSeries^(2 * n + 5) +
      ((catalan (n + 3) : ℤ⟦X⟧) - 2 * (catalan (n + 2) : ℤ⟦X⟧)) * X^2 *
        innerVertexSeries^(2 * n + 8) := by
  let c : ℕ → ℤ⟦X⟧ := fun i => (catalan i : ℤ⟦X⟧)
  have hterm : ∀ x ∈ antidiagonal n, boundarySeries (x.1 + 2) * boundarySeries (x.2 + 2) =
      c x.1 * c x.2 * innerVertexSeries^(2 * n + 2) -
      (c x.1 * c (x.2 + 1) + c (x.1 + 1) * c x.2) * X * innerVertexSeries^(2 * n + 5) +
      c (x.1 + 1) * c (x.2 + 1) * X^2 * innerVertexSeries^(2 * n + 8) := by
    intro x hx
    rw [mem_antidiagonal] at hx
    rw [boundarySeries_add_two, boundarySeries_add_two, ← hx]
    ring
  have hexp : ∑ x ∈ antidiagonal n, boundarySeries (x.1 + 2) * boundarySeries (x.2 + 2) =
      (∑ x ∈ antidiagonal n, c x.1 * c x.2) * innerVertexSeries^(2 * n + 2) -
      ((∑ x ∈ antidiagonal n, c x.1 * c (x.2 + 1)) +
        (∑ x ∈ antidiagonal n, c (x.1 + 1) * c x.2)) * X * innerVertexSeries^(2 * n + 5) +
      (∑ x ∈ antidiagonal n, c (x.1 + 1) * c (x.2 + 1)) * X^2 * innerVertexSeries^(2 * n + 8) := by
    rw [sum_congr rfl hterm]
    simp only [sum_mul, add_mul, ← sum_add_distrib, ← sum_sub_distrib]
  have h1 := congrArg (Nat.cast : ℕ → ℤ⟦X⟧) (catalan_succ' n)
  have h2 := congrArg (Nat.cast : ℕ → ℤ⟦X⟧) (simpleBoundary_catalan_sum_right n)
  have h3 := congrArg (Nat.cast : ℕ → ℤ⟦X⟧) (simpleBoundary_catalan_sum_left n)
  have h4 := congrArg (Nat.cast : ℕ → ℤ⟦X⟧) (simpleBoundary_catalan_sum_both n)
  push_cast at h1 h2 h3 h4
  rw [hexp]
  linear_combination (-innerVertexSeries^(2 * n + 2)) * h1 - X * innerVertexSeries^(2 * n + 5) * h2 -
    X * innerVertexSeries^(2 * n + 5) * h3 + X^2 * innerVertexSeries^(2 * n + 8) * h4

/-- Krikun's root-edge recursion for the boundary series. -/
private theorem boundarySeries_rec (p : ℕ) (hp : 1 ≤ p) :
    boundarySeries p = X * boundarySeries (p + 1) + ∑ a ∈ range p, boundarySeries (a + 1) * boundarySeries (p - a) +
      if p = 2 then 1 else 0 := by
  have hV := simpleBoundary_innerVertexFixedPoint_eq
  rcases Nat.lt_or_ge p 3 with h3 | h3
  · interval_cases p
    · simp only [Nat.reduceAdd, range_one, sum_singleton, zero_add, Nat.sub_zero,
        OfNat.one_ne_ofNat, ite_false, add_zero, boundarySeries_two, boundarySeries_one]
      simp only [innerVertexSeries] at hV ⊢
      linear_combination 2 * (4 * X * (1 + 4 * innerVertexFixedPoint) - 1) * hV
    · simp only [Nat.reduceAdd, sum_range_succ, range_one, sum_singleton, zero_add,
        Nat.sub_zero, ite_true, boundarySeries_two, boundarySeries_three, boundarySeries_one, Nat.reduceSub]
      simp only [innerVertexSeries] at hV ⊢
      linear_combination 8 * (1 - X * (1 + 4 * innerVertexFixedPoint)^3) * hV
  · obtain ⟨n, rfl⟩ : ∃ n, p = n + 3 := ⟨p - 3, by omega⟩
    rw [sum_range_succ, sum_range_succ']
    have hmid : ∑ i ∈ range (n + 1), boundarySeries (i + 1 + 1) * boundarySeries (n + 3 - (i + 1)) =
        ∑ x ∈ antidiagonal n, boundarySeries (x.1 + 2) * boundarySeries (x.2 + 2) := by
      rw [Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i l => boundarySeries (i + 2) * boundarySeries (l + 2)) n]
      apply sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      rw [show n + 3 - (i + 1) = n - i + 2 by omega]
    rw [hmid, boundarySeries_mid, show n + 3 - (n + 2) = 1 by omega, Nat.sub_zero,
      show n + 2 + 1 = n + 3 by omega, show n + 3 + 1 = n + 4 by omega,
      boundarySeries_add_four, boundarySeries_add_three]
    simp only [show n + 3 ≠ 2 by omega, ite_false, add_zero]
    linear_combination (-((catalan (n + 1) : ℤ⟦X⟧) * innerVertexSeries^(2 * n + 3) -
      (catalan (n + 2) : ℤ⟦X⟧) * X * innerVertexSeries^(2 * n + 6))) * simpleBoundary_two_boundarySeries_one +
      ((catalan (n + 1) : ℤ⟦X⟧) * innerVertexSeries^(2 * n + 2) -
        (catalan (n + 2) : ℤ⟦X⟧) * X * innerVertexSeries^(2 * n + 5)) * simpleBoundary_innerVertexSeries_sq

/-! ## Coefficients -/

/-- The integer coefficient `[t^j] W_p`. -/
private def simpleBoundaryCoefficient (j p : ℕ) : ℤ := coeff j (boundarySeries p)

/-- The right-hand side of the root-edge recursion for a bivariate coefficient array. -/
private def simpleBoundaryRecRHS (N : ℕ → ℕ → ℤ) (j p : ℕ) : ℤ :=
  (if j = 0 then 0 else N (j - 1) (p + 1)) +
    ∑ a ∈ range p, ∑ x ∈ antidiagonal j, N x.1 (a + 1) * N x.2 (p - a) +
    if p = 2 ∧ j = 0 then 1 else 0

private theorem simpleBoundaryCoefficient_rec (j p : ℕ) (hp : 1 ≤ p) : simpleBoundaryCoefficient j p = simpleBoundaryRecRHS simpleBoundaryCoefficient j p := by
  have hX : coeff j (X * boundarySeries (p + 1)) = if j = 0 then 0 else simpleBoundaryCoefficient (j - 1) (p + 1) := by
    rcases j with _ | j
    · simp
    · simp [simpleBoundaryCoefficient, coeff_succ_X_mul]
  have hI : coeff j (if p = 2 then (1 : ℤ⟦X⟧) else 0) = if p = 2 ∧ j = 0 then 1 else 0 := by
    by_cases h1 : p = 2 <;> by_cases h2 : j = 0 <;> simp [h1, h2, coeff_one]
  rw [simpleBoundaryCoefficient, boundarySeries_rec p hp, map_add, map_add, hX, hI, map_sum, simpleBoundaryRecRHS]
  simp only [coeff_mul, simpleBoundaryCoefficient]

private theorem simpleBoundaryCoefficient_zero_right (j : ℕ) : simpleBoundaryCoefficient j 0 = 0 := by
  simp [simpleBoundaryCoefficient, boundarySeries]

private theorem simpleBoundaryCoefficient_zero_one : simpleBoundaryCoefficient 0 1 = 0 := by
  rw [simpleBoundaryCoefficient, boundarySeries_one, coeff_zero_eq_constantCoeff_apply]
  simp [simpleBoundary_constantCoeff_innerVertexFixedPoint]

/-- Uniqueness for the root-edge recursion with vanishing perimeter-zero and `(0,1)` values. -/
private theorem simpleBoundary_eq_of_rec {N M : ℕ → ℕ → ℤ}
    (hN0 : ∀ j, N j 0 = 0) (hM0 : ∀ j, M j 0 = 0) (hN01 : N 0 1 = 0) (hM01 : M 0 1 = 0)
    (hN : ∀ j p, 1 ≤ p → N j p = simpleBoundaryRecRHS N j p)
    (hM : ∀ j p, 1 ≤ p → M j p = simpleBoundaryRecRHS M j p) (j p : ℕ) : N j p = M j p := by
  obtain ⟨n, hn⟩ : ∃ n, 3 * j + 2 * p = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing j p with
  | _ n ih =>
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · rw [hN0, hM0]
  rw [hN j p hp, hM j p hp]
  unfold simpleBoundaryRecRHS
  congr 1
  congr 1
  · split_ifs with hj
    · rfl
    · exact ih _ (by omega) _ _ rfl
  · apply sum_congr rfl
    intro a ha
    rw [mem_range] at ha
    apply sum_congr rfl
    intro x hx
    rw [mem_antidiagonal] at hx
    by_cases h1 : x.2 = 0 ∧ p - a = 1
    · rw [h1.1, h1.2, hN01, hM01, mul_zero, mul_zero]
    by_cases h2 : x.1 = 0 ∧ a + 1 = 1
    · rw [h2.1, h2.2, hN01, hM01, zero_mul, zero_mul]
    rw [ih (3 * x.1 + 2 * (a + 1)) (by omega) x.1 (a + 1) rfl,
      ih (3 * x.2 + 2 * (p - a)) (by omega) x.2 (p - a) rfl]


/-! ## Closed forms -/

private theorem simpleBoundary_catalan_succ_mul (q : ℕ) :
    (catalan (q + 1) : ℤ) * ((q : ℤ) + 2) = 2 * (2 * (q : ℤ) + 1) * catalan q := by
  have e1 := congrArg (Nat.cast : ℕ → ℤ) (succ_mul_catalan_eq_centralBinom (q + 1))
  have e2 := congrArg (Nat.cast : ℕ → ℤ) (succ_mul_catalan_eq_centralBinom q)
  have e3 := congrArg (Nat.cast : ℕ → ℤ) (Nat.succ_mul_centralBinom_succ q)
  push_cast at e1 e2 e3
  have h4 : ((q : ℤ) + 1) * ((catalan (q + 1) : ℤ) * ((q : ℤ) + 2) -
      2 * (2 * (q : ℤ) + 1) * catalan q) = 0 := by
    linear_combination ((q : ℤ) + 1) * e1 + e3 - 2 * (2 * (q : ℤ) + 1) * e2
  have h5 := (mul_eq_zero.mp h4).resolve_left (by positivity)
  linear_combination h5

private theorem simpleBoundary_choose_mul (q : ℕ) :
    ((q + 2 : ℕ) : ℤ) * ((2 * (q + 2)).choose (q + 2) : ℤ) =
      4 * (2 * (q : ℤ) + 1) * (2 * (q : ℤ) + 3) * catalan q := by
  have e1 := congrArg (Nat.cast : ℕ → ℤ) (succ_mul_catalan_eq_centralBinom (q + 1))
  have e4 := congrArg (Nat.cast : ℕ → ℤ) (Nat.succ_mul_centralBinom_succ (q + 1))
  rw [Nat.centralBinom_eq_two_mul_choose (q + 1 + 1)] at e4
  have hc1 := simpleBoundary_catalan_succ_mul q
  push_cast at e1 e4 ⊢
  linear_combination e4 - 2 * (2 * (q : ℤ) + 3) * e1 + 2 * (2 * (q : ℤ) + 3) * hc1

private theorem simpleBoundaryCoefficient_succ_add_two (i q : ℕ) :
    simpleBoundaryCoefficient (i + 1) (q + 2) * ((i + 1).factorial : ℤ) * ((2 * q + i + 4).doubleFactorial : ℤ) =
      4^i * ((2 * q + 3 * i + 2).doubleFactorial : ℤ) * ((q + 2 : ℕ) : ℤ) *
        ((2 * (q + 2)).choose (q + 2) : ℤ) := by
  have hQ : simpleBoundaryCoefficient (i + 1) (q + 2) = (catalan q : ℤ) * innerVertexSeriesPowCoeff (2 * q + 1) (i + 1) -
      (catalan (q + 1) : ℤ) * innerVertexSeriesPowCoeff (2 * q + 4) i := by
    simp only [simpleBoundaryCoefficient, boundarySeries_add_two, map_sub, mul_assoc, coeff_natCast_mul,
      coeff_succ_X_mul, innerVertexSeriesPowCoeff]
  have h1 := innerVertexSeriesPowCoeff_closed (i + 1) (2 * q)
  rw [show 2 * q + 1 + (i + 1) = 2 * q + i + 2 by omega,
    show 2 * q + 3 * (i + 1) - 1 = 2 * q + 3 * i + 2 by omega, Nat.factorial_succ] at h1
  have h2 := innerVertexSeriesPowCoeff_closed i (2 * q + 3)
  rw [show 2 * q + 3 + 1 = 2 * q + 4 by omega,
    show 2 * q + 4 + i = (2 * q + i + 2) + 2 by omega, Nat.doubleFactorial_add_two,
    show 2 * q + 3 + 3 * i - 1 = 2 * q + 3 * i + 2 by omega] at h2
  have hc1 := simpleBoundary_catalan_succ_mul q
  have hc2 := simpleBoundary_choose_mul q
  rw [hQ, show 2 * q + i + 4 = (2 * q + i + 2) + 2 by omega, Nat.doubleFactorial_add_two,
    Nat.factorial_succ]
  push_cast at h1 h2 hc2 ⊢
  linear_combination (catalan q : ℤ) * (2 * (q : ℤ) + i + 4) * h1 -
    (catalan (q + 1) : ℤ) * ((i : ℤ) + 1) * h2 -
    2 * 4^i * ((2 * q + 3 * i + 2).doubleFactorial : ℤ) * ((i : ℤ) + 1) * hc1 -
    4^i * ((2 * q + 3 * i + 2).doubleFactorial : ℤ) * hc2

private theorem simpleBoundaryCoefficient_succ_one (i : ℕ) :
    simpleBoundaryCoefficient (i + 1) 1 * ((i + 1).factorial : ℤ) * ((i + 2).doubleFactorial : ℤ) =
      4^i * ((3 * i).doubleFactorial : ℤ) * 2 := by
  have hQ : 2 * simpleBoundaryCoefficient (i + 1) 1 = -innerVertexSeriesPowCoeff 1 (i + 1) + 6 * innerVertexSeriesPowCoeff 2 i := by
    have h := congrArg (coeff (i + 1)) simpleBoundary_two_boundarySeries_one
    simp only [map_sub, map_add, coeff_one, mul_assoc, coeff_ofNat_mul, coeff_succ_X_mul,
      Nat.add_one_ne_zero, ite_false] at h
    simp only [simpleBoundaryCoefficient, innerVertexSeriesPowCoeff, pow_one]
    linear_combination h
  have h1 := innerVertexSeriesPowCoeff_closed (i + 1) 0
  rw [show 0 + 1 + (i + 1) = i + 2 by omega, show 0 + 3 * (i + 1) - 1 = 3 * i + 2 by omega,
    Nat.doubleFactorial_add_two (3 * i), Nat.factorial_succ] at h1
  have h2 := innerVertexSeriesPowCoeff_closed i 1
  rw [show 1 + 1 + i = i + 2 by omega, show 1 + 3 * i - 1 = 3 * i by omega] at h2
  have key : 2 * (simpleBoundaryCoefficient (i + 1) 1 * ((i + 1).factorial : ℤ) *
      ((i + 2).doubleFactorial : ℤ)) = 2 * (4^i * ((3 * i).doubleFactorial : ℤ) * 2) := by
    rw [Nat.factorial_succ]
    push_cast at h1 h2 ⊢
    linear_combination (((i : ℤ) + 1) * (i.factorial : ℤ) * ((i + 2).doubleFactorial : ℤ)) * hQ -
      h1 + 6 * ((i : ℤ) + 1) * h2
  exact mul_left_cancel₀ two_ne_zero key

private theorem simpleBoundary_natCast_div_eq {c : ℤ} {n d : ℕ} (hd : 0 < d) (h : c * d = n) :
    ((n / d : ℕ) : ℤ) = c := by
  have hc : 0 ≤ c := by
    by_contra hneg
    rw [not_le] at hneg
    have h1 : c * (d : ℤ) < 0 := mul_neg_of_neg_of_pos hneg (by exact_mod_cast hd)
    have h2 : (0 : ℤ) ≤ n := by positivity
    linarith
  obtain ⟨c', rfl⟩ := Int.eq_ofNat_of_zero_le hc
  have h' : c' * d = n := by exact_mod_cast h
  rw [← h', Nat.mul_div_cancel _ hd]

/-- The integer coefficients are Krikun's closed formula, with exact natural division. -/
private theorem simpleBoundaryCoefficient_eq_formula (j p : ℕ) : simpleBoundaryCoefficient j p =
    ((if p = 0 ∨ (j = 0 ∧ p = 1) then 0
      else if j = 0 then catalan (p - 2)
      else (4^(j - 1) * Nat.doubleFactorial (2 * p + 3 * j - 5) * p * Nat.choose (2 * p) p) /
        (Nat.factorial j * Nat.doubleFactorial (2 * p + j - 1)) : ℕ) : ℤ) := by
  rcases Nat.lt_or_ge p 2 with hp | hp
  · interval_cases p
    · simp [simpleBoundaryCoefficient_zero_right]
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp [simpleBoundaryCoefficient_zero_one]
      · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        symm
        apply simpleBoundary_natCast_div_eq (Nat.mul_pos (Nat.factorial_pos _)
          (Nat.doubleFactorial_pos _))
        rw [show i + 1 - 1 = i by omega, show 2 * 1 + 3 * (i + 1) - 5 = 3 * i by omega,
          show 2 * 1 + (i + 1) - 1 = i + 2 by omega, show Nat.choose (2 * 1) 1 = 2 by decide]
        have h := simpleBoundaryCoefficient_succ_one i
        push_cast at h ⊢
        linear_combination h
  · obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [simpleBoundaryCoefficient, boundarySeries_add_two, mul_assoc, simpleBoundary_constantCoeff_innerVertexSeries]
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      symm
      apply simpleBoundary_natCast_div_eq (Nat.mul_pos (Nat.factorial_pos _)
        (Nat.doubleFactorial_pos _))
      rw [show i + 1 - 1 = i by omega,
        show 2 * (q + 2) + 3 * (i + 1) - 5 = 2 * q + 3 * i + 2 by omega,
        show 2 * (q + 2) + (i + 1) - 1 = 2 * q + i + 4 by omega]
      have h := simpleBoundaryCoefficient_succ_add_two i q
      push_cast at h ⊢
      linear_combination h

end BGW.RandomMaps
