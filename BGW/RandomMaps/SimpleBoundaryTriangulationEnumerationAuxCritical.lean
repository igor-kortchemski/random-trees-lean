/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxGenerating
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.LinearCombination

/-!
# The critical generating function of simple-boundary triangulations

Evaluation of Krikun's parametrization at the critical point `t = 1 / sqrt 432`, where
`g = sqrt 3`, and summation of the boundary series against the binomial series of
`(1 - 12 y)^(3/2)`.
-/

noncomputable section

open PowerSeries Finset Filter Topology

namespace BGW.RandomMaps

/-! ## A Raabe-type test with exponent `5/4` -/

private theorem simpleBoundary_summable_of_fourth_ratio {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (h : ∀ n : ℕ, f (n + 1)^4 * ((n : ℝ) + 2)^5 ≤ f n^4 * ((n : ℝ) + 1)^5) : Summable f := by
  have hbound : ∀ n : ℕ, f n^4 * ((n : ℝ) + 1)^5 ≤ f 0^4 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc f (n + 1)^4 * (((n + 1 : ℕ) : ℝ) + 1)^5 = f (n + 1)^4 * ((n : ℝ) + 2)^5 := by
            push_cast; ring
        _ ≤ f n^4 * ((n : ℝ) + 1)^5 := h n
        _ ≤ f 0^4 := ih
  have hle : ∀ n : ℕ, f n ≤ (f 0^4)^((4 : ℝ)⁻¹) * (((n : ℝ) + 1)^((5 : ℝ) / 4))⁻¹ := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 : f n^4 ≤ f 0^4 / ((n : ℝ) + 1)^5 := by
      rw [le_div_iff₀ (by positivity)]
      exact hbound n
    have h2 : f n = (f n^4)^((4 : ℝ)⁻¹) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hf n)]
      norm_num
    rw [h2]
    calc (f n^4)^((4 : ℝ)⁻¹) ≤ (f 0^4 / ((n : ℝ) + 1)^5)^((4 : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      _ = (f 0^4)^((4 : ℝ)⁻¹) * (((n : ℝ) + 1)^((5 : ℝ) / 4))⁻¹ := by
        rw [Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv,
          ← Real.rpow_natCast ((n : ℝ) + 1) 5, ← Real.rpow_mul hn.le]
        norm_num
  refine Summable.of_nonneg_of_le hf hle (Summable.mul_left _ ?_)
  have hs := (summable_nat_add_iff 1).mpr
    (Real.summable_nat_rpow_inv.mpr (show (1 : ℝ) < 5 / 4 by norm_num))
  simpa only [Nat.cast_add, Nat.cast_one] using hs

/-! ## Summability of `g` at the critical point -/

private theorem simpleBoundary_doubleFactorial_three_mul_add_five (k : ℕ) :
    (3 * k + 5).doubleFactorial =
      (3 * k + 5) * (3 * k + 3) * (3 * k + 1) * (3 * k - 1).doubleFactorial := by
  rcases k with _ | k
  · decide
  · rw [show 3 * (k + 1) + 5 = (3 * k + 2) + 2 + 2 + 2 by omega,
      show 3 * (k + 1) + 3 = (3 * k + 2) + 2 + 2 by omega,
      show 3 * (k + 1) + 1 = (3 * k + 2) + 2 by omega,
      show 3 * (k + 1) - 1 = 3 * k + 2 by omega,
      Nat.doubleFactorial_add_two, Nat.doubleFactorial_add_two, Nat.doubleFactorial_add_two]
    ring

/-- Two-step ratio of the coefficients of `g`. -/
private theorem innerVertexSeriesPowCoeff_one_add_two (k : ℕ) :
    ((k : ℤ) + 1) * ((k : ℤ) + 2) * ((k : ℤ) + 3) * innerVertexSeriesPowCoeff 1 (k + 2) =
      16 * (3 * (k : ℤ) + 1) * (3 * (k : ℤ) + 3) * (3 * (k : ℤ) + 5) * innerVertexSeriesPowCoeff 1 k := by
  have h0 := innerVertexSeriesPowCoeff_closed k 0
  have h2 := innerVertexSeriesPowCoeff_closed (k + 2) 0
  simp only [Nat.cast_zero, zero_add] at h0 h2
  rw [show 1 + (k + 2) = (k + 1) + 2 by omega, Nat.doubleFactorial_add_two,
    show 3 * (k + 2) - 1 = 3 * k + 5 by omega, simpleBoundary_doubleFactorial_three_mul_add_five,
    Nat.factorial_succ, Nat.factorial_succ] at h2
  rw [show 1 + k = k + 1 by omega] at h0
  have hpos : (0 : ℤ) < (k.factorial : ℤ) * ((k + 1).doubleFactorial : ℤ) := by
    have := Nat.factorial_pos k
    have := Nat.doubleFactorial_pos (k + 1)
    positivity
  apply mul_right_cancel₀ hpos.ne'
  push_cast at h0 h2 ⊢
  linear_combination h2 - 16 * (3 * (k : ℤ) + 1) * (3 * (k : ℤ) + 3) * (3 * (k : ℤ) + 5) * h0

private theorem simpleBoundary_poly_ratio (n e : ℕ) (he : e ≤ 1) :
    ((3 * ((2 * n + e : ℕ) : ℝ) + 1) * (3 * ((2 * n + e : ℕ) : ℝ) + 5))^4 * ((n : ℝ) + 2)^5 ≤
      (9 * (((2 * n + e : ℕ) : ℝ) + 2) * (((2 * n + e : ℕ) : ℝ) + 3))^4 * ((n : ℝ) + 1)^5 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he with rfl | rfl
  · push_cast
    apply sub_nonneg.mp
    ring_nf
    positivity
  · push_cast
    apply sub_nonneg.mp
    ring_nf
    positivity

/-- The coefficient series of `g` converges at the critical point. -/
private theorem simpleBoundary_summable_innerVertexSeries {r : ℝ} (hr : 0 < r) (hr2 : r^2 = 1 / 432) :
    Summable fun k : ℕ => (innerVertexSeriesPowCoeff 1 k : ℝ) * r^k := by
  let b : ℕ → ℝ := fun k => (innerVertexSeriesPowCoeff 1 k : ℝ) * r^k
  have hb0 (k : ℕ) : 0 ≤ b k := by
    have h1 : 0 < innerVertexSeriesPowCoeff 1 k := innerVertexSeriesPowCoeff_pos 0 k
    positivity
  have hrat (k : ℕ) : b (k + 2) * (9 * ((k : ℝ) + 2) * ((k : ℝ) + 3)) =
      b k * ((3 * (k : ℝ) + 1) * (3 * (k : ℝ) + 5)) := by
    have h := congrArg (Int.cast : ℤ → ℝ) (innerVertexSeriesPowCoeff_one_add_two k)
    push_cast at h
    have hk : (0 : ℝ) < 3 * ((k : ℝ) + 1) := by positivity
    apply mul_left_cancel₀ hk.ne'
    simp only [b, pow_add]
    linear_combination r^k * r^2 * 27 * h + 432 * (3 * (k : ℝ) + 1) * (3 * (k : ℝ) + 3) *
      (3 * (k : ℝ) + 5) * (innerVertexSeriesPowCoeff 1 k : ℝ) * r^k * hr2
  have hsub (e : ℕ) (he : e ≤ 1) : Summable fun n : ℕ => b (2 * n + e) := by
    apply simpleBoundary_summable_of_fourth_ratio (fun n => hb0 _)
    intro n
    set k := 2 * n + e with hk
    have hk2 : 2 * (n + 1) + e = k + 2 := by omega
    rw [hk2]
    have hD : (0 : ℝ) < 9 * ((k : ℝ) + 2) * ((k : ℝ) + 3) := by positivity
    have hpoly := simpleBoundary_poly_ratio n e he
    rw [← hk] at hpoly
    have key : b (k + 2)^4 * ((n : ℝ) + 2)^5 * (9 * ((k : ℝ) + 2) * ((k : ℝ) + 3))^4 ≤
        b k^4 * ((n : ℝ) + 1)^5 * (9 * ((k : ℝ) + 2) * ((k : ℝ) + 3))^4 := by
      calc b (k + 2)^4 * ((n : ℝ) + 2)^5 * (9 * ((k : ℝ) + 2) * ((k : ℝ) + 3))^4 =
            (b (k + 2) * (9 * ((k : ℝ) + 2) * ((k : ℝ) + 3)))^4 * ((n : ℝ) + 2)^5 := by ring
        _ = b k^4 * (((3 * (k : ℝ) + 1) * (3 * (k : ℝ) + 5))^4 * ((n : ℝ) + 2)^5) := by
            rw [hrat]; ring
        _ ≤ b k^4 * ((9 * ((k : ℝ) + 2) * ((k : ℝ) + 3))^4 * ((n : ℝ) + 1)^5) :=
            mul_le_mul_of_nonneg_left hpoly (by positivity)
        _ = _ := by ring
    exact le_of_mul_le_mul_right key (by positivity)
  exact Summable.even_add_odd (by simpa using hsub 0 (by norm_num)) (hsub 1 le_rfl)

/-! ## Evaluation of coefficient series -/

/-- The real terms `[t^j] f * r^j`. -/
private def seriesEvalTerm (r : ℝ) (f : ℤ⟦X⟧) (j : ℕ) : ℝ := ((coeff j f : ℤ) : ℝ) * r^j

private theorem seriesEvalTerm_mul {r a b : ℝ} {f h : ℤ⟦X⟧}
    (hf : HasSum (seriesEvalTerm r f) a) (hh : HasSum (seriesEvalTerm r h) b) :
    HasSum (seriesEvalTerm r (f * h)) (a * b) := by
  have hfn : Summable fun j => ‖seriesEvalTerm r f j‖ := summable_norm_iff.mpr hf.summable
  have hhn : Summable fun j => ‖seriesEvalTerm r h j‖ := summable_norm_iff.mpr hh.summable
  have hterm : seriesEvalTerm r (f * h) =
      fun n => ∑ kl ∈ antidiagonal n, seriesEvalTerm r f kl.1 * seriesEvalTerm r h kl.2 := by
    funext n
    simp only [seriesEvalTerm, coeff_mul, Int.cast_sum, Int.cast_mul, sum_mul]
    apply sum_congr rfl
    intro kl hkl
    rw [mem_antidiagonal] at hkl
    rw [← hkl, pow_add]
    ring
  rw [hterm]
  have hsum := summable_sum_mul_antidiagonal_of_summable_norm' hfn hf.summable hhn hh.summable
  convert hsum.hasSum using 1
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hfn hhn, hf.tsum_eq, hh.tsum_eq]

private theorem seriesEvalTerm_one (r : ℝ) : HasSum (seriesEvalTerm r 1) 1 := by
  have h : seriesEvalTerm r 1 = fun j => if j = 0 then 1 else 0 := by
    funext j
    by_cases hj : j = 0 <;> simp [seriesEvalTerm, coeff_one, hj]
  rw [h]
  exact hasSum_ite_eq 0 1

private theorem hasSum_seriesEvalTerm_innerVertexSeries_pow {r E : ℝ} (hE : HasSum (seriesEvalTerm r innerVertexSeries) E) (m : ℕ) :
    HasSum (seriesEvalTerm r (innerVertexSeries^m)) (E^m) := by
  induction m with
  | zero => simpa using seriesEvalTerm_one r
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact seriesEvalTerm_mul ih hE

private theorem seriesEvalTerm_X_mul {r a : ℝ} {f : ℤ⟦X⟧} (hf : HasSum (seriesEvalTerm r f) a) :
    HasSum (seriesEvalTerm r (X * f)) (r * a) := by
  rw [← hasSum_nat_add_iff' 1]
  have h0 : ∑ i ∈ range 1, seriesEvalTerm r (X * f) i = 0 := by simp [seriesEvalTerm]
  rw [h0, sub_zero]
  convert hf.mul_left r using 1
  funext n
  simp only [seriesEvalTerm, coeff_succ_X_mul, pow_succ]
  ring

private theorem seriesEvalTerm_sub {r a b : ℝ} {f h : ℤ⟦X⟧}
    (hf : HasSum (seriesEvalTerm r f) a) (hh : HasSum (seriesEvalTerm r h) b) :
    HasSum (seriesEvalTerm r (f - h)) (a - b) := by
  convert hf.sub hh using 1
  funext j
  simp [seriesEvalTerm, sub_mul]

private theorem seriesEvalTerm_add {r a b : ℝ} {f h : ℤ⟦X⟧}
    (hf : HasSum (seriesEvalTerm r f) a) (hh : HasSum (seriesEvalTerm r h) b) :
    HasSum (seriesEvalTerm r (f + h)) (a + b) := by
  convert hf.add hh using 1
  funext j
  simp [seriesEvalTerm, add_mul]

private theorem seriesEvalTerm_natCast_mul {r a : ℝ} {f : ℤ⟦X⟧} (c : ℕ)
    (hf : HasSum (seriesEvalTerm r f) a) : HasSum (seriesEvalTerm r ((c : ℤ⟦X⟧) * f)) (c * a) := by
  convert hf.mul_left (c : ℝ) using 1
  funext j
  simp [seriesEvalTerm, mul_assoc]

/-! ## The critical point -/

private theorem simpleBoundary_sqrt_432 : Real.sqrt 432 = 12 * Real.sqrt 3 := by
  calc Real.sqrt 432 = Real.sqrt (12^2 * 3) := by norm_num
    _ = Real.sqrt (12^2) * Real.sqrt 3 := Real.sqrt_mul (by positivity) _
    _ = 12 * Real.sqrt 3 := by rw [Real.sqrt_sq (by norm_num)]

private theorem simpleBoundary_sqrt_three_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private theorem simpleBoundary_sqrt_three_pos : 0 < Real.sqrt 3 := by positivity

private theorem simpleBoundary_r_mul : 12 * (1 / Real.sqrt 432) * Real.sqrt 3 = 1 := by
  rw [simpleBoundary_sqrt_432]
  have h := simpleBoundary_sqrt_three_pos.ne'
  field_simp

/-- At the critical point `1 / sqrt 432`, the series `g` sums to `sqrt 3`. -/
private theorem simpleBoundary_eval_innerVertexSeries :
    HasSum (seriesEvalTerm (1 / Real.sqrt 432) innerVertexSeries) (Real.sqrt 3) := by
  have hs := simpleBoundary_sqrt_three_pos
  have hs2 := simpleBoundary_sqrt_three_sq
  have h12 := simpleBoundary_r_mul
  have hrpos : 0 < 1 / Real.sqrt 432 := by positivity
  have hr2 : (1 / Real.sqrt 432)^2 = 1 / 432 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hsum : Summable (seriesEvalTerm (1 / Real.sqrt 432) innerVertexSeries) := by
    convert simpleBoundary_summable_innerVertexSeries hrpos hr2 using 2 with k
    simp [seriesEvalTerm, innerVertexSeriesPowCoeff]
  obtain ⟨E, hE⟩ := hsum
  have h2 := hasSum_seriesEvalTerm_innerVertexSeries_pow hE 2
  rw [simpleBoundary_innerVertexSeries_sq, mul_assoc] at h2
  have h3 := seriesEvalTerm_add (seriesEvalTerm_one (1 / Real.sqrt 432))
    (seriesEvalTerm_natCast_mul 8 (seriesEvalTerm_X_mul (hasSum_seriesEvalTerm_innerVertexSeries_pow hE 3)))
  push_cast at h3
  have hEq : E^2 = 1 + 8 * (1 / Real.sqrt 432 * E^3) := h2.unique h3
  have hE1 : 1 ≤ E := by
    have h0 : seriesEvalTerm (1 / Real.sqrt 432) innerVertexSeries 0 = 1 := by
      simp [seriesEvalTerm, coeff_zero_eq_constantCoeff_apply, simpleBoundary_constantCoeff_innerVertexSeries]
    rw [← h0]
    apply le_hasSum hE 0
    intro j _
    have h1 : 0 < innerVertexSeriesPowCoeff 1 j := innerVertexSeriesPowCoeff_pos 0 j
    simp only [innerVertexSeriesPowCoeff, pow_one] at h1
    simp only [seriesEvalTerm]
    positivity
  have hcube : (E - Real.sqrt 3)^2 * (2 * E + Real.sqrt 3) = 0 := by
    linear_combination (-3 * Real.sqrt 3) * hEq - 2 * E^3 * h12 + Real.sqrt 3 * hs2
  have hpos : 0 < 2 * E + Real.sqrt 3 := by linarith
  have hsq := (mul_eq_zero.mp hcube).resolve_right hpos.ne'
  have hEs : E = Real.sqrt 3 := by
    have := (pow_eq_zero_iff (n := 2) (by norm_num)).mp hsq
    linarith
  rw [hEs] at hE
  exact hE

/-! ## Boundary sums at the critical point -/

private theorem simpleBoundary_hasSum_coefficient_one :
    HasSum (fun j => (simpleBoundaryCoefficient j 1 : ℝ) * (1 / Real.sqrt 432)^j) (1 / 2 - Real.sqrt 3 / 4) := by
  have hs := simpleBoundary_sqrt_three_pos
  have hE := simpleBoundary_eval_innerVertexSeries
  have h := (seriesEvalTerm_add (seriesEvalTerm_sub (seriesEvalTerm_one (1 / Real.sqrt 432)) hE)
    (seriesEvalTerm_natCast_mul 6 (seriesEvalTerm_X_mul (hasSum_seriesEvalTerm_innerVertexSeries_pow hE 2)))).mul_left (1 / 2)
  have hW : 2 * boundarySeries 1 = (1 - innerVertexSeries) + ((6 : ℕ) : ℤ⟦X⟧) * (X * innerVertexSeries^2) := by
    rw [simpleBoundary_two_boundarySeries_one]
    push_cast
    ring
  convert h using 1
  · funext j
    have hj := congrArg (coeff j) hW
    rw [coeff_ofNat_mul] at hj
    simp only [seriesEvalTerm, simpleBoundaryCoefficient]
    rw [← hj]
    push_cast
    ring
  · rw [simpleBoundary_sqrt_432]
    push_cast
    field_simp
    ring

private theorem simpleBoundary_hasSum_coefficient_add_two (q : ℕ) :
    HasSum (fun j => (simpleBoundaryCoefficient j (q + 2) : ℝ) * (1 / Real.sqrt 432)^j)
      (3^(q + 2) * catalan q / (2 * Real.sqrt 3 * ((q : ℝ) + 2))) := by
  have hs := simpleBoundary_sqrt_three_pos
  have hs2 := simpleBoundary_sqrt_three_sq
  have h12 := simpleBoundary_r_mul
  have hE := simpleBoundary_eval_innerVertexSeries
  have h := seriesEvalTerm_sub (seriesEvalTerm_natCast_mul (catalan q) (hasSum_seriesEvalTerm_innerVertexSeries_pow hE (2 * q + 1)))
    (seriesEvalTerm_natCast_mul (catalan (q + 1)) (seriesEvalTerm_X_mul (hasSum_seriesEvalTerm_innerVertexSeries_pow hE (2 * q + 4))))
  have hW : boundarySeries (q + 2) = (catalan q : ℤ⟦X⟧) * innerVertexSeries^(2 * q + 1) -
      (catalan (q + 1) : ℤ⟦X⟧) * (X * innerVertexSeries^(2 * q + 4)) := by
    rw [boundarySeries_add_two, mul_assoc]
  rw [← hW] at h
  convert h using 1
  · funext j
    simp only [seriesEvalTerm, simpleBoundaryCoefficient]
  have hcR : (catalan (q + 1) : ℝ) * ((q : ℝ) + 2) = 2 * (2 * (q : ℝ) + 1) * catalan q := by
    exact_mod_cast simpleBoundary_catalan_succ_mul q
  have hp1 : Real.sqrt 3^(2 * q + 1) = 3^q * Real.sqrt 3 := by rw [pow_succ, pow_mul, hs2]
  have hp4 : Real.sqrt 3^(2 * q + 4) = 3^(q + 2) := by
    rw [show 2 * q + 4 = 2 * (q + 2) by ring, pow_mul, hs2]
  rw [hp1, hp4, div_eq_iff (by positivity)]
  linear_combination (-2) * 3^q * ((q : ℝ) + 2) * (catalan q : ℝ) * hs2 +
    2 * 3^(q + 2) * (1 / Real.sqrt 432) * Real.sqrt 3 * hcR +
    (2 * (q : ℝ) + 1) * (catalan q : ℝ) * 3^(q + 2) / 3 * h12

/-! ## The binomial series of `(1 - 12 y)^(3/2)` -/

private theorem simpleBoundary_ring_choose_succ (a : ℝ) (n : ℕ) :
    Ring.choose a (n + 1) * ((n : ℝ) + 1) = Ring.choose a n * (a - n) := by
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_succ_right,
    Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
    Polynomial.smeval_natCast, Nat.factorial_succ]
  simp only [smul_eq_mul, nsmul_eq_mul, pow_one, pow_zero, mul_one, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]
  have h1 : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

private theorem simpleBoundary_choose_three_halves (q : ℕ) :
    Ring.choose (3 / 2 : ℝ) (q + 2) * (-12)^(q + 2) * ((q : ℝ) + 2) =
      12 * 3^(q + 2) * catalan q := by
  induction q with
  | zero =>
    have h0 := simpleBoundary_ring_choose_succ (3 / 2 : ℝ) 0
    have h1 := simpleBoundary_ring_choose_succ (3 / 2 : ℝ) 1
    rw [Ring.choose_zero_right] at h0
    push_cast at h0 h1 ⊢
    simp only [catalan_zero, Nat.cast_one]
    linear_combination 144 * h1 + 72 * h0
  | succ q ih =>
    have h := simpleBoundary_ring_choose_succ (3 / 2 : ℝ) (q + 2)
    have hc : (catalan (q + 1) : ℝ) * ((q : ℝ) + 2) = 2 * (2 * (q : ℝ) + 1) * catalan q := by
      exact_mod_cast simpleBoundary_catalan_succ_mul q
    apply mul_right_cancel₀ (show (q : ℝ) + 2 ≠ 0 by positivity)
    rw [show q + 1 + 2 = q + 2 + 1 by omega]
    push_cast at h ⊢
    linear_combination (-12)^(q + 3) * ((q : ℝ) + 2) * h +
      (-12) * (3 / 2 - ((q : ℝ) + 2)) * ih - 12 * 3^(q + 3) * hc

private theorem simpleBoundary_hasSum_binomial {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n => Ring.choose (3 / 2 : ℝ) n * x^n) ((1 + x)^(3 / 2 : ℝ)) := by
  have hmem : x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right]
    exact ENNReal.ofReal_lt_one.mpr (by rwa [Real.norm_eq_abs])
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := (3 / 2 : ℝ))).hasSum hmem
  simp only [zero_add] at h
  convert h using 2 with n
  rw [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]

/-- Each critical boundary term, written against the binomial series. -/
private theorem simpleBoundary_Z_eq (p : ℕ) (y : ℝ) :
    (∑' j, (simpleBoundaryCoefficient j p : ℝ) * (1 / Real.sqrt 432)^j) * y^p =
      Ring.choose (3 / 2 : ℝ) p * (-12 * y)^p / (24 * Real.sqrt 3) +
        (if p = 0 then -1 / (24 * Real.sqrt 3) else if p = 1 then y / 2 else 0) := by
  have hs := simpleBoundary_sqrt_three_pos
  have hs2 := simpleBoundary_sqrt_three_sq
  rcases Nat.lt_or_ge p 2 with hp | hp
  · interval_cases p
    · simp [simpleBoundaryCoefficient_zero_right]
      ring
    · rw [simpleBoundary_hasSum_coefficient_one.tsum_eq]
      simp only [Ring.choose_one_right, one_ne_zero, ite_false, ite_true, pow_one]
      field_simp
      linear_combination (-48) * y * hs2
  · obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
    rw [(simpleBoundary_hasSum_coefficient_add_two q).tsum_eq, ite_eq_right (by omega), ite_eq_right (by omega),
      add_zero, mul_pow, ← mul_assoc]
    have hC : Ring.choose (3 / 2 : ℝ) (q + 2) * (-12)^(q + 2) =
        12 * 3^(q + 2) * catalan q / ((q : ℝ) + 2) := by
      rw [eq_div_iff (by positivity)]
      exact simpleBoundary_choose_three_halves q
    rw [hC]
    field_simp
    ring

private theorem simpleBoundary_hasSum_critical_lt {y : ℝ} (hy0 : 0 ≤ y) (hy : y < 1 / 12) :
    HasSum (fun p => (∑' j, (simpleBoundaryCoefficient j p : ℝ) * (1 / Real.sqrt 432)^j) * y^p)
      (y / 2 + ((1 - 12 * y)^(3 / 2 : ℝ) - 1) / (24 * Real.sqrt 3)) := by
  have hb := (simpleBoundary_hasSum_binomial (x := -12 * y)
    (by rw [abs_lt]; constructor <;> linarith)).div_const (24 * Real.sqrt 3)
  have hd : HasSum (fun p : ℕ => if p = 0 then -1 / (24 * Real.sqrt 3)
      else if p = 1 then y / 2 else 0) (-1 / (24 * Real.sqrt 3) + y / 2) := by
    convert (hasSum_ite_eq 0 (-1 / (24 * Real.sqrt 3))).add (hasSum_ite_eq 1 (y / 2)) using 1
    funext p
    rcases Nat.lt_or_ge p 2 with hp | hp
    · interval_cases p <;> simp
    · simp [show p ≠ 0 by omega, show p ≠ 1 by omega]
  convert hb.add hd using 1
  · funext p
    exact simpleBoundary_Z_eq p y
  · rw [show (1 : ℝ) + -12 * y = 1 - 12 * y by ring]
    ring

/-- Monotone passage to the endpoint of a nonnegative power series. -/
private theorem simpleBoundary_hasSum_endpoint {a : ℕ → ℝ} {F : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (ha : ∀ p, 0 ≤ a p) (hF : ∀ y, 0 ≤ y → y < R → HasSum (fun p => a p * y^p) (F y))
    (hcont : ContinuousWithinAt F (Set.Iio R) R) : HasSum (fun p => a p * R^p) (F R) := by
  have hev : ∀ᶠ y in 𝓝[<] R, 0 ≤ y ∧ y < R := by
    filter_upwards [Ioo_mem_nhdsLT hR] with y hy using ⟨hy.1.le, hy.2⟩
  have hFlim : Tendsto F (𝓝[<] R) (𝓝 (F R)) := hcont
  have hnn : ∀ p, 0 ≤ a p * R^p := fun p => mul_nonneg (ha p) (pow_nonneg hR.le p)
  have hpartial : ∀ N, ∑ p ∈ range N, a p * R^p ≤ F R := by
    intro N
    have hlim : Tendsto (fun y => ∑ p ∈ range N, a p * y^p) (𝓝[<] R)
        (𝓝 (∑ p ∈ range N, a p * R^p)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      exact (continuous_finsetSum _ fun p _ => continuous_const.mul (continuous_pow p)).tendsto R
    apply le_of_tendsto_of_tendsto hlim hFlim
    filter_upwards [hev] with y hy
    exact sum_le_hasSum (range N) (fun p _ => mul_nonneg (ha p) (pow_nonneg hy.1 p))
      (hF y hy.1 hy.2)
  have hsum : Summable fun p => a p * R^p := summable_of_sum_range_le hnn hpartial
  have hle : ∑' p, a p * R^p ≤ F R := Real.tsum_le_of_sum_range_le hnn hpartial
  have hge : F R ≤ ∑' p, a p * R^p := by
    apply le_of_tendsto hFlim
    filter_upwards [hev] with y hy
    rw [← (hF y hy.1 hy.2).tsum_eq]
    exact (hF y hy.1 hy.2).summable.tsum_le_tsum
      (fun p => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.1 hy.2.le p) (ha p)) hsum
  exact (le_antisymm hle hge) ▸ hsum.hasSum

/-- Krikun's critical generating function, in terms of the integer coefficients. -/
private theorem simpleBoundary_hasSum_critical {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1 / 12) :
    HasSum (fun p => (∑' j, (simpleBoundaryCoefficient j p : ℝ) * (1 / Real.sqrt 432)^j) * y^p)
      (y / 2 + ((1 - 12 * y)^(3 / 2 : ℝ) - 1) / (24 * Real.sqrt 3)) := by
  rcases hy.lt_or_eq with h | rfl
  · exact simpleBoundary_hasSum_critical_lt hy0 h
  · have hQ (j p : ℕ) : (0 : ℝ) ≤ (simpleBoundaryCoefficient j p : ℝ) := by
      rw [simpleBoundaryCoefficient_eq_formula]
      positivity
    have hcont : ContinuousWithinAt
        (fun y : ℝ => y / 2 + ((1 - 12 * y)^(3 / 2 : ℝ) - 1) / (24 * Real.sqrt 3))
        (Set.Iio (1 / 12)) (1 / 12) := by
      apply Continuous.continuousWithinAt
      have h1 : Continuous fun y : ℝ => (1 - 12 * y)^(3 / 2 : ℝ) :=
        (Real.continuous_rpow_const (by norm_num)).comp
          (continuous_const.sub (continuous_const.mul continuous_id))
      exact (continuous_id.div_const 2).add ((h1.sub continuous_const).div_const _)
    exact simpleBoundary_hasSum_endpoint (by norm_num)
      (fun p => tsum_nonneg fun j => mul_nonneg (hQ j p) (by positivity))
      (fun y hy0 hy => simpleBoundary_hasSum_critical_lt hy0 hy) hcont

end BGW.RandomMaps
