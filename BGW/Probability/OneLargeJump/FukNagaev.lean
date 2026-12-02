/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Non-asymptotic Fuk–Nagaev estimates

This file proves five results:
* `exp_sub_one_sub_le_sq_half_of_nonpos` bounds the negative exponential residual;
* `exp_le_bennett` is the pointwise divided-difference form of Bennett's inequality;
* `truncatedStep_mgf_le_bennett` integrates that inequality for shifted truncated variables;
* `pi_truncatedSum_ge_le` applies exponential Markov to a finite independent product;
* `fukNagaev_truncated_le` combines the preceding estimates at the optimizing parameter.

At cutoff `y`, the truncated first-moment convention is
`β = ∫ z, if (z : ℝ) ≤ y then (z : ℝ) else 0 ∂ν`. The shifted variable is `z + 1` below the
cutoff and `1` above it. The core's envelope `V` bounds the truncated integral of `(z + 1)²`,
plus `1` for the above-cutoff branch, plus `(β + 1)²`. Its support premise is `ν {z < -1} = 0`.

-/

@[expose] public section

namespace BGW.Probability.OneLargeJump

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable section

private theorem exp_residual_eq_tsum (x : ℝ) :
    Real.exp x - 1 - x = ∑' n : ℕ, x ^ (n + 2) / (n + 2).factorial := by
  have h := (NormedSpace.expSeries_div_summable x).sum_add_tsum_nat_add 2
  have hexp : Real.exp x = ∑' n : ℕ, x ^ n / n.factorial := by
    rw [Real.exp_eq_exp_ℝ]
    exact congrFun NormedSpace.exp_eq_tsum_div x
  rw [← h] at hexp
  simp [Finset.sum_range_succ] at hexp
  linarith

private theorem exp_residual_le_of_nonneg {x c : ℝ} (hx : 0 ≤ x) (hxc : x ≤ c)
    (hc : 0 < c) :
    Real.exp x - 1 - x ≤ x ^ 2 / c ^ 2 * (Real.exp c - 1 - c) := by
  have hxc0 : 0 ≤ c := hc.le
  have hterm (n : ℕ) :
      x ^ (n + 2) / (n + 2).factorial ≤
        x ^ 2 / c ^ 2 * (c ^ (n + 2) / (n + 2).factorial) := by
    have hpow : x ^ n ≤ c ^ n := pow_le_pow_left₀ hx hxc n
    have hfact : 0 < ((n + 2).factorial : ℝ) := by positivity
    rw [div_le_iff₀ hfact]
    calc
      x ^ (n + 2) = x ^ 2 * x ^ n := by ring
      _ ≤ x ^ 2 * c ^ n := mul_le_mul_of_nonneg_left hpow (sq_nonneg x)
      _ = x ^ 2 / c ^ 2 * (c ^ (n + 2) / (n + 2).factorial) *
          (n + 2).factorial := by
        field_simp [hc.ne']
        ring
  have hsummable : Summable fun n : ℕ =>
      x ^ 2 / c ^ 2 * (c ^ (n + 2) / (n + 2).factorial) :=
    ((NormedSpace.expSeries_div_summable c).comp_injective (add_left_injective 2)).mul_left _
  rw [exp_residual_eq_tsum, exp_residual_eq_tsum]
  calc
    (∑' n : ℕ, x ^ (n + 2) / (n + 2).factorial) ≤
        ∑' n : ℕ, x ^ 2 / c ^ 2 * (c ^ (n + 2) / (n + 2).factorial) :=
      Summable.tsum_le_tsum hterm
        ((NormedSpace.expSeries_div_summable x).comp_injective (add_left_injective 2)) hsummable
    _ = x ^ 2 / c ^ 2 * ∑' n : ℕ, c ^ (n + 2) / (n + 2).factorial := tsum_mul_left

/-- For `w ≤ 0`, the negative exponential residual is bounded by `w²/2`. -/
theorem exp_sub_one_sub_le_sq_half_of_nonpos {w : ℝ} (hw : w ≤ 0) :
    Real.exp w - 1 - w ≤ w ^ 2 / 2 := by
  have hw0 : 0 ≤ -w := neg_nonneg.mpr hw
  have hA : 0 ≤ 1 + w + w ^ 2 / 2 := by nlinarith [sq_nonneg (w + 1)]
  have hexp : 1 - w + w ^ 2 / 2 ≤ Real.exp (-w) := by
    simpa only [neg_sq, sub_eq_add_neg] using
      Real.quadratic_le_exp_of_nonneg (x := -w) hw0
  have hmul : 1 ≤ (1 + w + w ^ 2 / 2) * Real.exp (-w) := by
    calc
      1 ≤ (1 + w + w ^ 2 / 2) * (1 - w + w ^ 2 / 2) := by
        nlinarith [sq_nonneg (w ^ 2)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp hA
  have hmul' := mul_le_mul_of_nonneg_left hmul (Real.exp_pos w).le
  have hid : Real.exp w * Real.exp (-w) = 1 := by rw [← Real.exp_add]; simp
  have hwexp : Real.exp w ≤ 1 + w + w ^ 2 / 2 := by
    calc
      Real.exp w = Real.exp w * 1 := by ring
      _ ≤ Real.exp w * ((1 + w + w ^ 2 / 2) * Real.exp (-w)) := hmul'
      _ = (1 + w + w ^ 2 / 2) * (Real.exp w * Real.exp (-w)) := by ring
      _ = 1 + w + w ^ 2 / 2 := by rw [hid, mul_one]
  linarith

/-- Bennett's pointwise divided-difference inequality. -/
theorem exp_le_bennett {t B w : ℝ} (ht : 0 ≤ t) (hB : 0 < B) (hw : w ≤ B) :
    Real.exp (t * w) ≤
      1 + t * w + w ^ 2 * ((Real.exp (t * B) - 1 - t * B) / B ^ 2) := by
  have hres : 0 ≤ Real.exp (t * B) - 1 - t * B := by
    linarith [Real.add_one_le_exp (t * B)]
  rcases le_or_gt w 0 with hw0 | hw0
  · have htw : t * w ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht hw0
    have hlow := exp_sub_one_sub_le_sq_half_of_nonpos htw
    have hquad : (t * B) ^ 2 / 2 ≤ Real.exp (t * B) - 1 - t * B := by
      have := Real.quadratic_le_exp_of_nonneg (mul_nonneg ht hB.le)
      linarith
    have hratio : t ^ 2 / 2 ≤ (Real.exp (t * B) - 1 - t * B) / B ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hB)]
      nlinarith
    have hsquare := mul_le_mul_of_nonneg_left hratio (sq_nonneg w)
    have hsquare' : (t * w) ^ 2 / 2 ≤
        w ^ 2 * ((Real.exp (t * B) - 1 - t * B) / B ^ 2) := by
      calc
        (t * w) ^ 2 / 2 = w ^ 2 * (t ^ 2 / 2) := by ring
        _ ≤ _ := hsquare
    linarith
  · rcases ht.eq_or_lt with rfl | ht0
    · simp
    · have hx : 0 ≤ t * w := (mul_pos ht0 hw0).le
      have hxc : t * w ≤ t * B := mul_le_mul_of_nonneg_left hw ht
      have hc : 0 < t * B := mul_pos ht0 hB
      have h := exp_residual_le_of_nonneg hx hxc hc
      have heq : (t * w) ^ 2 / (t * B) ^ 2 = w ^ 2 / B ^ 2 := by
        field_simp [ht0.ne', hB.ne']
      rw [heq] at h
      have heq' : w ^ 2 / B ^ 2 * (Real.exp (t * B) - 1 - t * B) =
          w ^ 2 * ((Real.exp (t * B) - 1 - t * B) / B ^ 2) := by ring
      rw [heq'] at h
      linarith


/-- Bennett's MGF bound at `q = β + 1`, where `β` is the exact truncated integral and
`B = y + 1`. The integrand is the shifted truncated variable, including its value `1` above the
cutoff. The second-moment integral is the truncated one; the `+ 1` accounts for the branch above
the cutoff. -/
theorem truncatedStep_mgf_le_bennett
    (ν : Measure ℤ) [IsProbabilityMeasure ν] (hν : ν {z | z < -1} = 0)
    (y β t : ℝ) (hy : 1 ≤ y)
    (hβ : β = ∫ z, if (z : ℝ) ≤ y then (z : ℝ) else 0 ∂ν) (ht : 0 ≤ t) :
    (∫ z, if (z : ℝ) ≤ y then Real.exp (t * (((z : ℝ) + 1) - (β + 1)))
        else Real.exp (t * (1 - (β + 1))) ∂ν) ≤
      1 + ((Real.exp (t * (y + 1)) - 1 - t * (y + 1)) / (y + 1) ^ 2) *
        ((∫ z, if (z : ℝ) ≤ y then ((z : ℝ) + 1) ^ 2 else 0 ∂ν) +
          1 + (β + 1) ^ 2) := by
  let T : ℤ → ℝ := fun z => if (z : ℝ) ≤ y then (z : ℝ) else 0
  let W : ℤ → ℝ := fun z => if (z : ℝ) ≤ y then (z : ℝ) + 1 else 1
  let M : ℤ → ℝ := fun z => if (z : ℝ) ≤ y then ((z : ℝ) + 1) ^ 2 else 0
  let q : ℝ := β + 1
  let B : ℝ := y + 1
  let A : ℝ := (Real.exp (t * B) - 1 - t * B) / B ^ 2
  let F : ℤ → ℝ := fun z => if (z : ℝ) ≤ y then
    Real.exp (t * (((z : ℝ) + 1) - (β + 1))) else Real.exp (t * (1 - (β + 1)))
  let G : ℤ → ℝ := fun z => 1 + t * (W z - q) + A * (M z + 1 + q ^ 2)
  have hFeq (z : ℤ) : F z = Real.exp (t * (W z - q)) := by
    dsimp [F, W, q]
    split_ifs <;> rfl
  change (∫ z, F z ∂ν) ≤ 1 + A * ((∫ z, M z ∂ν) + 1 + q ^ 2)
  have hB : 0 < B := by dsimp [B]; linarith
  have hae : ∀ᵐ (z : ℤ) ∂ν, -1 ≤ (z : ℝ) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hν] with z hz
    change ¬z < -1 at hz
    exact_mod_cast le_of_not_gt hz
  have hWbounds (z : ℤ) (hz : -1 ≤ (z : ℝ)) : 0 ≤ W z ∧ W z ≤ B := by
    dsimp [W, B]
    split_ifs with h
    · constructor <;> linarith
    · constructor <;> linarith
  have hTbounds (z : ℤ) (hz : -1 ≤ (z : ℝ)) : -1 ≤ T z ∧ T z ≤ y := by
    dsimp [T]
    split_ifs with h
    · constructor <;> linarith
    · constructor <;> linarith
  have hWsq (z : ℤ) (hz : -1 ≤ (z : ℝ)) : W z ^ 2 ≤ M z + 1 := by
    dsimp [W, M]
    split_ifs with h
    · simp
    · simp
  have hTint : Integrable T ν := by
    apply Integrable.of_bound (by fun_prop) y
    filter_upwards [hae] with z hz
    obtain ⟨hlo, hhi⟩ := hTbounds z hz
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hWint : Integrable W ν := by
    apply Integrable.of_bound (by fun_prop) B
    filter_upwards [hae] with z hz
    obtain ⟨hlo, hhi⟩ := hWbounds z hz
    rw [Real.norm_eq_abs, abs_of_nonneg hlo]
    exact hhi
  have hMint : Integrable M ν := by
    apply Integrable.of_bound (by fun_prop) (B ^ 2)
    filter_upwards [hae] with z hz
    obtain ⟨hlo, hhi⟩ := hWbounds z hz
    have hM0 : 0 ≤ M z := by dsimp [M]; split_ifs <;> positivity
    have hMW : M z ≤ W z ^ 2 := by dsimp [M, W]; split_ifs <;> simp
    rw [Real.norm_eq_abs, abs_of_nonneg hM0]
    exact hMW.trans ((sq_le_sq₀ hlo (hlo.trans hhi)).2 hhi)
  have hβlow : -1 ≤ β := by
    rw [hβ]
    change -1 ≤ ∫ z, T z ∂ν
    have h := integral_mono_ae (integrable_const (-1 : ℝ)) hTint
      (hae.mono fun z hz => (hTbounds z hz).1)
    simpa using h
  have hβhigh : β ≤ y := by
    rw [hβ]
    change (∫ z, T z ∂ν) ≤ y
    have h := integral_mono_ae hTint (integrable_const y)
      (hae.mono fun z hz => (hTbounds z hz).2)
    simpa using h
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hqB : q ≤ B := by dsimp [q, B]; linarith
  have hFint : Integrable F ν := by
    apply Integrable.of_bound (by fun_prop) (Real.exp (t * B))
    filter_upwards [hae] with z hz
    obtain ⟨hlo, hhi⟩ := hWbounds z hz
    rw [hFeq, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ ht
    linarith
  have hmean : (∫ z, W z ∂ν) = q := by
    have hpoint : W = fun z => T z + 1 := by
      funext z
      dsimp [W, T]
      split_ifs <;> simp
    rw [hpoint, integral_add hTint (integrable_const 1)]
    have hT : (∫ z, T z ∂ν) = β := by simpa [T] using hβ.symm
    simp [hT, q]
  have hA : 0 ≤ A := by
    apply div_nonneg _ (sq_nonneg B)
    linarith [Real.add_one_le_exp (t * B)]
  have hGint : Integrable G ν := by
    dsimp [G]
    exact ((integrable_const 1).add
      ((hWint.sub (integrable_const q)).const_mul t)).add
      (((hMint.add (integrable_const 1)).add (integrable_const (q ^ 2))).const_mul A)
  calc
    (∫ z, F z ∂ν) ≤ ∫ z, G z ∂ν := by
      apply integral_mono_ae hFint hGint
      filter_upwards [hae] with z hz
      obtain ⟨hlo, hhi⟩ := hWbounds z hz
      have hb := exp_le_bennett (w := W z - q) ht hB (by linarith)
      have hsquare : (W z - q) ^ 2 ≤ M z + 1 + q ^ 2 := by
        have := hWsq z hz
        nlinarith [mul_nonneg hq0 hlo]
      have hmul := mul_le_mul_of_nonneg_right hsquare hA
      rw [hFeq]
      dsimp [G]
      dsimp [A] at hmul ⊢
      linarith
    _ = 1 + A * ((∫ z, M z ∂ν) + 1 + q ^ 2) := by
      calc
        (∫ z, G z ∂ν) = ∫ z, (1 - t * q + A * (1 + q ^ 2)) +
            t * W z + A * M z ∂ν := by
          apply integral_congr_ae
          filter_upwards [] with z
          dsimp [G]
          ring
        _ = _ := by
          have hc : Integrable (fun _ : ℤ => 1 - t * q + A * (1 + q ^ 2)) ν :=
            integrable_const _
          have htW : Integrable (fun z => t * W z) ν := hWint.const_mul t
          have hAM : Integrable (fun z => A * M z) ν := hMint.const_mul A
          have hadd1 := integral_add (hc.add htW) hAM
          have hadd2 := integral_add hc htW
          have hadd1' : (∫ z, 1 - t * q + A * (1 + q ^ 2) + t * W z + A * M z ∂ν) =
              (∫ z, 1 - t * q + A * (1 + q ^ 2) + t * W z ∂ν) +
                ∫ z, A * M z ∂ν := by
            simpa only [Pi.add_apply] using hadd1
          rw [hadd1', hadd2, integral_const_mul, integral_const_mul, hmean, integral_const]
          simp only [probReal_univ, one_smul]
          ring


/-- For `t ≥ 0`, exponential Markov bounds the probability that the sum of `j` independent
integer variables, centred by `j * β`, is at least `s` while every coordinate is at most `y`.
The bound is `exp (-t * s)` times the `j`-th power of the shifted truncated MGF. -/
theorem pi_truncatedSum_ge_le
    (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (y β s t : ℝ) (j : ℕ) (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin j => ν).real
        {x | s ≤ (∑ i, (x i : ℝ)) - (j : ℝ) * β ∧ ∀ i, (x i : ℝ) ≤ y} ≤
      Real.exp (-t * s) *
        (∫ z, if (z : ℝ) ≤ y then Real.exp (t * (((z : ℝ) + 1) - (β + 1)))
          else Real.exp (t * (1 - (β + 1))) ∂ν) ^ j := by
  let μ : Measure (Fin j → ℤ) := Measure.pi fun _ => ν
  let E : Set (Fin j → ℤ) :=
    {x | s ≤ (∑ i, (x i : ℝ)) - (j : ℝ) * β ∧ ∀ i, (x i : ℝ) ≤ y}
  let F : ℤ → ℝ := fun z => if (z : ℝ) ≤ y then
    Real.exp (t * (((z : ℝ) + 1) - (β + 1))) else Real.exp (t * (1 - (β + 1)))
  let P : (Fin j → ℤ) → ℝ := fun x => ∏ i, F (x i)
  change μ.real E ≤ Real.exp (-t * s) * (∫ z, F z ∂ν) ^ j
  have hFint : Integrable F ν := by
    apply Integrable.of_bound (by fun_prop) (Real.exp (t * (max y 0 - β)))
    filter_upwards [] with z
    dsimp [F]
    split_ifs with hz
    · rw [abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ ht
      linarith [le_max_left y 0]
    · rw [abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ ht
      linarith [le_max_right y 0]
  have hPint : Integrable P μ := by
    exact Integrable.fintype_prod (fun _ => hFint)
  rw [← integral_indicator_one (MeasurableSet.of_discrete (s := E))]
  calc
    (∫ x, E.indicator 1 x ∂μ) ≤ ∫ x, Real.exp (-t * s) * P x ∂μ := by
      apply integral_mono_of_nonneg
      · filter_upwards [] with x
        exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
      · exact hPint.const_mul (Real.exp (-t * s))
      · filter_upwards [] with x
        by_cases hx : x ∈ E
        · rw [Set.indicator_of_mem hx]
          have hx1 : s ≤ (∑ i, (x i : ℝ)) - (j : ℝ) * β := hx.1
          have hx2 : ∀ i, (x i : ℝ) ≤ y := hx.2
          have hprod : P x = Real.exp (∑ i, t * ((x i : ℝ) - β)) := by
            dsimp [P]
            rw [Real.exp_sum]
            apply Finset.prod_congr rfl
            intro i hi
            dsimp [F]
            simp only [hx2 i, ↓reduceIte]
            congr 2
            ring
          rw [hprod, ← Real.exp_add]
          have hid : -t * s + ∑ i, t * ((x i : ℝ) - β) =
              t * ((∑ i, (x i : ℝ)) - (j : ℝ) * β - s) := by
            simp_rw [mul_sub]
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
          rw [hid]
          simpa using Real.exp_le_exp.mpr (mul_nonneg ht (sub_nonneg.mpr hx1))
        · rw [Set.indicator_of_notMem hx]
          have hP : 0 ≤ P x := by dsimp [P, F]; positivity
          positivity
    _ = Real.exp (-t * s) * (∫ z, F z ∂ν) ^ j := by
      rw [integral_const_mul]
      dsimp [P, μ]
      rw [integral_fintype_prod_eq_pow, Fintype.card_fin]


/-- If `ν {z < -1} = 0`, `β` is the integral of `z` truncated at `y`, and the truncated
second-moment expression plus `1 + (β + 1)²` is at most `V`, then the probability that the
`j`-fold sum centred by `j * β` is at least `s`, with all coordinates at most `y`, is at most
`exp (s / (y + 1)) * (1 + s * (y + 1) / (m * V)) ^ (-(s / (y + 1)))`. -/
theorem fukNagaev_truncated_le
    (ν : Measure ℤ) [IsProbabilityMeasure ν] (hν : ν {z | z < -1} = 0)
    (y s V β : ℝ) (m j : ℕ) (hy : 1 ≤ y) (hs : 0 < s) (hm : 1 ≤ m) (hjm : j ≤ m)
    (hV : 0 < V)
    (hβ : β = ∫ z, if (z : ℝ) ≤ y then (z : ℝ) else 0 ∂ν)
    (hVmoment : (∫ z, if (z : ℝ) ≤ y then ((z : ℝ) + 1) ^ 2 else 0 ∂ν) +
        1 + (β + 1) ^ 2 ≤ V) :
    (Measure.pi fun _ : Fin j => ν).real
        {x | s ≤ (∑ i, (x i : ℝ)) - (j : ℝ) * β ∧ ∀ i, (x i : ℝ) ≤ y} ≤
      Real.exp (s / (y + 1)) *
        (1 + s * (y + 1) / ((m : ℝ) * V)) ^ (-(s / (y + 1))) := by
  let B : ℝ := y + 1
  let R : ℝ := s * B / ((m : ℝ) * V)
  let t : ℝ := Real.log (1 + R) / B
  let I : ℝ := ∫ z, if (z : ℝ) ≤ y then Real.exp (t * (((z : ℝ) + 1) - (β + 1)))
    else Real.exp (t * (1 - (β + 1))) ∂ν
  let A : ℝ := (Real.exp (t * B) - 1 - t * B) / B ^ 2
  let M : ℝ := (∫ z, if (z : ℝ) ≤ y then ((z : ℝ) + 1) ^ 2 else 0 ∂ν) +
    1 + (β + 1) ^ 2
  have hB : 0 < B := by dsimp [B]; linarith
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hm)
  have hR : 0 < R := by dsimp [R]; positivity
  have hlog : 0 ≤ Real.log (1 + R) := Real.log_nonneg (by linarith)
  have ht : 0 ≤ t := div_nonneg hlog hB.le
  have hA : 0 ≤ A := by
    apply div_nonneg _ (sq_nonneg B)
    linarith [Real.add_one_le_exp (t * B)]
  have hI : 0 ≤ I := by
    apply integral_nonneg
    intro z
    dsimp [I]
    split_ifs <;> positivity
  have hbase : I ≤ 1 + A * V := by
    have h := truncatedStep_mgf_le_bennett ν hν y β t hy hβ ht
    change I ≤ 1 + A * M at h
    have hmul := mul_le_mul_of_nonneg_left hVmoment hA
    change M ≤ V at hVmoment
    linarith
  have htB : t * B = Real.log (1 + R) := by dsimp [t]; field_simp [hB.ne']
  have hres : Real.exp (t * B) - 1 - t * B ≤ R := by
    rw [htB, Real.exp_log (by linarith : 0 < 1 + R)]
    linarith
  have hAle : A ≤ R / B ^ 2 := by
    exact div_le_div_of_nonneg_right hres (sq_nonneg B)
  have hjcast : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hjm
  have hjexp : (j : ℝ) * R * V / B ^ 2 ≤ s / B := by
    calc
      (j : ℝ) * R * V / B ^ 2 = (j : ℝ) * (R * V / B ^ 2) := by ring
      _ ≤ (m : ℝ) * (R * V / B ^ 2) := by
        apply mul_le_mul_of_nonneg_right hjcast
        positivity
      _ = s / B := by
        dsimp [R]
        field_simp [hB.ne', hm0.ne', hV.ne']
  have hneg : Real.exp (-t * s) = (1 + R) ^ (-(s / B)) := by
    rw [Real.rpow_def_of_pos (by linarith : 0 < 1 + R)]
    congr 1
    dsimp [t]
    ring
  calc
    (Measure.pi fun _ : Fin j => ν).real
        {x | s ≤ (∑ i, (x i : ℝ)) - (j : ℝ) * β ∧ ∀ i, (x i : ℝ) ≤ y} ≤
        Real.exp (-t * s) * I ^ j := pi_truncatedSum_ge_le ν y β s t j ht
    _ ≤ Real.exp (-t * s) * (1 + A * V) ^ j := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      exact pow_le_pow_left₀ hI hbase j
    _ ≤ Real.exp (-t * s) * (Real.exp (A * V)) ^ j := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      apply pow_le_pow_left₀ (by positivity) _ j
      linarith [Real.add_one_le_exp (A * V)]
    _ = Real.exp (-t * s) * Real.exp ((j : ℝ) * (A * V)) := by
      rw [← Real.exp_nat_mul]
    _ ≤ Real.exp (-t * s) * Real.exp ((j : ℝ) * R * V / B ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      apply Real.exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonneg_left hAle
        (mul_nonneg (Nat.cast_nonneg j) hV.le)
      calc
        (j : ℝ) * (A * V) = (j : ℝ) * V * A := by ring
        _ ≤ (j : ℝ) * V * (R / B ^ 2) := hmul
        _ = (j : ℝ) * R * V / B ^ 2 := by ring
    _ ≤ Real.exp (-t * s) * Real.exp (s / B) := by
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hjexp) (Real.exp_nonneg _)
    _ = Real.exp (s / (y + 1)) *
        (1 + s * (y + 1) / ((m : ℝ) * V)) ^ (-(s / (y + 1))) := by
      change Real.exp (-t * s) * Real.exp (s / B) =
        Real.exp (s / B) * (1 + R) ^ (-(s / B))
      rw [hneg, mul_comm]

end

end BGW.Probability.OneLargeJump
