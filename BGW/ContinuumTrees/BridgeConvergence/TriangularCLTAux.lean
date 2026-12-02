/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.RealWalk
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Characteristic functions of centered triangular arrays

A third-moment Taylor bound and logarithmic asymptotics give the scalar triangular central limit
theorem in a form suitable for the increments of rescaled random walks.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Complex
open scoped Topology ENNReal NNReal BigOperators

namespace BGW.Probability.BridgeConvergence

open BGW.Probability.RealWalk

/-- Centered triangular rows with a uniform third absolute moment. -/
def TriangularThirdMomentBound (ν : ℕ → ProbabilityMeasure ℝ) (M : ℝ) : Prop :=
  ∀ n, MemLp id 3 (ν n : Measure ℝ) ∧
    (∫ x, x ∂(ν n : Measure ℝ)) = 0 ∧ (∫ x, |x| ^ 3 ∂(ν n : Measure ℝ)) ≤ M

private lemma norm_exp_secondTaylor_le (u : ℝ) :
    ‖Complex.exp (u * Complex.I) -
      (1 + u * Complex.I + (u * Complex.I) ^ 2 / 2)‖ ≤ 4 * |u| ^ 3 := by
  by_cases hu : |u| ≤ 1
  · have h := Complex.exp_bound (x := u * Complex.I) (by simpa using hu)
      (n := 3) (by decide)
    calc
      _ = ‖Complex.exp (u * Complex.I) -
          ∑ m ∈ Finset.range 3, (u * Complex.I) ^ m / m.factorial‖ := by
        congr 2
        norm_num [Finset.sum_range_succ]
      _ ≤ ‖u * Complex.I‖ ^ 3 * ((4 : ℝ) * (6 * 3 : ℝ)⁻¹) := h
      _ = (2 / 9 : ℝ) * |u| ^ 3 := by
        simp
        ring
      _ ≤ 4 * |u| ^ 3 := by nlinarith [pow_nonneg (abs_nonneg u) 3]
  · have hu' : 1 < |u| := lt_of_not_ge hu
    have hexp : ‖Complex.exp (u * Complex.I)‖ = 1 := by simp [Complex.norm_exp]
    have htri := norm_sub_le (Complex.exp (u * Complex.I))
      (1 + u * Complex.I + (u * Complex.I) ^ 2 / 2)
    have hpoly : ‖1 + u * Complex.I + (u * Complex.I) ^ 2 / 2‖ ≤
        1 + |u| + |u| ^ 2 / 2 := by
      calc
        _ ≤ ‖1 + u * Complex.I‖ + ‖(u * Complex.I) ^ 2 / 2‖ := norm_add_le _ _
        _ ≤ (1 + |u|) + |u| ^ 2 / 2 := by
          apply add_le_add
          · calc
              _ ≤ ‖(1 : ℂ)‖ + ‖u * Complex.I‖ := norm_add_le _ _
              _ = 1 + |u| := by simp
          · simp
    have hcube : |u| ^ 2 ≤ |u| ^ 3 := by
      have hnonneg : 0 ≤ |u| ^ 2 * (|u| - 1) := mul_nonneg (sq_nonneg _) (by linarith)
      nlinarith
    rw [hexp] at htri
    nlinarith

private lemma integral_charFun_sub_secondTaylor_le {ν : ProbabilityMeasure ℝ}
    (hmem : MemLp id 3 (ν : Measure ℝ))
    (hmean : ∫ x : ℝ, x ∂(ν : Measure ℝ) = 0) (t : ℝ) :
    ‖charFun (ν : Measure ℝ) t -
      (1 - ((∫ x, x ^ 2 ∂ν : ℝ) : ℂ) * t ^ 2 / 2)‖ ≤
      4 * |t| ^ 3 * ∫ x : ℝ, |x| ^ 3 ∂(ν : Measure ℝ) := by
  let A : ℂ := t * Complex.I
  have hmem1 : MemLp id 1 (ν : Measure ℝ) := hmem.mono_exponent (by norm_num)
  have hmem2 : MemLp id 2 (ν : Measure ℝ) := hmem.mono_exponent (by norm_num)
  have hint1 : Integrable (fun x : ℝ => x) ν := hmem1.integrable (by norm_num)
  have hint2 : Integrable (fun x : ℝ => x ^ 2) ν := by
    simpa only [id_eq, Real.norm_eq_abs, sq_abs] using hmem2.integrable_norm_pow'
  have hint3 : Integrable (fun x : ℝ => |x| ^ 3) ν := by
    simpa using hmem.integrable_norm_pow'
  have hexp : Integrable (fun x : ℝ => Complex.exp (A * x)) ν := by
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards [] with x
    simp [Complex.norm_exp, A]
  have hlin : Integrable (fun x : ℝ => A * x) ν := hint1.ofReal.const_mul A
  have hquad : Integrable (fun x : ℝ => (A * x) ^ 2 / 2) ν := by
    convert hint2.ofReal.const_mul (A ^ 2 / 2) using 1
    funext x
    simp only [mul_pow, div_eq_mul_inv]
    norm_cast
    exact mul_right_comm _ _ _
  have hpoly : Integrable (fun x : ℝ => 1 + A * x + (A * x) ^ 2 / 2) ν :=
    (integrable_const 1).add hlin |>.add hquad
  have heval : (∫ x : ℝ, (1 + A * x + (A * x) ^ 2 / 2) ∂ν) =
      1 - ((∫ x, x ^ 2 ∂ν : ℝ) : ℂ) * t ^ 2 / 2 := by
    have hlinEval : (∫ x : ℝ, A * x ∂ν) = 0 := by
      rw [integral_const_mul]
      change A * (∫ x : ℝ, (x : ℂ) ∂ν) = 0
      have hi := integral_ofReal (𝕜 := ℂ) (μ := (ν : Measure ℝ)) (f := id)
      simp only [id_eq] at hi
      calc
        A * ∫ x : ℝ, (x : ℂ) ∂ν = A * ((∫ x, x ∂ν : ℝ) : ℂ) :=
          congrArg (A * ·) hi
        _ = 0 := by rw [hmean]; simp
    have hquadEval : (∫ x : ℝ, (A * x) ^ 2 / 2 ∂ν) =
        -((∫ x, x ^ 2 ∂ν : ℝ) : ℂ) * t ^ 2 / 2 := by
      rw [show (fun x : ℝ => (A * x) ^ 2 / 2) =
          fun x : ℝ => (A ^ 2 / 2) * ((x ^ 2 : ℝ) : ℂ) by
            funext x
            simp only [mul_pow, div_eq_mul_inv]
            norm_cast
            ring,
        integral_const_mul]
      change (A ^ 2 / 2) * (∫ x : ℝ, ((x ^ 2 : ℝ) : ℂ) ∂ν) = _
      have hi := integral_ofReal (𝕜 := ℂ) (μ := (ν : Measure ℝ))
        (f := fun x : ℝ => x ^ 2)
      calc
        (A ^ 2 / 2) * ∫ x : ℝ, ((x ^ 2 : ℝ) : ℂ) ∂ν =
            (A ^ 2 / 2) * ((∫ x, x ^ 2 ∂ν : ℝ) : ℂ) := congrArg ((A ^ 2 / 2) * ·) hi
        _ = _ := by dsimp [A]; rw [mul_pow, Complex.I_sq]; ring
    calc
      (∫ x : ℝ, (1 + A * x + (A * x) ^ 2 / 2) ∂ν) =
          (∫ x : ℝ, (1 + A * x) ∂ν) + ∫ x : ℝ, (A * x) ^ 2 / 2 ∂ν :=
        integral_add ((integrable_const 1).add hlin) hquad
      _ = ((∫ _x : ℝ, (1 : ℂ) ∂ν) + ∫ x : ℝ, A * x ∂ν) +
          ∫ x : ℝ, (A * x) ^ 2 / 2 ∂ν := by rw [integral_add (integrable_const 1) hlin]
      _ = 1 - ((∫ x, x ^ 2 ∂ν : ℝ) : ℂ) * t ^ 2 / 2 := by
        rw [hlinEval, hquadEval, integral_const]
        simp [measureReal_def]
        ring
  calc
    ‖charFun (ν : Measure ℝ) t -
        (1 - ((∫ x, x ^ 2 ∂ν : ℝ) : ℂ) * t ^ 2 / 2)‖ =
        ‖∫ x : ℝ, (Complex.exp (A * x) -
          (1 + A * x + (A * x) ^ 2 / 2)) ∂ν‖ := by
      rw [charFun_apply_real, show (fun x : ℝ => Complex.exp (t * x * Complex.I)) =
          (fun x : ℝ => Complex.exp (A * x)) by
            funext x
            dsimp [A]
            ring_nf,
        integral_sub hexp hpoly, heval]
    _ ≤ ∫ x : ℝ, 4 * |t| ^ 3 * |x| ^ 3 ∂ν := by
      apply norm_integral_le_of_norm_le (hint3.const_mul (4 * |t| ^ 3))
      filter_upwards [] with x
      convert norm_exp_secondTaylor_le (t * x) using 1
      · dsimp [A]
        push_cast; ring_nf
      · rw [abs_mul, mul_pow]
        ring
    _ = 4 * |t| ^ 3 * ∫ x, |x| ^ 3 ∂ν := integral_const_mul _ _

/-- Characteristic functions of centered triangular block sums converge to the Gaussian limit. -/
theorem tendsto_charFun_triangular {ν : ℕ → ProbabilityMeasure ℝ} {M σ Δ : ℝ}
    (hσ : 0 < σ) (hν : TriangularThirdMomentBound ν M)
    (hvar : Tendsto (fun n => ∫ x, x ^ 2 ∂(ν n : Measure ℝ)) atTop (𝓝 (σ ^ 2)))
    (k : ℕ → ℕ) (hkdiv : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 Δ)) (u : ℝ) :
    Tendsto (fun n => charFun (sumLaw (ν n) (k n) : Measure ℝ) (u / (σ * Real.sqrt n)))
      atTop (𝓝 (Complex.exp (-(Δ : ℂ) * u ^ 2 / 2))) := by
  let w : ℕ → ℂ := fun n => charFun (ν n : Measure ℝ) (u / σ / Real.sqrt n) - 1
  have hnz : Tendsto (fun n : ℕ => (n : ℂ) * w n) atTop (𝓝 (-(u : ℂ) ^ 2 / 2)) := by
    have hmain : Tendsto (fun n : ℕ => -((∫ x, x ^ 2 ∂(ν n : Measure ℝ) : ℝ) : ℂ) *
        (u / σ) ^ 2 / 2) atTop (𝓝 (-(u : ℂ) ^ 2 / 2)) := by
      have hv0 := (Complex.continuous_ofReal.tendsto _).comp hvar
      have hv : Tendsto (fun n : ℕ => ((∫ x, x ^ 2 ∂(ν n : Measure ℝ) : ℝ) : ℂ)) atTop
          (𝓝 ((σ : ℂ) ^ 2)) := by
        simpa only [Function.comp_def, Complex.ofReal_pow] using hv0
      have hv' : Tendsto (fun n : ℕ => -((∫ x, x ^ 2 ∂(ν n : Measure ℝ) : ℝ) : ℂ) *
          (u / σ) ^ 2 / 2) atTop (𝓝 (-(σ ^ 2 : ℂ) * (u / σ) ^ 2 / 2)) :=
        (hv.neg.mul_const ((u / σ : ℂ) ^ 2)).div_const 2
      convert hv' using 1
      field_simp [Complex.ofReal_ne_zero.mpr hσ.ne']
    apply hmain.congr_dist
    have herr : Tendsto (fun n : ℕ => 4 * M * |u / σ| ^ 3 / Real.sqrt n) atTop (𝓝 0) := by
      have hs := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
      have hsqrt := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      have hinv : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hsqrt
      have hzero : Tendsto (fun n : ℕ => (4 * M * |u / σ| ^ 3) / Real.sqrt n) atTop
          (𝓝 0) := by
        simpa only [div_eq_mul_inv, mul_zero] using
        (tendsto_const_nhds (x := (4 * M * |u / σ| ^ 3 : ℝ))).mul hinv
      simpa using hzero
    apply squeeze_zero' (Eventually.of_forall fun n => dist_nonneg) ?_
      herr
    have hb : ∀ᶠ n : ℕ in atTop,
        dist ((n : ℂ) * w (n : ℕ))
          (-((∫ x, x ^ 2 ∂(ν n : Measure ℝ) : ℝ) : ℂ) * (u / σ) ^ 2 / 2) ≤
          4 * M * |u / σ| ^ 3 / Real.sqrt n := by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn
      have hs : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hnR).ne'
      have hbound := integral_charFun_sub_secondTaylor_le (hν n).1 (hν n).2.1
        (u / σ / Real.sqrt n)
      have hbound' : ‖charFun (ν n : Measure ℝ) (u / σ / Real.sqrt n) -
          (1 - ((∫ x, x ^ 2 ∂(ν n : Measure ℝ) : ℝ) : ℂ) *
            ((u / σ / Real.sqrt n : ℝ) : ℂ) ^ 2 / 2)‖ ≤
          4 * |u / σ| ^ 3 * M / (Real.sqrt n) ^ 3 := by
        apply hbound.trans
        have hthird := (hν n).2.2
        calc
          4 * |u / σ / Real.sqrt n| ^ 3 * ∫ x, |x| ^ 3 ∂(ν n : Measure ℝ) ≤
              4 * |u / σ / Real.sqrt n| ^ 3 * M := by
            apply mul_le_mul_of_nonneg_left hthird (by positivity)
          _ = 4 * |u / σ| ^ 3 * M / (Real.sqrt n) ^ 3 := by
            rw [abs_div, div_pow, abs_of_pos (Real.sqrt_pos.2 hnR)]
            ring
      have hrootR : (u / σ / Real.sqrt (n : ℝ)) ^ 2 = (u / σ) ^ 2 / (n : ℝ) := by
        rw [div_pow]
        field_simp [hs]
        rw [Real.sq_sqrt hnR.le]
      have hrootC : ((u / σ / Real.sqrt n : ℝ) : ℂ) ^ 2 =
          ((u : ℂ) / σ) ^ 2 / (n : ℂ) := by
        exact_mod_cast hrootR
      have hdist : dist ((n : ℂ) * w n)
          (-((∫ x : ℝ, x ^ 2 ∂(ν n : Measure ℝ) : ℝ) : ℂ) * (u / σ) ^ 2 / 2) =
          (n : ℝ) * ‖charFun (ν n : Measure ℝ) (u / σ / Real.sqrt n) -
            (1 - ((∫ x : ℝ, x ^ 2 ∂(ν n : Measure ℝ) : ℝ) : ℂ) *
              ((u / σ / Real.sqrt n : ℝ) : ℂ) ^ 2 / 2)‖ := by
        rw [dist_eq]
        calc
          ‖(n : ℂ) * w n -
              -((∫ x : ℝ, x ^ 2 ∂(ν n : Measure ℝ) : ℝ) : ℂ) * (u / σ) ^ 2 / 2‖ =
              ‖(n : ℂ) * (charFun (ν n : Measure ℝ) (u / σ / Real.sqrt n) -
                (1 - ((∫ x : ℝ, x ^ 2 ∂(ν n : Measure ℝ) : ℝ) : ℂ) *
                  ((u / σ / Real.sqrt n : ℝ) : ℂ) ^ 2 / 2))‖ := by
            congr 1
            dsimp [w]
            rw [hrootC]
            field_simp [show (n : ℂ) ≠ 0 by exact_mod_cast hn.ne']
            ring
          _ = (n : ℝ) * ‖charFun (ν n : Measure ℝ) (u / σ / Real.sqrt n) -
              (1 - ((∫ x : ℝ, x ^ 2 ∂(ν n : Measure ℝ) : ℝ) : ℂ) *
                ((u / σ / Real.sqrt n : ℝ) : ℂ) ^ 2 / 2)‖ := by
            rw [Complex.norm_mul, Complex.norm_natCast]
      have hnle : (n : ℝ) * ‖charFun (ν n : Measure ℝ) (u / σ / Real.sqrt n) -
          (1 - ((∫ x : ℝ, x ^ 2 ∂(ν n : Measure ℝ) : ℝ) : ℂ) *
            ((u / σ / Real.sqrt n : ℝ) : ℂ) ^ 2 / 2)‖ ≤
          (n : ℝ) * (4 * |u / σ| ^ 3 * M / (Real.sqrt n) ^ 3) :=
        mul_le_mul_of_nonneg_left hbound' (Nat.cast_nonneg n)
      rw [hdist]
      apply hnle.trans
      have hnsq : (n : ℝ) = (Real.sqrt n) ^ 2 := (Real.sq_sqrt hnR.le).symm
      field_simp [hs]
      conv_lhs => rw [hnsq]
      apply le_of_eq
      ac_rfl
    simpa only [dist_comm] using hb
  have hkz : Tendsto (fun n => (k n : ℂ) * w n) atTop (𝓝 (-(Δ : ℂ) * u ^ 2 / 2)) := by
    have hkdivC : Tendsto (fun n => (k n : ℂ) / n) atTop (𝓝 (Δ : ℂ)) := by
      have hh := (Complex.continuous_ofReal.tendsto _).comp hkdiv
      simpa only [Function.comp_def, Complex.ofReal_div, Complex.ofReal_natCast] using hh
    have h := hkdivC.mul hnz
    have hlim : Tendsto (fun x => (k x : ℂ) / x * (x * w x)) atTop
        (𝓝 (-(Δ : ℂ) * u ^ 2 / 2)) := by
      convert h using 1
      ring_nf
    apply hlim.congr'
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
    field_simp [show (n : ℂ) ≠ 0 by exact_mod_cast hn]
  have hz : Tendsto w atTop (𝓝 0) := by
    have hi : Tendsto (fun n : ℕ => (1 / (n : ℝ) : ℂ)) atTop (𝓝 0) := by
      have hr := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
      have hc := (Complex.continuous_ofReal.tendsto 0).comp hr
      simpa only [Function.comp_def, Complex.ofReal_div, Complex.ofReal_natCast,
        Complex.ofReal_zero, Complex.ofReal_one] using hc
    have hdiv := hnz.mul hi
    have hlim : Tendsto (fun n : ℕ => (n : ℂ) * w n * (1 / (n : ℂ))) atTop (𝓝 0) := by
      convert hdiv using 1
      simp
    apply hlim.congr'
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
    field_simp [show (n : ℂ) ≠ 0 by exact_mod_cast hn]
  have hlog : Tendsto (fun n => (k n : ℂ) * Complex.log (1 + w n)) atTop
      (𝓝 (-(Δ : ℂ) * u ^ 2 / 2)) := by
    have hnlog := Complex.tendsto_nat_mul_log_one_add_of_tendsto hnz
    have hkdivC : Tendsto (fun n => (k n : ℂ) / n) atTop (𝓝 (Δ : ℂ)) :=
      by
        have hh := (Complex.continuous_ofReal.tendsto _).comp hkdiv
        simpa only [Function.comp_def, Complex.ofReal_div, Complex.ofReal_natCast] using hh
    have h := hkdivC.mul hnlog
    have hlim : Tendsto (fun x => (k x : ℂ) / x * (x * Complex.log (1 + w x))) atTop
        (𝓝 (-(Δ : ℂ) * u ^ 2 / 2)) := by
      convert h using 1
      ring_nf
    apply hlim.congr'
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
    field_simp [show (n : ℂ) ≠ 0 by exact_mod_cast hn]
  have hexp := (Complex.continuous_exp.tendsto _).comp hlog
  apply hexp.congr'
  filter_upwards [hz.eventually_ne (show (0 : ℂ) ≠ -1 by norm_num)] with n hn
  have hw : 1 + w n ≠ 0 := by
    intro hz0
    apply hn
    calc w n = (1 + w n) - 1 := by ring
      _ = -1 := by rw [hz0]; ring
  change Complex.exp ((k n : ℂ) * Complex.log (1 + w n)) = _
  rw [Complex.exp_nat_mul, Complex.exp_log hw]
  have hscaled : charFun (sumLaw (ν n) (k n) : Measure ℝ) (u / (σ * Real.sqrt n)) =
      charFun (ν n : Measure ℝ) (u / (σ * Real.sqrt n)) ^ k n :=
    charFun_sumLaw (ν n) (k n) (u / (σ * Real.sqrt n))
  rw [hscaled]
  congr 2
  dsimp [w]
  by_cases hn0 : n = 0
  · subst n
    simp
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
    have hs : Real.sqrt (n : ℝ) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (by exact_mod_cast hnpos)
    field_simp [hs, hσ.ne']
    ring

end BGW.Probability.BridgeConvergence
