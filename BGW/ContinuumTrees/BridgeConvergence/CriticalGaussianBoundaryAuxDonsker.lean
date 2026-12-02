/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/

/- Adapted from private helpers in `BGW/ContinuumTrees/BridgeConvergence/TriangularDonsker.lean`
and the characteristic-function lemma in
`BGW/ContinuumTrees/BridgeConvergence/TriangularCLTAux.lean`; the third-moment input is the
row-dependent `M` used here. -/
module

public import BGW.ContinuumTrees.BridgeConvergence.TriangularDonsker
public import BGW.ContinuumTrees.BridgeConvergence.TriangularCLTAux
public import BGW.ContinuumTrees.BridgeConvergence.TriangularTightnessAux
public import BGW.StableTrees.StableProcessBrownian
public import BGW.StableTrees.WalkPathFDD
import BGW.StableTrees.StableProcessLimits
import BGW.Probability.WeakConvergence
import BGW.Skorokhod.MeasurableJumps
import BGW.Skorokhod.Separable
import BGW.Skorokhod.CompleteMetricCompleteness
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Lyapunov-rate triangular Donsker theorem

The third-moment bound may vary by row, provided its quotient by `√n` tends to zero.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Complex
open scoped Topology ENNReal NNReal BigOperators

namespace BGW.Probability.BridgeConvergence

open BGW.Skorokhod BGW.Probability.RealWalk BGW.StableTrees BGW.ContinuumTrees.BrownianD

private lemma bd_norm_exp_secondTaylor_le (u : ℝ) :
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

private lemma bd_integral_charFun_sub_secondTaylor_le {ν : ProbabilityMeasure ℝ}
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
      convert bd_norm_exp_secondTaylor_le (t * x) using 1
      · dsimp [A]
        push_cast; ring_nf
      · rw [abs_mul, mul_pow]
        ring
    _ = 4 * |t| ^ 3 * ∫ x, |x| ^ 3 ∂ν := integral_const_mul _ _

/-- Centered rows whose third absolute moment is at most `M n`. -/
private def BoundaryThirdMomentBound (ν : ℕ → ProbabilityMeasure ℝ)
    (M : ℕ → ℝ) : Prop :=
  ∀ n, MemLp id 3 (ν n : Measure ℝ) ∧
    (∫ x, x ∂(ν n : Measure ℝ)) = 0 ∧ (∫ x, |x| ^ 3 ∂(ν n : Measure ℝ)) ≤ M n

/-- Characteristic functions of centered triangular block sums converge to the Gaussian limit. -/
private theorem bd_tendsto_charFun_triangular {ν : ℕ → ProbabilityMeasure ℝ} {σ Δ : ℝ}
    (M : ℕ → ℝ) (hM : Tendsto (fun n => M n / Real.sqrt n) atTop (𝓝 0))
    (hσ : 0 < σ) (hν : BoundaryThirdMomentBound ν M)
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
    have herr : Tendsto (fun n : ℕ => 4 * M n * |u / σ| ^ 3 / Real.sqrt n) atTop
        (𝓝 0) := by
      have hlim := hM.const_mul (4 * |u / σ| ^ 3)
      rw [mul_zero] at hlim
      apply hlim.congr'
      filter_upwards with n
      field_simp
    apply squeeze_zero' (Eventually.of_forall fun n => dist_nonneg) ?_
      herr
    have hb : ∀ᶠ n : ℕ in atTop,
        dist ((n : ℂ) * w (n : ℕ))
          (-((∫ x, x ^ 2 ∂(ν n : Measure ℝ) : ℝ) : ℂ) * (u / σ) ^ 2 / 2) ≤
          4 * M n * |u / σ| ^ 3 / Real.sqrt n := by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn
      have hs : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hnR).ne'
      have hbound := bd_integral_charFun_sub_secondTaylor_le (hν n).1 (hν n).2.1
        (u / σ / Real.sqrt n)
      have hbound' : ‖charFun (ν n : Measure ℝ) (u / σ / Real.sqrt n) -
          (1 - ((∫ x, x ^ 2 ∂(ν n : Measure ℝ) : ℝ) : ℂ) *
            ((u / σ / Real.sqrt n : ℝ) : ℂ) ^ 2 / 2)‖ ≤
          4 * |u / σ| ^ 3 * M n / (Real.sqrt n) ^ 3 := by
        apply hbound.trans
        have hthird := (hν n).2.2
        calc
          4 * |u / σ / Real.sqrt n| ^ 3 * ∫ x, |x| ^ 3 ∂(ν n : Measure ℝ) ≤
              4 * |u / σ / Real.sqrt n| ^ 3 * M n := by
            apply mul_le_mul_of_nonneg_left hthird (by positivity)
          _ = 4 * |u / σ| ^ 3 * M n / (Real.sqrt n) ^ 3 := by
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
          (n : ℝ) * (4 * |u / σ| ^ 3 * M n / (Real.sqrt n) ^ 3) :=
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


private theorem bd_stableLawAt_two_eq {t : ℝ} (ht : 0 < t) :
    (stableLawAt 2 t : Measure ℝ) = gaussianReal 0 (2 * Real.toNNReal t) := by
  change Measure.map (fun x : ℝ => t ^ (1 / (2 : ℝ)) * x) (stableLaw 2 : Measure ℝ) = _
  rw [stableLaw_two]
  change Measure.map (t ^ (1 / (2 : ℝ)) * ·) (gaussianReal 0 2) = _
  rw [gaussianReal_map_const_mul]
  simp only [mul_zero]
  congr 1
  have hpow : t ^ (1 / (2 : ℝ)) = Real.sqrt t := by
    rw [Real.sqrt_eq_rpow]
  rw [hpow]
  ext
  simp only [NNReal.coe_mul, NNReal.coe_mk]
  norm_num
  rw [Real.sq_sqrt ht.le, max_eq_left ht.le]
  ring

private theorem bd_charFun_map_div (μ : Measure ℝ) (c u : ℝ) :
    charFun (μ.map (fun x => x / c)) u = charFun μ (u / c) := by
  have h : (fun x : ℝ => x / c) = (c⁻¹ * ·) := by
    funext x
    rw [div_eq_inv_mul]
  rw [h, charFun_map_mul, div_eq_inv_mul]

private theorem bd_tendsto_floor_sub_div {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    Tendsto (fun n : ℕ => ((⌊(n : ℝ) * t⌋₊ - ⌊(n : ℝ) * s⌋₊ : ℕ) : ℝ) / n) atTop
      (𝓝 (t - s)) := by
  have ht : 0 ≤ t := hs.trans hst
  have hb' := (tendsto_nat_floor_mul_div_atTop (R := ℝ) ht).comp tendsto_natCast_atTop_atTop
  have ha' := (tendsto_nat_floor_mul_div_atTop (R := ℝ) hs).comp tendsto_natCast_atTop_atTop
  have hsub := hb'.sub ha'
  apply hsub.congr'
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hfloor : ⌊(n : ℝ) * s⌋₊ ≤ ⌊(n : ℝ) * t⌋₊ := by
    apply Nat.floor_mono
    exact mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg n)
  simp only [Function.comp_apply]
  rw [Nat.cast_sub hfloor, mul_comm (n : ℝ) t, mul_comm (n : ℝ) s]
  field_simp

/-- Scaled block sums of a centered triangular array converge to the Gaussian increment law
(normalized as the index-two stable law). -/
private theorem bd_tendsto_triangular_block_law {ρ : ℕ → ProbabilityMeasure ℝ} {M : ℕ → ℝ} {σ : ℝ}
    (hM : Tendsto (fun n => M n / Real.sqrt n) atTop (𝓝 0))
    (hσ : 0 < σ) (h3 : BoundaryThirdMomentBound ρ M)
    (hvar : Tendsto (fun n => ∫ x, x ^ 2 ∂(ρ n : Measure ℝ)) atTop (𝓝 (σ ^ 2)))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    Tendsto (fun n : ℕ => (sumLaw (ρ n) (⌊(n : ℝ) * t⌋₊ - ⌊(n : ℝ) * s⌋₊)).map
      (fun x => x / (σ / Real.sqrt 2 * Real.sqrt n))) atTop (𝓝 (stableLawAt 2 (t - s))) := by
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  intro u
  have hclt := bd_tendsto_charFun_triangular M hM hσ h3 hvar
    (fun n => ⌊(n : ℝ) * t⌋₊ - ⌊(n : ℝ) * s⌋₊) (bd_tendsto_floor_sub_div hs hst.le)
    (Real.sqrt 2 * u)
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  have harg (n : ℕ) : u / (σ / Real.sqrt 2 * Real.sqrt n) =
      Real.sqrt 2 * u / (σ * Real.sqrt n) := by
    by_cases hn : Real.sqrt (n : ℝ) = 0
    · simp [hn]
    · field_simp
  have hlim : charFun (stableLawAt 2 (t - s) : Measure ℝ) u =
      Complex.exp (-((t - s : ℝ) : ℂ) * ((Real.sqrt 2 * u : ℝ) : ℂ) ^ 2 / 2) := by
    rw [bd_stableLawAt_two_eq (sub_pos.mpr hst), charFun_gaussianReal]
    congr 1
    have hsq : ((Real.sqrt 2 * u : ℝ) : ℂ) ^ 2 = 2 * (u : ℂ) ^ 2 := by
      have : (Real.sqrt 2 * u) ^ 2 = 2 * u ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
      exact_mod_cast this
    rw [hsq]
    simp only [NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_toNNReal _ (sub_pos.mpr hst).le]
    push_cast
    ring
  rw [hlim]
  refine hclt.congr fun n => ?_
  rw [ProbabilityMeasure.toMeasure_map, bd_charFun_map_div, harg]

/-- Increments of the triangular step paths converge to independent Gaussian increments. -/
private theorem bd_tendsto_triangular_increments {ρ : ℕ → ProbabilityMeasure ℝ} {M : ℕ → ℝ} {σ : ℝ}
    (hM : Tendsto (fun n => M n / Real.sqrt n) atTop (𝓝 0))
    (hσ : 0 < σ) (h3 : BoundaryThirdMomentBound ρ M)
    (hvar : Tendsto (fun n => ∫ x, x ^ 2 ∂(ρ n : Measure ℝ)) atTop (𝓝 (σ ^ 2)))
    {k : ℕ} (t : Fin (k + 1) → Set.Icc (0 : ℝ) 1) (ht : StrictMono t) :
    Tendsto (fun n => (stepPathLaw (ρ n) 1 (fun n => σ / Real.sqrt 2 * Real.sqrt n) n).map
      (incrementsMap t)) atTop (𝓝 (incrementVectorLaw 2 (fun i => (t i : ℝ)))) := by
  let B : ℕ → ℝ := fun n => σ / Real.sqrt 2 * Real.sqrt n
  let μ : ℕ → Fin k → ProbabilityMeasure ℝ := fun n i =>
    (sumLaw (ρ n) (⌊(n : ℝ) * t i.succ⌋₊ - ⌊(n : ℝ) * t i.castSucc⌋₊)).map
      (fun x => x / B n)
  have hμ' : Tendsto μ atTop (𝓝 fun i : Fin k =>
      stableLawAt 2 ((t i.succ : ℝ) - t i.castSucc)) := by
    apply tendsto_pi_nhds.2
    intro i
    exact bd_tendsto_triangular_block_law hM hσ h3 hvar (t i.castSucc).property.1
      (ht Fin.castSucc_lt_succ)
  have hprod := ProbabilityMeasure.continuous_pi.continuousAt.tendsto.comp hμ'
  have heq (n : ℕ) : (stepPathLaw (ρ n) 1 B n).map (incrementsMap t) =
      ProbabilityMeasure.pi (fun i : Fin k => μ n i) := by
    apply Subtype.ext
    exact map_stepPathLaw_incrementsMap (ρ n) 1 B n t ht.monotone
  have hprod' : Tendsto (fun n => (stepPathLaw (ρ n) 1 B n).map (incrementsMap t)) atTop
      (𝓝 (ProbabilityMeasure.pi (fun i : Fin k =>
        stableLawAt 2 ((t i.succ : ℝ) - t i.castSucc)))) :=
    hprod.congr' (Filter.Eventually.of_forall fun n => (heq n).symm)
  simpa only [incrementVectorLaw] using hprod'

/-! ## Identification of subsequential limits -/

private theorem bd_ae_continuous_eval_of_no_jump' {T : ℝ} (P : ProbabilityMeasure (D T ℝ))
    (t : Set.Icc (0 : ℝ) T)
    (ht : (P : Measure (D T ℝ)) {f | Function.leftLim f t ≠ f t} = 0) :
    ∀ᵐ f ∂(P : Measure (D T ℝ)), ContinuousAt (fun g : D T ℝ => g t) f := by
  have hj : ∀ᵐ f : D T ℝ ∂(P : Measure (D T ℝ)), Function.leftLim f t = f t := by
    simpa only [ae_iff, not_not] using ht
  filter_upwards [hj] with f hf
  apply continuousAt_eval
  rw [continuousAt_iff_continuous_left'_right']
  constructor
  · change Tendsto f (𝓝[<] t) (𝓝 (f t))
    simpa [hf] using (isCadlag f).tendsto_nhdsLT_leftLim t
  · exact (isCadlag f).isRightContinuous t

private theorem bd_exists_good_approximation' {T : ℝ} (P : ProbabilityMeasure (D T ℝ))
    (t : Set.Icc (0 : ℝ) T) :
    ∃ s : ℕ → Set.Icc (0 : ℝ) T,
      (∀ n, t ≤ s n) ∧ Tendsto s atTop (𝓝 t) ∧
      ∀ n, ∀ᵐ f ∂(P : Measure (D T ℝ)),
        ContinuousAt (fun g : D T ℝ => g (s n)) f := by
  by_cases ht : (t : ℝ) = T
  · refine ⟨fun _ => t, fun _ => le_rfl, tendsto_const_nhds, fun _ => ?_⟩
    have heq : t = ⟨T, t.property.1.trans t.property.2, le_rfl⟩ := Subtype.ext ht
    rw [heq]
    have hT : 0 ≤ T := t.property.1.trans t.property.2
    have hLip : LipschitzWith 1 (fun g : D T ℝ => g ⟨T, hT, le_rfl⟩) :=
      LipschitzWith.of_dist_le_mul fun f g => by simpa using dist_eval_top_le hT f g
    exact Eventually.of_forall fun _ => hLip.continuous.continuousAt
  · have htT : (t : ℝ) < T := lt_of_le_of_ne t.property.2 ht
    have hex (n : ℕ) : ∃ s : Set.Icc (0 : ℝ) T, t < s ∧ (s : ℝ) < (t : ℝ) + 1 / (n + 1 : ℝ) ∧
        (P : Measure (D T ℝ)) {f | Function.leftLim f s ≠ f s} = 0 := by
      have hε : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      let J := {s : Set.Icc (0 : ℝ) T |
        (P : Measure (D T ℝ)) {f | Function.leftLim f s ≠ f s} ≠ 0}
      have hJ : Set.Countable (Subtype.val '' J : Set ℝ) :=
        (countable_setOf_measure_jump_ne_zero P).image Subtype.val
      have hd := hJ.dense_compl ℝ
      obtain ⟨s, hsJ, hs⟩ := hd.exists_mem_open isOpen_Ioo
        (Set.nonempty_Ioo.mpr (lt_min htT (by linarith : (t : ℝ) < (t : ℝ) + 1 / (n + 1 : ℝ))))
      let u : Set.Icc (0 : ℝ) T := ⟨s, t.property.1.trans hs.1.le,
        (hs.2.trans_le (min_le_left _ _)).le⟩
      refine ⟨u, hs.1, hs.2.trans_le (min_le_right _ _), ?_⟩
      by_contra hu
      exact hsJ ⟨u, hu, rfl⟩
    choose s hts hclose hj using hex
    refine ⟨s, fun n => (hts n).le, ?_, fun n =>
      bd_ae_continuous_eval_of_no_jump' P (s n) (hj n)⟩
    apply tendsto_subtype_rng.mpr
    have hr : Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) atTop (𝓝 0) := by
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add hr)
      (fun n => (hts n).le) (fun n => (hclose n).le)

private theorem tendsto_eval_of_right' {T : ℝ} (f : D T ℝ)
    {s : ℕ → Set.Icc (0 : ℝ) T} {t : Set.Icc (0 : ℝ) T}
    (hs : ∀ n, t ≤ s n) (hlim : Tendsto s atTop (𝓝 t)) :
    Tendsto (fun n => f (s n)) atTop (𝓝 (f t)) := by
  exact (continuousWithinAt_Ioi_iff_Ici.mp ((isCadlag f).isRightContinuous t)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall hs⟩)

private theorem tendsto_stableLawAt_two {d : ℝ} (hd : 0 < d)
    {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 d)) :
    Tendsto (fun n => stableLawAt 2 (u n)) atTop (𝓝 (stableLawAt 2 d)) := by
  have hp : Tendsto (fun n => (u n) ^ (1 / (2 : ℝ))) atTop (𝓝 (d ^ (1 / (2 : ℝ)))) :=
    (Real.continuousAt_rpow_const d (1 / 2) (Or.inl hd.ne')).tendsto.comp hu
  apply tendsto_probabilityMeasure_map_of_ae_tendsto (stableLaw 2)
    (fun _ => by fun_prop) (by fun_prop)
  exact Eventually.of_forall fun x => hp.mul_const x

/-- Every cluster law of a family whose increments converge to independent Gaussian increments has
these increments. -/
private theorem bd_map_increments_of_tendsto' {Q : ℕ → ProbabilityMeasure (D 1 ℝ)}
    (hinc : ∀ {k : ℕ} (v : Fin (k + 1) → Set.Icc (0 : ℝ) 1), StrictMono v →
      Tendsto (fun n => (Q n).map (incrementsMap v)) atTop
        (𝓝 (incrementVectorLaw 2 (fun i => (v i : ℝ)))))
    {q : ℕ → ℕ} (hq : Tendsto q atTop atTop) {P : ProbabilityMeasure (D 1 ℝ)}
    (hP : Tendsto (fun j => Q (q j)) atTop (𝓝 P))
    {k : ℕ} (t : Fin (k + 1) → Set.Icc (0 : ℝ) 1) (ht : StrictMono t) :
    P.map (incrementsMap t) = incrementVectorLaw 2 (fun i => (t i : ℝ)) := by
  choose s hs hlim hcont using fun i => bd_exists_good_approximation' P (t i)
  let v : ℕ → Fin (k + 1) → Set.Icc (0 : ℝ) 1 := fun n i => s i n
  have hv : ∀ᶠ n in atTop, StrictMono (v n) := by
    have hpair : ∀ i j, ∀ᶠ n in atTop, i < j → v n i < v n j := by
      intro i j
      by_cases hij : i < j
      · exact ((hlim i).eventually_lt (hlim j) (ht hij)).mono fun _ hn _ => hn
      · exact Eventually.of_forall fun _ hh => (hij hh).elim
    have hh := Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (hpair i)
    exact hh.mono fun _ hn i j hij => hn i j hij
  have heq : ∀ᶠ n in atTop,
      P.map (incrementsMap (v n)) = incrementVectorLaw 2 (fun i => (v n i : ℝ)) := by
    filter_upwards [hv] with n hn
    have hc : ∀ᵐ f ∂(P : Measure (D 1 ℝ)), ContinuousAt (incrementsMap (v n)) f := by
      have hh := ae_all_iff.mpr fun i => hcont i n
      filter_upwards [hh] with f hf
      apply continuousAt_pi.mpr
      intro i
      exact (hf i.succ).sub (hf i.castSucc)
    have hm := BGW.Probability.tendsto_map_of_ae_continuousAt hP
      (fun _ => (measurable_incrementsMap (v n)).aemeasurable) hc
    exact tendsto_nhds_unique hm ((hinc (v n) hn).comp hq)
  have hleft : Tendsto (fun n => P.map (incrementsMap (v n))) atTop
      (𝓝 (P.map (incrementsMap t))) := by
    apply tendsto_probabilityMeasure_map_of_ae_tendsto P
      (fun _ => measurable_incrementsMap _) (measurable_incrementsMap _)
    apply Eventually.of_forall
    intro f
    apply tendsto_pi_nhds.mpr
    intro i
    exact (tendsto_eval_of_right' f (hs i.succ) (hlim i.succ)).sub
      (tendsto_eval_of_right' f (hs i.castSucc) (hlim i.castSucc))
  have hright : Tendsto (fun n => incrementVectorLaw 2 (fun i => (v n i : ℝ))) atTop
      (𝓝 (incrementVectorLaw 2 (fun i => (t i : ℝ)))) := by
    apply ProbabilityMeasure.continuous_pi.continuousAt.tendsto.comp
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_stableLawAt_two (sub_pos.mpr (ht Fin.castSucc_lt_succ))
    exact ((continuous_subtype_val.tendsto _).comp (hlim i.succ)).sub
      ((continuous_subtype_val.tendsto _).comp (hlim i.castSucc))
  exact tendsto_nhds_unique hleft (hright.congr' (heq.mono fun _ hh => hh.symm))

/-- Cluster laws of step paths start at zero. -/
private theorem bd_ae_start_of_tendsto {ρ : ℕ → ProbabilityMeasure ℝ} {B : ℕ → ℝ}
    {q : ℕ → ℕ} {P : ProbabilityMeasure (D 1 ℝ)}
    (hP : Tendsto (fun j => stepPathLaw (ρ (q j)) 1 B (q j)) atTop (𝓝 P)) :
    ∀ᵐ f : D 1 ℝ ∂(P : Measure (D 1 ℝ)), f ⟨0, le_rfl, zero_le_one⟩ = 0 := by
  let z : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let Q : ProbabilityMeasure ℝ := ⟨Measure.dirac 0, inferInstance⟩
  have hz : Continuous (fun f : D 1 ℝ => f z) := by
    apply LipschitzWith.continuous (K := 1)
    apply LipschitzWith.of_dist_le_mul
    intro f g
    rw [NNReal.coe_one, one_mul]
    exact dist_eval_zero_le zero_le_one f g
  have hzero (n : ℕ) (ν : ProbabilityMeasure ℝ) :
      (stepPathLaw ν 1 B n).map (fun f : D 1 ℝ => f z) = Q := by
    apply Subtype.ext
    change Measure.map (fun f : D 1 ℝ => f z)
      (Measure.map (realStepPath 1 n (B n)) (iidLaw ν : Measure (ℕ → ℝ))) = _
    rw [Measure.map_map (measurable_eval z) (measurable_realStepPath 1 n (B n))]
    have heq : (fun f : D 1 ℝ => f z) ∘ realStepPath 1 n (B n) = fun _ => 0 := by
      funext ω
      exact realStepPath_apply_zero zero_le_one n (B n) ω
    rw [heq]
    simp [Q]
  have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hP hz
  have hPQ : P.map (fun f : D 1 ℝ => f z) = Q :=
    tendsto_nhds_unique hm (by simpa only [hzero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => Q) atTop (𝓝 Q)))
  have hae : ∀ᵐ x : ℝ ∂(P.map (fun f : D 1 ℝ => f z) : Measure ℝ), x = 0 := by
    rw [hPQ]
    simp [Q]
  exact (ae_map_iff (measurable_eval z).aemeasurable (measurableSet_singleton 0)).mp hae

/-- **Triangular Donsker theorem.** Centered rows with a row-dependent third-moment bound
`M n` satisfying `M n / √n → 0` and variances converging to `σ²` have step paths, normalized by
`σ√n/√2`, converging to `√2 · B`. -/
private theorem bd_tendsto_triangularStepPathLaw {ρ : ℕ → ProbabilityMeasure ℝ}
    {M : ℕ → ℝ} {C σ : ℝ}
    (hM : Tendsto (fun n => M n / Real.sqrt n) atTop (𝓝 0))
    (hC : 0 ≤ C) (hσ : 0 < σ) (h3 : BoundaryThirdMomentBound ρ M)
    (h2 : TriangularSecondMomentBound ρ C)
    (hvar : Tendsto (fun n => ∫ x, x ^ 2 ∂(ρ n : Measure ℝ)) atTop (𝓝 (σ ^ 2))) :
    Tendsto (fun n => stepPathLaw (ρ n) 1 (fun n => σ / Real.sqrt 2 * Real.sqrt n) n) atTop
      (𝓝 (wienerD (NNReal.sqrt 2) 1)) := by
  let B : ℕ → ℝ := fun n => σ / Real.sqrt 2 * Real.sqrt n
  have hσ' : 0 < σ / Real.sqrt 2 := by positivity
  have htight : IsTightMeasureSet
      {((μ : ProbabilityMeasure (D 1 ℝ)) : Measure (D 1 ℝ)) |
        μ ∈ Set.range (fun n => stepPathLaw (ρ n) 1 B n)} := by
    convert isTightMeasureSet_triangularStepPathLaw hC hσ' h2 using 1
    ext μ
    simp [B]
  rw [← stableProcessLaw_two zero_lt_one]
  apply Filter.tendsto_of_subseq_tendsto
  intro q hq
  have hc := isCompact_closure_of_isTightMeasureSet htight
  obtain ⟨P, _, r, hr, hlim⟩ := hc.tendsto_subseq
    (fun n => subset_closure (Set.mem_range_self (q n)))
  have hqr : Tendsto (q ∘ r) atTop atTop := hq.comp hr.tendsto_atTop
  have hstable : IsStableLevyLaw 2 1 P := by
    refine ⟨fun _ => bd_ae_start_of_tendsto (ρ := ρ) (q := q ∘ r) hlim, ?_⟩
    intro k t ht _
    have h := bd_map_increments_of_tendsto' (Q := fun n => stepPathLaw (ρ n) 1 B n)
      (fun v hv => bd_tendsto_triangular_increments hM hσ h3 hvar v hv) hqr hlim t ht
    exact congrArg ProbabilityMeasure.toMeasure h
  have heq := (eq_stableProcessLaw_iff (by norm_num) zero_lt_one).mpr hstable
  exact ⟨r, heq ▸ hlim⟩


end BGW.Probability.BridgeConvergence
