/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.TimeChange.LogJumpGeneratorAuxConvergence
import all BGW.Probability.TimeChange.LogJumpGeneratorAuxCompactTests
import all BGW.Probability.TimeChange.LogJumpGeneratorAuxRemainder
import all BGW.Probability.TimeChange.LogJumpGeneratorAuxTail
import all BGW.Probability.TimeChange.LogJumpGeneratorAuxTaylor
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.CompMul

/-!
# Expanding test functions for compact exit in [BertoinKortchemski2016]

Dilating one smooth bump gives functions equal to one at the starting state. Their generators
are uniformly small by A2 on the compensation interval and A1 outside it.
-/

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal NNReal

namespace BGW.Probability.TimeChange

private theorem exists_bound_largeJumpMass (data : LogJumpGeneratorData)
    (hdata : data.Valid) (hA1 : scaledJumpRatioVagueConvergence data) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j, (scaledJumpLaw data j).real (jumpTail 1) ≤ B := by
  let _ : IsMarkovKernel data.P := hdata.1
  obtain ⟨R, hR, htail, _⟩ := exists_uniform_logRatioJumpTail data hdata hA1 zero_lt_one
  let W := jumpWindow (1 / 4) (R : ℝ)
  have hW := tendsto_integral_of_compactSupport data hA1 W
    (continuous_jumpWindow _ _) (hasCompactSupport_jumpWindow _ _)
    ⟨1 / 4, by norm_num, fun _ => jumpWindow_zero_near (by norm_num)⟩
  simp_rw [← integral_scaledJumpLaw data hdata] at hW
  obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto _ hW).subset_closedBall 0
  refine ⟨max 0 B + 1, by positivity, fun j => ?_⟩
  let _ := finite_scaledJumpLaw data j
  let μ := scaledJumpLaw data j
  have hWint : Integrable W μ :=
    (continuous_jumpWindow _ _).integrable_of_hasCompactSupport (hasCompactSupport_jumpWindow _ _)
  have hI₁ := integrable_tail_indicator (integrable_levyWeight μ) (R := 1) le_rfl
  have hIR := integrable_tail_indicator (integrable_levyWeight μ) hR
  have hbound : (jumpTail 1).indicator (fun _ => (1 : ℝ)) ≤
      fun y => W y + (jumpTail R).indicator (fun _ => (1 : ℝ)) y := by
    intro y
    change (jumpTail 1).indicator (fun _ => (1 : ℝ)) y ≤
      W y + (jumpTail R).indicator (fun _ => (1 : ℝ)) y
    by_cases hy : y ∈ jumpTail 1
    · rw [indicator_of_mem hy]
      by_cases hR' : y ∈ jumpTail R
      · rw [indicator_of_mem hR']
        exact le_add_of_nonneg_left (jumpWindow_nonneg _ _ _)
      · rw [indicator_of_notMem hR', add_zero]
        have hlow : 1 < |y| := by simpa [jumpTail] using hy
        have hhigh : |y| ≤ (R : ℝ) := le_of_not_gt hR'
        rw [show W y = 1 from jumpWindow_one (by norm_num) (by linarith) hhigh]
    · rw [indicator_of_notMem hy]
      exact add_nonneg (jumpWindow_nonneg _ _ _) (indicator_nonneg (by simp) _)
  have hi := integral_mono hI₁ (hWint.add hIR) hbound
  rw [integral_add' hWint hIR,
    integral_indicator_const (μ := μ) (1 : ℝ) (measurable_jumpTail 1),
    integral_indicator_const (μ := μ) (1 : ℝ) (measurable_jumpTail R)] at hi
  simp only [smul_eq_mul, mul_one] at hi
  have hs : |∫ y, W y ∂μ| ≤ B := by
    simpa [Real.dist_eq] using Metric.mem_closedBall.mp (hB ⟨j, rfl⟩)
  exact hi.trans (add_le_add ((le_abs_self _).trans (hs.trans (le_max_right _ _))) (htail j).le)

private noncomputable def exitBump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, by norm_num, by norm_num⟩

private theorem exitBump_test : (exitBump : ℝ → ℝ) ∈ smoothCompactSupportTestSet :=
  ⟨exitBump.contDiff, exitBump.hasCompactSupport⟩

private theorem dilation_taylor_bound {φ : ℝ → ℝ} {C c : ℝ} (hc0 : 0 ≤ c)
    (hTaylor : ∀ u v, |φ (u + v) - φ u - deriv φ u * v -
        deriv (deriv φ) u * (v ^ 2 / 2)| ≤ C * |v| ^ 3)
    (hdf : ∀ u, deriv (fun w => φ (c * w)) u = c * deriv φ (c * u))
    (hddf : ∀ u, deriv (deriv (fun w => φ (c * w))) u =
      c ^ 2 * deriv (deriv φ) (c * u))
    (z y : ℝ) :
    |jumpIncrement (fun w => φ (c * w)) z y -
        jumpTaylor (fun w => φ (c * w)) z y| ≤ C * (c ^ 3 * |y| ^ 3) := by
  rw [jumpIncrement, jumpTaylor, ← sub_sub, hdf, hddf]
  have heq : φ (c * (z + y)) - φ (c * z) - c * deriv φ (c * z) * y -
      c ^ 2 * deriv (deriv φ) (c * z) * (y ^ 2 / 2) =
      φ (c * z + c * y) - φ (c * z) - deriv φ (c * z) * (c * y) -
        deriv (deriv φ) (c * z) * ((c * y) ^ 2 / 2) := by
    rw [mul_add c z y]
    ring
  rw [heq]
  simpa only [abs_mul, abs_of_nonneg hc0, mul_pow] using hTaylor (c * z) (c * y)

private theorem dilation_increment_bound {φ : ℝ → ℝ} {c : ℝ} {L : ℝ≥0}
    (hc : 0 ≤ c) (hL : LipschitzWith L φ) (z y : ℝ) :
    |jumpIncrement (fun w => φ (c * w)) z y| ≤ (L : ℝ) * c * |y| := by
  have hd : dist (c * (z + y)) (c * z) = c * |y| := by
    rw [Real.dist_eq, mul_add c z y, add_sub_cancel_left, abs_mul, abs_of_nonneg hc]
  have hl := hL.dist_le_mul (c * (z + y)) (c * z)
  rw [hd, Real.dist_eq, ← mul_assoc] at hl
  exact hl

private theorem abs_jumpRemainder_dilation_le {φ : ℝ → ℝ} {C c : ℝ} {L : ℝ≥0} {R : ℕ}
    (hR : 1 ≤ R) (hc0 : 0 ≤ c) (hC : 0 ≤ C) (hcu : c ^ 3 ≤ c)
    (hφrange : ∀ v, 0 ≤ φ v ∧ φ v ≤ 1)
    (htaylor : ∀ z y, |jumpIncrement (fun w => φ (c * w)) z y -
      jumpTaylor (fun w => φ (c * w)) z y| ≤ C * (c ^ 3 * |y| ^ 3))
    (hL : LipschitzWith L φ) (z y : ℝ) :
    |jumpRemainder (fun w => φ (c * w)) z y| ≤ C * c * truncatedSquare y +
      ((L : ℝ) * c * R) * (jumpTail 1).indicator (fun _ => (1 : ℝ)) y +
        (jumpTail R).indicator (fun _ => (1 : ℝ)) y := by
  by_cases hy : |y| ≤ 1
  · have hy' : y ∈ Icc (-1 : ℝ) 1 := abs_le.mp hy
    rw [jumpRemainder, indicator_of_mem hy']
    refine (htaylor z y).trans ?_
    have htail₁ : y ∉ jumpTail 1 := by simpa [jumpTail, not_lt] using hy
    have htailR : y ∉ jumpTail R := fun h => htail₁ (jumpTail_antitone hR h)
    dsimp only [truncatedSquare]
    rw [indicator_of_mem hy', indicator_of_notMem htail₁, indicator_of_notMem htailR,
      mul_zero, add_zero, add_zero, pow_succ |y| 2, sq_abs, mul_assoc C c]
    apply mul_le_mul_of_nonneg_left _ hC
    exact mul_le_mul hcu (mul_le_of_le_one_right (sq_nonneg y) hy)
      (mul_nonneg (sq_nonneg y) (abs_nonneg y)) hc0
  · have hy' : y ∉ Icc (-1 : ℝ) 1 := fun h => hy (abs_le.mpr h)
    have hy₁ : y ∈ jumpTail 1 := by simpa [jumpTail] using lt_of_not_ge hy
    rw [jumpRemainder, indicator_of_notMem hy', sub_zero]
    dsimp only [truncatedSquare]
    rw [indicator_of_notMem hy', mul_zero, zero_add, indicator_of_mem hy₁, mul_one]
    by_cases hyR : y ∈ jumpTail R
    · rw [indicator_of_mem hyR]
      have h₁ := hφrange (c * (z + y))
      have h₂ := hφrange (c * z)
      have hinc : |jumpIncrement (fun w => φ (c * w)) z y| ≤ 1 := by
        change |φ (c * (z + y)) - φ (c * z)| ≤ 1
        exact abs_le.mpr ⟨by linarith only [h₁.1, h₂.2], by linarith only [h₁.2, h₂.1]⟩
      exact hinc.trans (le_add_of_nonneg_left (by positivity))
    · rw [indicator_of_notMem hyR, add_zero]
      have hyR' : |y| ≤ (R : ℝ) := le_of_not_gt hyR
      exact (dilation_increment_bound hc0 hL z y).trans
        (mul_le_mul_of_nonneg_left hyR' (by positivity))

private theorem exists_exitDilation (x B ε : ℝ) (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ c * |x| ≤ 1 ∧ c * B ≤ ε / 2 := by
  let d := |x| + 1
  let e := B + 1
  have hd : 0 < d := by dsimp [d]; positivity
  have he : 0 < e := by dsimp [e]; positivity
  let c := min (1 / d) (min 1 (ε / 2 / e))
  have hc : 0 < c := by dsimp only [c]; positivity
  have hmid : c ≤ min 1 (ε / 2 / e) := min_le_right _ _
  have hleft : c ≤ 1 / d := min_le_left _ _
  have hright : c ≤ ε / 2 / e := hmid.trans (min_le_right _ _)
  refine ⟨c, hc, hmid.trans (min_le_left _ _), ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hc.le).trans
      ((le_div_iff₀ hd).mp hleft)
  · exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hc.le).trans
      ((le_div_iff₀ he).mp hright)

private theorem abs_integral_remainder_le (data : LogJumpGeneratorData) (hdata : data.Valid)
    (f : ℝ → ℝ) (hf : f ∈ smoothCompactSupportTestSet) (j : ℕ) (z : ℝ)
    {C c : ℝ} {L : ℝ≥0} {R : ℕ} (hR : 1 ≤ R)
    (hE : ∀ y, |jumpRemainder f z y| ≤ C * c * truncatedSquare y +
      ((L : ℝ) * c * R) * (jumpTail 1).indicator (fun _ => (1 : ℝ)) y +
        (jumpTail R).indicator (fun _ => (1 : ℝ)) y) :
    let μ := scaledJumpLaw data j
    |∫ y, jumpRemainder f z y ∂μ| ≤
      C * c * (∫ y, truncatedSquare y ∂μ) + (L : ℝ) * c * R * μ.real (jumpTail 1) +
        μ.real (jumpTail R) := by
  let _ : IsMarkovKernel data.P := hdata.1
  let _ := finite_scaledJumpLaw data j
  let μ := scaledJumpLaw data j
  let E : ℝ → ℝ := fun y => C * c * truncatedSquare y +
    ((L : ℝ) * c * R) * (jumpTail 1).indicator (fun _ => (1 : ℝ)) y +
      (jumpTail R).indicator (fun _ => (1 : ℝ)) y
  have hE' : ∀ y, |jumpRemainder f z y| ≤ E y := hE
  have hq := integrable_truncatedSquare (integrable_levyWeight μ)
  have hi₁ := integrable_tail_indicator (integrable_levyWeight μ) (R := 1) le_rfl
  have hiR := integrable_tail_indicator (integrable_levyWeight μ) hR
  have hreq := (integrable_jumpRemainder (integrable_levyWeight μ) f hf z).abs
  have hsq := hq.const_mul (C * c)
  have hmass := hi₁.const_mul ((L : ℝ) * c * R)
  have hsum : Integrable E μ := (hsq.add hmass).add hiR
  have habs := (abs_integral_le_integral_abs (f := jumpRemainder f z) (μ := μ)).trans
    (integral_mono hreq hsum hE')
  have hsplit := integral_add (hsq.add hmass) hiR
  simp only [Pi.add_apply] at hsplit
  dsimp only [E] at habs
  rw [hsplit, integral_add hsq hmass, integral_const_mul, integral_const_mul,
    integral_indicator_const (μ := μ) (1 : ℝ) (measurable_jumpTail 1),
    integral_indicator_const (μ := μ) (1 : ℝ) (measurable_jumpTail R)] at habs
  simp only [smul_eq_mul, mul_one] at habs
  exact habs

private theorem abs_compound_bound (data : LogJumpGeneratorData) (hdata : data.Valid)
    (f : ℝ → ℝ) (hf : f ∈ smoothCompactSupportTestSet) (j : ℕ) (z : ℝ)
    {C c : ℝ} {L : ℝ≥0} {R : ℕ} (hR : 1 ≤ R)
    {m₁ m₂ M B₁ B₂ δ : ℝ}
    (hC : 0 ≤ C) (hc0 : 0 ≤ c)
    (hlinAbs : |data.a j * ∫ y in Icc (-1) 1, y ∂logRatioJumpLaw data.P j| ≤ m₁)
    (hquadAbs : |data.a j * ∫ y in Icc (-1) 1, y ^ 2 ∂logRatioJumpLaw data.P j| ≤ m₂)
    (hdfAbs : |deriv f z| ≤ c * B₁)
    (hddfAbs : |deriv (deriv f) z / 2| ≤ c * (B₂ / 2))
    (hm : (scaledJumpLaw data j).real (jumpTail 1) ≤ M)
    (ht : (scaledJumpLaw data j).real (jumpTail R) ≤ δ)
    (hE : ∀ y, |jumpRemainder f z y| ≤ C * c * truncatedSquare y +
      ((L : ℝ) * c * R) * (jumpTail 1).indicator (fun _ => (1 : ℝ)) y +
        (jumpTail R).indicator (fun _ => (1 : ℝ)) y) :
    |compoundGenerator data j f z| ≤
      (C * c * m₂ + (L : ℝ) * c * R * M + δ) +
        m₁ * (c * B₁) + m₂ * (c * (B₂ / 2)) := by
  let μ := scaledJumpLaw data j
  have habs := abs_integral_remainder_le data hdata f hf j z hR hE
  have hmoment : (∫ y, truncatedSquare y ∂μ) ≤ m₂ := by
    change (∫ y, (Icc (-1 : ℝ) 1).indicator (fun z => z ^ 2) y ∂μ) ≤ m₂
    rw [integral_scaledJumpLaw data hdata, integral_indicator measurableSet_Icc]
    exact (le_abs_self _).trans hquadAbs
  rw [compound_eq_remainder_add_moments data hdata f hf]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have hfirst := abs_add_le (∫ y, jumpRemainder f z y ∂μ)
    ((data.a j * ∫ y in Icc (-1) 1, y ∂logRatioJumpLaw data.P j) * deriv f z)
  rw [abs_mul] at hfirst
  calc
    _ ≤ |∫ y, jumpRemainder f z y ∂μ| +
        |data.a j * ∫ y in Icc (-1) 1, y ∂logRatioJumpLaw data.P j| * |deriv f z| +
        |data.a j * ∫ y in Icc (-1) 1, y ^ 2 ∂logRatioJumpLaw data.P j| *
          |deriv (deriv f) z / 2| := add_le_add_left hfirst _
    _ ≤ (C * c * m₂ + (L : ℝ) * c * R * M + δ) +
        m₁ * (c * B₁) + m₂ * (c * (B₂ / 2)) := by
      have hr : |∫ y, jumpRemainder f z y ∂μ| ≤
          C * c * m₂ + (L : ℝ) * c * R * M + δ :=
        habs.trans (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left hmoment (mul_nonneg hC hc0))
          (mul_le_mul_of_nonneg_left hm (by positivity))) ht)
      exact add_le_add (add_le_add hr
        (mul_le_mul hlinAbs hdfAbs (abs_nonneg _) ((abs_nonneg _).trans hlinAbs)))
        (mul_le_mul hquadAbs hddfAbs (abs_nonneg _) ((abs_nonneg _).trans hquadAbs))

private theorem exists_abs_bound_of_tendsto {u : ℕ → ℝ} {l : ℝ}
    (hu : Tendsto u atTop (𝓝 l)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j, |u j| ≤ M := by
  obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto _ hu).subset_closedBall (0 : ℝ)
  refine ⟨max 0 B, le_max_left _ _, fun j => ?_⟩
  have h := Metric.mem_closedBall.mp (hB ⟨j, rfl⟩)
  rw [Real.dist_eq, sub_zero] at h
  exact h.trans (le_max_right _ _)

private theorem dilation_second_deriv (φ : ℝ → ℝ) (c z : ℝ) :
    deriv (deriv (fun w => φ (c * w))) z = c ^ 2 * deriv (deriv φ) (c * z) := by
  rw [show deriv (fun w => φ (c * w)) = fun u => c * deriv φ (c * u) from
    funext (deriv_comp_mul_left c φ), deriv_const_mul_field, deriv_comp_mul_left]
  simp only [smul_eq_mul, pow_two, mul_assoc]

private theorem dilation_test {φ : ℝ → ℝ} (hφ : φ ∈ smoothCompactSupportTestSet)
    {c : ℝ} (hc : c ≠ 0) :
    (fun w : ℝ => φ (c * w)) ∈ smoothCompactSupportTestSet := by
  have hconst : ContDiff ℝ ∞ (fun _ : ℝ => c) := contDiff_const
  have hid : ContDiff ℝ ∞ (id : ℝ → ℝ) := contDiff_id
  have hmul : ContDiff ℝ ∞ (fun w : ℝ => c * w) := hconst.mul hid
  have hd : ContDiff ℝ ∞ φ := hφ.1
  have hcomp : ContDiff ℝ ∞ (φ ∘ fun w : ℝ => c * w) := hd.comp hmul
  have hcs : HasCompactSupport φ := hφ.2
  have hs : HasCompactSupport (fun w : ℝ => φ (c • w)) := hcs.comp_smul hc
  exact ⟨hcomp, hs⟩

private theorem compound_dilation_bound (data : LogJumpGeneratorData) (hdata : data.Valid)
    {φ : ℝ → ℝ} (hφ : φ ∈ smoothCompactSupportTestSet) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hφrange : ∀ v, 0 ≤ φ v ∧ φ v ≤ 1) {C : ℝ} (hC : 0 ≤ C)
    (hTaylor : ∀ u v, |φ (u + v) - φ u - deriv φ u * v -
      deriv (deriv φ) u * (v ^ 2 / 2)| ≤ C * |v| ^ 3)
    {L : ℝ≥0} (hL : LipschitzWith L φ) {R : ℕ} (hR : 1 ≤ R)
    {m₁ m₂ M B₁ B₂ δ : ℝ}
    (hb₁ : ∀ u, |deriv φ u| ≤ B₁) (hb₂ : ∀ u, |deriv (deriv φ) u| ≤ B₂)
    (j : ℕ) (z : ℝ)
    (hlin : |data.a j * ∫ y in Icc (-1) 1, y ∂logRatioJumpLaw data.P j| ≤ m₁)
    (hquad : |data.a j * ∫ y in Icc (-1) 1, y ^ 2 ∂logRatioJumpLaw data.P j| ≤ m₂)
    (hm : (scaledJumpLaw data j).real (jumpTail 1) ≤ M)
    (ht : (scaledJumpLaw data j).real (jumpTail R) ≤ δ) :
    |compoundGenerator data j (fun w => φ (c * w)) z| ≤
      c * (C * m₂ + (L : ℝ) * R * M + m₁ * B₁ + m₂ * (B₂ / 2)) + δ := by
  let f : ℝ → ℝ := fun w => φ (c * w)
  have hf : f ∈ smoothCompactSupportTestSet := dilation_test hφ hc0.ne'
  have hdf (u : ℝ) : deriv f u = c * deriv φ (c * u) :=
    deriv_comp_mul_left c φ u
  have hddf (u : ℝ) : deriv (deriv f) u = c ^ 2 * deriv (deriv φ) (c * u) :=
    dilation_second_deriv φ c u
  have hsq : c ^ 2 ≤ c := by
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hc1 hc0.le
  have hcu : c ^ 3 ≤ c :=
    calc
      c ^ 3 = c ^ 2 * c := by ring
      _ ≤ c ^ 2 := mul_le_of_le_one_right (sq_nonneg c) hc1
      _ ≤ c := hsq
  have hdfAbs : |deriv f z| ≤ c * B₁ := by
    rw [hdf, abs_mul, abs_of_nonneg hc0.le]
    exact mul_le_mul_of_nonneg_left (hb₁ (c * z)) hc0.le
  have hddfAbs : |deriv (deriv f) z / 2| ≤ c * (B₂ / 2) := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), hddf, abs_mul,
      abs_of_nonneg (sq_nonneg c), mul_div_assoc]
    exact mul_le_mul hsq (div_le_div_of_nonneg_right (hb₂ (c * z)) (by norm_num))
      (by positivity) hc0.le
  have hE := abs_jumpRemainder_dilation_le hR hc0.le hC hcu hφrange
    (dilation_taylor_bound hc0.le hTaylor hdf hddf) hL z
  calc
    _ ≤ (C * c * m₂ + (L : ℝ) * c * R * M + δ) +
        m₁ * (c * B₁) + m₂ * (c * (B₂ / 2)) :=
      abs_compound_bound data hdata f hf j z hR hC hc0.le hlin hquad hdfAbs hddfAbs hm ht hE
    _ = _ := by ring

private theorem exists_exitTest_small_compound (data : LogJumpGeneratorData) (hdata : data.Valid)
    (hA1 : scaledJumpRatioVagueConvergence data) (hA2 : scaledTruncatedLogJumpMomentsConverge data) (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : ℝ → ℝ, f ∈ smoothCompactSupportTestSet ∧ f x = 1 ∧ (∀ z, 0 ≤ f z ∧ f z ≤ 1) ∧
      ∀ j z, |compoundGenerator data j f z| ≤ ε := by
  obtain ⟨R, hR, ht, _⟩ := exists_uniform_logRatioJumpTail data hdata hA1 (half_pos hε)
  obtain ⟨M, hM, hm⟩ := exists_bound_largeJumpMass data hdata hA1
  obtain ⟨m₁, hm₁, hlin⟩ := exists_abs_bound_of_tendsto hA2.1
  obtain ⟨m₂, hm₂, hquad⟩ := exists_abs_bound_of_tendsto hA2.2
  obtain ⟨C, hC, hTaylor⟩ := second_order_remainder_bound exitBump_test
  obtain ⟨L, hL⟩ := exists_lipschitzWith_of_smooth_compactSupport exitBump_test
  have hφ' := contDiff_deriv_top exitBump_test.1
  obtain ⟨B₁, hB₁, hb₁⟩ :=
    exists_bound_of_compactSupport hφ'.continuous exitBump_test.2.deriv
  obtain ⟨B₂, hB₂, hb₂⟩ :=
    exists_bound_of_compactSupport (contDiff_deriv_top hφ').continuous exitBump_test.2.deriv.deriv
  let bound := C * m₂ + (L : ℝ) * R * M + m₁ * B₁ + m₂ * (B₂ / 2)
  have hbound : 0 ≤ bound := by dsimp [bound]; positivity
  obtain ⟨c, hc0, hc1, hcx, hcε⟩ := exists_exitDilation x bound ε hbound hε
  let φ : ℝ → ℝ := exitBump
  have hφrange (v : ℝ) : 0 ≤ φ v ∧ φ v ≤ 1 := ⟨exitBump.nonneg, exitBump.le_one⟩
  refine ⟨fun z => φ (c * z), dilation_test exitBump_test hc0.ne', ?_,
    fun z => hφrange (c * z), fun j z => ?_⟩
  · apply exitBump.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg hc0.le]
    exact hcx
  · have h := compound_dilation_bound data hdata exitBump_test hc0 hc1 hφrange hC hTaylor
      hL hR hb₁ hb₂ j z (hlin j) (hquad j) (hm j) (ht j).le
    exact h.trans (show c * bound + ε / 2 ≤ ε by linarith only [hcε])

private theorem exists_exitTest_small_interp (data : LogJumpGeneratorData) (hdata : data.Valid)
    (hA1 : scaledJumpRatioVagueConvergence data) (hA2 : scaledTruncatedLogJumpMomentsConverge data) (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : ℝ → ℝ, f ∈ smoothCompactSupportTestSet ∧ f x = 1 ∧ (∀ z, 0 ≤ f z ∧ f z ≤ 1) ∧
      ∀ n z, |interpGenerator data n f z| ≤ ε := by
  obtain ⟨f, hf, hfx, hrange, hB⟩ := exists_exitTest_small_compound data hdata hA1 hA2 x hε
  refine ⟨f, hf, hfx, hrange, fun n z => ?_⟩
  let θ := interpFraction n z
  have hθ : 0 ≤ θ := Nat.zero_le_self_sub_floor (by positivity)
  have hθ' : θ ≤ 1 := (Nat.self_sub_floor_lt_one _).le
  unfold interpGenerator
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hθ'), abs_of_nonneg hθ]
  calc
    _ ≤ (1 - θ) * ε + θ * ε := add_le_add
      (mul_le_mul_of_nonneg_left (hB _ _) (sub_nonneg.2 hθ'))
      (mul_le_mul_of_nonneg_left (hB _ _) hθ)
    _ = ε := by ring

end BGW.Probability.TimeChange
