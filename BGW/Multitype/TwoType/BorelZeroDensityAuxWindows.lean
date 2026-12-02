/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Multitype.TwoType.BorelZeroDensityAuxScales
import BGW.ContinuumTrees.BridgeConvergence.BulkGaussianAuxDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Private moving-window estimates for the zero-density [FerayKortchemski2018] regime. -/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace BGW.Multitype.TwoType.LongCycleFactorization

open BGW.Probability.BridgeConvergence
open Asymptotics

private theorem zeroDensity_normalDensity_uniform {a b ε : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (hε : 0 < ε) :
    ∃ d > 0, ∀ v ∈ Icc a b, ∀ w ∈ Icc a b, |v - w| < d → ∀ x : ℝ,
      |normalDensity v x - normalDensity w x| < ε := by
  have hb : 0 < b := ha.trans_le hab
  let s := Real.sqrt (2 * Real.pi * a)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity [Real.pi_pos])
  have ht : Tendsto (fun R : ℝ => Real.exp (-R / (8 * b))) atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    have h : Tendsto (fun R : ℝ => R / (8 * b)) atTop atTop :=
      tendsto_id.atTop_div_const (by positivity)
    rw [show (fun R : ℝ => -R / (8 * b)) = (fun R : ℝ => -(R / (8 * b))) by
      funext R
      rw [neg_div]]
    exact tendsto_neg_atTop_atBot.comp h
  obtain ⟨R, hR, htail⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (ht.eventually (gt_mem_nhds (by positivity : 0 < ε / 2 * s)))).exists
  let Q := Icc a b ×ˢ Icc (-R) R
  have hcont : ContinuousOn (fun p : ℝ × ℝ => normalDensity p.1 p.2) Q := by
    intro p hp
    have hv : 0 < p.1 := ha.trans_le hp.1.1
    have he := ((continuousAt_snd.pow 2).neg.div
      (continuousAt_const.mul continuousAt_fst) (by positivity : 2 * p.1 ≠ 0)).rexp
    exact (he.div ((continuousAt_const.mul continuousAt_fst).sqrt)
      (by positivity [Real.pi_pos] : Real.sqrt (2 * Real.pi * p.1) ≠ 0)).continuousWithinAt
  obtain ⟨d, hd, hc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hcont) ε hε
  refine ⟨d, hd, fun v hv w hw hdist x => ?_⟩
  by_cases hx : |x| ≤ R
  · apply hc (v, x) ⟨hv, abs_le.mp hx⟩ (w, x) ⟨hw, abs_le.mp hx⟩
    simpa [Prod.dist_eq, Real.dist_eq] using hdist
  · have hsmall (u : ℝ) (hu : u ∈ Icc a b) : |normalDensity u x| < ε / 2 := by
      have hu₀ := ha.trans_le hu.1
      have hs₁ : s ≤ Real.sqrt (2 * Real.pi * u) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hu.1 (by positivity [Real.pi_pos]))
      have hx' : R ≤ x ^ 2 := by
        have hx₁ : 1 ≤ |x| := hR.trans (le_of_lt (lt_of_not_ge hx))
        nlinarith [abs_nonneg x, sq_abs x]
      have he : -x ^ 2 / (2 * u) ≤ -R / (8 * b) := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        nlinarith [mul_nonneg (show 0 ≤ R by linarith) (sub_nonneg.mpr hu.2),
          mul_nonneg (show 0 ≤ R by linarith) (sub_nonneg.mpr hab)]
      rw [normalDensity, abs_of_nonneg (by positivity)]
      apply (div_lt_iff₀ (by positivity)).2
      exact ((Real.exp_le_exp.mpr he).trans_lt htail).trans_le
        (mul_le_mul_of_nonneg_left hs₁ (half_pos hε).le)
    calc
      _ ≤ |normalDensity v x| + |normalDensity w x| := abs_sub _ _
      _ < ε := by linarith [hsmall v hv, hsmall w hw]

private theorem zeroDensity_window_error (K : ℕ → ℕ) (hKtop : Tendsto K atTop atTop)
    {u : ℝ} :
    Tendsto (fun n => ((1 + u) + (K n : ℝ) ^ (3 / 4 : ℝ)) / (K n : ℝ))
      atTop (𝓝 0) := by
  have hKR : Tendsto (fun n => (K n : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_iff (R := ℝ)).mpr hKtop
  have hp := (tendsto_rpow_neg_atTop (y := (1 : ℝ) / 4) (by norm_num)).comp hKR
  have hi := tendsto_inv_atTop_zero.comp hKR
  have h := (hi.const_mul (1 + u)).add hp
  have he : (fun n => (1 + u) * (K n : ℝ)⁻¹ + (K n : ℝ) ^ (-(1 / 4 : ℝ))) =ᶠ[atTop]
      (fun n => ((1 + u) + (K n : ℝ) ^ (3 / 4 : ℝ)) / (K n : ℝ)) := by
    filter_upwards [hKR.eventually_gt_atTop 0] with n hn
    have hpow : (K n : ℝ) ^ (3 / 4 : ℝ) / (K n : ℝ) =
        (K n : ℝ) ^ (-(1 / 4 : ℝ)) := by
      calc
        (K n : ℝ) ^ (3 / 4 : ℝ) / (K n : ℝ) =
            (K n : ℝ) ^ (3 / 4 : ℝ) / (K n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (K n : ℝ) ^ (3 / 4 - 1 : ℝ) := (Real.rpow_sub hn _ _).symm
        _ = (K n : ℝ) ^ (-(1 / 4 : ℝ)) := by norm_num
    rw [← hpow]
    simp only [div_eq_mul_inv, add_mul]
  have h' : Tendsto
      (fun n => (1 + u) * (K n : ℝ)⁻¹ + (K n : ℝ) ^ (-(1 / 4 : ℝ)))
      atTop (𝓝 ((1 + u) * 0 + 0)) := by
    simpa only [Function.comp_apply] using h
  simpa only [mul_zero, add_zero] using h'.congr' he

private theorem zeroDensity_window_abs_length (u : ℝ) (K : ℕ) (j : ℤ)
    (hj : |(j : ℝ)| ≤ (K : ℝ) ^ (3 / 4 : ℝ)) :
    |(((⌊u * (K : ℝ)⌋ + j : ℤ) : ℝ) - u * (K : ℝ))| ≤
      1 + (K : ℝ) ^ (3 / 4 : ℝ) := by
  have hfloor := Int.floor_le (u * (K : ℝ))
  have hfloor' := Int.sub_one_lt_floor (u * (K : ℝ))
  have hj' := abs_le.mp hj
  push_cast
  rw [abs_le]
  constructor <;> linarith [hj'.1, hj'.2]

end BGW.Multitype.TwoType.LongCycleFactorization
