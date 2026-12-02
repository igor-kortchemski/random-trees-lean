/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.BridgeConvergence.LargeEndpointLLT
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Series estimates for matching a tilted mean
-/

namespace BGW.Probability.BridgeConvergence

open BGW.Analysis.Complex
open Filter Set
open scoped Asymptotics BigOperators NNReal Topology

private theorem exists_zero_of_leadingCoefficient_neg (a : ℕ → ℝ) (i : ℕ)
    (ha : Summable (fun k => ‖a k‖)) (hzero : ∀ k < i, a k = 0)
    (hi : a i < 0) (hone : 0 < ∑' k, a k) :
    ∃ x ∈ Ioc (0 : ℝ) 1, (∑' k, a k * x ^ k) = 0 := by
  let f (x : ℝ) := ∑' k, a k * x ^ k
  let C := ∑' k, ‖a k‖
  have hC : 0 ≤ C := tsum_nonneg fun k => norm_nonneg (a k)
  have hbound (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (k : ℕ) :
      ‖a k * x ^ k‖ ≤ ‖a k‖ := by
    rw [norm_mul, norm_pow, Real.norm_of_nonneg hx.1]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hx.1 hx.2)
  have hcont : ContinuousOn f (Icc 0 1) :=
    continuousOn_tsum (fun k => by fun_prop) ha (fun k x hx => hbound x hx k)
  let x₀ := min (1 / 2 : ℝ) (-a i / (2 * (C + 1)))
  have hx₀ : 0 < x₀ := lt_min (by norm_num) (div_pos (neg_pos.mpr hi) (by positivity))
  have hx₁ : x₀ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hsmall : x₀ * C < -a i := by
    have h := (le_div_iff₀ (show 0 < 2 * (C + 1) by positivity)).mp (min_le_right
      (1 / 2 : ℝ) (-a i / (2 * (C + 1))))
    change x₀ * (2 * (C + 1)) ≤ -a i at h
    nlinarith [mul_nonneg hx₀.le hC]
  let d (k : ℕ) := if k = i then a i else 0
  have hd : Summable d := by
    apply summable_of_ne_finset_zero (s := {i})
    intro k hk
    have hki : k ≠ i := by simpa using hk
    simp [d, hki]
  have hsumD : (∑' k, d k) = a i := by
    simp [d, tsum_ite_eq]
  have hdom (k : ℕ) : a k * x₀ ^ k ≤ x₀ ^ i * (d k + x₀ * ‖a k‖) := by
    rcases lt_trichotomy k i with hki | hki | hik
    · simp [hzero k hki, d, hki.ne]
    · subst k
      simp only [d, ite_eq_left rfl]
      calc
        a i * x₀ ^ i = x₀ ^ i * a i := mul_comm _ _
        _ ≤ x₀ ^ i * (a i + x₀ * ‖a i‖) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
    · rw [show d k = 0 by simp [d, hik.ne'], zero_add, ← mul_assoc, ← pow_succ]
      calc
        a k * x₀ ^ k ≤ ‖a k‖ * x₀ ^ k :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ ‖a k‖ * x₀ ^ (i + 1) :=
          mul_le_mul_of_nonneg_left (pow_right_anti₀ hx₀.le hx₁ hik)
            (norm_nonneg _)
        _ = x₀ ^ (i + 1) * ‖a k‖ := mul_comm _ _
  have hmodel := (hd.add (ha.mul_left x₀)).mul_left (x₀ ^ i)
  have hleft := ha.of_norm_bounded (hbound x₀ ⟨hx₀.le, hx₁⟩)
  have hneg : f x₀ ≤ 0 := by
    calc
      f x₀ ≤ ∑' k, x₀ ^ i * (d k + x₀ * ‖a k‖) := hleft.tsum_le_tsum hdom hmodel
      _ = x₀ ^ i * (a i + x₀ * C) := by
        rw [tsum_mul_left, hd.tsum_add (ha.mul_left x₀), hsumD, tsum_mul_left]
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hx₀.le _) (by linarith)
  have hpos : 0 ≤ f 1 := by simpa [f] using hone.le
  obtain ⟨x, hx, hroot⟩ := intermediate_value_Icc hx₁
    (hcont.mono (Icc_subset_Icc_left hx₀.le))
    (show 0 ∈ Icc (f x₀) (f 1) from ⟨hneg, hpos⟩)
  exact ⟨x, ⟨hx₀.trans_le hx.1, hx.2⟩, hroot⟩

private theorem summable_signed_weight {w : ℕ → ℝ≥0} {r m : ℝ} (hr : 0 ≤ r)
    (h₀ : Summable (fun k : ℕ => (w k : ℝ) * r ^ k))
    (h₁ : Summable (fun k : ℕ => (k : ℝ) * (w k : ℝ) * r ^ k)) :
    Summable (fun k : ℕ => ‖((k : ℝ) - m) * (w k : ℝ) * r ^ k‖) := by
  refine (h₁.add (h₀.mul_left ‖m‖)).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro k
  change ‖((k : ℝ) - m) * (w k : ℝ) * r ^ k‖ ≤
    (k : ℝ) * (w k : ℝ) * r ^ k + ‖m‖ * ((w k : ℝ) * r ^ k)
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (NNReal.coe_nonneg _),
    Real.norm_of_nonneg (pow_nonneg hr _)]
  calc
    ‖(k : ℝ) - m‖ * (w k : ℝ) * r ^ k ≤
        (‖(k : ℝ)‖ + ‖m‖) * (w k : ℝ) * r ^ k :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (NNReal.coe_nonneg _)) (pow_nonneg hr _)
    _ = _ := by rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; ring

private theorem tsum_signed_weight {w : ℕ → ℝ≥0} {q m : ℝ}
    (h₀ : Summable (fun k : ℕ => (w k : ℝ) * q ^ k))
    (h₁ : Summable (fun k : ℕ => (k : ℝ) * (w k : ℝ) * q ^ k)) :
    (∑' k : ℕ, ((k : ℝ) - m) * (w k : ℝ) * q ^ k) =
      (∑' k : ℕ, (k : ℝ) * (w k : ℝ) * q ^ k) -
        m * (∑' k : ℕ, (w k : ℝ) * q ^ k) := by
  simp_rw [sub_mul, mul_assoc m]
  rw [h₁.tsum_sub (h₀.mul_left m), tsum_mul_left]

private theorem weightSeries_pos {w : ℕ → ℝ≥0} {q : ℝ} (hq : 0 < q)
    (hs : Summable (fun k : ℕ => (w k : ℝ) * q ^ k)) {i : ℕ} (hi : w i ≠ 0) :
    0 < ∑' k : ℕ, (w k : ℝ) * q ^ k :=
  hs.tsum_pos (fun k => by positivity) i
    (mul_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hi)) (pow_pos hq _))

private theorem positiveScale_cpow (q : ℝ) (hq : 0 < q) (z : ℂ) (hz : z ≠ 0) (α : ℝ) :
    ((q : ℂ) * z) ^ (-(α : ℂ)) = ((q ^ (-α) : ℝ) : ℂ) * z ^ (-(α : ℂ)) := by
  have hq₀ := Complex.ofReal_ne_zero.mpr hq.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hq₀ hz),
    Complex.log_ofReal_mul hq hz, Complex.ofReal_log hq.le,
    add_mul, Complex.exp_add, ← Complex.cpow_def_of_ne_zero hq₀,
    ← Complex.cpow_def_of_ne_zero hz, ← Complex.ofReal_neg, ← Complex.ofReal_cpow hq.le]

private theorem singular_realPart_tendsto_atTop (G : ℂ → ℂ) {ρ c α : ℝ}
    (hc : 0 < c) (hα : 0 < α) (hG : AlgebraicSingularityAtRadius G ρ c α) :
    Tendsto (fun z : ℝ => (G ((ρ : ℂ) - (z : ℂ))).re) (𝓝[>] 0) atTop := by
  have hreal : Tendsto (fun z : ℝ => (z : ℂ)) (𝓝[>] 0)
      (𝓝[{z : ℂ | 0 < z.re}] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with z hz
    simpa using hz
  have he := hG.comp_tendsto hreal
  have hr : (fun z : ℝ => (G ((ρ : ℂ) - (z : ℂ))).re) ~[𝓝[>] 0]
      (fun z : ℝ => c * z ^ (-α)) := by
    rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff] at he ⊢
    intro ε hε
    filter_upwards [he hε, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with z hz hp
    have hp' : 0 < z := hp
    change ‖G ((ρ : ℂ) - (z : ℂ)) - (c : ℂ) * (z : ℂ) ^ (-(α : ℂ))‖ ≤
      ε * ‖(c : ℂ) * (z : ℂ) ^ (-(α : ℂ))‖ at hz
    rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow hp'.le, ← Complex.ofReal_mul,
      Complex.norm_real] at hz
    refine (Complex.abs_re_le_norm (G ((ρ : ℂ) - (z : ℂ)) -
      ((c * z ^ (-α) : ℝ) : ℂ))).trans ?_
    simpa only [Complex.sub_re, Complex.ofReal_re, Real.norm_eq_abs] using hz
  exact hr.symm.tendsto_atTop
    ((tendsto_rpow_neg_nhdsGT_zero (neg_neg_of_pos hα)).const_mul_atTop hc)

private theorem exists_r_lt_radius_of_tendsto_re {G : ℂ → ℂ} {ρ : ℝ}
    (h : Tendsto (fun z : ℝ => (G ((ρ : ℂ) - (z : ℂ))).re) (𝓝[>] 0) atTop)
    {s : ℝ} (hs : s < ρ) (M : ℝ) :
    ∃ r ∈ Ioo s ρ, M < (G (r : ℂ)).re := by
  have hsmall : ∀ᶠ z in 𝓝[>] (0 : ℝ), z ∈ Ioo 0 (ρ - s) :=
    Ioo_mem_nhdsGT (sub_pos.mpr hs)
  have he := hsmall.and (h.eventually_gt_atTop M)
  obtain ⟨z, hz, hM⟩ := he.exists
  exact ⟨ρ - z, ⟨by linarith [hz.2], by linarith [hz.1]⟩, by
    simpa only [Complex.ofReal_sub] using hM⟩

end BGW.Probability.BridgeConvergence
