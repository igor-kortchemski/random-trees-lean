/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Defs
public import BGW.Analysis.RegularVariation.Defs
import BGW.Probability.TimeChange.ChainFosterDriftAuxSmooth
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Transfer an interior state-power drift to a monotone equivalent of the rate scale. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace BGW.Probability.TimeChange.FosterEstimates

open BGW.Analysis.RegularVariation

private theorem transformed_deriv (ℓ : ℝ → ℝ) (hℓ : ContDiff ℝ 2 ℓ) (α p r : ℝ) :
    let f := fun t : ℝ => α * t + p * ℓ (t / r)
    deriv f = (fun t => α + (p / r) * deriv ℓ (t / r)) ∧
      deriv (deriv f) = fun t => (p / r / r) * deriv (deriv ℓ) (t / r) := by
  dsimp only
  have hℓ₁ := hℓ.differentiable (by norm_num)
  have hℓ₂ := ((contDiff_succ_iff_deriv (n := 1)).mp hℓ).2.2.differentiable (by norm_num)
  have h₁ : deriv (fun t : ℝ => α * t + p * ℓ (t / r)) =
      fun t => α + (p / r) * deriv ℓ (t / r) := by
    funext t
    have hdiv : HasDerivAt (fun y : ℝ => y / r) (1 / r) t :=
      (hasDerivAt_id t).div_const r
    have ht := ((hℓ₁ (t / r)).hasDerivAt.comp t hdiv).const_mul p
    have hd := ((hasDerivAt_id t).const_mul α).add ht
    change HasDerivAt (fun y : ℝ => α * y + p * ℓ (y / r))
      (α * 1 + p * (deriv ℓ (t / r) * (1 / r))) t at hd
    rw [hd.deriv]
    ring
  refine ⟨h₁, ?_⟩
  rw [h₁]
  funext t
  have hdiv : HasDerivAt (fun y : ℝ => y / r) (1 / r) t :=
    (hasDerivAt_id t).div_const r
  have ht := ((hℓ₂ (t / r)).hasDerivAt.comp t hdiv).const_mul (p / r)
  have hd := ht.const_add α
  change HasDerivAt (fun y : ℝ => α + (p / r) * deriv ℓ (y / r))
    ((p / r) * (deriv (deriv ℓ) (t / r) * (1 / r))) t at hd
  rw [hd.deriv]
  ring

private theorem regularlyVaryingSeq_of_equivalent {a v : ℕ → ℝ} {γ : ℝ}
    (hrv : RegularlyVaryingSeq γ a) (ha : ∀ n, 1 ≤ n → 0 < a n) (hv : ∀ n, 0 < v n)
    (heq : Tendsto (fun n => v n / a n) atTop (𝓝 1)) : RegularlyVaryingSeq γ v := by
  intro r hr
  have hm := tendsto_nat_floor_mul_atTop r hr
  have h := ((heq.comp hm).mul (hrv r hr)).div heq one_ne_zero
  rw [one_mul, div_one] at h
  refine h.congr' ?_
  filter_upwards [hm.eventually_ge_atTop 1, eventually_ge_atTop 1] with n hn₁ hn₂
  change (v ⌊r * n⌋₊ / a ⌊r * n⌋₊ * (a ⌊r * n⌋₊ / a n)) / (v n / a n) = _
  field_simp [(ha _ hn₁).ne', (ha _ hn₂).ne', (hv n).ne']

/-- A strict interior power drift persists under a smooth monotone equivalent rate. -/
public theorem exists_modulated_power_drift (P : Kernel ℕ ℕ) [IsMarkovKernel P]
    {a : ℕ → ℝ} {γ b r c : ℝ} {N : ℕ}
    (hγ : 0 < γ) (hb : γ < b) (hbr : b < r) (hc : 0 < c)
    (hrv : RegularlyVaryingSeq γ a) (ha : ∀ n, 1 ≤ n → 0 < a n)
    (hint : ∀ n, N < n → Integrable (fun k : ℕ => (k : ℝ) ^ r) (P n))
    (hd : ∀ n, N < n →
      (∫ k, (k : ℝ) ^ r ∂P n) - (n : ℝ) ^ r ≤ -c * (n : ℝ) ^ r / a n) :
    ∃ v : ℕ → ℝ, (∀ n, 0 < v n) ∧ Monotone v ∧
      Tendsto (fun n => v n / a n) atTop (𝓝 1) ∧ RegularlyVaryingSeq γ v ∧
      ∃ M : ℕ, N ≤ M ∧ ∃ d : ℝ, 0 < d ∧
        (∀ n, M < n → Integrable (fun k => v k ^ (b / γ)) (P n)) ∧
        ∀ n, M < n → (∫ k, v k ^ (b / γ) ∂P n) - v n ^ (b / γ) ≤
          -d * v n ^ (b / γ - 1) := by
  let p := b / γ
  let α := b / r
  have hbp := hγ.trans hb
  have hr := hbp.trans hbr
  have hp : 0 < p := div_pos hbp hγ
  have hα : 0 < α := div_pos hbp hr
  have hα' : α < 1 := (div_lt_one hr).mpr hbr
  obtain ⟨ℓ, hℓ, hequiv, hℓ₁, hℓ₂⟩ := exists_smooth_log_equivalent hrv ha
  let h (t : ℝ) := α * t + p * ℓ (t / r)
  have hh : ContDiff ℝ 2 h := by
    unfold h
    exact (contDiff_const.mul contDiff_id).add
      (contDiff_const.mul (hℓ.comp (contDiff_id.div_const r)))
  obtain ⟨hh₁, hh₂⟩ := transformed_deriv ℓ hℓ α p r
  have hdiv : Tendsto (fun t : ℝ => t / r) atTop atTop := tendsto_id.atTop_div_const hr
  have h₁ : Tendsto (deriv h) atTop (𝓝 α) := by
    change deriv h = _ at hh₁
    rw [hh₁]
    simpa only [Function.comp_def, mul_zero, add_zero] using
      (tendsto_const_nhds (x := α)).add ((hℓ₁.comp hdiv).const_mul (p / r))
  have h₂ : Tendsto (deriv (deriv h)) atTop (𝓝 0) := by
    change deriv (deriv h) = _ at hh₂
    rw [hh₂]
    simpa only [Function.comp_def, mul_zero] using (hℓ₂.comp hdiv).const_mul (p / r / r)
  obtain ⟨F, hF, hmono, hFeq, ht⟩ := exists_patched_log_scale h hh hα hα' h₁ h₂
  let S (n : ℕ) : ℝ := (n : ℝ) ^ r
  have hS (n : ℕ) : 0 ≤ S n := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hSt : Tendsto S atTop atTop := (tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop
  let v (n : ℕ) := F (S n) ^ p⁻¹
  have hv (n : ℕ) : 0 < v n := Real.rpow_pos_of_pos (hF _ (hS _)) _
  have hvmono : Monotone v := by
    intro n m hnm
    apply Real.rpow_le_rpow (hF _ (hS _)).le _ (inv_nonneg.mpr hp.le)
    exact hmono (hS n) (hS m) (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hnm) hr.le)
  have hV (n : ℕ) : v n ^ p = F (S n) := by
    dsimp [v]
    rw [← Real.rpow_mul (hF _ (hS _)).le, inv_mul_cancel₀ hp.ne', Real.rpow_one]
  have hvEq : Tendsto (fun n => v n / a n) atTop (𝓝 1) := by
    apply hequiv.congr'
    filter_upwards [hSt.eventually hFeq, eventually_ge_atTop 1] with n hf hn
    congr 1
    dsimp [v]
    rw [hf, ← Real.exp_mul, show Real.log (S n) = r * Real.log n from
      Real.log_rpow (by exact_mod_cast hn : (0 : ℝ) < n) r]
    have hcancel : r * Real.log n / r = Real.log n := by field_simp
    unfold h
    rw [hcancel]
    congr 1
    dsimp [p, α]
    field_simp [hγ.ne', hr.ne', hbp.ne']
  have hhalf := hvEq.eventually (Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))
  have hev := (hSt.eventually ht).and (hhalf.and (eventually_ge_atTop 1))
  obtain ⟨M, hM⟩ := eventually_atTop.1 hev
  refine ⟨v, hv, hvmono, hvEq, regularlyVaryingSeq_of_equivalent hrv ha hv hvEq,
    max N M, le_max_left _ _, c * α / 4, by positivity, ?_⟩
  have hrow (n : ℕ) (hn : max N M < n) :
      Integrable (fun k => v k ^ p) (P n) ∧
        (∫ k, v k ^ p ∂P n) - v n ^ p ≤ -(c * α / 4) * v n ^ (p - 1) := by
    have hnN := (le_max_left N M).trans_lt hn
    obtain ⟨⟨s, hs, hslo, htan⟩, hhalf, hn₁⟩ := hM n ((le_max_right N M).trans hn.le)
    let g (k : ℕ) := v n ^ p + s * (S k - S n)
    have hg : Integrable g (P n) := (integrable_const _).add
      (((hint n hnN).sub (integrable_const (S n))).const_mul _)
    have hpt (k : ℕ) : v k ^ p ≤ g k := by
      dsimp [g]
      rw [hV k, hV n]
      exact (sub_le_iff_le_add.mp (htan _ (hS k))).trans_eq (add_comm _ _)
    have hi : Integrable (fun k => v k ^ p) (P n) := hg.mono'
      (measurable_of_countable _).aestronglyMeasurable (ae_of_all _ fun k => by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hv k).le _)]
        exact hpt k)
    have hI := integral_mono hi hg hpt
    change (∫ k, v k ^ p ∂P n) ≤
      ∫ k, (fun _ : ℕ => v n ^ p) k + (fun j => s * (S j - S n)) k ∂P n at hI
    have hSn : Integrable S (P n) := hint n hnN
    have hsub : Integrable (fun k => S k - S n) (P n) :=
      hSn.sub (integrable_const (S n))
    rw [integral_add (integrable_const (v n ^ p)) (hsub.const_mul s), integral_const_mul] at hI
    change (∫ k, v k ^ p ∂P n) ≤
      (∫ _k, v n ^ p ∂P n) + s * (∫ k, S k - (fun _ : ℕ => S n) k ∂P n) at hI
    rw [integral_sub hSn (integrable_const (S n))] at hI
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hI
    have hgain := mul_le_mul_of_nonneg_left (hd n hnN) hs
    have ha₀ : 0 < a n := ha n hn₁
    have hvsub : v n ^ p = v n ^ (p - 1) * v n := by
      rw [Real.rpow_sub_one (hv n).ne', div_mul_cancel₀ _ (hv n).ne']
    change α / 2 * F (S n) ≤ s * S n at hslo
    have hbound : α / 4 * v n ^ (p - 1) ≤ s * S n / a n := by
      rw [← hV n, hvsub] at hslo
      change 1 / 2 < v n / a n at hhalf
      have haV := (lt_div_iff₀ ha₀).mp hhalf
      apply (le_div_iff₀ ha₀).mpr
      have hl := mul_le_mul_of_nonneg_left haV.le
        (mul_nonneg (half_pos hα).le (Real.rpow_pos_of_pos (hv n) (p - 1)).le)
      nlinarith only [hl, hslo]
    refine ⟨hi, ?_⟩
    have hbnd := mul_le_mul_of_nonpos_left hbound (neg_nonpos.mpr hc.le)
    change s * ((∫ x, S x ∂P n) - S n) ≤ _ at hgain
    rw [show s * (-c * S n / a n) = -c * (s * S n / a n) by ring] at hgain
    linarith only [hI, hgain, hbnd]
  exact ⟨fun n hn => (hrow n hn).1, fun n hn => (hrow n hn).2⟩

end BGW.Probability.TimeChange.FosterEstimates
