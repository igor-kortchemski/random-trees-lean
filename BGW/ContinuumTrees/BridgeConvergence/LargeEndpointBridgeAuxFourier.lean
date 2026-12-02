/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.BridgeConvergence.LargeEndpointLLT
import all BGW.Probability.BridgeConvergence.LargeEndpointLLTAuxFourier
import all BGW.Probability.BridgeConvergence.LargeEndpointLLTAux
import BGW.ContinuumTrees.BridgeConvergence.BulkGaussianAuxDensity
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Topology.Algebra.Order.Field

/-!
# Fourier estimates for residual sums of large-endpoint tilted rows

The Fourier inversion estimates apply to a real center, even when the residual count times
the common row mean is not an integer.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Asymptotics Topology ENNReal NNReal BigOperators

namespace BGW.Probability.BridgeConvergence

open BGW.Analysis.Complex

private theorem residual_row_error_lt (ν : PMF ℕ) {n : ℕ} (z : ℤ)
    {σ Bn L a A' Cp q0 A ε α : ℝ}
    (hα : 0 < α) (hn1 : 1 ≤ n) (hσn : 0 < σ) (hσdef : σ = Real.sqrt (stepVariance ν))
    (h1 : Integrable (fun j : ℕ => (j : ℝ) ^ 1) ν.toMeasure)
    (h2 : Integrable (fun j : ℕ => (j : ℝ) ^ 2) ν.toMeasure)
    (h3' : Integrable (fun j : ℕ => (j : ℝ) ^ 3) ν.toMeasure)
    (hLn : stepThirdCentralMoment ν ≤ L * σ ^ 3) (hL0 : 0 < L)
    (ha0 : 0 < a) (ha1 : a ≤ 1) (haL : L * a ≤ 1 / 4)
    (hA'1 : 1 ≤ A') (hCA : Cp * A' ^ (-α) ≤ 1 / 2) (hq00 : 0 ≤ q0) (hA8 : 8 ≤ A)
    (hannn : ∀ s : ℝ, a ≤ |s| → |s| ≤ A' → ‖stepCharFun ν (s / σ)‖ ≤ q0)
    (hptn : ∀ s : ℝ, 1 ≤ |s| → |s| ≤ Real.pi * σ →
      ‖stepCharFun ν (s / σ)‖ ≤ Cp * |s| ^ (-α))
    (hrn : Bn / (σ * Real.sqrt n) ∈ Set.Ioo (1 / 2 : ℝ) 2)
    (hκn : 1 / 2 < σ ^ 2 * n / Bn ^ 2)
    (hd2n : |σ ^ 2 * n / Bn ^ 2 - 1| * A ^ 2 < 2)
    (hEn : (2 * Real.pi)⁻¹ * (2 * A * (8 * L * A ^ 3 * (Real.sqrt (n : ℝ))⁻¹ +
      4 * A ^ 4 * ((n : ℝ))⁻¹ + |σ ^ 2 * n / Bn ^ 2 - 1| * A ^ 2)) < ε / 4)
    (hQn : (2 * Real.pi)⁻¹ * (4 * A') * (Real.sqrt n * q0 ^ n) < ε / 4)
    (hHn : (2 * Real.pi)⁻¹ * (4 * A') * (Real.sqrt n * (1 / 2) ^ n) < ε / 4)
    (hAε : (2 * Real.pi)⁻¹ * (4 * Real.exp (-A)) < ε / 4)
    (hσA : A' / Real.pi ≤ σ) (hsqA : 2 * A / a ≤ Real.sqrt n)
    (hnbig : ⌈2 * A ^ 2 + 2 / α⌉₊ ≤ n) :
    |Bn * (sumMeasureZ ν n {z}).toReal -
      normalDensity 1 (((z : ℝ) - (n : ℝ) * stepMean ν) / Bn)| < ε := by
  have hN : (0 : ℝ) < n := by exact_mod_cast hn1
  have hsq : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hN
  have hσsq : 0 < σ * Real.sqrt (n : ℝ) := mul_pos hσn hsq
  have hBpos : 0 < Bn := by
    have h' : 0 < Bn / (σ * Real.sqrt (n : ℝ)) := by linarith only [hrn.1]
    exact (div_pos_iff_of_pos_right hσsq).mp h'
  have hv0 : 0 < stepVariance ν := by
    rw [hσdef] at hσn
    exact Real.sqrt_pos.mp hσn
  have hv : stepVariance ν = σ ^ 2 := by
    rw [hσdef]
    exact (Real.sq_sqrt hv0.le).symm
  have hA'0 : 0 < A' := by linarith only [hA'1]
  have hκle : σ * Real.sqrt n ≤ 2 * Bn := by
    have h := hrn.1
    rw [lt_div_iff₀ hσsq] at h
    linarith only [h]
  have hBle : Bn ^ 2 ≤ 2 * σ ^ 2 * n := by
    have h := hκn
    rw [lt_div_iff₀ (by positivity)] at h
    linarith only [h]
  have hBσ : Bn / σ ≤ 2 * Real.sqrt n := by
    have h := hrn.2
    rw [div_lt_iff₀ hσsq] at h
    rw [div_le_iff₀ hσn]
    linarith only [h]
  have hBσ' : Real.sqrt n / 2 ≤ Bn / σ := by
    rw [div_le_div_iff₀ (by norm_num) hσn]
    linarith only [hκle]
  have hnbig' : 2 * A ^ 2 + 2 / α ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hnbig)
  have hαpos : 0 ≤ 2 / α := by positivity
  have hnA : 2 * A ^ 2 ≤ (n : ℝ) := by linarith only [hnbig', hαpos]
  have hαn : 2 ≤ α * n := by
    have h : 2 / α ≤ n := by linarith only [hnbig', sq_nonneg A]
    rw [div_le_iff₀ hα] at h
    linarith only [h]
  have hA'σ : A' ≤ σ * Real.pi := (div_le_iff₀ Real.pi_pos).mp hσA
  have hAX1 : A ≤ a * (Bn / σ) := by
    have h := (div_le_iff₀ ha0).mp hsqA
    calc
      A ≤ a * (Real.sqrt n / 2) := by linarith only [h]
      _ ≤ a * (Bn / σ) := mul_le_mul_of_nonneg_left hBσ' ha0.le
  have hX12 : a * (Bn / σ) ≤ A' * (Bn / σ) :=
    mul_le_mul_of_nonneg_right (ha1.trans hA'1) (by positivity)
  have hX2B : A' * (Bn / σ) ≤ Bn * Real.pi := by
    calc
      A' * (Bn / σ) ≤ (σ * Real.pi) * (Bn / σ) :=
        mul_le_mul_of_nonneg_right hA'σ (by positivity)
      _ = Bn * Real.pi := by field_simp
  let y := ((z : ℝ) - (n : ℝ) * stepMean ν) / Bn
  have hbound := abs_scaled_sub_normalDensity_le_pieces ν (k := n) z
    y Bn A (a * (Bn / σ)) (A' * (Bn / σ))
    (8 * L * A ^ 3 * (Real.sqrt (n : ℝ))⁻¹ + 4 * A ^ 4 * ((n : ℝ))⁻¹ +
      |σ ^ 2 * n / Bn ^ 2 - 1| * A ^ 2) (q0 ^ n) ((1 / 2) ^ n * A' ^ 2 * (Bn / σ) ^ 2)
    hA8 hAX1 hX12 hX2B (pow_nonneg hq00 n) (by positivity)
    (fun u hu => central_row_bound ν hn1 hσn hBpos hv h1 h2 h3' hLn hL0.le hκle
      (by linarith only [hA8]) hu hnA (le_of_lt hd2n))
    (fun u _ hu2 => gauss_row_bound ν hσn hBpos hv h1 h2 h3' hLn hL0.le ha1 haL hBle hu2)
    (fun u hu1 hu2 => by
      have hy1 : a ≤ |σ * (u / Bn)| := by
        rw [abs_mul, abs_of_pos hσn, abs_div, abs_of_pos hBpos]
        calc
          a = σ * (a * (Bn / σ) / Bn) := by field_simp
          _ ≤ σ * (|u| / Bn) := by gcongr
      have hy2 : |σ * (u / Bn)| ≤ A' := by
        rw [abs_mul, abs_of_pos hσn, abs_div, abs_of_pos hBpos]
        calc
          σ * (|u| / Bn) ≤ σ * (A' * (Bn / σ) / Bn) := by gcongr
          _ = A' := by field_simp
      have heq : u / Bn = σ * (u / Bn) / σ := by field_simp
      have h := hannn _ hy1 hy2
      rw [← heq] at h
      rw [norm_centeredStepCharFun]
      exact pow_le_pow_left₀ (norm_nonneg _) h n)
    (fun u hu1 hu2 => by
      have hy1 : A' ≤ |σ * (u / Bn)| := by
        rw [abs_mul, abs_of_pos hσn, abs_div, abs_of_pos hBpos]
        calc
          A' = σ * (A' * (Bn / σ) / Bn) := by field_simp
          _ ≤ σ * (|u| / Bn) := by gcongr
      have hy2 : |σ * (u / Bn)| ≤ Real.pi * σ := by
        rw [abs_mul, abs_of_pos hσn, abs_div, abs_of_pos hBpos]
        calc
          σ * (|u| / Bn) ≤ σ * (Bn * Real.pi / Bn) := by gcongr
          _ = Real.pi * σ := by field_simp
      have heq : u / Bn = σ * (u / Bn) / σ := by field_simp
      have h := hptn _ (hA'1.trans hy1) hy2
      rw [← heq, ← norm_centeredStepCharFun] at h
      exact pow_row_bound hσn hBpos hA'1 hCA hαn hy1 h (norm_nonneg _))
    (by simpa only [y, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_natCast, Complex.ofReal_intCast] using scaled_atom_real ν hBpos n z)
  have hpi : 0 < (2 * Real.pi)⁻¹ := by positivity
  have hBσ0 : 0 < Bn / σ := by positivity
  have hS3 : (2 * Real.pi)⁻¹ * (2 * (q0 ^ n * (A' * (Bn / σ)))) ≤
      (2 * Real.pi)⁻¹ * (4 * A') * (Real.sqrt n * q0 ^ n) := by
    have hq : 0 ≤ q0 ^ n := pow_nonneg hq00 n
    have h : 2 * (q0 ^ n * (A' * (Bn / σ))) ≤ 4 * A' * (Real.sqrt n * q0 ^ n) := by
      have h' := mul_le_mul_of_nonneg_left hBσ (mul_nonneg hq hA'0.le)
      linarith only [h']
    calc
      _ ≤ (2 * Real.pi)⁻¹ * (4 * A' * (Real.sqrt n * q0 ^ n)) :=
        mul_le_mul_of_nonneg_left h hpi.le
      _ = _ := by ring
  have hS4 : (2 * Real.pi)⁻¹ *
      (2 * ((1 / 2) ^ n * A' ^ 2 * (Bn / σ) ^ 2 / (A' * (Bn / σ)))) ≤
      (2 * Real.pi)⁻¹ * (4 * A') * (Real.sqrt n * (1 / 2) ^ n) := by
    have heq : (1 / 2) ^ n * A' ^ 2 * (Bn / σ) ^ 2 / (A' * (Bn / σ)) =
        (1 / 2) ^ n * A' * (Bn / σ) := by
      field_simp
    rw [heq]
    have hh : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
    have h : 2 * ((1 / 2) ^ n * A' * (Bn / σ)) ≤ 4 * A' * (Real.sqrt n * (1 / 2) ^ n) := by
      have h' := mul_le_mul_of_nonneg_left hBσ (mul_nonneg hh hA'0.le)
      linarith only [h']
    calc
      _ ≤ (2 * Real.pi)⁻¹ * (4 * A' * (Real.sqrt n * (1 / 2) ^ n)) :=
        mul_le_mul_of_nonneg_left h hpi.le
      _ = _ := by ring
  calc
    _ ≤ _ := hbound
    _ = (2 * Real.pi)⁻¹ * (2 * A * (8 * L * A ^ 3 * (Real.sqrt (n : ℝ))⁻¹ +
          4 * A ^ 4 * ((n : ℝ))⁻¹ + |σ ^ 2 * n / Bn ^ 2 - 1| * A ^ 2)) +
        (2 * Real.pi)⁻¹ * (4 * Real.exp (-A)) +
        (2 * Real.pi)⁻¹ * (2 * (q0 ^ n * (A' * (Bn / σ)))) +
        (2 * Real.pi)⁻¹ * (2 * ((1 / 2) ^ n * A' ^ 2 * (Bn / σ) ^ 2 / (A' * (Bn / σ)))) := by
      ring
    _ < ε := by linarith only [hEn, hAε, hS3, hS4, hQn, hHn]

private theorem uniform_residual_llt_of (μ : PMF ℕ) (G : ℂ → ℂ)
    (ρ c α : ℝ) (b : ℕ → ℝ)
    (hc : 0 < c) (hα : 0 < α)
    (hθ : ∀ n, Summable (fun k : ℕ => Real.exp (Real.log (b n) * (k : ℝ)) * (μ k).toReal))
    (x : ℕ → ℕ)
    (hΔ : DeltaAnalyticAtRadius G ρ) (hG : AlgebraicSingularityAtRadius G ρ c α)
    (hF : ∀ w : ℂ, ‖w‖ < ρ → HasSum (fun j : ℕ => ((μ j).toReal : ℂ) * w ^ j) (G w))
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < ρ)
    (hmatch : ∀ᶠ n in atTop, stepMean (tiltRow μ b hθ n) = (x n : ℝ) / (n : ℝ))
    (hx : Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop atTop)
    (hδ : (fun n => 1 - b n / ρ) ~[atTop] (fun n => α * (n : ℝ) / (x n : ℝ)))
    (hσ : (tiltSigma μ b hθ) ~[atTop] (fun n => Real.sqrt α / (1 - b n / ρ)))
    {ℓ : ℝ}
    (hm2 : Tendsto (fun n => stepRawMoment (tiltRow μ b hθ n) 2 /
      stepVariance (tiltRow μ b hθ n)) atTop (𝓝 (α + 1)))
    (hm3 : Tendsto (fun n => stepRawMoment (tiltRow μ b hθ n) 3 /
      tiltSigma μ b hθ n ^ 3) atTop (𝓝 ℓ))
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (B : ℕ → ℝ)
    (hr : Tendsto (fun n => B n / (tiltSigma μ b hθ n * Real.sqrt (k n : ℝ))) atTop (𝓝 1)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z : ℤ,
      |B n * (sumMeasureZ (tiltRow μ b hθ n) (k n) {z}).toReal -
        normalDensity 1 (((z : ℝ) - k n * stepMean (tiltRow μ b hθ n)) / B n)| < ε := by
  intro ε hε
  have hρ : 0 < ρ := hΔ.1
  have hm : Tendsto (fun n => stepMean (tiltRow μ b hθ n)) atTop atTop :=
    hx.congr' (hmatch.mono fun n hn => hn.symm)
  have hlim : Tendsto b atTop (𝓝 ρ) :=
    (tendsto_tilt_toRadius_of_tendsto_mean_atTop μ G hρ hF b hθ hb hm).mono_right
      nhdsWithin_le_nhds
  have hδ0 := tendsto_delta_nhdsGT hρ hb hlim
  have hδne : ∀ᶠ n in atTop, (1 - b n / ρ) ≠ 0 :=
    (hδ0.eventually self_mem_nhdsWithin).mono fun n hn => ne_of_gt hn
  have hσδ := tendsto_sigma_mul_delta hσ hδne
  have hσtop := tendsto_sigma_atTop hα hσ hδ0
  have hσpos : ∀ᶠ n in atTop, 0 < tiltSigma μ b hθ n := hσtop.eventually_gt_atTop 0
  have hmδ : Tendsto (fun n => stepMean (tiltRow μ b hθ n) * (1 - b n / ρ))
      atTop (𝓝 α) := by
    have h := (Asymptotics.IsEquivalent.refl (u := fun n => (x n : ℝ) / (n : ℝ))
      (l := atTop)).mul hδ
    have h' : ((fun n => (x n : ℝ) / (n : ℝ)) * fun n => 1 - b n / ρ) ~[atTop]
        (fun _ => α) := by
      apply h.congr_right
      filter_upwards [hx.eventually_gt_atTop 0] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by
        intro h0
        rw [h0, div_zero] at hn
        exact lt_irrefl _ hn
      have hx0 : (x n : ℝ) ≠ 0 := by
        intro h0
        rw [h0, zero_div] at hn
        exact lt_irrefl _ hn
      simp only [Pi.mul_apply]
      field_simp
    apply h'.tendsto_const.congr'
    filter_upwards [hmatch] with n hn
    simp only [Pi.mul_apply, hn]
  have hm1 : Tendsto (fun n => stepMean (tiltRow μ b hθ n) / tiltSigma μ b hθ n) atTop
      (𝓝 (Real.sqrt α)) := by
    have h := hmδ.div hσδ (Real.sqrt_pos.mpr hα).ne'
    rw [Real.div_sqrt] at h
    apply h.congr'
    filter_upwards [hδne] with n hn
    exact mul_div_mul_right _ _ hn
  obtain ⟨L, hL0, hL⟩ := exists_third_bound μ G hθ hF hb hσpos hm1 hm2 hm3
  obtain ⟨Cp, hCp, hpt⟩ := eventually_powerTail μ G hc hα hθ hΔ hG hF hb hlim hσδ
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = min 1 (1 / (4 * L)) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha_def]; exact lt_min one_pos (by positivity)
  have ha1 : a ≤ 1 := by rw [ha_def]; exact min_le_left _ _
  have haL : L * a ≤ 1 / 4 := by
    calc
      L * a ≤ L * (1 / (4 * L)) := by
        rw [ha_def]
        exact mul_le_mul_of_nonneg_left (min_le_right _ _) hL0.le
      _ = 1 / 4 := by field_simp
  obtain ⟨A', hA'_def⟩ : ∃ A' : ℝ, A' = max 1 ((2 * Cp) ^ α⁻¹) := ⟨_, rfl⟩
  have hA'1 : 1 ≤ A' := by rw [hA'_def]; exact le_max_left _ _
  have hA'0 : 0 < A' := by linarith
  have hCA : Cp * A' ^ (-α) ≤ 1 / 2 := by
    have h1 : 2 * Cp ≤ A' ^ α := by
      calc
        2 * Cp = ((2 * Cp) ^ α⁻¹) ^ α := (Real.rpow_inv_rpow (by positivity) hα.ne').symm
        _ ≤ A' ^ α := by
          apply Real.rpow_le_rpow (by positivity) _ hα.le
          rw [hA'_def]
          exact le_max_right _ _
    rw [Real.rpow_neg hA'0.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hA'0 α)]
    linarith
  obtain ⟨q0, hq00, hq01, hann⟩ :=
    eventually_annulus μ G hc hα hρ hθ hG hF hb hlim hσδ hσtop
    (a := a) (A := A') ha0
  have hexpA : Tendsto (fun A : ℝ => (2 * Real.pi)⁻¹ * (4 * Real.exp (-A)))
      atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.const_mul ((2 * Real.pi)⁻¹ * 4)
    simpa [mul_assoc] using h
  obtain ⟨A, hA8, hAε⟩ := ((eventually_ge_atTop (8 : ℝ)).and
    (hexpA.eventually_lt_const (by positivity : (0 : ℝ) < ε / 4))).exists
  have hκ2 : Tendsto (fun n => tiltSigma μ b hθ n ^ 2 * (k n : ℝ) / B n ^ 2)
      atTop (𝓝 1) := by
    have h := (hr.pow 2).inv₀ (by norm_num)
    simp only [one_pow, inv_one] at h
    apply h.congr'
    filter_upwards with n
    rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg (k n)), inv_div]
  have hsqrtInv : Tendsto (fun n : ℕ => (Real.sqrt (k n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hk))
  have hnInv : Tendsto (fun n : ℕ => ((k n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hk)
  have h3 : Tendsto (fun n => |tiltSigma μ b hθ n ^ 2 * (k n : ℝ) / B n ^ 2 - 1| * A ^ 2) atTop
      (𝓝 0) := by
    simpa using ((hκ2.sub_const 1).abs).mul_const (A ^ 2)
  have hE : Tendsto (fun n : ℕ => (2 * Real.pi)⁻¹ * (2 * A * (8 * L * A ^ 3 *
      (Real.sqrt (k n : ℝ))⁻¹ + 4 * A ^ 4 * ((k n : ℝ))⁻¹ +
        |tiltSigma μ b hθ n ^ 2 * (k n : ℝ) / B n ^ 2 - 1| * A ^ 2))) atTop (𝓝 0) := by
    have h := (((hsqrtInv.const_mul (8 * L * A ^ 3)).add (hnInv.const_mul (4 * A ^ 4))).add
      h3).const_mul (2 * A) |>.const_mul (2 * Real.pi)⁻¹
    simpa using h
  have hQ : Tendsto (fun n : ℕ => (2 * Real.pi)⁻¹ * (4 * A') * (Real.sqrt (k n) * q0 ^ k n))
      atTop (𝓝 0) := by
    simpa using ((tendsto_sqrt_mul_pow hq00 hq01).comp hk).const_mul ((2 * Real.pi)⁻¹ * (4 * A'))
  have hH : Tendsto (fun n : ℕ => (2 * Real.pi)⁻¹ * (4 * A') *
      (Real.sqrt (k n) * (1 / 2) ^ k n)) atTop (𝓝 0) := by
    simpa using (tendsto_sqrt_mul_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).comp hk |>.const_mul ((2 * Real.pi)⁻¹ * (4 * A'))
  have hpos4 : (0 : ℝ) < ε / 4 := by positivity
  filter_upwards [hb, hσpos, hL, hpt, hann, hk.eventually (eventually_ge_atTop 1),
    hr.eventually (Ioo_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1) (by norm_num : (1 : ℝ) < 2)),
    hκ2.eventually_const_lt (by norm_num : (1 : ℝ) / 2 < 1),
    h3.eventually_lt_const (by norm_num : (0 : ℝ) < 2),
    hE.eventually_lt_const hpos4, hQ.eventually_lt_const hpos4,
    hH.eventually_lt_const hpos4, hσtop.eventually_ge_atTop (A' / Real.pi),
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hk)).eventually_ge_atTop
      (2 * A / a),
    hk.eventually (eventually_ge_atTop ⌈2 * A ^ 2 + 2 / α⌉₊)]
    with n hbn hσn hLn hptn hannn hn1 hrn hκn hd2n hEn hQn hHn hσA hsqA hnbig z
  exact residual_row_error_lt (tiltRow μ b hθ n) z hα hn1 hσn rfl
    (integrable_tilt_pow μ G hF hbn.1 hbn.2 (hθ n) 1)
    (integrable_tilt_pow μ G hF hbn.1 hbn.2 (hθ n) 2)
    (integrable_tilt_pow μ G hF hbn.1 hbn.2 (hθ n) 3) hLn hL0 ha0 ha1 haL hA'1 hCA hq00 hA8
    hannn hptn hrn hκn hd2n hEn hQn hHn hAε hσA hsqA hnbig

private theorem largeEndpoint_residual
    (μ : PMF ℕ) (G : ℂ → ℂ) (ρ c α : ℝ) (b : ℕ → ℝ) (hc : 0 < c) (hα : 0 < α)
    (hθ : ∀ n, Summable (fun j : ℕ => Real.exp (Real.log (b n) * (j : ℝ)) * (μ j).toReal))
    (x : ℕ → ℕ)
    (hΔ : DeltaAnalyticAtRadius G ρ) (hG : AlgebraicSingularityAtRadius G ρ c α)
    (hPGF : ∀ w : ℂ, ‖w‖ < ρ → G w = complexStepPGF μ w)
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < ρ)
    (hmatch : ∀ᶠ n in atTop, stepMean (tiltRow μ b hθ n) = (x n : ℝ) / (n : ℝ))
    (hx : Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop atTop)
    (k : ℕ → ℕ) {d : ℝ} (hd : 0 < d)
    (hk : Tendsto (fun n => (k n : ℝ) / (n : ℝ)) atTop (𝓝 d)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z : ℤ,
      |largeEndpointNorm α x n * (sumMeasureZ (tiltRow μ b hθ n) (k n) {z}).toReal -
        normalDensity d (((z : ℝ) - k n * stepMean (tiltRow μ b hθ n)) /
          largeEndpointNorm α x n)| < ε := by
  let σ := tiltSigma μ b hθ
  let B := largeEndpointNorm α x
  have hs := Real.sqrt_pos.mpr hd
  have hF := (complexStepPGF_radius μ G ρ c α hc hα hΔ hG hPGF).1
  have hσ := largeEndpointSigma_asymptotic μ G ρ c α b hc hα hθ x hΔ hG hPGF hb hmatch hx
  have hδ := largeEndpointDelta_asymptotic μ G ρ c α b hc hα hθ x hΔ hG hPGF hb hmatch hx
  obtain ⟨hbρ, _⟩ := tilt_limits_of μ G hΔ.1 hθ hF hb hmatch hx hσ
  have hσtop : Tendsto σ atTop atTop :=
    tendsto_sigma_atTop hα hσ (tendsto_delta_nhdsGT hΔ.1 hb hbρ)
  have hkn : Tendsto (fun n => (k n : ℝ)) atTop atTop := by
    refine (hk.pos_mul_atTop hd tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    exact div_mul_cancel₀ _ hn0
  have hktop : Tendsto k atTop atTop := tendsto_natCast_atTop_iff.mp hkn
  have hne : ∀ᶠ n in atTop, σ n * Real.sqrt (n : ℝ) ≠ 0 := by
    filter_upwards [hσtop.eventually_gt_atTop 0, eventually_ge_atTop 1] with n hn hN
    positivity
  have hB := (Asymptotics.isEquivalent_iff_tendsto_one hne).mp
    (largeEndpointNorm_isEquivalent μ G ρ c α b hc hα hθ x hΔ hG hPGF hb hmatch hx)
  -- The residual sum has variance asymptotic to d B².
  have hratio : Tendsto (fun n => (B n * Real.sqrt d) / (σ n * Real.sqrt (k n : ℝ)))
      atTop (𝓝 1) := by
    have hh := (hB.mul (tendsto_const_nhds (x := Real.sqrt d))).div hk.sqrt hs.ne'
    rw [one_mul, div_self hs.ne'] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hktop.eventually (eventually_ge_atTop 1),
      hσtop.eventually_gt_atTop 0] with n hn hnk hsn
    change (B n / (σ n * Real.sqrt (n : ℝ))) * Real.sqrt d /
      Real.sqrt ((k n : ℝ) / n) = _
    rw [Real.sqrt_div (Nat.cast_nonneg _)]
    have hN : Real.sqrt (n : ℝ) ≠ 0 := by positivity
    have hK : Real.sqrt (k n : ℝ) ≠ 0 := by positivity
    field_simp [hN, hK, hsn.ne']
  intro ε hε
  have h := uniform_residual_llt_of μ G ρ c α b hc hα hθ x hΔ hG hF hb hmatch hx hδ hσ
    (largeEndpointRawMoment_two_div_variance μ G ρ c α b hc hα hθ x hΔ hG hPGF hb hmatch hx)
    (largeEndpointRawMoment_three_div_sigma μ G ρ c α b hc hα hθ x hΔ hG hPGF hb hmatch hx)
    k hktop (fun n => B n * Real.sqrt d) hratio (ε * Real.sqrt d) (mul_pos hε hs)
  filter_upwards [h] with n hn z
  let v := (z : ℝ) - k n * stepMean (tiltRow μ b hθ n)
  have hGaussian : normalDensity 1 (v / (B n * Real.sqrt d)) =
      Real.sqrt d * normalDensity d (v / B n) := by
    have hscale := normalDensity_mul_sq hs 1 (v / (B n * Real.sqrt d))
    rw [Real.sq_sqrt hd.le, mul_one] at hscale
    have he : Real.sqrt d * (v / (B n * Real.sqrt d)) = v / B n := by
      rw [div_mul_eq_div_div, ← mul_div_assoc, mul_div_cancel_left₀ _ hs.ne']
    rw [he] at hscale
    exact ((div_eq_iff hs.ne').mp hscale.symm).trans (mul_comm _ _)
  have hzn := hn z
  change |B n * Real.sqrt d * (sumMeasureZ (tiltRow μ b hθ n) (k n) {z}).toReal -
    normalDensity 1 (v / (B n * Real.sqrt d))| < _ at hzn
  rw [hGaussian, mul_right_comm, mul_comm (Real.sqrt d) (normalDensity d _),
    ← sub_mul, abs_mul, abs_of_pos hs] at hzn
  exact lt_of_mul_lt_mul_right hzn hs.le

private theorem large_residual_atom_tendsto {ν : ℕ → PMF ℕ} {α : ℝ} {x k : ℕ → ℕ}
    {d w : ℝ} (hd : 0 < d)
    (hLLT : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z : ℤ,
      |largeEndpointNorm α x n * (sumMeasureZ (ν n) (k n) {z}).toReal -
        normalDensity d (((z : ℝ) - (k n : ℝ) * stepMean (ν n)) /
          largeEndpointNorm α x n)| < ε)
    {z : ℕ → ℤ}
    (hz : Tendsto (fun n => ((z n : ℝ) - (k n : ℝ) * stepMean (ν n)) /
      largeEndpointNorm α x n) atTop (𝓝 w)) :
    Tendsto (fun n => largeEndpointNorm α x n * (sumMeasureZ (ν n) (k n) {z n}).toReal)
      atTop (𝓝 (normalDensity d w)) := by
  have he : Tendsto (fun n => largeEndpointNorm α x n *
      (sumMeasureZ (ν n) (k n) {z n}).toReal -
        normalDensity d (((z n : ℝ) - (k n : ℝ) * stepMean (ν n)) /
          largeEndpointNorm α x n)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    exact (hLLT ε hε).mono fun n hn => by simpa only [Real.dist_eq, sub_zero] using hn (z n)
  simpa only [sub_add_cancel, zero_add] using
    he.add (tendsto_normalDensity hd tendsto_const_nhds hz)

private theorem large_full_atom {ν : ℕ → PMF ℕ} {α : ℝ} {x : ℕ → ℕ}
    (hLLT : UniformLargeEndpointGaussianLLT ν α x) :
    Tendsto (fun n => largeEndpointNorm α x n *
      (sumMeasureZ (ν n) n {(x n : ℤ)}).toReal) atTop (𝓝 (normalDensity 1 0)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  exact (hLLT ε hε).mono fun n hn => by
    simpa only [Real.dist_eq, endpointLLTError, add_zero, Int.cast_zero, zero_div] using hn 0

end BGW.Probability.BridgeConvergence
