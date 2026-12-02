/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.Attraction.GeneratingFunctionSource
public import BGW.Probability.BridgeConvergence.TriangularGaussianLLTAuxEstimates
import all BGW.StableTrees.Attraction.BoundaryGaussianLLTAuxSeries
import all BGW.StableTrees.Attraction.BoundaryGaussianLLTAuxDensity
import all BGW.StableTrees.Attraction.BoundaryGaussianLLTAuxBounds

/-!
# The boundary regime along the rows

Under the hypotheses of the boundary theorems, the law has two atoms, the displacement is
`λ n = n (M (b n) - m)`, and `ε n → 0` from above. The scale square is asymptotic to `n V`; the
ratio identifying that scale tends to one. Monotonicity at `1 - 1 / r n` gives eventual
`1 < ε n * r n` for the canonical norming `r`, and `ε n * B n → ∞`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BigOperators Asymptotics

namespace BGW.Probability.BridgeConvergence

open BGW.Probability.RandomWalk BGW.StableTrees.Attraction

section Regime

variable (μ : PMF ℕ) {α : ℝ} {L : ℝ → ℝ} {b lam : ℕ → ℝ} {x : ℕ → ℕ}

private theorem bd_row_eq (hθ : ∀ n, Summable (fun k : ℕ =>
      Real.exp (Real.log (b n) * (k : ℝ)) * (μ k).toReal)) (n : ℕ) :
    movingStepLaw μ (fun n => Real.log (b n)) hθ n = tiltedStepLaw μ (Real.log (b n)) (hθ n) :=
  rfl

private theorem bd_lam_eq (hθ : ∀ n, Summable (fun k : ℕ =>
      Real.exp (Real.log (b n) * (k : ℝ)) * (μ k).toReal))
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < 1)
    (hm1 : Summable fun k : ℕ => (k : ℝ) * (μ k).toReal)
    (hmatch : ∀ᶠ n in atTop,
      stepMean (movingStepLaw μ (fun n => Real.log (b n)) hθ n) = (x n : ℝ) / (n : ℝ))
    (hx : ∀ᶠ n in atTop, (x n : ℝ) = (n : ℝ) * mean (stepIntegerMeasure μ) + lam n) :
    ∀ᶠ n in atTop, lam n = (n : ℝ) * (bdM μ (b n) - stepMean μ) := by
  filter_upwards [hb, hmatch, hx, eventually_ge_atTop 1] with n hbn hmn hxn hn1
  rw [bd_row_eq μ hθ n, bd_tilt_mean μ hbn.1 (hθ n)] at hmn
  rw [bd_mean_eq μ hm1] at hxn
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold bdM
  rw [hmn, mul_sub, mul_div_cancel₀ _ hn]
  linarith

/-- Under `λ n / r n → -∞` the law is not a point mass. -/
private theorem bd_two_atoms (hθ : ∀ n, Summable (fun k : ℕ =>
      Real.exp (Real.log (b n) * (k : ℝ)) * (μ k).toReal))
    (hlr : Tendsto (fun n => lam n / norming (stepIntegerMeasure μ) α n) atTop atBot)
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < 1)
    (hm1 : Summable fun k : ℕ => (k : ℝ) * (μ k).toReal)
    (hmatch : ∀ᶠ n in atTop,
      stepMean (movingStepLaw μ (fun n => Real.log (b n)) hθ n) = (x n : ℝ) / (n : ℝ))
    (hx : ∀ᶠ n in atTop, (x n : ℝ) = (n : ℝ) * mean (stepIntegerMeasure μ) + lam n) :
    ∃ j k : ℕ, j ≠ k ∧ μ j ≠ 0 ∧ μ k ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k₀, hk₀⟩ := bd_exists_support μ
  have hzero : ∀ j, j ≠ k₀ → μ j = 0 := fun j hj => hcon k₀ j (Ne.symm hj) hk₀
  have ha1 : (μ k₀).toReal = 1 := by
    have h := bd_tsum_a μ
    rwa [tsum_eq_single k₀ (fun j hj => by simp [hzero j hj])] at h
  have hm : stepMean μ = k₀ := by
    unfold stepMean
    rw [tsum_eq_single k₀ (fun j hj => by simp [hzero j hj]), ha1, mul_one]
  have hM : ∀ b' : ℝ, 0 < b' → bdM μ b' = k₀ := by
    intro b' hb'
    unfold bdM bdZ
    rw [tsum_eq_single k₀ (fun j hj => by simp [hzero j hj]),
      tsum_eq_single k₀ (fun j hj => by simp [hzero j hj]), ha1]
    have hp : b' ^ k₀ ≠ 0 := (pow_pos hb' _).ne'
    simp only [pow_one, pow_zero, one_mul, mul_one]
    field_simp
  have hlam0 : ∀ᶠ n in atTop, lam n = 0 := by
    filter_upwards [bd_lam_eq μ hθ hb hm1 hmatch hx, hb] with n hn hbn
    rw [hn, hM (b n) hbn.1, hm, sub_self, mul_zero]
  have hneg := hlr.eventually (eventually_lt_atBot (-1 : ℝ))
  obtain ⟨n, hn1, hn2⟩ := (hneg.and hlam0).exists
  rw [hn2, zero_div] at hn1
  linarith

/-- The tilts tend to the radius. -/
private theorem bd_eps_tendsto (hgf : IsGeneratingFunctionStable (stepIntegerMeasure μ) α L)
    (hα : 1 < α) (hm1 : Summable fun k : ℕ => (k : ℝ) * (μ k).toReal)
    {j k : ℕ} (hjk : j ≠ k) (hj : μ j ≠ 0) (hk : μ k ≠ 0)
    (hθ : ∀ n, Summable (fun k : ℕ => Real.exp (Real.log (b n) * (k : ℝ)) * (μ k).toReal))
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < 1)
    (hln : Tendsto (fun n => lam n / (n : ℝ)) atTop (𝓝 0))
    (hmatch : ∀ᶠ n in atTop,
      stepMean (movingStepLaw μ (fun n => Real.log (b n)) hθ n) = (x n : ℝ) / (n : ℝ))
    (hx : ∀ᶠ n in atTop, (x n : ℝ) = (n : ℝ) * mean (stepIntegerMeasure μ) + lam n) :
    Tendsto (fun n => 1 - b n) atTop (𝓝[>] 0) := by
  have hG := bd_G1C μ hgf hα hm1 hjk hj hk
  obtain ⟨v₀, c₂, hv₀, hc₂, hlow⟩ := bd_lower_bounds μ hm1 hjk hj hk
  have hgap : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < stepMean μ - bdM μ (1 - s) := by
    filter_upwards [hG.eventually (lt_mem_nhds one_pos), bd_small_eventually μ,
      self_mem_nhdsWithin] with s hg hs (hs0 : 0 < s)
    obtain ⟨-, hVv, -⟩ := hlow s hs0 (hs.le.trans (min_le_left _ _))
      (hs.le.trans (min_le_right _ _))
    have hden : 0 < s * bdV μ (1 - s) := mul_pos hs0 (by linarith)
    exact (mul_pos_iff_of_pos_left (sub_pos.mpr hα)).mp ((div_pos_iff_of_pos_right hden).mp hg)
  have hMlim : Tendsto (fun n => bdM μ (b n)) atTop (𝓝 (stepMean μ)) := by
    have h := hln.const_add (stepMean μ)
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [bd_lam_eq μ hθ hb hm1 hmatch hx, eventually_ge_atTop 1] with n hn hn1
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hn, mul_div_cancel_left₀ _ hn0]
    ring
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, hb.mono fun n hn => sub_pos.mpr hn.2⟩
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [hb] with n hn
    linarith [hn.2]
  · obtain ⟨s, hgs, hs⟩ := (hgap.and (Ioo_mem_nhdsGT (lt_min ha one_pos))).exists
    have hsa : s < a := hs.2.trans_le (min_le_left _ _)
    have hs1 : s < 1 := hs.2.trans_le (min_le_right _ _)
    filter_upwards [hMlim.eventually (lt_mem_nhds (by linarith : bdM μ (1 - s) < stepMean μ)),
      hb] with n hMn hbn
    by_contra hcon
    push Not at hcon
    have hle : b n ≤ 1 - s := by linarith
    have hmono := bd_mean_mono μ hbn.1 hle (by linarith [hs.1])
    have hMn' : bdM μ (1 - s) < bdM μ (b n) := hMn
    unfold bdM at hMn'
    linarith

private theorem bd_ratio_tendsto (hgf : IsGeneratingFunctionStable (stepIntegerMeasure μ) α L)
    (hα : 1 < α) (hm1 : Summable fun k : ℕ => (k : ℝ) * (μ k).toReal)
    {j k : ℕ} (hjk : j ≠ k) (hj : μ j ≠ 0) (hk : μ k ≠ 0)
    (hε : Tendsto (fun n => 1 - b n) atTop (𝓝[>] 0)) :
    Tendsto (fun n => (α - 1) * (stepMean μ - bdM μ (b n)) / ((1 - b n) * bdV μ (b n)))
      atTop (𝓝 1) := by
  have h := (bd_G1C μ hgf hα hm1 hjk hj hk).comp hε
  refine h.congr (fun n => ?_)
  simp only [Function.comp_apply, sub_sub_cancel]

/-- Eventual facts at the row tilts. -/
private theorem bd_row_facts (hm1 : Summable fun k : ℕ => (k : ℝ) * (μ k).toReal)
    {j k : ℕ} (hjk : j ≠ k) (hj : μ j ≠ 0) (hk : μ k ≠ 0)
    (hε : Tendsto (fun n => 1 - b n) atTop (𝓝[>] 0)) :
    ∃ v₀ : ℝ, 0 < v₀ ∧ ∀ᶠ n in atTop, 0 < 1 - b n ∧ 1 - b n < 1 / 2 ∧
      1 / 2 ≤ bdZ μ 0 (b n) ∧ v₀ ≤ bdV μ (b n) := by
  obtain ⟨v₀, c₂, hv₀, hc₂, hlow⟩ := bd_lower_bounds μ hm1 hjk hj hk
  refine ⟨v₀, hv₀, ?_⟩
  filter_upwards [hε.eventually (bd_small_eventually μ), hε.eventually self_mem_nhdsWithin]
    with n hn (hn0 : 0 < 1 - b n)
  obtain ⟨hZ, hV, -⟩ := hlow (1 - b n) hn0 (hn.le.trans (min_le_left _ _))
    (hn.le.trans (min_le_right _ _))
  rw [sub_sub_cancel] at hZ hV
  exact ⟨hn0, hn.trans_le (min_le_left _ _), hZ, hV⟩

/-- **The scale theorem along the rows.** -/
private theorem bd_scale_equiv (hgf : IsGeneratingFunctionStable (stepIntegerMeasure μ) α L)
    (hα : 1 < α) (hm1 : Summable fun k : ℕ => (k : ℝ) * (μ k).toReal)
    {j k : ℕ} (hjk : j ≠ k) (hj : μ j ≠ 0) (hk : μ k ≠ 0)
    (hθ : ∀ n, Summable (fun k : ℕ => Real.exp (Real.log (b n) * (k : ℝ)) * (μ k).toReal))
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < 1)
    (hε : Tendsto (fun n => 1 - b n) atTop (𝓝[>] 0))
    (hmatch : ∀ᶠ n in atTop,
      stepMean (movingStepLaw μ (fun n => Real.log (b n)) hθ n) = (x n : ℝ) / (n : ℝ))
    (hx : ∀ᶠ n in atTop, (x n : ℝ) = (n : ℝ) * mean (stepIntegerMeasure μ) + lam n) :
    Asymptotics.IsEquivalent atTop
      (fun n => Real.sqrt ((α - 1) * |lam n| / (1 - b n)) ^ 2)
      (fun n => (n : ℝ) * stepVariance (movingStepLaw μ (fun n => Real.log (b n)) hθ n)) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have hr := bd_ratio_tendsto μ hgf hα hm1 hjk hj hk hε
  obtain ⟨v₀, hv₀, hfacts⟩ := bd_row_facts μ hm1 hjk hj hk hε
  refine hr.congr' ?_
  filter_upwards [hb, bd_lam_eq μ hθ hb hm1 hmatch hx, hr.eventually (lt_mem_nhds one_pos),
    hfacts, eventually_ge_atTop 1] with n hbn hlamn hrn hfn hn1
  obtain ⟨hε0, -, -, hVv⟩ := hfn
  have hV0 : 0 < bdV μ (b n) := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hgap : 0 < stepMean μ - bdM μ (b n) := by
    have hden : 0 < (1 - b n) * bdV μ (b n) := mul_pos hε0 hV0
    exact (mul_pos_iff_of_pos_left hα1).mp ((div_pos_iff_of_pos_right hden).mp hrn)
  have habs : |lam n| = (n : ℝ) * (stepMean μ - bdM μ (b n)) := by
    rw [hlamn, abs_of_nonpos (by nlinarith)]
    ring
  have hVrow : stepVariance (movingStepLaw μ (fun n => Real.log (b n)) hθ n) = bdV μ (b n) := by
    rw [bd_row_eq μ hθ n]
    exact bd_tilt_var μ hbn.1 (hθ n)
  have hnn : 0 ≤ (α - 1) * |lam n| / (1 - b n) :=
    div_nonneg (mul_nonneg hα1.le (abs_nonneg _)) hε0.le
  have e3 : (n : ℝ) ≠ 0 := hn0.ne'
  simp only [Pi.div_apply]
  rw [hVrow, Real.sq_sqrt hnn, habs]
  rw [div_div, show (α - 1) * ((n : ℝ) * (stepMean μ - bdM μ (b n))) =
      (n : ℝ) * ((α - 1) * (stepMean μ - bdM μ (b n))) by ring,
    show (1 - b n) * ((n : ℝ) * bdV μ (b n)) = (n : ℝ) * ((1 - b n) * bdV μ (b n)) by ring,
    mul_div_mul_left _ _ e3]

/-- Facts on the canonical norming in both variance cases. -/
private theorem bd_norming_facts (hgf : IsGeneratingFunctionStable (stepIntegerMeasure μ) α L)
    (hα : 1 < α)
    (hlr : Tendsto (fun n => lam n / norming (stepIntegerMeasure μ) α n) atTop atBot) :
    Tendsto (norming (stepIntegerMeasure μ) α) atTop atTop ∧ ∃ CU : ℝ, ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * L (norming (stepIntegerMeasure μ) α n) /
        norming (stepIntegerMeasure μ) α n ^ α ≤ CU := by
  have hP := bd_isProb μ
  have hnat := bd_hnat μ
  by_cases hsq : Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepIntegerMeasure μ)
  · have h2 : α = 2 := hgf.eq_two_of_integrable_sq hnat hsq
    have hr : ∀ n : ℕ, norming (stepIntegerMeasure μ) α n =
        Real.sqrt (n * variance (stepIntegerMeasure μ) / 2) :=
      fun n => norming_eq_sqrt_variance hsq α n
    have hσ0 : 0 ≤ variance (stepIntegerMeasure μ) := integral_nonneg fun z => sq_nonneg _
    have hσpos : 0 < variance (stepIntegerMeasure μ) := by
      rcases hσ0.lt_or_eq with h | h
      · exact h
      · exfalso
        obtain ⟨n, hn⟩ := (hlr.eventually (eventually_lt_atBot (-1 : ℝ))).exists
        rw [hr n, ← h, mul_zero, zero_div, Real.sqrt_zero, div_zero] at hn
        linarith
    have hrtop : Tendsto (norming (stepIntegerMeasure μ) α) atTop atTop := by
      have h' : Tendsto (fun n : ℕ => (n : ℝ) * variance (stepIntegerMeasure μ) / 2)
          atTop atTop := by
        have h'' := tendsto_natCast_atTop_atTop.atTop_mul_const (half_pos hσpos)
        exact h''.congr (fun n => by ring)
      exact (Real.tendsto_sqrt_atTop.comp h').congr (fun n => (hr n).symm)
    refine ⟨hrtop, ?_⟩
    have hL := (hgf.tendsto_of_integrable_sq hnat hsq).comp hrtop
    have hlim := (hL.const_mul 2).div_const (variance (stepIntegerMeasure μ))
    refine ⟨2 * ((variance (stepIntegerMeasure μ) + mean (stepIntegerMeasure μ) ^ 2 -
      mean (stepIntegerMeasure μ)) / 2) / variance (stepIntegerMeasure μ) + 1, ?_⟩
    filter_upwards [hlim.eventually (gt_mem_nhds (lt_add_one _)), eventually_ge_atTop 1]
      with n hn hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hrsq : norming (stepIntegerMeasure μ) α n ^ α =
        n * variance (stepIntegerMeasure μ) / 2 := by
      rw [hr n, h2, Real.rpow_two, Real.sq_sqrt (div_nonneg (mul_nonneg hn0.le hσ0)
        (by norm_num))]
    rw [hrsq]
    have heq : (n : ℝ) * L (norming (stepIntegerMeasure μ) α n) /
        (n * variance (stepIntegerMeasure μ) / 2) =
        2 * L (norming (stepIntegerMeasure μ) α n) / variance (stepIntegerMeasure μ) := by
      rw [show (n : ℝ) * L (norming (stepIntegerMeasure μ) α n) /
          (n * variance (stepIntegerMeasure μ) / 2) =
          2 * L (norming (stepIntegerMeasure μ) α n) / variance (stepIntegerMeasure μ) *
            ((n : ℝ) / n) by ring, div_self hn0.ne', mul_one]
    rw [heq]
    exact hn.le
  · obtain ⟨hrtop, hequiv⟩ := hgf.norming_rpow_isEquivalent hnat hα (fun _ => hsq)
    refine ⟨hrtop, 2, ?_⟩
    have hpos : ∀ᶠ n in atTop, norming (stepIntegerMeasure μ) α n ^ α ≠ 0 := by
      filter_upwards [hrtop.eventually_gt_atTop 0] with n hn
      exact (Real.rpow_pos_of_pos hn α).ne'
    have h1 := (Asymptotics.isEquivalent_iff_tendsto_one hpos).mp hequiv.symm
    filter_upwards [h1.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))] with n hn
    exact hn.le

/-- `1 < ε n r n` eventually, for the canonical norming `r`. -/
private theorem bd_eps_r (hgf : IsGeneratingFunctionStable (stepIntegerMeasure μ) α L)
    (hα : 1 < α) (hm1 : Summable fun k : ℕ => (k : ℝ) * (μ k).toReal)
    {j k : ℕ} (hjk : j ≠ k) (hj : μ j ≠ 0) (hk : μ k ≠ 0)
    (hθ : ∀ n, Summable (fun k : ℕ => Real.exp (Real.log (b n) * (k : ℝ)) * (μ k).toReal))
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < 1)
    (hlr : Tendsto (fun n => lam n / norming (stepIntegerMeasure μ) α n) atTop atBot)
    (hmatch : ∀ᶠ n in atTop,
      stepMean (movingStepLaw μ (fun n => Real.log (b n)) hθ n) = (x n : ℝ) / (n : ℝ))
    (hx : ∀ᶠ n in atTop, (x n : ℝ) = (n : ℝ) * mean (stepIntegerMeasure μ) + lam n) :
    ∀ᶠ n in atTop, 1 < (1 - b n) * norming (stepIntegerMeasure μ) α n := by
  obtain ⟨hrtop, CU, hCU⟩ := bd_norming_facts μ hgf hα hlr
  obtain ⟨C₁, s₁, hC₁, hs₁, hgapU⟩ := bd_gap_upper μ hgf hα hm1 hjk hj hk
  obtain ⟨s₂, hs₂, hDL⟩ := bd_exists_s0 (bd_D_le_L μ hgf hα hm1)
  have hneg : Tendsto (fun n => -(lam n / norming (stepIntegerMeasure μ) α n)) atTop atTop :=
    tendsto_neg_atBot_atTop.comp hlr
  filter_upwards [hneg.eventually (eventually_gt_atTop (C₁ * (2 * α * CU))), hCU,
    hrtop.eventually (eventually_gt_atTop (max 1 (max (1 / s₁) (1 / s₂)))),
    bd_lam_eq μ hθ hb hm1 hmatch hx, hb, eventually_ge_atTop 1]
    with n hKn hCUn hrn hlamn hbn hn1
  set r := norming (stepIntegerMeasure μ) α n with hrdef
  have hr1 : 1 < r := lt_of_le_of_lt (le_max_left _ _) hrn
  have hr0 : 0 < r := by linarith
  have hs1 : 1 / r < s₁ :=
    (one_div_lt hr0 hs₁).mpr (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hrn)
  have hs2 : 1 / r < s₂ :=
    (one_div_lt hr0 hs₂).mpr (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hrn)
  have hs0 : 0 < 1 / r := by positivity
  have hsr1 : 1 / r < 1 := by rw [div_lt_one hr0]; exact hr1
  have hgapn := hgapU (1 / r) hs0 hs1
  have hDn := hDL (1 / r) hs0 hs2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hnr : (0 : ℝ) ≤ n / r := by positivity
  have hid : (n : ℝ) / r * ((1 / r) ^ (α - 1) * L (1 / (1 / r))) = (n : ℝ) * L r / r ^ α := by
    have hrα : r ^ α ≠ 0 := (Real.rpow_pos_of_pos hr0 α).ne'
    have hrne : r ≠ 0 := hr0.ne'
    rw [one_div_one_div, one_div, Real.inv_rpow hr0.le, Real.rpow_sub_one hrne, inv_div,
      show (n : ℝ) / r * (r / r ^ α * L r) = n * L r / r ^ α * (r / r) by ring, div_self hrne,
      mul_one]
  have hbound : (n : ℝ) / r * (stepMean μ - bdM μ (1 - 1 / r)) ≤ C₁ * (2 * α * CU) := by
    have hα0 : 0 ≤ 2 * α := by linarith
    calc (n : ℝ) / r * (stepMean μ - bdM μ (1 - 1 / r)) ≤ n / r * (C₁ * bdD μ (1 / r)) :=
          mul_le_mul_of_nonneg_left hgapn hnr
      _ ≤ n / r * (C₁ * (2 * α * ((1 / r) ^ (α - 1) * L (1 / (1 / r))))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDn hC₁.le) hnr
      _ = C₁ * (2 * α * ((n : ℝ) / r * ((1 / r) ^ (α - 1) * L (1 / (1 / r))))) := by ring
      _ = C₁ * (2 * α * ((n : ℝ) * L r / r ^ α)) := by rw [hid]
      _ ≤ C₁ * (2 * α * CU) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCUn hα0) hC₁.le
  have hlam' : -(lam n / r) = (n : ℝ) / r * (stepMean μ - bdM μ (b n)) := by
    rw [hlamn]
    ring
  rw [hlam'] at hKn
  have hlt : stepMean μ - bdM μ (1 - 1 / r) < stepMean μ - bdM μ (b n) :=
    lt_of_mul_lt_mul_left (lt_of_le_of_lt hbound hKn) hnr
  have hbn' : b n < 1 - 1 / r := by
    by_contra hcon
    push Not at hcon
    have hmono := bd_mean_mono μ (by linarith) hcon hbn.2
    unfold bdM at hlt
    linarith
  have h1r : 1 / r < 1 - b n := by linarith
  rw [div_lt_iff₀ hr0] at h1r
  linarith

/-- `ε n * B n → ∞` for the boundary scale `B`. -/
private theorem bd_T_tendsto (hgf : IsGeneratingFunctionStable (stepIntegerMeasure μ) α L)
    (hα : 1 < α) (hm1 : Summable fun k : ℕ => (k : ℝ) * (μ k).toReal)
    {j k : ℕ} (hjk : j ≠ k) (hj : μ j ≠ 0) (hk : μ k ≠ 0)
    (hθ : ∀ n, Summable (fun k : ℕ => Real.exp (Real.log (b n) * (k : ℝ)) * (μ k).toReal))
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < 1)
    (hlr : Tendsto (fun n => lam n / norming (stepIntegerMeasure μ) α n) atTop atBot)
    (hmatch : ∀ᶠ n in atTop,
      stepMean (movingStepLaw μ (fun n => Real.log (b n)) hθ n) = (x n : ℝ) / (n : ℝ))
    (hx : ∀ᶠ n in atTop, (x n : ℝ) = (n : ℝ) * mean (stepIntegerMeasure μ) + lam n) :
    Tendsto (fun n => (α - 1) * |lam n| * (1 - b n)) atTop atTop ∧
      Tendsto (fun n => (1 - b n) * Real.sqrt ((α - 1) * |lam n| / (1 - b n))) atTop atTop := by
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hneg : Tendsto (fun n => -(lam n / norming (stepIntegerMeasure μ) α n)) atTop atTop :=
    tendsto_neg_atBot_atTop.comp hlr
  have h1 : Tendsto (fun n => (α - 1) * |lam n| * (1 - b n)) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (hneg.const_mul_atTop hα1)
    filter_upwards [bd_eps_r μ hgf hα hm1 hjk hj hk hθ hb hlr hmatch hx, hb] with n hn hbn
    set r := norming (stepIntegerMeasure μ) α n
    have hr0 : 0 < r := by
      by_contra hcon
      push Not at hcon
      have : (1 - b n) * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith [hbn.2]) hcon
      linarith
    have hl : -(lam n / r) ≤ |lam n| / r := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (neg_le_abs _) hr0.le
    have h2 : |lam n| / r ≤ |lam n| * (1 - b n) := by
      rw [div_le_iff₀ hr0, mul_assoc]
      linarith [mul_le_mul_of_nonneg_left hn.le (abs_nonneg (lam n))]
    have h3 := mul_le_mul_of_nonneg_left (hl.trans h2) hα1.le
    linarith
  refine ⟨h1, ?_⟩
  refine (Real.tendsto_sqrt_atTop.comp h1).congr' ?_
  filter_upwards [hb] with n hbn
  have hε0 : 0 < 1 - b n := by linarith [hbn.2]
  simp only [Function.comp_apply]
  have e : (α - 1) * |lam n| * (1 - b n) = (1 - b n) ^ 2 * ((α - 1) * |lam n| / (1 - b n)) := by
    rw [show (1 - b n) ^ 2 * ((α - 1) * |lam n| / (1 - b n)) =
      (α - 1) * |lam n| * (1 - b n) * ((1 - b n) / (1 - b n)) by ring, div_self hε0.ne', mul_one]
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hε0.le]

end Regime

end BGW.Probability.BridgeConvergence
