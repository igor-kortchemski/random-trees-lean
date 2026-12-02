/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Multitype.TwoType.BorelZeroDensityAuxWhiteTails
import BGW.ContinuumTrees.BridgeConvergence.BulkGaussianAuxDensity
import BGW.Multitype.TwoType.BorelOffspringRows
import BGW.Multitype.TwoType.JointBridgeLimitPrefixAux
import BGW.Multitype.TwoType.BorelZeroDensityAuxWhiteKernel
import all BGW.Multitype.TwoType.BorelZeroDensityAuxWindows

/-! Assembly of the white-row Gaussian local limit from central and tail estimates. -/

open Filter Set
open scoped NNReal Topology
open BGW.Probability.BridgeConvergence BGW.Probability.WeightedBridge

namespace BGW.Multitype.TwoType.LongCycleFactorization

private theorem zeroDensity_white_signed (p : ℕ → ℝ≥0) (ell : ℕ → ℕ)
    (hp : ∀ n, 0 < p n ∧ p n < 1)
    (hp' : ∀ᶠ n in atTop, 3 / 4 ≤ p n)
    (a μ B : ℕ → ℝ) (ha : ∀ n, a n = 1 - (p n : ℝ))
    (hμ : ∀ n, μ n = (ell n : ℝ) * p n / a n)
    (hB : ∀ n, B n = Real.sqrt (μ n) / a n)
    (hell : Tendsto ell atTop atTop)
    (hT : Tendsto (fun n => a n ^ 2 * μ n) atTop atTop) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z : ℤ,
      |B n * (if z < 0 then 0 else
        (normalizer (stepWeights (rowPMF (p n))) (ell n) z.toNat : ℝ)) -
        normalDensity 1 (((z : ℝ) - μ n) / B n)| < ε := by
  classical
  have han n : 0 < a n ∧ a n ≤ 1 := by
    have h := hp n
    exact ⟨by rw [ha]; exact sub_pos.mpr (by exact_mod_cast h.2),
      by rw [ha]; linarith [NNReal.coe_nonneg (p n)]⟩
  have hμn n : 0 ≤ μ n := by rw [hμ]; exact div_nonneg (by positivity) (han n).1.le
  have hBn n : 0 ≤ B n := by rw [hB]; exact div_nonneg (Real.sqrt_nonneg _) (han n).1.le
  have hμtop : Tendsto μ atTop atTop := by
    apply tendsto_atTop_mono _ hT
    intro n
    exact mul_le_of_le_one_left (hμn n) (pow_le_one₀ (han n).1.le (han n).2)
  have hBs : Tendsto (fun n => μ n / B n) atTop atTop := by
    apply (Real.tendsto_sqrt_atTop.comp hT).congr'
    filter_upwards [hμtop.eventually_gt_atTop 0] with n hn
    change Real.sqrt (a n ^ 2 * μ n) = μ n / B n
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (han n).1.le, hB]
    have hsq := Real.sq_sqrt hn.le
    field_simp [(han n).1.ne', (Real.sqrt_pos.mpr hn).ne']
    nlinarith [congrArg (fun y : ℝ => y * a n) hsq]
  have hBμ : Tendsto (fun n => B n / μ n) atTop (𝓝 0) := by
    simpa only [inv_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hBs
  intro ε hε
  by_contra! hbad
  obtain ⟨f, hf, hbad⟩ := extraction_of_frequently_atTop hbad
  choose z hz using hbad
  let x n := ((z n : ℝ) - μ (f n)) / B (f n)
  by_cases hx : Tendsto (fun n => |x n|) atTop atTop
  · have hφ : Tendsto (fun n => normalDensity 1 (x n)) atTop (𝓝 0) := by
      have hs : Tendsto (fun n => x n ^ 2) atTop atTop := by
        simpa only [← sq, sq_abs] using hx.atTop_mul_atTop₀ hx
      have he := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (hs.atTop_div_const (by norm_num : (0 : ℝ) < 2)))
      simpa only [normalDensity, mul_one, neg_div, Function.comp_def, zero_div] using
        he.div_const (Real.sqrt (2 * Real.pi))
    have hx' : Tendsto (fun n => |((z n).toNat - μ (f n)) / B (f n)|) atTop atTop := by
      apply tendsto_atTop.mpr
      intro c
      filter_upwards [hx.eventually_ge_atTop c, (hBs.comp hf.tendsto_atTop).eventually_ge_atTop c]
        with n hn hc
      by_cases hs : z n < 0
      · simpa only [Int.toNat_of_nonpos hs.le, Nat.cast_zero, zero_sub, neg_div, abs_neg,
          abs_of_nonneg (div_nonneg (hμn _) (hBn _)), Function.comp_apply] using hc
      · rw [show ((z n).toNat : ℝ) = (z n : ℝ) by
          exact_mod_cast Int.toNat_of_nonneg (le_of_not_gt hs)]
        exact hn
    have htail := zeroDensity_white_tail_limit (p ∘ f) (ell ∘ f) (fun n => (z n).toNat)
      ((hp'.and (Eventually.of_forall fun n => (hp n).2)) |> hf.tendsto_atTop.eventually)
      (a ∘ f) (μ ∘ f) (B ∘ f) (fun n => ha (f n)) (fun n => hμ (f n)) (fun n => hB (f n))
      (hell.comp hf.tendsto_atTop) (hT.comp hf.tendsto_atTop) hx'
    have hmass : Tendsto (fun n => B (f n) * (if z n < 0 then 0 else
        (normalizer (stepWeights (rowPMF (p (f n)))) (ell (f n)) (z n).toNat : ℝ)))
        atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (hBn _) ?_) ?_ htail
      · split <;> positivity
      · filter_upwards with n
        apply mul_le_mul_of_nonneg_left _ (hBn _)
        split
        · positivity
        · exact le_rfl
    obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp (hmass.sub hφ) ε hε).exists
    exact (not_lt_of_ge (hz n)) (by simpa only [sub_self, Real.dist_eq, sub_zero] using hn)
  · simp only [tendsto_atTop, not_forall, not_eventually] at hx
    obtain ⟨R, hR⟩ := hx
    have hmem : ∃ᶠ n in atTop, x n ∈ Icc (-R) R :=
      hR.mono fun n hn => abs_le.mp (lt_of_not_ge hn).le
    obtain ⟨b, hb, g, hg, hlim⟩ := isCompact_Icc.tendsto_subseq' hmem
    let j := f ∘ g
    have hj := (hf.comp hg).tendsto_atTop
    have hsign : ∀ᶠ n in atTop, 0 ≤ z (g n) := by
      filter_upwards [hlim.eventually_const_le (by linarith : b - 1 < b),
        (hBs.comp hj).eventually_gt_atTop (|b| + 2),
        (hμtop.comp hj).eventually_gt_atTop 0] with n hn hm hμ'
      by_contra! hs
      have hb' : 0 < B (j n) := by rw [hB]; exact div_pos (Real.sqrt_pos.mpr hμ') (han _).1
      have hcast : (z (g n) : ℝ) ≤ 0 := by exact_mod_cast hs.le
      have hxle : x (g n) ≤ -(μ (j n) / B (j n)) := by
        rw [← neg_div]
        change ((z (g n) : ℝ) - μ (j n)) / B (j n) ≤ -μ (j n) / B (j n)
        exact div_le_div_of_nonneg_right (by linarith) hb'.le
      change b - 1 ≤ x (g n) at hn
      change |b| + 2 < μ (j n) / B (j n) at hm
      linarith [abs_nonneg b, neg_abs_le b]
    have hcenter : Tendsto (fun n => (((z (g n)).toNat : ℝ) - μ (j n)) / B (j n))
        atTop (𝓝 b) := by
      apply hlim.congr'
      filter_upwards [hsign] with n hn
      have hc : ((z (g n)).toNat : ℝ) = (z (g n) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hn
      change x (g n) = _
      rw [hc]
      rfl
    have hpeak := zeroDensity_stirling_peak (p ∘ j) (ell ∘ j) (fun n => (z (g n)).toNat)
      (Eventually.of_forall fun n => hp (j n)) ((hell.comp hj).eventually_gt_atTop 0)
      (a ∘ j) (μ ∘ j) (B ∘ j) (fun n => ha (j n)) (fun n => hμ (j n)) (fun n => hB (j n))
      (hμtop.comp hj) (hBμ.comp hj) hcenter
    have hφ := tendsto_normalDensity one_pos (tendsto_const_nhds (x := (1 : ℝ))) hlim
    obtain ⟨n, hsign', hn⟩ :=
      (hsign.and (Metric.tendsto_nhds.mp (hpeak.sub hφ) ε hε)).exists
    apply (not_lt_of_ge (hz (g n)))
    simpa only [j, Function.comp_apply, x, Real.dist_eq, sub_self, sub_zero,
      ite_eq_right (not_lt_of_ge hsign')] using hn

private theorem zeroDensity_white_uniform (p : ℕ → ℝ≥0) (L J : ℕ → ℕ)
    (hp : ∀ n, 0 < p n ∧ p n < 1)
    (hp' : ∀ᶠ n in atTop, 3 / 4 ≤ p n)
    (hL : ∀ n, 0 < L n) (hLtop : Tendsto L atTop atTop)
    (hJL : Tendsto (fun n => (J n : ℝ) / L n) atTop (𝓝 1))
    (hG : Tendsto (fun n => (L n : ℝ) * (1 - (p n : ℝ))) atTop atTop) :
    UniformRowNormalizerGaussianLLT (fun n => rowPMF (p n)) L
      (fun n => (p n : ℝ) / (1 - (p n : ℝ)))
      (fun n => Real.sqrt (variance (p n) * (J n : ℝ))) := by
  classical
  intro δ ε hδ hε
  by_contra! hbad
  obtain ⟨f, hf, hbad⟩ := extraction_of_frequently_atTop hbad
  choose k hlo hhi z hz using hbad
  have hmem n : (k n : ℝ) / L (f n) ∈ Icc δ 2 := by
    have hn : (0 : ℝ) < (L (f n) : ℝ) := by exact_mod_cast hL (f n)
    exact ⟨(le_div_iff₀ hn).mpr (hlo n), (div_le_iff₀ hn).mpr (hhi n)⟩
  obtain ⟨c, hc, g, hg, hratio⟩ := isCompact_Icc.tendsto_subseq hmem
  have hc0 := hδ.trans_le hc.1
  let j := f ∘ g
  have hj := (hf.comp hg).tendsto_atTop
  let r n := (k (g n) : ℝ) / L (j n)
  let a n := 1 - (p (j n) : ℝ)
  let μ n := (k (g n) : ℝ) * p (j n) / a n
  let B n := Real.sqrt (μ n) / a n
  let D n := Real.sqrt (variance (p (j n)) * (J (j n) : ℝ))
  let s n := Real.sqrt ((J (j n) : ℝ) / k (g n))
  have hkt : Tendsto (k ∘ g) atTop atTop := by
    rw [← tendsto_natCast_atTop_iff (R := ℝ)]
    apply ((tendsto_natCast_atTop_atTop.comp (hLtop.comp hj)).atTop_mul_pos hc0 hratio).congr
    intro n
    have hn : (L (j n) : ℝ) ≠ 0 := by exact_mod_cast (hL _).ne'
    exact mul_div_cancel₀ _ hn
  have hT : Tendsto (fun n => a n ^ 2 * μ n) atTop atTop := by
    have hG' : Tendsto (fun n => (k (g n) : ℝ) * a n) atTop atTop := by
      apply ((hG.comp hj).atTop_mul_pos hc0 hratio).congr
      intro n
      have hn : (L (j n) : ℝ) ≠ 0 := by exact_mod_cast (hL _).ne'
      change ((L (j n) : ℝ) * a n) * r n = _
      dsimp [r]
      field_simp
    apply tendsto_atTop_mono' _ ?_ (hG'.const_mul_atTop (by norm_num : (0 : ℝ) < 3 / 4))
    filter_upwards [hj.eventually hp'] with n hn
    have ha : 0 < a n := sub_pos.mpr (by exact_mod_cast (hp (j n)).2)
    have hpR : (3 / 4 : ℝ) ≤ p (j n) := by exact_mod_cast hn
    have hnon : 0 ≤ (k (g n) : ℝ) * a n := by positivity
    convert mul_le_mul_of_nonneg_right hpR hnon using 1
    dsimp only [μ]
    field_simp
  have hs : Tendsto s atTop (𝓝 (Real.sqrt (1 / c))) := by
    apply (((hJL.comp hj).div hratio hc0.ne').sqrt).congr'
    filter_upwards [hkt.eventually_gt_atTop 0] with n hn
    have hl : (L (j n) : ℝ) ≠ 0 := by exact_mod_cast (hL _).ne'
    exact congrArg Real.sqrt (div_div_div_cancel_right₀ hl _ _)
  let M := Real.sqrt (1 / c) + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hinit := zeroDensity_white_signed (p ∘ j) (k ∘ g) (fun n => hp (j n))
    (hj.eventually hp') a μ B (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    hkt hT (ε / (2 * M)) (by positivity)
  obtain ⟨d, hd, hclose⟩ := zeroDensity_normalDensity_uniform
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 2)
    (show 0 < ε / (2 * M) by positivity)
  obtain ⟨n, hAtom, hM', hSpos, hk, hl, hh, hd'⟩ :=
    (hinit.and ((hs.eventually_le_const (show Real.sqrt (1 / c) < M by dsimp [M]; linarith)).and
      ((hs.eventually_const_lt (by positivity : 0 < Real.sqrt (1 / c))).and
        ((hkt.eventually_gt_atTop 0).and
          (((hJL.comp hj).eventually_const_le (by norm_num : (1 / 2 : ℝ) < 1)).and
          (((hJL.comp hj).eventually_le_const (by norm_num : (1 : ℝ) < 2)).and
            (Metric.tendsto_nhds.mp (hJL.comp hj) d hd))))))).exists
  have hAn : 0 < a n := sub_pos.mpr (by exact_mod_cast (hp (j n)).2)
  have hμn : 0 < μ n := by
    have hkR : (0 : ℝ) < (k (g n) : ℝ) := by exact_mod_cast hk
    have hpR : (0 : ℝ) < (p (j n) : ℝ) := by exact_mod_cast (hp _).1
    dsimp [μ]
    positivity
  have hBn : 0 < B n := by dsimp [B]; positivity
  have hBs : B n = Real.sqrt (variance (p (j n)) * (k (g n) : ℝ)) := by
    rw [variance_eq (hp _).2, ← show a n = 1 - (p (j n) : ℝ) from rfl]
    symm
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) hBn.le).mpr
    dsimp only [B]
    rw [div_pow, Real.sq_sqrt hμn.le]
    dsimp [μ]
    field_simp
  have hDs : D n = B n * s n := by
    rw [hBs]
    have hkR : (0 : ℝ) < (k (g n) : ℝ) := by exact_mod_cast hk
    have hv := (variance_pos (hp (j n)).1 (hp (j n)).2).le
    dsimp only [s, D]
    rw [← Real.sqrt_mul (mul_nonneg hv hkR.le)]
    congr 1
    field_simp
  have hvar : s n ^ 2 * r n = (J (j n) : ℝ) / L (j n) := by
    dsimp [s, r]
    rw [Real.sq_sqrt (by positivity)]
    have hkR : (k (g n) : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    field_simp
  let x := ((z (g n) : ℝ) - μ n) / B n
  have hGaussian := normalDensity_mul_sq hSpos (r n) (x / s n)
  rw [mul_div_cancel₀ _ hSpos.ne', hvar] at hGaussian
  have hdensity := hclose _ ⟨hl, hh⟩ 1 ⟨by norm_num, by norm_num⟩
    (by simpa only [Real.dist_eq] using hd') x
  let mass : ℝ := if z (g n) < 0 then 0 else
    (normalizer (stepWeights (rowPMF (p (j n)))) (k (g n)) (z (g n)).toNat : ℝ)
  have he := hAtom (z (g n))
  change |B n * mass - normalDensity 1 x| < _ at he
  have htotal :
      |B n * mass - normalDensity ((J (j n) : ℝ) / L (j n)) x| < ε / M := by
    calc
      _ ≤ |B n * mass - normalDensity 1 x| +
        |normalDensity 1 x - normalDensity ((J (j n) : ℝ) / L (j n)) x| := abs_sub_le _ _ _
      _ < ε / (2 * M) + ε / (2 * M) := add_lt_add he (by rwa [abs_sub_comm])
      _ = ε / M := by field_simp; ring
  have hμ' : (k (g n) : ℝ) * ((p (j n) : ℝ) / (1 - (p (j n) : ℝ))) = μ n := by
    dsimp only [μ, a]
    ring
  apply (not_lt_of_ge (hz (g n)))
  change |D n * mass - normalDensity (r n)
      (((z (g n) : ℝ) - (k (g n) : ℝ) * ((p (j n) : ℝ) / (1 - (p (j n) : ℝ)))) /
        D n)| < ε
  rw [hμ']
  rw [hDs, ← div_div]
  change |B n * s n * mass - normalDensity (r n) (x / s n)| < ε
  rw [(div_eq_iff hSpos.ne').mp hGaussian.symm]
  rw [show B n * s n * mass - normalDensity ((J (j n) : ℝ) / L (j n)) x * s n =
      s n * (B n * mass - normalDensity ((J (j n) : ℝ) / L (j n)) x) by ring,
    abs_mul, abs_of_pos hSpos]
  calc
    _ < s n * (ε / M) := mul_lt_mul_of_pos_left htotal hSpos
    _ ≤ M * (ε / M) := mul_le_mul_of_nonneg_right hM' (by positivity)
    _ = ε := mul_div_cancel₀ _ hM.ne'

end BGW.Multitype.TwoType.LongCycleFactorization
