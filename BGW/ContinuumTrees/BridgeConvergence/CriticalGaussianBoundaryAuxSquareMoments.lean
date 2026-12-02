/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.Attraction.BoundaryGaussianLLTAuxRegime
public import BGW.ContinuumTrees.BridgeConvergence.CriticalGaussianBoundaryAuxMoments
public import BGW.ContinuumTrees.BridgeConvergence.TriangularMoments
import all BGW.StableTrees.Attraction.BoundaryGaussianLLTAuxRegime
import all BGW.ContinuumTrees.BridgeConvergence.CriticalGaussianBoundaryAuxMoments

/-!
# Moment limits for raw squares at the Gaussian boundary

Low moments converge by dominated convergence. In infinite variance, finite truncations of the
central second-moment series prove that the tilted variance diverges.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators Asymptotics

namespace BGW.Probability.BridgeConvergence

open BGW.Probability.RandomWalk BGW.StableTrees.Attraction

namespace CriticalGaussianBoundary

private theorem bdSM_z_lim (μ : PMF ℕ) (p : ℕ)
    (hp : Summable (fun k : ℕ => (k : ℝ) ^ p * (μ k).toReal)) {b : ℕ → ℝ}
    (hb0 : ∀ᶠ n in atTop, 0 < b n) (hb1 : ∀ᶠ n in atTop, b n ≤ 1)
    (hblim : Tendsto b atTop (𝓝 1)) :
    Tendsto (fun n => bdZ μ p (b n)) atTop (𝓝 (bdZ μ p 1)) := by
  unfold bdZ
  apply tendsto_tsum_of_dominated_convergence (𝓕 := atTop) hp
  · intro k
    simpa using (hblim.pow k).const_mul ((k : ℝ) ^ p * (μ k).toReal)
  · filter_upwards [hb0, hb1] with n h0 h1 k
    have hbk0 : 0 ≤ b n ^ k := pow_nonneg h0.le _
    have hbk1 : b n ^ k ≤ 1 := pow_le_one₀ h0.le h1
    have hk : (0 : ℝ) ≤ (k : ℝ) ^ p := by positivity
    have ha : 0 ≤ (μ k).toReal := bd_a_nonneg μ k
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hk ha), abs_of_nonneg hbk0]
    simpa using mul_le_mul_of_nonneg_left hbk1 (mul_nonneg hk ha)

private theorem bdSM_zero (μ : PMF ℕ) : bdZ μ 0 1 = 1 := by
  simpa only [bdZ, pow_zero, one_pow, one_mul, mul_one] using bd_tsum_a μ

private theorem bdSM_one (μ : PMF ℕ) : bdZ μ 1 1 = stepMean μ := by
  simp [bdZ, stepMean]

private theorem bdSM_two (μ : PMF ℕ) : bdZ μ 2 1 = stepRawMoment μ 2 := by
  simp [bdZ, stepRawMoment]

private theorem bdSM_mean_lim (μ : PMF ℕ) {b : ℕ → ℝ}
    (hθ : ∀ n, Summable (fun k : ℕ =>
      Real.exp (Real.log (b n) * (k : ℝ)) * (μ k).toReal))
    (hm1 : Summable fun k : ℕ => (k : ℝ) * (μ k).toReal)
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < 1) (hblim : Tendsto b atTop (𝓝 1)) :
    Tendsto (fun n => stepMean (movingStepLaw μ (fun n => Real.log (b n)) hθ n))
      atTop (𝓝 (stepMean μ)) := by
  have h0 := bdSM_z_lim μ 0 (by simpa using bd_summable_a μ) (hb.mono fun n hn => hn.1)
    (hb.mono fun n hn => hn.2.le) hblim
  have h1 := bdSM_z_lim μ 1 (by simpa using hm1) (hb.mono fun n hn => hn.1)
    (hb.mono fun n hn => hn.2.le) hblim
  have hd := h1.div h0 (by rw [bdSM_zero μ]; norm_num)
  have heq : stepMean μ = bdZ μ 1 1 / bdZ μ 0 1 := by
    rw [bdSM_zero μ, bdSM_one μ, div_one]
  rw [heq]
  refine hd.congr' ?_
  filter_upwards [hb] with n hn
  change bdZ μ 1 (b n) / bdZ μ 0 (b n) = _
  exact (bd_tilt_mean μ hn.1 (hθ n)).symm

private theorem bdSM_centered_summable (ν : PMF ℕ)
    (h1 : Summable fun k : ℕ => (k : ℝ) * (ν k).toReal)
    (h2 : Summable fun k : ℕ => (k : ℝ) ^ 2 * (ν k).toReal) :
    Summable (fun k : ℕ => ((k : ℝ) - stepMean ν) ^ 2 * (ν k).toReal) := by
  have hs := (h2.sub (h1.mul_left (2 * stepMean ν))).add
    ((bd_summable_a ν).mul_left (stepMean ν ^ 2))
  apply hs.congr
  intro k
  ring

private theorem bdSM_central_eq (ν : PMF ℕ)
    (h1 : Summable fun k : ℕ => (k : ℝ) * (ν k).toReal)
    (h2 : Summable fun k : ℕ => (k : ℝ) ^ 2 * (ν k).toReal) :
    stepVariance ν = ∑' k : ℕ, ((k : ℝ) - stepMean ν) ^ 2 * (ν k).toReal := by
  have hi1 : Integrable (fun k : ℕ => (k : ℝ) ^ 1) ν.toMeasure := by
    rw [integrable_pmf_iff]
    apply h1.congr
    intro k
    norm_num [Real.norm_eq_abs, abs_of_nonneg]
    ring
  have hi2 : Integrable (fun k : ℕ => (k : ℝ) ^ 2) ν.toMeasure := by
    rw [integrable_pmf_iff]
    apply h2.congr
    intro k
    norm_num [Real.norm_eq_abs, abs_of_nonneg]
    ring
  have hc : Integrable (fun k : ℕ => ((k : ℝ) - stepMean ν) ^ 2) ν.toMeasure := by
    have ha := (hi2.sub (hi1.const_mul (2 * stepMean ν))).add (integrable_const (stepMean ν ^ 2))
    apply ha.congr
    filter_upwards with k
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  have heq : stepCentralVariance ν = stepVariance ν := by
    rw [stepCentralVariance_eq ν hi1 hi2]
    rfl
  rw [← heq]
  unfold stepCentralVariance stepRealMeasure
  rw [integral_map (measurable_of_countable _).aemeasurable (by fun_prop),
    PMF.integral_eq_tsum _ _ hc]
  exact tsum_congr fun k => by rw [smul_eq_mul, mul_comm]

private theorem bdSM_range_le (ν : PMF ℕ)
    (h1 : Summable fun k : ℕ => (k : ℝ) * (ν k).toReal)
    (h2 : Summable fun k : ℕ => (k : ℝ) ^ 2 * (ν k).toReal) (K : ℕ) :
    (∑ k ∈ Finset.range K, ((k : ℝ) - stepMean ν) ^ 2 * (ν k).toReal) ≤ stepVariance ν := by
  rw [bdSM_central_eq ν h1 h2]
  exact Summable.sum_le_tsum _ (fun k _ => mul_nonneg (sq_nonneg _) (bd_a_nonneg ν k))
    (bdSM_centered_summable ν h1 h2)

private theorem bdSM_not_summable_base (μ : PMF ℕ)
    (hm1 : Summable fun k : ℕ => (k : ℝ) * (μ k).toReal)
    (hnot : ¬ Summable fun k : ℕ => (k : ℝ) ^ 2 * (μ k).toReal) :
    ¬ Summable (fun k : ℕ => ((k : ℝ) - stepMean μ) ^ 2 * (μ k).toReal) := by
  intro hc
  apply hnot
  have hs := (hc.add (hm1.mul_left (2 * stepMean μ))).sub
    ((bd_summable_a μ).mul_left (stepMean μ ^ 2))
  apply hs.congr
  intro k
  ring

private theorem bdSM_variance_lim_fin (μ : PMF ℕ) {b : ℕ → ℝ}
    (hθ : ∀ n, Summable (fun k : ℕ =>
      Real.exp (Real.log (b n) * (k : ℝ)) * (μ k).toReal))
    (hm1 : Summable fun k : ℕ => (k : ℝ) * (μ k).toReal)
    (hm2 : Summable fun k : ℕ => (k : ℝ) ^ 2 * (μ k).toReal)
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < 1) (hblim : Tendsto b atTop (𝓝 1)) :
    Tendsto (fun n => stepVariance (movingStepLaw μ (fun n => Real.log (b n)) hθ n))
      atTop (𝓝 (stepRawMoment μ 2 - stepMean μ ^ 2)) := by
  have h0 := bdSM_z_lim μ 0 (by simpa using bd_summable_a μ) (hb.mono fun n hn => hn.1)
    (hb.mono fun n hn => hn.2.le) hblim
  have h1 := bdSM_z_lim μ 1 (by simpa using hm1) (hb.mono fun n hn => hn.1)
    (hb.mono fun n hn => hn.2.le) hblim
  have h2 := bdSM_z_lim μ 2 hm2 (hb.mono fun n hn => hn.1)
    (hb.mono fun n hn => hn.2.le) hblim
  have hd0 := h2.div h0 (by rw [bdSM_zero μ]; norm_num)
  have hd1 := h1.div h0 (by rw [bdSM_zero μ]; norm_num)
  have heq : stepRawMoment μ 2 - stepMean μ ^ 2 =
      bdZ μ 2 1 / bdZ μ 0 1 - (bdZ μ 1 1 / bdZ μ 0 1) ^ 2 := by
    simp only [bdSM_zero μ, bdSM_one μ, bdSM_two μ, div_one]
  rw [heq]
  refine (hd0.sub (hd1.pow 2)).congr' ?_
  filter_upwards [hb] with n hn
  exact (bd_tilt_var μ hn.1 (hθ n)).symm

/-- In infinite variance, the variance of the boundary tilts diverges: finite truncations of the
central second-moment series converge termwise and the full series is infinite. -/
private theorem bdSM_variance_atTop_inf (μ : PMF ℕ) {b : ℕ → ℝ}
    (hθ : ∀ n, Summable (fun k : ℕ =>
      Real.exp (Real.log (b n) * (k : ℝ)) * (μ k).toReal))
    (hm1 : Summable fun k : ℕ => (k : ℝ) * (μ k).toReal)
    (hnot : ¬ Summable fun k : ℕ => (k : ℝ) ^ 2 * (μ k).toReal)
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < 1) (hblim : Tendsto b atTop (𝓝 1)) :
    Tendsto (fun n => stepVariance (movingStepLaw μ (fun n => Real.log (b n)) hθ n))
      atTop atTop := by
  let ν := movingStepLaw μ (fun n => Real.log (b n)) hθ
  have hmean := bdSM_mean_lim μ hθ hm1 hb hblim
  have h0 := bdSM_z_lim μ 0 (by simpa using bd_summable_a μ) (hb.mono fun n hn => hn.1)
    (hb.mono fun n hn => hn.2.le) hblim
  have hbase : Tendsto (fun K : ℕ => ∑ k ∈ Finset.range K,
      ((k : ℝ) - stepMean μ) ^ 2 * (μ k).toReal) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg
      (fun k => mul_nonneg (sq_nonneg _) (bd_a_nonneg μ k))).mp
      (bdSM_not_summable_base μ hm1 hnot)
  rw [tendsto_atTop_atTop]
  intro R
  obtain ⟨K, hK⟩ := (hbase.eventually_ge_atTop (R + 1)).exists
  have hterms : Tendsto (fun n => ∑ k ∈ Finset.range K,
      ((k : ℝ) - stepMean (ν n)) ^ 2 * (ν n k).toReal) atTop
      (𝓝 (∑ k ∈ Finset.range K, ((k : ℝ) - stepMean μ) ^ 2 * (μ k).toReal)) := by
    apply tendsto_finsetSum
    intro i _
    have hki : Tendsto (fun n => ((i : ℝ) - stepMean (ν n)) ^ 2) atTop
        (𝓝 (((i : ℝ) - stepMean μ) ^ 2)) := (tendsto_const_nhds.sub hmean).pow 2
    have hbk : Tendsto (fun n => (ν n i).toReal) atTop (𝓝 ((μ i).toReal)) := by
      have h := ((hblim.pow i).const_mul ((μ i).toReal)).div h0
        (by rw [bdSM_zero μ]; norm_num)
      rw [bdSM_zero μ, one_pow, mul_one, div_one] at h
      apply h.congr'
      filter_upwards [hb] with n hn
      exact (bd_tilt_apply μ hn.1 (hθ n) i).symm
    exact hki.mul hbk
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hb.and (hterms.eventually_const_lt (show R < ∑ k ∈ Finset.range K,
      ((k : ℝ) - stepMean μ) ^ 2 * (μ k).toReal by linarith [hK])))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hbn, hsum⟩ := hN n hn
  have hs2 : Summable fun k : ℕ => (k : ℝ) ^ 2 * (ν n k).toReal := by
    have hi := bd_tilt_integrable μ hbn.1 hbn.2 (hθ n) 2
    rw [integrable_pmf_iff] at hi
    refine hi.congr fun k => ?_
    rw [Real.norm_of_nonneg (by positivity), mul_comm]
    rfl
  have hs1 : Summable fun k : ℕ => (k : ℝ) * (ν n k).toReal := by
    have hi := bd_tilt_integrable μ hbn.1 hbn.2 (hθ n) 1
    rw [integrable_pmf_iff] at hi
    refine hi.congr fun k => ?_
    rw [pow_one, Real.norm_of_nonneg (Nat.cast_nonneg _), mul_comm]
    rfl
  exact (hsum.trans_le (bdSM_range_le (ν n) hs1 hs2 K)).le

private theorem bdSM_integral_sq_eq (μ : PMF ℕ)
    (hsq : Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepIntegerMeasure μ)) :
    (∫ z, (z : ℝ) ^ 2 ∂stepIntegerMeasure μ) =
      variance (stepIntegerMeasure μ) + mean (stepIntegerMeasure μ) ^ 2 := by
  let _ : IsProbabilityMeasure (stepIntegerMeasure μ) := by
    unfold stepIntegerMeasure
    infer_instance
  have hmem : MemLp (fun z : ℤ => (z : ℝ)) 2 (stepIntegerMeasure μ) :=
    (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).2 hsq
  have hv := ProbabilityTheory.variance_eq_sub hmem
  rw [ProbabilityTheory.variance_eq_integral hmem.aemeasurable] at hv
  simp only [Pi.pow_apply] at hv
  change (∫ z, (z : ℝ) ^ 2 ∂stepIntegerMeasure μ) =
    (∫ z, ((z : ℝ) - mean (stepIntegerMeasure μ)) ^ 2 ∂stepIntegerMeasure μ) +
      mean (stepIntegerMeasure μ) ^ 2
  simp only [mean]
  rw [hv]
  ring

/-- On the finite-variance domain, the source variance is the raw second moment minus the
squared mean of the step law. -/
private theorem bdSM_variance_eq (μ : PMF ℕ)
    (hm1 : Summable fun k : ℕ => (k : ℝ) * (μ k).toReal)
    (hm2 : Summable fun k : ℕ => (k : ℝ) ^ 2 * (μ k).toReal)
    (hsq : Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepIntegerMeasure μ)) :
    stepRawMoment μ 2 - stepMean μ ^ 2 = variance (stepIntegerMeasure μ) := by
  have hi2 := bdSM_integral_sq_eq μ hsq
  have hint : Integrable (fun j : ℕ => (j : ℝ) ^ 2) μ.toMeasure := by
    rw [integrable_pmf_iff]
    refine hm2.congr fun k => ?_
    rw [Real.norm_of_nonneg (by positivity), mul_comm]
  have hI : (∫ z, (z : ℝ) ^ 2 ∂stepIntegerMeasure μ) = stepRawMoment μ 2 := by
    rw [stepIntegerMeasure, integral_map (by fun_prop) (by fun_prop)]
    simp only [Int.cast_natCast]
    rw [PMF.integral_eq_tsum _ _ hint]
    simp only [stepRawMoment, smul_eq_mul]
    exact tsum_congr fun j => mul_comm _ _
  have hmeq : stepMean μ = mean (stepIntegerMeasure μ) :=
    stepMean_eq_randomWalkMean_of_summable μ hm1
  rw [hmeq]
  linarith

private theorem not_isLatticeLaw_of_hasSpan_one {ν : Measure ℤ} (h : HasSpan ν 1) :
    ¬ IsLatticeLaw ν := by
  rintro ⟨b, d, hd, hbd⟩
  have hone : d ∣ 1 := h.2.2 d ⟨b, hbd⟩
  exact (not_le_of_gt hd) (Nat.le_of_dvd (by omega) hone)

private theorem bdSM_variance_pos (μ : PMF ℕ)
    (hsq : Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepIntegerMeasure μ))
    (hspan : HasSpan (stepIntegerMeasure μ) 1) : 0 < variance (stepIntegerMeasure μ) := by
  let _ : IsProbabilityMeasure (stepIntegerMeasure μ) := by
    unfold stepIntegerMeasure
    infer_instance
  have hmem : MemLp (fun z : ℤ => (z : ℝ)) 2 (stepIntegerMeasure μ) :=
    (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).2 hsq
  have hne : variance (stepIntegerMeasure μ) ≠ 0 := by
    intro hv
    have hv' : Var[(fun z : ℤ => (z : ℝ)); stepIntegerMeasure μ] = 0 := by
      rw [ProbabilityTheory.variance_eq_integral hmem.aemeasurable]
      exact hv
    obtain ⟨z₀, hz₀⟩ := (ae_eq_integral_of_variance_eq_zero hmem hv').exists
    have hconst : ∀ᵐ z ∂stepIntegerMeasure μ, z = z₀ := by
      filter_upwards [ae_eq_integral_of_variance_eq_zero hmem hv'] with z hz
      have hzm : (z : ℝ) = (z₀ : ℝ) := hz.trans hz₀.symm
      exact_mod_cast hzm
    have hlat : IsLatticeLaw (stepIntegerMeasure μ) := by
      refine ⟨z₀, 2, by omega, ?_⟩
      filter_upwards [hconst] with z hz
      simp [hz]
    exact not_isLatticeLaw_of_hasSpan_one hspan hlat
  have hnonneg : 0 ≤ variance (stepIntegerMeasure μ) := by
    unfold BGW.Probability.RandomWalk.variance
    exact integral_nonneg fun z => sq_nonneg _
  exact lt_of_le_of_ne hnonneg hne.symm

open scoped Classical in
/-- Moment limits for the scaled raw squares under the boundary tilts: the scaled square is in
`L²` eventually, `n` times its mean tends to the raw-square limit (finite variance uses `α = 2`),
and `n` times its second moment tends to zero. -/
private theorem bdSM_moments (μ : PMF ℕ) (α : ℝ) (L : ℝ → ℝ)
    (b lam : ℕ → ℝ) (x : ℕ → ℕ)
    (hθ : ∀ n, Summable (fun j : ℕ => Real.exp (Real.log (b n) * (j : ℝ)) * (μ j).toReal))
    (hgf : IsGeneratingFunctionStable (stepIntegerMeasure μ) α L) (hα : 1 < α)
    (hspan : HasSpan (stepIntegerMeasure μ) 1)
    (hlr : Tendsto (fun n => lam n / norming (stepIntegerMeasure μ) α n) atTop atBot)
    (hln : Tendsto (fun n => lam n / (n : ℝ)) atTop (𝓝 0))
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < 1)
    (hmatch : ∀ᶠ n in atTop,
      stepMean (movingStepLaw μ (fun n => Real.log (b n)) hθ n) = (x n : ℝ) / (n : ℝ))
    (hx : ∀ᶠ n in atTop, (x n : ℝ) = (n : ℝ) * mean (stepIntegerMeasure μ) + lam n) :
    (∀ᶠ n in atTop, MemLp (fun j : ℕ => (1 - b n) / |lam n| * (j : ℝ) ^ 2)
      2 (movingStepLaw μ (fun n => Real.log (b n)) hθ n).toMeasure) ∧
    Tendsto (fun n : ℕ => (n : ℝ) * ∫ j, (1 - b n) / |lam n| * (j : ℝ) ^ 2
      ∂(movingStepLaw μ (fun n => Real.log (b n)) hθ n).toMeasure) atTop
      (𝓝 (α - 1 + if Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepIntegerMeasure μ) then
        mean (stepIntegerMeasure μ) ^ 2 / variance (stepIntegerMeasure μ) else 0)) ∧
    Tendsto (fun n : ℕ => (n : ℝ) * ∫ j, ((1 - b n) / |lam n| * (j : ℝ) ^ 2) ^ 2
      ∂(movingStepLaw μ (fun n => Real.log (b n)) hθ n).toMeasure) atTop (𝓝 0) := by
  let ν := movingStepLaw μ (fun n => Real.log (b n)) hθ
  let B := fun n => Real.sqrt ((α - 1) * |lam n| / (1 - b n))
  have hP : IsProbabilityMeasure (stepIntegerMeasure μ) := bd_isProb μ
  have hm1 := bd_summable_mom1 μ (hgf.integrable (bd_hnat μ) hα)
  obtain ⟨j, k, hjk, hj, hk⟩ := bd_two_atoms μ hθ hlr hb hm1 hmatch hx
  have hε := bd_eps_tendsto μ hgf hα hm1 hjk hj hk hθ hb hln hmatch hx
  have hblim : Tendsto b atTop (𝓝 1) := by
    have hε0 : Tendsto (fun n => 1 - b n) atTop (𝓝 0) := hε.mono_right nhdsWithin_le_nhds
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hε0
    simpa only [sub_zero, sub_sub_cancel] using h
  have hequiv := bd_scale_equiv μ hgf hα hm1 hjk hj hk hθ hb hε hmatch hx
  obtain ⟨hTlam, hT⟩ := bd_T_tendsto μ hgf hα hm1 hjk hj hk hθ hb hlr hmatch hx
  obtain ⟨v₀, hv₀, hfacts⟩ := bd_row_facts μ hm1 hjk hj hk hε
  have halpha : 0 < α - 1 := sub_pos.mpr hα
  have hVpos : ∀ᶠ n in atTop, 0 < stepVariance (ν n) := by
    filter_upwards [hfacts, hb] with n hn hbn
    change 0 < stepVariance (tiltedStepLaw μ (Real.log (b n)) (hθ n))
    rw [bd_tilt_var μ hbn.1 (hθ n)]
    exact hv₀.trans_le hn.2.2.2
  have hnonzero : ∀ᶠ n : ℕ in atTop, (n : ℝ) * stepVariance (ν n) ≠ 0 := by
    filter_upwards [hVpos, eventually_ge_atTop 1] with n hn hn1
    exact (mul_pos (Nat.cast_pos.mpr (by omega)) hn).ne'
  have hscale : Tendsto (fun n : ℕ => B n ^ 2 / ((n : ℝ) * stepVariance (ν n)))
      atTop (𝓝 1) := (Asymptotics.isEquivalent_iff_tendsto_one hnonzero).mp hequiv
  have hratio : Tendsto (fun n : ℕ => (n : ℝ) * stepVariance (ν n) / B n ^ 2)
      atTop (𝓝 1) := by
    have h := hscale.inv₀ one_ne_zero
    rw [inv_one] at h
    exact h.congr (fun n => inv_div _ _)
  have hlam : ∀ᶠ n in atTop, 0 < |lam n| := by
    filter_upwards [hTlam.eventually_gt_atTop 0] with n hpos
    exact abs_pos.mpr fun h0 => by simp [h0] at hpos
  have hB2 : ∀ᶠ n in atTop, B n ^ 2 = (α - 1) * |lam n| / (1 - b n) := by
    filter_upwards [hb, hlam] with n hbn hLn
    exact Real.sq_sqrt (div_nonneg (mul_nonneg halpha.le hLn.le) (by linarith [hbn.2]))
  have hBpos : ∀ᶠ n in atTop, 0 < B n := by
    filter_upwards [hb, hlam] with n hbn hLn
    exact Real.sqrt_pos.mpr (div_pos (mul_pos halpha hLn) (by linarith [hbn.2]))
  have hraw (n p : ℕ) (hi : Integrable (fun j : ℕ => (j : ℝ) ^ p) (ν n).toMeasure) :
      (∫ j, (j : ℝ) ^ p ∂(ν n).toMeasure) = stepRawMoment (ν n) p := by
    rw [PMF.integral_eq_tsum _ _ hi]
    simp only [stepRawMoment, smul_eq_mul]
    exact tsum_congr fun j => mul_comm _ _
  have hraw2 : ∀ᶠ n in atTop, stepRawMoment (ν n) 2 =
      stepVariance (ν n) + stepMean (ν n) ^ 2 := by
    filter_upwards [hb] with n hn
    change stepRawMoment (tiltedStepLaw μ (Real.log (b n)) (hθ n)) 2 =
      stepVariance (tiltedStepLaw μ (Real.log (b n)) (hθ n)) +
        stepMean (tiltedStepLaw μ (Real.log (b n)) (hθ n)) ^ 2
    rw [bd_tilt_rawMoment μ hn.1 (hθ n) 2, bd_tilt_var μ hn.1 (hθ n),
      bd_tilt_mean μ hn.1 (hθ n)]
    ring
  have hmean_eq : ∀ᶠ n : ℕ in atTop,
      (α - 1) * ((n : ℝ) * stepVariance (ν n) / B n ^ 2 *
        (1 + stepMean (ν n) ^ 2 / stepVariance (ν n))) =
      (n : ℝ) * ∫ j, (1 - b n) / |lam n| * (j : ℝ) ^ 2 ∂(ν n).toMeasure := by
    filter_upwards [hb, hB2, hVpos, hlam, hraw2] with n hbn hBs hVn hLn hr2
    have hi : Integrable (fun j : ℕ => (j : ℝ) ^ 2) (ν n).toMeasure :=
      bd_tilt_integrable μ hbn.1 hbn.2 (hθ n) 2
    rw [integral_const_mul, hraw n 2 hi, hr2, hBs]
    have he : 1 - b n ≠ 0 := (sub_pos.mpr hbn.2).ne'
    have hV : stepVariance (ν n) ≠ 0 := hVn.ne'
    have hL : |lam n| ≠ 0 := hLn.ne'
    have ha : α - 1 ≠ 0 := halpha.ne'
    field_simp
  have hf : ∀ᶠ n in atTop, MemLp (fun j : ℕ => (1 - b n) / |lam n| * (j : ℝ) ^ 2)
      2 (ν n).toMeasure := by
    filter_upwards [hb] with n hn
    have hi := bd_tilt_integrable μ hn.1 hn.2 (hθ n) 4
    refine (memLp_two_iff_integrable_sq
      (measurable_of_countable _).aestronglyMeasurable).2 ?_
    refine (hi.const_mul (((1 - b n) / |lam n|) ^ 2)).congr (ae_of_all _ fun j => ?_)
    simp only [mul_pow]
    ring
  obtain ⟨C₄, s₄, hC₄, hs₄, hfourthbound⟩ := bd_fourth_bound μ hgf hα hm1 hjk hj hk
  have hfourth : Tendsto (fun n : ℕ => (n : ℝ) * ∫ j,
      ((1 - b n) / |lam n| * (j : ℝ) ^ 2) ^ 2 ∂(ν n).toMeasure) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n => ((1 - b n) * B n) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hT
    have hz : Tendsto (fun n => (2 * (α - 1) ^ 2 * C₄) / ((1 - b n) * B n) ^ 2)
        atTop (𝓝 0) := tendsto_const_nhds.div_atTop hpow
    refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (Nat.cast_nonneg _)
      (integral_nonneg fun j => sq_nonneg _)) ?_ hz
    filter_upwards [hb, hB2, hBpos, hVpos, hlam,
      hratio.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)),
      hε.eventually self_mem_nhdsWithin,
      hε.eventually (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs₄))]
      with n hbn hBs hBn hVn hLn hu hε0 hεs
    have he : 0 < 1 - b n := hε0
    have h4 := hfourthbound (1 - b n) hε0 hεs
    rw [sub_sub_cancel] at h4
    have hm4 : stepRawMoment (ν n) 4 ≤ C₄ * stepVariance (ν n) / (1 - b n) ^ 2 := h4 (hθ n)
    have hi : Integrable (fun j : ℕ => (j : ℝ) ^ 4) (ν n).toMeasure :=
      bd_tilt_integrable μ hbn.1 hbn.2 (hθ n) 4
    have hint : (∫ j, ((1 - b n) / |lam n| * (j : ℝ) ^ 2) ^ 2 ∂(ν n).toMeasure) =
        ((1 - b n) / |lam n|) ^ 2 * stepRawMoment (ν n) 4 := by
      rw [← hraw n 4 hi, ← integral_const_mul]
      congr 1
      funext j
      ring
    have hc : (1 - b n) / |lam n| = (α - 1) / B n ^ 2 := by
      rw [hBs, div_div_eq_mul_div, mul_div_mul_left _ _ halpha.ne']
    rw [hint, hc]
    have hBne : B n ≠ 0 := hBn.ne'
    have hene : 1 - b n ≠ 0 := he.ne'
    calc (n : ℝ) * (((α - 1) / B n ^ 2) ^ 2 * stepRawMoment (ν n) 4)
        ≤ (n : ℝ) * (((α - 1) / B n ^ 2) ^ 2 *
            (C₄ * stepVariance (ν n) / (1 - b n) ^ 2)) := by
          gcongr
      _ = (α - 1) ^ 2 * C₄ * ((n : ℝ) * stepVariance (ν n) / B n ^ 2) /
            ((1 - b n) * B n) ^ 2 := by
          field_simp
      _ ≤ (α - 1) ^ 2 * C₄ * 2 / ((1 - b n) * B n) ^ 2 := by
          gcongr
      _ = 2 * (α - 1) ^ 2 * C₄ / ((1 - b n) * B n) ^ 2 := by ring
  refine ⟨hf, ?_, hfourth⟩
  have hlimgen (r : ℝ)
      (hr : Tendsto (fun n => stepMean (ν n) ^ 2 / stepVariance (ν n)) atTop (𝓝 r)) :
      Tendsto (fun n : ℕ => (n : ℝ) * ∫ j, (1 - b n) / |lam n| * (j : ℝ) ^ 2
        ∂(ν n).toMeasure) atTop (𝓝 ((α - 1) * (1 * (1 + r)))) :=
    ((hratio.mul (tendsto_const_nhds.add hr)).const_mul (α - 1)).congr' hmean_eq
  by_cases hsq : Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepIntegerMeasure μ)
  · rw [ite_eq_left hsq]
    have h2 : α = 2 := hgf.eq_two_of_integrable_sq (bd_hnat μ) hsq
    have hm2 := (bd_integrable_sq_iff μ).mp hsq
    have hv' := bdSM_variance_lim_fin μ hθ hm1 hm2 hb hblim
    have hmean := bdSM_mean_lim μ hθ hm1 hb hblim
    have hvar := bdSM_variance_pos μ hsq hspan
    have hmeq : stepMean μ = mean (stepIntegerMeasure μ) :=
      stepMean_eq_randomWalkMean_of_summable μ hm1
    rw [bdSM_variance_eq μ hm1 hm2 hsq] at hv'
    rw [hmeq] at hmean
    have hout := hlimgen _ ((hmean.pow 2).div hv' hvar.ne')
    convert hout using 2
    rw [h2]
    ring
  · rw [ite_eq_right hsq, add_zero]
    have hnsq : ¬ Summable (fun k : ℕ => (k : ℝ) ^ 2 * (μ k).toReal) :=
      fun hs => hsq ((bd_integrable_sq_iff μ).mpr hs)
    have hv' := bdSM_variance_atTop_inf μ hθ hm1 hnsq hb hblim
    have hr : Tendsto (fun n => stepMean (ν n) ^ 2 / stepVariance (ν n)) atTop (𝓝 0) := by
      have hbound : ∀ᶠ n in atTop, 0 ≤ stepMean (ν n) ^ 2 / stepVariance (ν n) ∧
          stepMean (ν n) ^ 2 / stepVariance (ν n) ≤
            (2 * stepMean μ) ^ 2 / stepVariance (ν n) := by
        filter_upwards [hVpos, hfacts, hb] with n hVn hfac hbn
        have hm0 : 0 ≤ stepMean (ν n) := bd_mean_nonneg _
        have hle : stepMean (ν n) ≤ 2 * stepMean μ := by
          change stepMean (tiltedStepLaw μ (Real.log (b n)) (hθ n)) ≤ 2 * stepMean μ
          rw [bd_tilt_mean μ hbn.1 (hθ n),
            div_le_iff₀ (by linarith [hfac.2.2.1] : 0 < bdZ μ 0 (b n))]
          have h1 := bd_Z1_le μ hm1 hbn.1.le hbn.2
          nlinarith [mul_nonneg (bd_mean_nonneg μ) (sub_nonneg.mpr hfac.2.2.1)]
        exact ⟨div_nonneg (sq_nonneg _) hVn.le,
          div_le_div_of_nonneg_right (pow_le_pow_left₀ hm0 hle 2) hVn.le⟩
      exact squeeze_zero' (hbound.mono fun n hn => hn.1) (hbound.mono fun n hn => hn.2)
        (tendsto_const_nhds.div_atTop hv')
    have hout := hlimgen 0 hr
    convert hout using 2
    ring

end CriticalGaussianBoundary

end BGW.Probability.BridgeConvergence
