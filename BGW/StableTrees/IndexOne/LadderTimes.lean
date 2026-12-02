/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.IndexOne.ArmendarizLoulakis
public import BGW.Probability.RandomWalk.NegativeDriftHittingTail
public import BGW.Analysis.RegularVariation.GeneratingTauberian
public import BGW.Probability.RandomWalk.WienerHopf

import all BGW.StableTrees.IndexOne.LadderTimesAuxCenter
import all BGW.StableTrees.IndexOne.LadderTimesAuxBerger
import all BGW.StableTrees.IndexOne.LadderTimesAuxRegular
import all BGW.StableTrees.IndexOne.ArmendarizLoulakis
import BGW.StableTrees.Attraction.TailTransfer
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Cauchy entrance and first weak-ladder asymptotics

For a centred downward-skip-free integer step law `ν`, write `b n = truncCentering ν a n`,
where `a` is a norming sequence. The explicit function `cauchyLambda ν` is the exponential
logarithmic series with coefficients `sumTail ν`. Under the index-one tail hypotheses,
Berger's estimate and the Wiener–Hopf factorization give the strict entrance survival,
first weak ascending ladder survival, and entrance-tail partial-sum asymptotics of
[KortchemskiRichier2020Condensation], Proposition 3.3. Its Corollary 3.4 supplies uniform
shifts of the ladder
survival, the negligibility of the entrance tail at a smaller threshold, and the big-jump
factorization ([KortchemskiRichier2020Condensation], Corollary 3.4).
-/

@[expose] public section

open Asymptotics Filter MeasureTheory
open scoped Topology
open BGW.Analysis.RegularVariation
open BGW.Probability.RandomWalk

/-! ## §1 The common explicit slowly varying function -/

namespace BGW.StableTrees.IndexOne

/-- For a non-probability `ν` the series may fail to be summable; `tsum` then takes the junk
value `0`, so `Λ = 1`. For a probability `ν` the series is summable. -/
noncomputable def cauchyLambda (ν : Measure ℤ) (x : ℝ) : ℝ :=
  expLogSeries (sumTail ν) x

/-- The defining equation of `cauchyLambda`. -/
theorem cauchyLambda_eq (ν : Measure ℤ) :
    cauchyLambda ν = expLogSeries (sumTail ν) := by
  rfl

/-- The explicit Cauchy ladder scale is strictly positive, without any hypothesis on `ν`. -/
theorem cauchyLambda_pos (ν : Measure ℤ) (x : ℝ) : 0 < cauchyLambda ν x := by
  exact expLogSeries_pos _ _

/-- The explicit Cauchy ladder scale is constant one at and below one. -/
theorem cauchyLambda_of_le_one (ν : Measure ℤ) {x : ℝ} (hx : x ≤ 1) :
    cauchyLambda ν x = 1 := by
  exact expLogSeries_of_le_one _ hx

/-- For a probability step law, the explicit Cauchy ladder scale is monotone. -/
theorem monotone_cauchyLambda (ν : Measure ℤ) [IsProbabilityMeasure ν] :
    Monotone (cauchyLambda ν) := by
  apply monotone_expLogSeries (fun _ => measureReal_nonneg)
  exact ⟨1, fun _ ⟨n, hn⟩ => hn ▸ measureReal_le_one⟩

/-! ## §2 Centering calibration -/

/-- The absolute centering is asymptotic to `n * indexOneIntegratedTail L |b_n|`. -/
theorem cauchy_absTruncCentering_asymp
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0)
    {L : ℝ → ℝ} (hLpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hLtail : Tendsto (fun x : ℝ => rightTail ν x / (L x / x)) atTop (𝓝 1))
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (a n)) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => |truncCentering ν a n| /
      ((n : ℝ) * indexOneIntegratedTail L |truncCentering ν a n|)) atTop (𝓝 1) := by
  have hcal := LadderTimesAux.upperMean_at_absCenter hν hmean ha
  have htop := LadderTimesAux.absCenter_atTop hν hmean ha
  have hM := (LadderTimesAux.upperMean_div_integratedTail hν hLpos hLmeas hLsv hLtail).comp htop
  have h := hM.div hcal one_ne_zero
  simp only [div_one, Function.comp_def] at h
  apply h.congr'
  filter_upwards [LadderTimesAux.center_calibration_basic hν hmean ha,
    eventually_gt_atTop (0 : ℕ)] with n hn hn0
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
  let b := LadderTimesAux.absCenter ν a n
  let M := LadderTimesAux.upperMean ν
  let J := indexOneIntegratedTail L
  change (M b / J b) / (M b / M (a n)) = b / ((n : ℝ) * J b)
  have hupper : M b ≠ 0 := (LadderTimesAux.upperMean_pos hν b).ne'
  rw [div_div_div_comm, div_self hupper, one_div_div]
  have he : b / (n : ℝ) = M (a n) := by
    change LadderTimesAux.absCenter ν a n / (n : ℝ) = M (a n)
    rw [hn.2, mul_div_cancel_left₀ _ hn']
  rw [← div_div, he]

/-- Under the index-one and norming hypotheses, the signed centering is eventually negative and
its absolute value diverges; these facts remove the asymptotic denominator junk values. -/
theorem cauchy_truncCentering_eventually_neg_and_abs_tendsto
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0)
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (a n)) atTop (𝓝 1)) :
    (∀ᶠ n : ℕ in atTop, truncCentering ν a n < 0) ∧
      Tendsto (fun n : ℕ => |truncCentering ν a n|) atTop atTop := by
  exact ⟨(LadderTimesAux.center_calibration_basic hν hmean ha).mono fun _ hn => hn.1,
    LadderTimesAux.absCenter_atTop hν hmean ha⟩

open LadderTimesAux

/-- Berger's estimate with explicit centering:
`sumTail ν n / (L |b_n| / indexOneIntegratedTail L |b_n|) → 1`. -/
theorem cauchy_sumTail_asymp
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0)
    {L : ℝ → ℝ} (hLpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hLtail : Tendsto (fun x : ℝ => rightTail ν x / (L x / x)) atTop (𝓝 1))
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (a n)) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => sumTail ν n /
      (L |truncCentering ν a n| / indexOneIntegratedTail L |truncCentering ν a n|))
      atTop (𝓝 1) := by
  have htop := absCenter_atTop hν hmean ha
  have htail := hLtail.comp htop
  have hcenter := cauchy_absTruncCentering_asymp hν hmean hLpos hLmeas hLsv hLtail ha
  have h := (berger_sumTail hν hmean ha).mul (htail.div hcenter one_ne_zero)
  simp only [div_one, mul_one, Function.comp_def] at h
  apply h.congr'
  filter_upwards [htop.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℕ)] with n hb hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hi := (integratedTail_pos hLpos (integratedTail_summable hν hLpos hLtail)
    (absCenter ν a n)).ne'
  change sumTail ν n / (n * rightTail ν (absCenter ν a n)) *
    ((rightTail ν (absCenter ν a n) / (L (absCenter ν a n) / absCenter ν a n)) /
      (absCenter ν a n / (n * indexOneIntegratedTail L (absCenter ν a n)))) =
    sumTail ν n / (L (absCenter ν a n) / indexOneIntegratedTail L (absCenter ν a n))
  field_simp [hn', hb.ne', hi, (hLpos _ hb).ne', (rightTail_pos hν _).ne']


private theorem sumTail_div_bergerRate
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0)
    {L : ℝ → ℝ} (hLpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hLtail : Tendsto (fun x : ℝ => rightTail ν x / (L x / x)) atTop (𝓝 1))
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (a n)) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => sumTail ν n / bergerRate ν L a n) atTop (𝓝 1) := by
  have he := isEquivalent_of_tendsto_one
    (cauchy_sumTail_asymp hν hmean hLpos hLmeas hLsv hLtail ha)
  have hr := isEquivalent_of_tendsto_one
    (bergerRate_calibration hν hmean hLpos hLmeas hLsv hLtail ha)
  exact (isEquivalent_iff_tendsto_one
    (Eventually.of_forall fun n : ℕ => (bergerRate_pos (a := a) hν hLpos n).ne')).1
    (he.trans hr.symm)

/-- There is a measurable nonnegative slowly varying real rate `h`, tending to zero, such that
`sumTail ν n / h n → 1`. This Berger-rate result uses only tail hypotheses,
without the local-atom model. -/
theorem cauchy_exists_bergerRate
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0)
    {L : ℝ → ℝ} (hLpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hLtail : Tendsto (fun x : ℝ => rightTail ν x / (L x / x)) atTop (𝓝 1))
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (a n)) atTop (𝓝 1)) :
    ∃ h : ℝ → ℝ, Measurable h ∧ (∀ x : ℝ, 0 < x → 0 ≤ h x) ∧
      SlowlyVarying h ∧ Tendsto h atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => sumTail ν n / h n) atTop (𝓝 1) := by
  exact ⟨bergerRate ν L a, bergerRate_measurable hν hLmeas,
    fun x _ => (bergerRate_pos hν hLpos x).le,
    bergerRate_slowlyVarying hν hmean hLpos hLmeas hLsv hLtail ha,
    bergerRate_zero hν hmean hLpos hLmeas hLsv hLtail ha,
    sumTail_div_bergerRate hν hmean hLpos hLmeas hLsv hLtail ha⟩

/-- Under the index-one tail hypotheses, Berger's estimate gives the Cesàro input to Rogozin's
lemma, so the common explicit Cauchy ladder scale is slowly varying. -/
theorem slowlyVarying_cauchyLambda
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0)
    {L : ℝ → ℝ} (hLpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hLtail : Tendsto (fun x : ℝ => rightTail ν x / (L x / x)) atTop (𝓝 1))
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (a n)) atTop (𝓝 1)) :
    SlowlyVarying (cauchyLambda ν) := by
  obtain ⟨h, _, _, _, hzero, hrate⟩ :=
    cauchy_exists_bergerRate hν hmean hLpos hLmeas hLsv hLtail ha
  have hc := (isEquivalent_of_tendsto_one hrate).symm.tendsto_nhds
    (hzero.comp tendsto_natCast_atTop_atTop)
  exact slowlyVarying_expLogSeries (hc.comp (tendsto_add_atTop_nat 1)).cesaro


/-! ## §3 Proposition 3.3 -/

private theorem entrance_series_eq (ν : Measure ℤ) [IsProbabilityMeasure ν] (x : ℝ) :
    ∑' n : ℕ, survivalTail ν (n + 1) * generatingBase x ^ n = cauchyLambda ν x :=
  (entranceGenerating_eq_exp ν (generatingBase_mem_Ico x)).tsum_eq

private theorem weakLadder_series_eq (ν : Measure ℤ) [IsProbabilityMeasure ν] (x : ℝ) :
    ∑' n : ℕ, weakLadderTail ν n * generatingBase x ^ n = max 1 x / cauchyLambda ν x := by
  rw [(weakLadderGenerating_eq ν (generatingBase_mem_Ico x)).tsum_eq,
    inv_one_sub_generatingBase, Real.exp_neg]
  rfl

private theorem entrance_div_bergerRate
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0)
    {L : ℝ → ℝ} (hLpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hLtail : Tendsto (fun x : ℝ => rightTail ν x / (L x / x)) atTop (𝓝 1))
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (a n)) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => (n : ℝ) * survivalTail ν (n + 1) /
      (bergerRate ν L a n * cauchyLambda ν n)) atTop (𝓝 1) :=
  tendsto_natCast_mul_div_expLogSeries_of_antitone
    (fun _ => measureReal_nonneg) (fun _ _ hab => antitone_survivalTail ν
      (Nat.succ_le_succ hab))
    (fun _ hs => (entranceGenerating_eq_exp ν hs).tsum_eq)
    (bergerRate_measurable hν hLmeas) (fun x _ => (bergerRate_pos hν hLpos x).le)
    (bergerRate_slowlyVarying hν hmean hLpos hLmeas hLsv hLtail ha)
    (bergerRate_zero hν hmean hLpos hLmeas hLsv hLtail ha)
    (sumTail_div_bergerRate hν hmean hLpos hLmeas hLsv hLtail ha)

/-- The strict entrance survival satisfies
`P(ζ > n) / (L |b_n| * cauchyLambda ν n / |b_n|) → 1`
([KortchemskiRichier2020Condensation], Proposition 3.3). -/
theorem cauchy_entrance_tail_asymp
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0)
    {L : ℝ → ℝ} (hLpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hLtail : Tendsto (fun x : ℝ => rightTail ν x / (L x / x)) atTop (𝓝 1))
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (a n)) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => survivalTail ν (n + 1) /
      (L |truncCentering ν a n| * cauchyLambda ν n / |truncCentering ν a n|))
      atTop (𝓝 1) := by
  have hr := bergerRate_calibration hν hmean hLpos hLmeas hLsv hLtail ha
  have hb := cauchy_absTruncCentering_asymp hν hmean hLpos hLmeas hLsv hLtail ha
  have h := ((entrance_div_bergerRate hν hmean hLpos hLmeas hLsv hLtail ha).mul hr).mul hb
  simp only [mul_one] at h
  apply h.congr'
  filter_upwards [(absCenter_atTop hν hmean ha).eventually_gt_atTop 0,
    eventually_gt_atTop (0 : ℕ)] with n hn hn0
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
  have hI := (integratedTail_pos hLpos (integratedTail_summable hν hLpos hLtail)
    (absCenter ν a n)).ne'
  change (n : ℝ) * survivalTail ν (n + 1) / (bergerRate ν L a n * cauchyLambda ν n) *
    (bergerRate ν L a n / (L (absCenter ν a n) / indexOneIntegratedTail L (absCenter ν a n))) *
    (absCenter ν a n / (n * indexOneIntegratedTail L (absCenter ν a n))) =
    survivalTail ν (n + 1) / (L (absCenter ν a n) * cauchyLambda ν n / absCenter ν a n)
  field_simp [hn.ne', hn', hI, (bergerRate_pos (a := a) hν hLpos n).ne',
    (hLpos _ hn).ne', (cauchyLambda_pos ν n).ne']

/-- The first weak ascending ladder survival is asymptotic to the reciprocal of the common
scale: `weakLadderTail ν n * cauchyLambda ν n → 1`
([KortchemskiRichier2020Condensation], Proposition 3.3). -/
theorem cauchy_firstLadder_tail_asymp
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0)
    {L : ℝ → ℝ} (hLpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hLtail : Tendsto (fun x : ℝ => rightTail ν x / (L x / x)) atTop (𝓝 1))
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (a n)) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => weakLadderTail ν n * cauchyLambda ν n) atTop (𝓝 1) := by
  have hΛ := slowlyVarying_cauchyLambda hν hmean hLpos hLmeas hLsv hLtail ha
  have hW : IsRegVaryAtTop
      (fun x : ℝ => ∑' n : ℕ, weakLadderTail ν n * generatingBase x ^ n) 1 := by
    intro c hc
    have h := (tendsto_const_nhds (x := c)).div (hΛ c hc) one_ne_zero
    simp only [div_one, Real.rpow_one] at *
    apply h.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      (tendsto_id.const_mul_atTop hc).eventually_ge_atTop 1] with x hx hcx
    change 1 ≤ c * x at hcx
    rw [weakLadder_series_eq, weakLadder_series_eq, max_eq_right hx, max_eq_right hcx]
    change c / (cauchyLambda ν (c * x) / cauchyLambda ν x) =
      (c * x / cauchyLambda ν (c * x)) / (x / cauchyLambda ν x)
    have hx0 := zero_lt_one.trans_le hx
    field_simp [hx0.ne', (cauchyLambda_pos ν x).ne', (cauchyLambda_pos ν (c * x)).ne']
  have h := tendsto_natCast_mul_div_generating_of_antitone (b := weakLadderTail ν)
    (fun _ => measureReal_nonneg) (antitone_weakLadderTail ν) one_pos hW
  simp only [Real.Gamma_one, div_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [weakLadder_series_eq, max_eq_right hn']
  field_simp [(zero_lt_one.trans_le hn').ne', (cauchyLambda_pos ν n).ne']

/-- The partial sum through `k = n` of the strict entrance survival probabilities is asymptotic
to the same scale: `∑ k ∈ range (n + 1), survivalTail ν (k + 1) ∼ cauchyLambda ν n`
([KortchemskiRichier2020Condensation], Proposition 3.3). -/
theorem cauchy_entranceTail_partialSum_asymp
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0)
    {L : ℝ → ℝ} (hLpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hLtail : Tendsto (fun x : ℝ => rightTail ν x / (L x / x)) atTop (𝓝 1))
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (a n)) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ =>
      (∑ k ∈ Finset.range (n + 1), survivalTail ν (k + 1)) / cauchyLambda ν n)
      atTop (𝓝 1) := by
  have hΛ := slowlyVarying_cauchyLambda hν hmean hLpos hLmeas hLsv hLtail ha
  have hE : IsRegVaryAtTop
      (fun x : ℝ => ∑' n : ℕ, survivalTail ν (n + 1) * generatingBase x ^ n) 0 := by
    intro c hc
    simpa only [entrance_series_eq, Real.rpow_zero] using hΛ c hc
  simpa only [entrance_series_eq, add_zero, Real.Gamma_one, div_one] using
    tendsto_sum_range_div_generating (a := fun n => survivalTail ν (n + 1))
      (fun _ => measureReal_nonneg) hE


/-! ## §4 Corollary 3.4 -/

private theorem slow_nat_ratio {g : ℝ → ℝ} (hm : Measurable g)
    (hnn : ∀ x, 0 < x → 0 ≤ g x) (hsv : SlowlyVarying g)
    {k : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hk : Tendsto (fun n : ℕ => (k n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => g (k n) / g n) atTop (𝓝 1) := by
  have h := BGW.StableTrees.Attraction.TailTransfer.slow_ratio_tendsto hm hnn hsv hc
    tendsto_natCast_atTop_atTop hk
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [div_mul_cancel₀ _ hn']

private theorem moving_index_atTop {k : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hk : Tendsto (fun n : ℕ => (k n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto k atTop atTop := by
  rw [tendsto_atTop]
  intro m
  filter_upwards [hk.eventually_const_lt (half_lt_self hc),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((m : ℝ) / (c / 2)),
    eventually_gt_atTop (0 : ℕ)] with n hkn hnm hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 := (div_le_iff₀ (half_pos hc)).1 hnm
  have h3 := (lt_div_iff₀ hn').1 hkn
  exact_mod_cast (show (m : ℝ) ≤ k n by linarith)

private theorem entrance_moving_ratio
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0)
    {L : ℝ → ℝ} (hLpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hLtail : Tendsto (fun x : ℝ => rightTail ν x / (L x / x)) atTop (𝓝 1))
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (a n)) atTop (𝓝 1))
    {k : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hk : Tendsto (fun n : ℕ => (k n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => survivalTail ν (n + 1) / survivalTail ν (k n + 1))
      atTop (𝓝 c) := by
  let g := bergerRate ν L a
  let Λ := cauchyLambda ν
  let q (n : ℕ) := g n * Λ n / (n : ℝ)
  have hE : (fun n : ℕ => survivalTail ν (n + 1)) ~[atTop] q := by
    apply isEquivalent_of_tendsto_one
    change Tendsto (fun n => survivalTail ν (n + 1) / (g n * Λ n / n)) atTop (𝓝 1)
    apply (entrance_div_bergerRate hν hmean hLpos hLmeas hLsv hLtail ha).congr'
    exact Eventually.of_forall fun n => by
      change n * survivalTail ν (n + 1) / (g n * Λ n) =
        survivalTail ν (n + 1) / (g n * Λ n / n)
      rw [div_div_eq_mul_div, mul_comm (survivalTail ν (n + 1))]
  have hg := slow_nat_ratio (bergerRate_measurable hν hLmeas)
    (fun x _ => (bergerRate_pos (a := a) hν hLpos x).le)
    (bergerRate_slowlyVarying hν hmean hLpos hLmeas hLsv hLtail ha) hc hk
  have hΛ := slow_nat_ratio (monotone_cauchyLambda ν).measurable
    (fun x _ => (cauchyLambda_pos ν x).le)
    (slowlyVarying_cauchyLambda hν hmean hLpos hLmeas hLsv hLtail ha) hc hk
  have htop := moving_index_atTop hc hk
  apply (hE.div (hE.comp_tendsto htop)).symm.tendsto_nhds
  have hden := hg.mul hΛ
  rw [mul_one] at hden
  have h := hk.div hden one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ), htop.eventually_gt_atTop 0] with n hn hm
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hm' : (k n : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  change (k n : ℝ) / n / ((g (k n) / g n) * (Λ (k n) / Λ n)) = q n / q (k n)
  dsimp [q]
  field_simp [hn', hm', (bergerRate_pos (a := a) hν hLpos n).ne',
    (bergerRate_pos (a := a) hν hLpos (k n)).ne',
    (cauchyLambda_pos ν n).ne', (cauchyLambda_pos ν (k n)).ne']

private theorem weakLadder_moving_ratio
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0)
    {L : ℝ → ℝ} (hLpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hLtail : Tendsto (fun x : ℝ => rightTail ν x / (L x / x)) atTop (𝓝 1))
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (a n)) atTop (𝓝 1))
    {k : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hk : Tendsto (fun n : ℕ => (k n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => weakLadderTail ν (k n) / weakLadderTail ν n)
      atTop (𝓝 1) := by
  have hW := cauchy_firstLadder_tail_asymp hν hmean hLpos hLmeas hLsv hLtail ha
  have he : weakLadderTail ν ~[atTop] (fun n : ℕ => (cauchyLambda ν n)⁻¹) := by
    apply isEquivalent_of_tendsto_one
    change Tendsto (fun n : ℕ => weakLadderTail ν n / (cauchyLambda ν n)⁻¹) atTop (𝓝 1)
    simpa only [div_inv_eq_mul] using hW
  have hΛ := slow_nat_ratio (monotone_cauchyLambda ν).measurable
    (fun x _ => (cauchyLambda_pos ν x).le)
    (slowlyVarying_cauchyLambda hν hmean hLpos hLmeas hLsv hLtail ha) hc hk
  apply ((he.comp_tendsto (moving_index_atTop hc hk)).div he).symm.tendsto_nhds
  change Tendsto (fun n : ℕ => (cauchyLambda ν (k n))⁻¹ / (cauchyLambda ν n)⁻¹)
    atTop (𝓝 1)
  simpa only [inv_one, inv_div, inv_div_inv] using hΛ.inv₀ one_ne_zero

private theorem eventually_pos_of_mul_tendsto_one {f g : ℕ → ℝ}
    (hf : ∀ n, 0 ≤ f n)
    (h : Tendsto (fun n => f n * g n) atTop (𝓝 1)) :
    ∀ᶠ n : ℕ in atTop, 0 < f n := by
  filter_upwards [h.eventually_const_lt (show (0 : ℝ) < 1 by norm_num)] with n hn
  refine lt_of_le_of_ne (hf n) (Ne.symm fun hz => ?_)
  rw [hz, zero_mul] at hn
  exact (lt_irrefl (0 : ℝ)) hn

/-- For `x n = o(n)`, the ratio of the shifted and unshifted first weak-ladder tails tends to
one uniformly over natural shifts `1 ≤ j ≤ x n`; this is the eventual uniform-ε form of
[KortchemskiRichier2020Condensation], Corollary 3.4(i). The hypothesis `1 ≤ j` fixes the
source's positive-shift domain; the squeeze also covers `j = 0` once the denominator is positive. -/
@[nolint unusedArguments] theorem cauchy_firstLadder_shift_ratio
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0)
    {L : ℝ → ℝ} (hLpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hLtail : Tendsto (fun x : ℝ => rightTail ν x / (L x / x)) atTop (𝓝 1))
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (a n)) atTop (𝓝 1))
    {x : ℕ → ℝ} (hx : Tendsto (fun n : ℕ => x n / (n : ℝ)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ j : ℕ,
      1 ≤ j → (j : ℝ) ≤ x n → j ≤ n →
      |weakLadderTail ν (n - j) / weakLadderTail ν n - 1| < ε := by
  intro ε hε
  let k (n : ℕ) := ⌊(1 / 2 : ℝ) * n⌋₊
  have hk : Tendsto (fun n : ℕ => (k n : ℝ) / n) atTop (𝓝 (1 / 2)) :=
    (tendsto_nat_floor_mul_div_atTop (R := ℝ) (by norm_num : (0 : ℝ) ≤ 1 / 2)).comp
      tendsto_natCast_atTop_atTop
  have h := weakLadder_moving_ratio hν hmean hLpos hLmeas hLsv hLtail ha
    (by norm_num : (0 : ℝ) < 1 / 2) hk
  have hpos := eventually_pos_of_mul_tendsto_one (f := weakLadderTail ν)
    (fun _ => measureReal_nonneg)
    (cauchy_firstLadder_tail_asymp hν hmean hLpos hLmeas hLsv hLtail ha)
  filter_upwards [h.eventually_lt_const (show 1 < 1 + ε by linarith),
    hx.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_gt_atTop (0 : ℕ), hpos] with n hn hxn hn0 hw j _ hj hjn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hkn : k n ≤ n - j := by
    apply Nat.floor_le_of_le
    rw [Nat.cast_sub hjn]
    linarith [(div_lt_iff₀ hn').1 hxn]
  have hlow : 1 ≤ weakLadderTail ν (n - j) / weakLadderTail ν n :=
    (one_le_div₀ hw).2 (antitone_weakLadderTail ν (Nat.sub_le _ _))
  have hu := div_le_div_of_nonneg_right (antitone_weakLadderTail ν hkn) hw.le
  rw [abs_of_nonneg (sub_nonneg.mpr hlow)]
  linarith

/-- For `x n = o(n)`, `P(ζ > n) / P(ζ ≥ x n) → 0`, with the denominator encoded by
`survivalTail ν ⌈x n⌉₊`; this is [KortchemskiRichier2020Condensation], Corollary 3.4(ii). -/
theorem cauchy_entrance_ratio_zero
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0)
    {L : ℝ → ℝ} (hLpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hLtail : Tendsto (fun x : ℝ => rightTail ν x / (L x / x)) atTop (𝓝 1))
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (a n)) atTop (𝓝 1))
    {x : ℕ → ℝ} (hx : Tendsto (fun n : ℕ => x n / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => survivalTail ν (n + 1) / survivalTail ν ⌈x n⌉₊)
      atTop (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro ε hε
    exact Eventually.of_forall fun n => hε.trans_le (div_nonneg measureReal_nonneg
      measureReal_nonneg)
  · intro ε hε
    let c := ε / 2
    have hc : 0 < c := half_pos hε
    let k (n : ℕ) := ⌊c * n⌋₊
    have hk : Tendsto (fun n : ℕ => (k n : ℝ) / n) atTop (𝓝 c) :=
      (tendsto_nat_floor_mul_div_atTop hc.le).comp tendsto_natCast_atTop_atTop
    have h := entrance_moving_ratio hν hmean hLpos hLmeas hLsv hLtail ha hc hk
    have hpos : ∀ᶠ n : ℕ in atTop, 0 < survivalTail ν (n + 1) := by
      have h := cauchy_entrance_tail_asymp hν hmean hLpos hLmeas hLsv hLtail ha
      exact eventually_pos_of_mul_tendsto_one (fun _ => measureReal_nonneg)
        (by simpa only [div_eq_mul_inv] using h)
    filter_upwards [h.eventually_lt_const (half_lt_self hε), hx.eventually_lt_const hc,
      eventually_gt_atTop (0 : ℕ), (moving_index_atTop hc hk).eventually hpos]
      with n hn hx' hn0 hp
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hk' : ⌈x n⌉₊ ≤ k n + 1 := Nat.ceil_le.2 <|
      ((div_lt_iff₀ hn').1 hx').le.trans (by
        simpa only [Nat.cast_add, Nat.cast_one, k] using (Nat.lt_floor_add_one (c * n)).le)
    exact (div_le_div_of_nonneg_left measureReal_nonneg hp
      (antitone_survivalTail ν hk')).trans_lt hn

/-- The closed upper step tail at `|b_n|` factors asymptotically as the product of entrance
survival `P(ζ ≥ n)` and first weak-ladder survival `P(T₁ > n)`
([KortchemskiRichier2020Condensation], Corollary 3.4(iii)). -/
theorem cauchy_bigJump_factor_asymp
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0)
    {L : ℝ → ℝ} (hLpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hLtail : Tendsto (fun x : ℝ => rightTail ν x / (L x / x)) atTop (𝓝 1))
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (a n)) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => rightTail ν |truncCentering ν a n| /
      (survivalTail ν n * weakLadderTail ν n)) atTop (𝓝 1) := by
  have hk : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hn)
    rw [Nat.cast_sub hn, Nat.cast_one]
    field_simp [hn']
  have hshift : Tendsto (fun n : ℕ => survivalTail ν n / survivalTail ν (n + 1))
      atTop (𝓝 1) := by
    have h := (entrance_moving_ratio hν hmean hLpos hLmeas hLsv hLtail ha one_pos hk).inv₀
      one_ne_zero
    rw [inv_one] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    rw [inv_div, Nat.sub_add_cancel hn]
  have he := cauchy_entrance_tail_asymp hν hmean hLpos hLmeas hLsv hLtail ha
  have hw := cauchy_firstLadder_tail_asymp hν hmean hLpos hLmeas hLsv hLtail ha
  have ht := hLtail.comp (absCenter_atTop hν hmean ha)
  have hprod := (hshift.mul he).mul hw
  simp only [mul_one] at hprod
  have h := ht.div hprod one_ne_zero
  simp only [div_one, Function.comp_def] at h
  apply h.congr'
  filter_upwards [(absCenter_atTop hν hmean ha).eventually_gt_atTop 0,
    he.eventually_const_lt zero_lt_one, eventually_pos_of_mul_tendsto_one
      (f := weakLadderTail ν) (fun _ => measureReal_nonneg) hw] with n hn hs hW
  have hE : survivalTail ν (n + 1) ≠ 0 := by
    intro hz
    rw [hz, zero_div] at hs
    exact (lt_irrefl (0 : ℝ)) hs
  change rightTail ν (absCenter ν a n) / (L (absCenter ν a n) / absCenter ν a n) /
    ((survivalTail ν n / survivalTail ν (n + 1)) *
      (survivalTail ν (n + 1) / (L (absCenter ν a n) * cauchyLambda ν n / absCenter ν a n)) *
      (weakLadderTail ν n * cauchyLambda ν n)) =
    rightTail ν (absCenter ν a n) / (survivalTail ν n * weakLadderTail ν n)
  have hs' : 0 < survivalTail ν (n + 1) := lt_of_le_of_ne measureReal_nonneg hE.symm
  have hs0 := (hs'.trans_le (antitone_survivalTail ν (Nat.le_succ n))).ne'
  field_simp [hE, hW.ne', hs0, hn.ne', (hLpos _ hn).ne', (cauchyLambda_pos ν n).ne']

end BGW.StableTrees.IndexOne
