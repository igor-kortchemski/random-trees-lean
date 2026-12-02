/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.StableTrees.IndexOne.ArmendarizLoulakis
import all BGW.StableTrees.IndexOne.FukNagaev
import all BGW.StableTrees.IndexOne.Tail
import BGW.Probability.RandomWalk.NegativeDriftHittingTail
import BGW.Analysis.RegularVariation.GeneratingTauberianAbelianAux

/-!
# Tail and centering estimates for the Cauchy ladder times
-/

open Filter MeasureTheory Set
open scoped Topology
open BGW.Analysis.RegularVariation BGW.Analysis.RegularVariation.SlowVariation
open BGW.Probability.RandomWalk

namespace BGW.StableTrees.IndexOne.LadderTimesAux

open ArmendarizLoulakisAux
open BGW.Analysis.RegularVariation.WienerHopfTauberian (tendsto_slow_ratio)

noncomputable section

variable {ν : Measure ℤ} [IsProbabilityMeasure ν]

theorem rightTail_pos (hν : IsIndexOneStepLaw ν) (x : ℝ) : 0 < rightTail ν x :=
  hν.nonstrict_tail_pos x

theorem rightTail_antitone : Antitone (rightTail ν) := by
  intro x y hxy
  exact measureReal_mono (fun _ hz => hxy.trans hz) (measure_ne_top ν _)

def upperMean (ν : Measure ℤ) (x : ℝ) : ℝ :=
  ∫ z in {z : ℤ | max 0 x < (z : ℝ)}, (z : ℝ) ∂ν

theorem upperMean_pos (hν : IsIndexOneStepLaw ν) (x : ℝ) : 0 < upperMean ν x := by
  have h := integral_mono_ae (μ := ν.restrict {z : ℤ | max 0 x < (z : ℝ)})
    (integrable_const (1 : ℝ))
    (hν.integrable.integrableOn (s := {z : ℤ | max 0 x < (z : ℝ)}))
  have hle : ∀ᵐ z : ℤ ∂ν.restrict {z : ℤ | max 0 x < (z : ℝ)},
      (1 : ℝ) ≤ (z : ℝ) := by
    apply (ae_restrict_iff' MeasurableSet.of_discrete).2
    filter_upwards [] with z hz
    have h0 : (0 : ℝ) < (z : ℝ) := (le_max_left _ _).trans_lt hz
    have hz' : (0 : ℤ) < z := by exact_mod_cast h0
    exact_mod_cast (show (1 : ℤ) ≤ z by omega)
  have htail : 0 < ν.real {z : ℤ | max 0 x < (z : ℝ)} := hν.tail_pos _
  exact htail.trans_le (by simpa [upperMean, measureReal_restrict_apply_univ] using h hle)

omit [IsProbabilityMeasure ν] in
theorem upperMean_antitone (hν : IsIndexOneStepLaw ν) : Antitone (upperMean ν) := by
  intro x y hxy
  apply setIntegral_mono_set hν.integrable.integrableOn
  · exact (ae_restrict_iff' MeasurableSet.of_discrete).2
      (Eventually.of_forall fun _ hz => (le_max_left _ _).trans hz.le)
  · exact Eventually.of_forall fun _ hz => (max_le_max_left 0 hxy).trans_lt hz

omit [IsProbabilityMeasure ν] in
theorem truncMean_eq_neg_upperMean (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0) {x : ℝ} (hx : 1 ≤ x) :
    truncMean ν x = -upperMean ν x := by
  rw [truncMean_eq_oneSided hν hx, upperMean, max_eq_right (zero_le_one.trans hx)]
  have h := integral_add_compl (s := {z : ℤ | x < (z : ℝ)})
    MeasurableSet.of_discrete hν.integrable
  rw [hmean, ← integral_indicator MeasurableSet.of_discrete.compl] at h
  have he : ({z : ℤ | x < (z : ℝ)}ᶜ).indicator (fun z => (z : ℝ)) =
      fun z : ℤ => if (z : ℝ) ≤ x then (z : ℝ) else 0 := by
    ext z
    simp [Set.indicator_apply, not_lt]
  rw [he] at h
  linarith

private theorem layer_sum (r : ℕ) (z : ℤ) :
    HasSum (fun j : ℕ => if (r : ℤ) + j + 1 ≤ z then (1 : ℝ) else 0)
      (max ((z : ℝ) - r) 0) := by
  let m := (z - (r : ℤ)).toNat
  have hm : (m : ℝ) = max ((z : ℝ) - r) 0 := by
    by_cases hz : (r : ℤ) ≤ z
    · have he := Int.toNat_of_nonneg (sub_nonneg.mpr hz)
      have he' : (m : ℝ) = (z : ℝ) - r := by exact_mod_cast he
      rw [he', max_eq_left]
      exact sub_nonneg.mpr (by exact_mod_cast hz)
    · have hm0 : m = 0 := Int.toNat_eq_zero.mpr (by omega)
      rw [hm0, Nat.cast_zero, max_eq_right]
      exact sub_nonpos.mpr (by exact_mod_cast (le_of_not_ge hz))
  rw [← hm]
  have he (j : ℕ) : (r : ℤ) + j + 1 ≤ z ↔ j ∈ Finset.range m := by
    simp only [Finset.mem_range, m]
    omega
  simp_rw [he]
  let f (j : ℕ) : ℝ := if j ∈ Finset.range m then 1 else 0
  have hs : HasSum f (∑ j ∈ Finset.range m, f j) :=
    hasSum_sum_of_ne_finset_zero (fun j hj => ite_eq_right hj)
  have he' : (∑ j ∈ Finset.range m, f j) = (m : ℝ) := by
    calc
      _ = ∑ _ ∈ Finset.range m, (1 : ℝ) :=
        Finset.sum_congr rfl (fun j hj => ite_eq_left hj)
      _ = _ := by simp
  exact he' ▸ hs

omit [IsProbabilityMeasure ν] in
private theorem integrable_positivePart (hν : IsIndexOneStepLaw ν) (r : ℕ) :
    Integrable (fun z : ℤ => max ((z : ℝ) - r) 0) ν := by
  apply hν.integrable.norm.mono' (measurable_of_countable _).aestronglyMeasurable
  filter_upwards [] with z
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
  exact max_le ((sub_le_self _ (Nat.cast_nonneg r)).trans (le_abs_self _)) (abs_nonneg _)

omit [IsProbabilityMeasure ν] in
private theorem hasSum_closedTail (hν : IsIndexOneStepLaw ν) (r : ℕ) :
    HasSum (fun j : ℕ => rightTail ν ((r + j + 1 : ℕ) : ℝ))
      (∫ z, max ((z : ℝ) - r) 0 ∂ν) := by
  let F (j : ℕ) (z : ℤ) : ℝ := if (r : ℤ) + j + 1 ≤ z then 1 else 0
  have hsum : ∀ z, HasSum (fun j => F j z) (max ((z : ℝ) - r) 0) := layer_sum r
  have hI : Integrable (fun z : ℤ => ∑' j, F j z) ν := by
    exact (integrable_positivePart hν r).congr (ae_of_all _ fun z => (hsum z).tsum_eq.symm)
  have h := hasSum_integral_of_dominated_convergence F
    (fun _ => (measurable_of_countable _).aestronglyMeasurable)
    (fun j => ae_of_all _ fun z => by dsimp [F]; split_ifs <;> norm_num)
    (ae_of_all _ fun z => (hsum z).summable) hI (ae_of_all _ hsum)
  convert h using 1
  ext j
  unfold rightTail
  rw [← integral_indicator_one MeasurableSet.of_discrete]
  apply integral_congr_ae
  filter_upwards [] with z
  simp only [F, indicator_apply, mem_ofPred_eq, Pi.one_apply]
  norm_cast

omit [IsProbabilityMeasure ν] in
theorem summable_closedTail (hν : IsIndexOneStepLaw ν) :
    Summable (fun k : ℕ => rightTail ν k) := by
  apply (summable_nat_add_iff 1).1
  simpa only [zero_add, Nat.cast_add, Nat.cast_one] using (hasSum_closedTail hν 0).summable

omit [IsProbabilityMeasure ν] in
theorem integratedTail_summable (hν : IsIndexOneStepLaw ν)
    {L : ℝ → ℝ} (hLpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLtail : Tendsto (fun x : ℝ => rightTail ν x / (L x / x)) atTop (𝓝 1)) :
    Summable (fun k : ℕ => L k / (k : ℝ)) := by
  have h := (hLtail.comp tendsto_natCast_atTop_atTop).eventually
    (Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.and (eventually_gt_atTop (0 : ℕ)))
  apply (summable_nat_add_iff N).1
  apply Summable.of_nonneg_of_le (f := fun k => 2 * rightTail ν ((k + N : ℕ) : ℝ))
  · intro k
    have hk : (0 : ℝ) < ((k + N : ℕ) : ℝ) := by
      exact_mod_cast (hN (k + N) (Nat.le_add_left _ _)).2
    exact div_nonneg (hLpos _ hk).le hk.le
  · intro k
    obtain ⟨hk, hpos⟩ := hN (k + N) (Nat.le_add_left _ _)
    have hp : (0 : ℝ) < ((k + N : ℕ) : ℝ) := by exact_mod_cast hpos
    have hq := (lt_div_iff₀ (div_pos (hLpos _ hp) hp)).1 hk
    linarith
  · exact ((summable_nat_add_iff N).2 (summable_closedTail hν)).mul_left 2

private theorem upperMean_natFloor (hν : IsIndexOneStepLaw ν) {x : ℝ} (hx : 0 ≤ x) :
    upperMean ν x = (⌊x⌋₊ : ℝ) * rightTail ν ((⌊x⌋₊ : ℝ) + 1) +
      natTail (fun k : ℕ => rightTail ν k) (⌊x⌋₊ + 1) := by
  let r : ℕ := ⌊x⌋₊
  have htail : {z : ℤ | x < (z : ℝ)} = {z : ℤ | (r : ℝ) + 1 ≤ (z : ℝ)} := by
    ext z
    simp only [mem_ofPred_eq]
    rw [← Int.floor_lt, ← Int.natCast_floor_eq_floor hx]
    exact ⟨fun h => by exact_mod_cast (show (r : ℤ) + 1 ≤ z by omega),
      fun h => by exact_mod_cast h⟩
  have hsum : natTail (fun k : ℕ => rightTail ν k) (r + 1) =
      ∫ z, max ((z : ℝ) - r) 0 ∂ν := by
    simpa only [natTail, add_right_comm r] using (hasSum_closedTail hν r).tsum_eq
  rw [upperMean, max_eq_right hx, htail, hsum, ← integral_indicator MeasurableSet.of_discrete]
  have hi (z : ℤ) :
      ({z : ℤ | (r : ℝ) + 1 ≤ (z : ℝ)}).indicator (fun z => (z : ℝ)) z =
        (r : ℝ) * ({z : ℤ | (r : ℝ) + 1 ≤ (z : ℝ)}).indicator 1 z +
          max ((z : ℝ) - r) 0 := by
    have hcut : (r : ℝ) + 1 ≤ (z : ℝ) ↔ (r : ℤ) + 1 ≤ z := by exact_mod_cast Iff.rfl
    by_cases hz : (r : ℤ) + 1 ≤ z
    · have hle : (r : ℝ) ≤ (z : ℝ) := by exact_mod_cast (show (r : ℤ) ≤ z by omega)
      simp only [indicator_apply, mem_ofPred_eq, hcut.mpr hz, ite_true, Pi.one_apply, mul_one,
        max_eq_left (sub_nonneg.mpr hle)]
      ring
    · have hle : (z : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show z ≤ (r : ℤ) by omega)
      simp only [indicator_apply, mem_ofPred_eq, hcut.not.mpr hz, ite_false, mul_zero, zero_add,
        max_eq_right (sub_nonpos.mpr hle)]
  simp_rw [hi]
  rw [integral_add, integral_const_mul, integral_indicator_one MeasurableSet.of_discrete]
  · rfl
  · exact ((integrable_const (1 : ℝ)).indicator MeasurableSet.of_discrete).const_mul _
  · exact integrable_positivePart hν r

theorem integratedTail_eq_natTail (L : ℝ → ℝ) (x : ℝ) :
    indexOneIntegratedTail L x = natTail (fun k : ℕ => L k / (k : ℝ)) ⌊x⌋₊ := by
  simp only [indexOneIntegratedTail, natTail, Nat.cast_add]

theorem upperMean_div_integratedTail (hν : IsIndexOneStepLaw ν)
    {L : ℝ → ℝ} (hLpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hLtail : Tendsto (fun x : ℝ => rightTail ν x / (L x / x)) atTop (𝓝 1)) :
    Tendsto (fun x : ℝ => upperMean ν x / indexOneIntegratedTail L x) atTop (𝓝 1) := by
  let q (k : ℕ) := L k / (k : ℝ)
  let T (k : ℕ) := rightTail ν k
  have hq := integratedTail_summable hν hLpos hLtail
  have hT := summable_closedTail hν
  have hqpos : ∀ᶠ k : ℕ in atTop, 0 < q k := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    exact div_pos (hLpos _ hk') hk'
  have hcal := tendsto_natTail_div_natTail hT hq (hLtail.comp tendsto_natCast_atTop_atTop)
    hqpos (fun r => by simpa only [integratedTail_eq_natTail, Nat.floor_natCast, q] using
      integratedTail_pos hLpos hq (r : ℝ))
  have hsmall := tendsto_local_div_integratedTail hLpos hLmeas hLsv hq
  have herr : Tendsto (fun r : ℕ => r * T r / natTail q r) atTop (𝓝 0) := by
    have h := (hLtail.comp tendsto_natCast_atTop_atTop).mul hsmall
    simp only [one_mul, Function.comp_def] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with r hr
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    dsimp [T, q]
    field_simp [(hLpos _ hr').ne', hr'.ne']
  have hterm : Tendsto (fun r : ℕ => T r / natTail q r) atTop (𝓝 0) := by
    apply (herr.div_atTop tendsto_natCast_atTop_atTop).congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with r hr
    have : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    field_simp
  have herr' : Tendsto (fun r : ℕ => (r : ℝ) * T (r + 1) / natTail q r) atTop (𝓝 0) := by
    have hi (r : ℕ) : 0 < natTail q r := by
      simpa only [integratedTail_eq_natTail, Nat.floor_natCast, q] using
        integratedTail_pos hLpos hq (r : ℝ)
    refine squeeze_zero (fun r => div_nonneg (mul_nonneg (Nat.cast_nonneg r)
      measureReal_nonneg) (hi r).le) (fun r => ?_) herr
    apply div_le_div_of_nonneg_right _ (hi r).le
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg r)
    exact rightTail_antitone (ν := ν) (by exact_mod_cast Nat.le_succ r : (r : ℝ) ≤ ↑(r + 1))
  have h := (hcal.sub hterm).add herr'
  simp only [sub_zero, add_zero] at h
  apply (h.comp tendsto_nat_floor_atTop).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [upperMean_natFloor hν hx, integratedTail_eq_natTail]
  change (natTail T ⌊x⌋₊ / natTail q ⌊x⌋₊ - T ⌊x⌋₊ / natTail q ⌊x⌋₊) +
    (⌊x⌋₊ : ℝ) * T (⌊x⌋₊ + 1) / natTail q ⌊x⌋₊ = _
  rw [natTail_eq_head_add hT ⌊x⌋₊]
  simp only [T, q, Nat.cast_add, Nat.cast_one]
  ring


omit [IsProbabilityMeasure ν] in
theorem local_div_integratedTail (hν : IsIndexOneStepLaw ν)
    {L : ℝ → ℝ} (hLpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hLtail : Tendsto (fun x : ℝ => rightTail ν x / (L x / x)) atTop (𝓝 1)) :
    Tendsto (fun x : ℝ => L x / indexOneIntegratedTail L x) atTop (𝓝 0) := by
  have hsum := integratedTail_summable hν hLpos hLtail
  have hL := tendsto_slow_ratio hLmeas (fun x hx => (hLpos x hx).le) hLsv one_pos
    (tendsto_nat_floor_div_atTop (R := ℝ))
  have h := ((tendsto_local_div_integratedTail hLpos hLmeas hLsv hsum).comp
    tendsto_nat_floor_atTop).div hL one_ne_zero
  simp only [div_one, Function.comp_def] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hf : (0 : ℝ) < (⌊x⌋₊ : ℕ) := by
    have hf' : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa only [Nat.cast_one] using hx)
    exact_mod_cast (show 0 < ⌊x⌋₊ by omega)
  rw [integratedTail_eq_natTail]
  change (L (⌊x⌋₊ : ℕ) / natTail (fun k : ℕ => L k / (k : ℝ)) ⌊x⌋₊) /
    (L (⌊x⌋₊ : ℕ) / L x) = _
  field_simp [(hLpos _ hx0).ne', (hLpos _ hf).ne']

theorem scaled_strict_div_upperMean (hν : IsIndexOneStepLaw ν)
    {L : ℝ → ℝ} (hLpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hLtail : Tendsto (fun x : ℝ => rightTail ν x / (L x / x)) atTop (𝓝 1)) :
    Tendsto (fun x : ℝ => scaledStrictTail ν x / upperMean ν x) atTop (𝓝 0) := by
  have hJ := local_div_integratedTail hν hLpos hLmeas hLsv hLtail
  have hM := upperMean_div_integratedTail hν hLpos hLmeas hLsv hLtail
  have hT := hLtail.mul hν.strict_div_nonstrict_tendsto_one
  have h := (hT.mul hJ).div hM one_ne_zero
  simp only [mul_one, one_mul, div_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hI := integratedTail_pos hLpos (integratedTail_summable hν hLpos hLtail) x
  simp only [Pi.div_apply, scaledStrictTail, strictTail]
  rw [← rightTail]
  field_simp [hx.ne', (hLpos _ hx).ne', (rightTail_pos hν x).ne',
    (upperMean_pos hν x).ne', hI.ne']

def absCenter (ν : Measure ℤ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  |truncCentering ν a n|

theorem center_calibration_basic (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0)
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (a n)) atTop (𝓝 1)) :
    ∀ᶠ n : ℕ in atTop, truncCentering ν a n < 0 ∧
      absCenter ν a n = (n : ℝ) * upperMean ν (a n) := by
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    (hν.tendsto_scale_atTop ha).eventually_ge_atTop 1] with n hn han
  have hb := truncMean_eq_neg_upperMean hν hmean han
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) * upperMean ν (a n) := mul_pos hn' (upperMean_pos hν _)
  have he : truncCentering ν a n = -((n : ℝ) * upperMean ν (a n)) := by
    simp [truncCentering, hb]
  exact ⟨by linarith, by rw [absCenter, he, abs_neg, abs_of_pos hp]⟩

theorem a_div_absCenter (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0)
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (a n)) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => a n / absCenter ν a n) atTop (𝓝 0) := by
  have haTop := hν.tendsto_scale_atTop ha
  have htail : Tendsto (fun x : ℝ =>
      rightTail ν x / (scaledStrictTail ν x / x)) atTop (𝓝 1) := by
    apply hν.nonstrict_div_strict_tendsto_one.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [scaledStrictTail, mul_div_cancel_left₀ _ hx.ne']
    rfl
  have hratio := scaled_strict_div_upperMean hν (fun _ hx => scaledStrictTail_pos hν hx)
    (scaledStrictTail_measurable ν) hν.scaledTail_slowlyVarying htail
  have hstrict := hν.tendsto_rescaled_strictTail ha one_pos
  simp only [one_mul, div_one] at hstrict
  have h := (hratio.comp haTop).div hstrict one_ne_zero
  simp only [zero_div, Function.comp_def] at h
  apply h.congr'
  filter_upwards [center_calibration_basic hν hmean ha, eventually_gt_atTop (0 : ℕ)]
    with n hn hn0
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
  rw [hn.2]
  dsimp [scaledStrictTail, strictTail]
  field_simp [hn', (hν.tail_pos (a n)).ne', (upperMean_pos hν _).ne']

theorem absCenter_atTop (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0)
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (a n)) atTop (𝓝 1)) :
    Tendsto (absCenter ν a) atTop atTop := by
  rw [tendsto_atTop]
  intro R
  filter_upwards [(hν.tendsto_scale_atTop ha).eventually_ge_atTop R,
    (a_div_absCenter hν hmean ha).eventually (Iio_mem_nhds zero_lt_one),
    center_calibration_basic hν hmean ha] with n hR hsmall hn
  have hb : 0 < absCenter ν a n := abs_pos.2 hn.1.ne
  exact hR.trans ((div_lt_one hb).1 hsmall).le

theorem upperMean_at_absCenter (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0)
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (a n)) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => upperMean ν (absCenter ν a n) / upperMean ν (a n))
      atTop (𝓝 1) := by
  obtain ⟨C, A, hC, hA, hAnn⟩ := hν.truncMean_sub_le_annular
  have haTop := hν.tendsto_scale_atTop ha
  have hB := absCenter_atTop hν hmean ha
  have hstrict := hν.tendsto_rescaled_strictTail ha one_pos
  simp only [one_mul, div_one] at hstrict
  have hsmall := (a_div_absCenter hν hmean ha).sqrt
  have hlim := ((hstrict.mul hsmall).const_mul C)
  simp only [Real.sqrt_zero, mul_zero] at hlim
  have hev := (haTop.eventually_ge_atTop A).and
    ((a_div_absCenter hν hmean ha).eventually (Iio_mem_nhds zero_lt_one))
  have hdiff : Tendsto (fun n : ℕ => (upperMean ν (a n) - upperMean ν (absCenter ν a n)) /
      upperMean ν (a n)) atTop (𝓝 0) := by
    apply squeeze_zero' ?_ ?_ hlim
    · filter_upwards [hev, center_calibration_basic hν hmean ha] with n hn hcal
      have hab := ((div_lt_one (abs_pos.2 hcal.1.ne)).1 hn.2).le
      exact div_nonneg (sub_nonneg.mpr (upperMean_antitone hν hab)) (upperMean_pos hν _).le
    · filter_upwards [hev, hB.eventually_gt_atTop 0, center_calibration_basic hν hmean ha]
        with n hn hbn hcal
      have ha1 := hA.trans hn.1
      have hab := (div_lt_one hbn).1 hn.2 |>.le
      have h := hAnn (a n) (absCenter ν a n) hn.1 hab
      rw [truncMean_eq_neg_upperMean hν hmean ha1,
        truncMean_eq_neg_upperMean hν hmean (ha1.trans hab)] at h
      have h' := div_le_div_of_nonneg_right h (upperMean_pos hν (a n)).le
      rw [neg_sub_neg] at h'
      refine h'.trans_eq ?_
      have hs : Real.sqrt (absCenter ν a n / a n) * (a n / absCenter ν a n) =
          Real.sqrt (a n / absCenter ν a n) := by
        rw [show absCenter ν a n / a n = (a n / absCenter ν a n)⁻¹ by rw [inv_div],
          Real.sqrt_inv]
        rw [mul_comm, ← div_eq_mul_inv, Real.div_sqrt]
      change C * (a n * strictTail ν (a n)) * Real.sqrt (absCenter ν a n / a n) /
        upperMean ν (a n) =
        C * ((n : ℝ) * strictTail ν (a n) * Real.sqrt (a n / absCenter ν a n))
      rw [← hs, hcal.2]
      have hn0 : (n : ℝ) ≠ 0 := by
        intro he
        apply hbn.ne'
        simpa only [he, zero_mul] using hcal.2
      field_simp [hn0, (upperMean_pos hν (a n)).ne']
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hdiff
  rw [sub_zero] at h
  apply h.congr'
  exact Eventually.of_forall fun n => by
    field_simp [(upperMean_pos hν (a n)).ne']
    ring

end

end BGW.StableTrees.IndexOne.LadderTimesAux
