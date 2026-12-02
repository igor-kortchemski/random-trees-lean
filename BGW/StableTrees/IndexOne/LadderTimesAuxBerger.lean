/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.StableTrees.IndexOne.LadderTimesAuxCenter
import all BGW.StableTrees.IndexOne.ArmendarizLoulakisAux2
import all BGW.StableTrees.IndexOne.FukNagaev
import all BGW.StableTrees.IndexOne.Tail
import all BGW.Probability.RandomWalk.NegativeDriftHittingTailAux
import all BGW.Probability.RandomWalk.NegativeDriftHittingTail
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# Berger's cumulative-tail estimate at Cauchy centering

The small-maximum event is controlled by the cumulative-tail Fuk–Nagaev inequality.
For the other events, a single increment is separated from the remaining coordinates.
-/

open Filter MeasureTheory Set
open scoped Topology
open BGW.Analysis.RegularVariation BGW.Probability.RandomWalk

namespace BGW.StableTrees.IndexOne.LadderTimesAux

open ArmendarizLoulakisAux2 (tendstoInMeasure_const_of_tendsto)

noncomputable section

variable {ν : Measure ℤ} [IsProbabilityMeasure ν] {a : ℕ → ℝ}

private theorem residual_centered_tail (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0)
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (a n)) atTop (𝓝 1))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => ν).real
      {x | ε * absCenter ν a (n + 1) ≤
        |(∑ i, (x i : ℝ)) - truncCentering ν a (n + 1)|}) atTop (𝓝 0) := by
  let P : Measure (ℕ → ℤ) := Measure.infinitePi fun _ => ν
  let S (n : ℕ) (ω : ℕ → ℤ) := ∑ i : Fin n, (ω i : ℝ)
  let X (n : ℕ) (ω : ℕ → ℤ) := (S n ω - truncCentering ν a n) / a n
  let Z (y : ℝ) := y + (1 - Real.eulerMascheroniConstant)
  let B := absCenter ν a
  have hcast : Measurable (fun z : ℤ => (z : ℝ)) := measurable_of_countable _
  have hS (n : ℕ) : Measurable (S n) :=
    Finset.measurable_fun_sum _ fun i _ => hcast.comp (measurable_pi_apply _)
  have hX (n : ℕ) : Measurable (X n) := ((hS n).sub_const _).div_const _
  have hdist : TendstoInDistribution X atTop Z (fun _ => P) stableLawOne := by
    apply (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      (fun n => (hX n).aemeasurable) (by fun_prop)).2
    intro f
    apply (tendsto_pi_sum_truncCentering ν hν ha f).congr'
    filter_upwards [] with n
    have hm : Measurable (fun (ω : ℕ → ℤ) (i : Fin n) => ω i) :=
      Measurable.of_eval fun i => measurable_pi_apply (i : ℕ)
    rw [← map_infinitePi_prefix ν n]
    exact integral_map hm.aemeasurable (measurable_of_countable _).aestronglyMeasurable
  have hr := a_div_absCenter hν hmean ha
  have hscaled := hdist.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ => p.2 * p.1) (by fun_prop)
    (tendstoInMeasure_const_of_tendsto P hr) (fun _ => aemeasurable_const)
  let Y (n : ℕ) (ω : ℕ → ℤ) := (ω 0 : ℝ) / B n
  have hY (n : ℕ) : Measurable (Y n) := (hcast.comp (measurable_pi_apply 0)).div_const _
  have hYlim : TendstoInMeasure P Y atTop (fun _ => 0) :=
    tendstoInMeasure_of_tendsto_ae (fun n => (hY n).aestronglyMeasurable)
      (ae_of_all _ fun ω => tendsto_const_nhds.div_atTop (absCenter_atTop hν hmean ha))
  have hdiff := hscaled.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ => p.1 - p.2) (by fun_prop) hYlim
    (fun n => (hY n).aemeasurable)
  let W : Set ℝ := {x | ε ≤ |x|}
  have hW : IsClosed W := isClosed_le continuous_const continuous_abs
  have hW0 : (0 : ℝ) ∉ W := by simpa [W] using hε.not_ge
  have hlim := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hdiff.tendsto
    (E := W) (by
      change (Measure.map (fun y => (0 : ℝ) * Z y - 0) stableLawOne) (frontier W) = 0
      simp only [zero_mul, sub_zero, Measure.map_const, measure_univ, one_smul]
      rw [Measure.dirac_apply' _ measurableSet_frontier,
        indicator_of_notMem (fun h => hW0 (hW.frontier_subset h))])
  change Tendsto (fun n => (P.map (fun ω =>
    a n / B n * X n ω - Y n ω)) W) atTop
    (𝓝 ((Measure.map (fun y => (0 : ℝ) * Z y - 0) stableLawOne) W)) at hlim
  simp only [zero_mul, sub_zero, Measure.map_const, measure_univ, one_smul,
    Measure.dirac_apply' _ hW.measurableSet, indicator_of_notMem hW0] at hlim
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (hlim.comp (tendsto_add_atTop_nat 1))
  simp only [ENNReal.toReal_zero, Function.comp_def] at ht
  apply ht.congr'
  filter_upwards [(tendsto_add_atTop_nat 1).eventually
    ((hν.tendsto_scale_atTop ha).eventually_gt_atTop 0),
    (tendsto_add_atTop_nat 1).eventually ((absCenter_atTop hν hmean ha).eventually_gt_atTop 0)]
    with n han hBn
  let rest : (ℕ → ℤ) → Fin n → ℤ := fun ω i => ω ((i : ℕ) + 1)
  have hrest : P.map rest = Measure.pi fun _ : Fin n => ν := by
    dsimp [P, rest]
    rw [Measure.map_infinitePi_infinitePi_of_inj (f := fun i : Fin n => (i : ℕ) + 1)
      (fun i j h => Fin.ext (Nat.add_right_cancel h)), Measure.infinitePi_eq_pi]
  have hmrest : Measurable rest := Measurable.of_eval fun i =>
    measurable_pi_apply ((i : ℕ) + 1)
  have hfun : Measurable (fun ω => a (n + 1) / B (n + 1) * X (n + 1) ω - Y (n + 1) ω) :=
    (measurable_const.mul (hX (n + 1))).sub (hY (n + 1))
  rw [← hrest, measureReal_def, Measure.map_apply hmrest MeasurableSet.of_discrete,
    Measure.map_apply hfun hW.measurableSet]
  apply congrArg (fun s : Set (ℕ → ℤ) => (P s).toReal)
  ext ω
  change ε ≤ |a (n + 1) / B (n + 1) * X (n + 1) ω - Y (n + 1) ω| ↔
    ε * B (n + 1) ≤ |(∑ i : Fin n, (rest ω i : ℝ)) - truncCentering ν a (n + 1)|
  have hsplit : S (n + 1) ω = (ω 0 : ℝ) + ∑ i : Fin n, (rest ω i : ℝ) := by
    simp [S, rest, Fin.sum_univ_succ]
  change 0 < B (n + 1) at hBn
  have he : a (n + 1) / B (n + 1) * X (n + 1) ω - Y (n + 1) ω =
      ((∑ i : Fin n, (rest ω i : ℝ)) - truncCentering ν a (n + 1)) / B (n + 1) := by
    dsimp [X, Y]
    rw [div_mul_div_comm, mul_comm (a (n + 1)), mul_div_mul_right _ _ han.ne',
      ← sub_div, hsplit]
    ring
  rw [he, abs_div, abs_of_pos hBn, le_div_iff₀ hBn]

private theorem mul_rightTail_absCenter (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0)
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (a n)) atTop (𝓝 1))
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (c * absCenter ν a n)) atTop (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro q hq
    exact Eventually.of_forall fun n => hq.trans_le (mul_nonneg (Nat.cast_nonneg n)
      measureReal_nonneg)
  · intro q hq
    let K := 2 / q
    have hK : 0 < K := by dsimp [K]; positivity
    have hbound : 1 / K < q := by dsimp [K]; rw [one_div_div]; linarith
    filter_upwards [(a_div_absCenter hν hmean ha).eventually
        (Iio_mem_nhds (div_pos hc hK)), (absCenter_atTop hν hmean ha).eventually_gt_atTop 0,
      (hν.tendsto_rescaled_tail ha hK).eventually (Iio_mem_nhds hbound)]
      with n hsmall hB htail
    have hcompare : K * a n ≤ c * absCenter ν a n := by
      have h := (div_lt_iff₀ hB).1 hsmall
      rw [div_mul_eq_mul_div] at h
      exact le_of_lt (by simpa only [mul_comm K] using (lt_div_iff₀ hK).1 h)
    exact (mul_le_mul_of_nonneg_left (rightTail_antitone hcompare) (Nat.cast_nonneg n)).trans_lt
      htail

private theorem truncated_endpoint_negligible (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0)
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (a n)) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => ν).real
      {x | 0 ≤ ∑ i, (x i : ℝ) ∧ ∀ i, (x i : ℝ) ≤ absCenter ν a n / 8} /
      ((n : ℝ) * rightTail ν (absCenter ν a n))) atTop (𝓝 0) := by
  let B := absCenter ν a
  let p (n : ℕ) := (n : ℝ) * rightTail ν (B n)
  obtain ⟨c, hc, K, hK, N, hN⟩ := hν.fukNagaev ha
  have hB := absCenter_atTop hν hmean ha
  have hp : Tendsto p atTop (𝓝 0) := by
    simpa only [one_mul] using mul_rightTail_absCenter hν hmean ha one_pos
  have htail := (hν.nonstrictTail_regVary (1 / 8) (by norm_num : (0 : ℝ) < 1 / 8)).comp hB
  norm_num [Real.rpow_neg_one] at htail
  have hlim : Tendsto (fun n : ℕ => Real.exp 8 * (9 / (8 * c)) ^ 4 * p n ^ 3)
      atTop (𝓝 0) := by
    simpa using (hp.pow 3).const_mul (Real.exp 8 * (9 / (8 * c)) ^ 4)
  apply squeeze_zero' (Eventually.of_forall fun n =>
    div_nonneg measureReal_nonneg (mul_nonneg (Nat.cast_nonneg n) measureReal_nonneg)) ?_ hlim
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop (0 : ℕ),
      (a_div_absCenter hν hmean ha).eventually
        (Iio_mem_nhds (lt_min (by norm_num : (0 : ℝ) < 1 / 8) (one_div_pos.mpr hK))),
      hB.eventually_gt_atTop 0, center_calibration_basic hν hmean ha,
      htail.eventually_lt_const (by norm_num : (8 : ℝ) < 9)]
    with n hn hn0 hsmall hbn hneg hT
  change 0 < B n at hbn
  have hna := (div_lt_iff₀ hbn).1 hsmall
  have hy : a n ≤ B n / 8 := by
    exact le_of_lt (by simpa [one_div, div_eq_mul_inv, mul_comm] using
      (lt_of_lt_of_le hna (mul_le_mul_of_nonneg_right (min_le_left _ _) hbn.le)))
  have hk : K * a n ≤ B n := by
    have h := hna.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) hbn.le)
    rw [one_div, inv_mul_eq_div] at h
    exact le_of_lt (by simpa [mul_comm] using (lt_div_iff₀ hK).1 h)
  have hN' := hN n hn n le_rfl (B n) (B n / 8) hk hy (by linarith)
  have ht : 0 < strictTail ν (B n / 8) := hν.tail_pos _
  have hpr : 0 < p n := mul_pos (by exact_mod_cast hn0) (rightTail_pos hν _)
  have hQ : 0 < (n : ℝ) * strictTail ν (B n / 8) :=
    mul_pos (by exact_mod_cast hn0) ht
  have hT' : rightTail ν (B n / 8) ≤ 9 * rightTail ν (B n) := by
    apply le_of_lt ((div_lt_iff₀ (rightTail_pos hν _)).1 ?_)
    change rightTail ν ((1 / 8) * B n) / rightTail ν (B n) < 9 at hT
    rwa [show (1 / 8 : ℝ) * B n = B n / 8 by ring] at hT
  have hLe : (n : ℝ) * strictTail ν (B n / 8) ≤ 9 * p n := by
    rw [mul_left_comm 9]
    apply mul_le_mul_of_nonneg_left
      ((strictTail_le_nonstrictTail ν (B n / 8)).trans hT') (Nat.cast_nonneg _)
  have hratio : B n / (B n / 8) = 8 := by
    rw [div_div_eq_mul_div, mul_comm, mul_div_cancel_right₀ _ hbn.ne']
  have hexp : -(B n / (2 * (B n / 8))) = -(4 : ℝ) := by
    rw [mul_comm 2, ← div_div, hratio]
    norm_num
  have hden : c * B n / ((n : ℝ) * (B n / 8) * strictTail ν (B n / 8)) =
      8 * c / ((n : ℝ) * strictTail ν (B n / 8)) := by
    field_simp [hbn.ne', hQ.ne']
  rw [hratio, hexp, ← strictTail, hden] at hN'
  have hbEq : B n = -(truncCentering ν a n) := abs_of_neg hneg.1
  have he : {x : Fin n → ℤ | B n ≤ ∑ i, (x i : ℝ) - (n : ℝ) * truncMean ν (a n) ∧
      ∀ i, (x i : ℝ) ≤ B n / 8} = {x | 0 ≤ ∑ i, (x i : ℝ) ∧
      ∀ i, (x i : ℝ) ≤ B n / 8} := by
    ext x
    change (_ ∧ _) ↔ (_ ∧ _)
    rw [hbEq, truncCentering]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, h₂⟩
  rw [he] at hN'
  refine (div_le_div_of_nonneg_right hN' hpr.le).trans ?_
  let u := (n : ℝ) * strictTail ν (B n / 8)
  have hu : 0 < 8 * c / u := div_pos (by positivity) hQ
  have hb : 0 ≤ 1 + 8 * c / u := add_nonneg zero_le_one hu.le
  have hinv : (1 + 8 * c / u)⁻¹ ≤ 9 / (8 * c) * p n := calc
    _ ≤ (8 * c / u)⁻¹ := inv_anti₀ hu (by linarith)
    _ = u / (8 * c) := inv_div _ _
    _ ≤ _ := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hLe (by positivity)
  change Real.exp 8 * (1 + 8 * c / u) ^ (-(4 : ℝ)) / p n ≤ _
  rw [Real.rpow_neg hb, Real.rpow_ofNat, ← inv_pow]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (inv_nonneg.mpr hb) hinv 4) (Real.exp_pos _).le) hpr.le).trans_eq ?_
  field_simp [hpr.ne']

theorem berger_sumTail (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0)
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (a n)) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => sumTail ν n / ((n : ℝ) * rightTail ν (absCenter ν a n)))
      atTop (𝓝 1) := by
  let B (n : ℕ) := absCenter ν a (n + 1)
  let P (n : ℕ) := Measure.pi fun _ : Fin n => ν
  let f (n : ℕ) := sumTail ν (n + 1) / (((n + 1 : ℕ) : ℝ) * rightTail ν (B n))
  suffices hf : Tendsto f atTop (𝓝 1) by
    apply (hf.comp (tendsto_sub_atTop_nat 1)).congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    simp only [f, B, Function.comp_def, Nat.sub_add_cancel hn]
  have hB := (absCenter_atTop hν hmean ha).comp (tendsto_add_atTop_nat 1)
  have hT (c : ℝ) (hc : 0 < c) :
      Tendsto (fun n : ℕ => rightTail ν (c * B n) / rightTail ν (B n)) atTop (𝓝 c⁻¹) := by
    simpa only [B, rightTail, Real.rpow_neg_one, Function.comp_def] using
      (hν.nonstrictTail_regVary c hc).comp hB
  have hden (n : ℕ) : 0 < ((n + 1 : ℕ) : ℝ) * rightTail ν (B n) :=
    mul_pos (by positivity) (rightTail_pos hν _)
  have hresUpper (c : ℝ) (hc : c < 1) :
      Tendsto (fun n : ℕ => (P n).real {x | -(c * B n) ≤ ∑ i, (x i : ℝ)})
        atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
      (residual_centered_tail hν hmean ha (ε := 1 - c) (by linarith))
    filter_upwards [(tendsto_add_atTop_nat 1).eventually
      (center_calibration_basic hν hmean ha)] with n hn
    apply measureReal_mono _ (measure_ne_top _ _)
    intro x hx
    change -(c * B n) ≤ ∑ i, (x i : ℝ) at hx
    have he : B n = -truncCentering ν a (n + 1) := abs_of_neg hn.1
    change (1 - c) * B n ≤ |(∑ i, (x i : ℝ)) - truncCentering ν a (n + 1)|
    exact le_trans (by linarith)
      (le_abs_self _)
  have hresLower (c : ℝ) (hc : 1 < c) :
      Tendsto (fun n : ℕ => (P n).real {x | -(c * B n) ≤ ∑ i, (x i : ℝ) ∧
        ∀ i, (x i : ℝ) < c * B n}) atTop (𝓝 1) := by
    let A (n : ℕ) : Set (Fin n → ℤ) := {x | ∑ i, (x i : ℝ) < -(c * B n)}
    let D (n : ℕ) : Set (Fin n → ℤ) := ⋃ i : Fin n, {x | c * B n ≤ (x i : ℝ)}
    have hA : Tendsto (fun n : ℕ => (P n).real (A n)) atTop (𝓝 0) := by
      apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
        (residual_centered_tail hν hmean ha (ε := c - 1) (by linarith))
      filter_upwards [(tendsto_add_atTop_nat 1).eventually
        (center_calibration_basic hν hmean ha)] with n hn
      apply measureReal_mono _ (measure_ne_top _ _)
      intro x hx
      change ∑ i, (x i : ℝ) < -(c * B n) at hx
      have he : B n = -truncCentering ν a (n + 1) := abs_of_neg hn.1
      change (c - 1) * B n ≤ |(∑ i, (x i : ℝ)) - truncCentering ν a (n + 1)|
      exact le_trans (by linarith) (neg_le_abs _)
    have hD : Tendsto (fun n : ℕ => (P n).real (D n)) atTop (𝓝 0) := by
      apply squeeze_zero (fun _ => measureReal_nonneg) ?_
        ((mul_rightTail_absCenter hν hmean ha (zero_lt_one.trans hc)).comp
          (tendsto_add_atTop_nat 1))
      intro n
      calc
        _ ≤ ∑ _ : Fin n, rightTail ν (c * B n) := by
          refine (measureReal_iUnion_fintype_le _).trans_eq ?_
          exact Finset.sum_congr rfl fun i _ => measureReal_pi_eval_tail ν i _
        _ ≤ _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast n.le_succ) measureReal_nonneg
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hA.add hD)
    simp only [add_zero, sub_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds ?_
      (fun _ => measureReal_le_one)
    intro n
    dsimp only
    have he : (A n ∪ D n)ᶜ = {x | -(c * B n) ≤ ∑ i, (x i : ℝ) ∧
        ∀ i, (x i : ℝ) < c * B n} := by ext x; simp [A, D]
    rw [← he, measureReal_compl MeasurableSet.of_discrete, probReal_univ]
    exact sub_le_sub_left (measureReal_union_le _ _) _
  have hnear : Tendsto (fun c : ℝ => c⁻¹) (𝓝 1) (𝓝 1) := by
    simpa using (continuousAt_inv₀ one_ne_zero : ContinuousAt (fun c : ℝ => c⁻¹) 1).tendsto
  rw [tendsto_order]
  constructor
  · intro r hr
    obtain ⟨l, u, hlu, hsub⟩ := (hnear.eventually_const_lt hr).exists_Ioo_subset
    obtain ⟨c, hc, hcu⟩ := exists_between hlu.2
    have hr' : r < c⁻¹ := hsub ⟨hlu.1.trans hc, hcu⟩
    have h := (hT c (zero_lt_one.trans hc)).mul (hresLower c hc)
    rw [mul_one] at h
    filter_upwards [h.eventually_const_lt hr'] with n hn
    refine hn.trans_le ?_
    have hL := div_le_div_of_nonneg_right (mul_residual_le_intWalk_nonneg ν n (c * B n))
      (hden n).le
    rwa [mul_div_mul_left _ _ (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0),
      mul_div_right_comm] at hL
  · intro r hr
    obtain ⟨l, u, hlu, hsub⟩ := (hnear.eventually_lt_const hr).exists_Ioo_subset
    obtain ⟨c, hcl, hc⟩ := exists_between (max_lt hlu.1 (by norm_num : (1 / 8 : ℝ) < 1))
    have hc8 : (1 / 8 : ℝ) < c := (le_max_right _ _).trans_lt hcl
    have hc0 := (by norm_num : (0 : ℝ) < 1 / 8).trans hc8
    have hr' : c⁻¹ < r := hsub ⟨(le_max_left _ _).trans_lt hcl, hc.trans hlu.2⟩
    have htr := (truncated_endpoint_negligible hν hmean ha).comp (tendsto_add_atTop_nat 1)
    have h := htr.add ((hT c hc0).add
      ((hT (1 / 8) (by norm_num)).mul (hresUpper c hc)))
    simp only [mul_zero, add_zero, zero_add] at h
    filter_upwards [h.eventually_lt_const hr'] with n hn
    refine lt_of_le_of_lt ?_ hn
    have he : (1 / 8 : ℝ) * B n = B n / 8 := by ring
    have hU := div_le_div_of_nonneg_right (intWalk_nonneg_le_truncated_add ν n
      (B n / 8) (c * B n) ((1 / 8 : ℝ) * B n) he.le) (hden n).le
    rwa [add_div, mul_div_mul_left _ _ (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0),
      add_div, mul_div_right_comm] at hU

end

end BGW.StableTrees.IndexOne.LadderTimesAux
