/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.StableTrees.Survival
import BGW.LocallyFinite.SurvivalBridges
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Iterated generating function time change

Private reciprocal-defect estimates for trajectories started inside the unit interval.
-/

noncomputable section

open Filter MeasureTheory
open BGW BGW.LocallyFinite BGW.StableTrees BGW.StableTrees.Survival
open scoped ENNReal Topology BigOperators

namespace BGW.Spine.SurvivedGenerationTailTime

private def step (μ : PMF ℕ) (x : ℝ) : ℝ := 1 - realGF μ (1 - x)

private theorem step_eq (μ : PMF ℕ) (x : ℝ) : step μ x = x - offspringDefect μ x := by
  unfold step offspringDefect
  ring

private theorem iterate_pgf_mem (μ : PMF ℕ) {s : ℝ≥0∞} (hs : s ≤ 1) (i : ℕ) :
    (offspringGF μ.toMeasure)^[i] s ≤ 1 := by
  induction i with
  | zero => exact hs
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (offspringGF_mono _ ih).trans_eq (offspringGF_one _)

private theorem iterate_step_eq (μ : PMF ℕ) {x : ℝ} (hx : x ∈ Set.Icc 0 1) (i : ℕ) :
    (step μ)^[i] x = 1 - ((offspringGF μ.toMeasure)^[i] (ENNReal.ofReal (1 - x))).toReal := by
  have hs : ENNReal.ofReal (1 - x) ≤ 1 := by
    simpa using ENNReal.ofReal_le_ofReal (show 1 - x ≤ 1 by linarith [hx.1])
  induction i with
  | zero => simp [ENNReal.toReal_ofReal (sub_nonneg.mpr hx.2)]
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, step, sub_sub_cancel,
      realGF_eq_pgfReal _ ENNReal.toReal_nonneg, pgfReal,
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (iterate_pgf_mem μ hs i))]

private theorem step_pos {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1) {x : ℝ}
    (hx : x ∈ Set.Ioc 0 1) : 0 < step μ x := by
  obtain ⟨k, hk, hμk⟩ := hc.exists_two_le_ne_zero hne
  have hs : Summable (fun k : ℕ => (μ k).toReal) :=
    ENNReal.summable_toReal (PMF.tsum_coe_ne_top μ)
  have hsum : (∑' k : ℕ, (μ k).toReal) = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun k => μ.apply_ne_top k), PMF.tsum_coe]
    simp
  apply sub_pos.mpr
  rw [← hsum]
  exact Summable.tsum_lt_tsum_of_nonneg (i := k)
    (fun j => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (by linarith [hx.2]) j))
    (fun j => mul_le_of_le_one_right ENNReal.toReal_nonneg
      (pow_le_one₀ (by linarith [hx.2]) (by linarith [hx.1])))
    (mul_lt_of_lt_one_right (ENNReal.toReal_pos hμk (μ.apply_ne_top k))
      (pow_lt_one₀ (by linarith [hx.2]) (by linarith [hx.1]) (by omega))) hs

private theorem iterate_step_pos_le {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    {x : ℝ} (hx : x ∈ Set.Ioc 0 1) (i : ℕ) :
    0 < (step μ)^[i] x ∧ (step μ)^[i] x ≤ x := by
  induction i with
  | zero => exact ⟨hx.1, le_rfl⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have hmem : (step μ)^[i] x ∈ Set.Ioc 0 1 := ⟨ih.1, ih.2.trans hx.2⟩
    refine ⟨step_pos hc hne hmem, ?_⟩
    rw [step_eq]
    exact (sub_le_self _ (offspringDefect_nonneg hc hmem.1.le hmem.2)).trans ih.2

private theorem time_step_bounds {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    {x : ℝ} (hx : x ∈ Set.Ioc 0 1) :
    1 ≤ survivalTime μ (step μ x) - survivalTime μ x ∧
      survivalTime μ (step μ x) - survivalTime μ x ≤
        offspringDefect μ x / offspringDefect μ (step μ x) := by
  have ha := step_pos hc hne hx
  have hxb := offspringDefect_pos hc hne hx.1 hx.2
  have hab : step μ x ≤ x := by
    rw [step_eq]
    exact sub_le_self _ hxb.le
  have hi := intervalIntegrable_inv_offspringDefect hc hne ha hab hx.2
  have hj := intervalIntegrable_inv_offspringDefect hc hne hx.1 hx.2 le_rfl
  have heq : survivalTime μ (step μ x) - survivalTime μ x =
      ∫ u in step μ x..x, (offspringDefect μ u)⁻¹ := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals hi hj
    unfold survivalTime
    linarith
  have hsub : x - step μ x = offspringDefect μ x := by rw [step_eq]; ring
  rw [heq]
  constructor
  · have hl := intervalIntegral.integral_mono_on hab intervalIntegrable_const hi
      (show ∀ z ∈ Set.Icc (step μ x) x, (offspringDefect μ x)⁻¹ ≤
        (offspringDefect μ z)⁻¹ from by
        intro z hz
        exact inv_anti₀ (offspringDefect_pos hc hne (ha.trans_le hz.1) (hz.2.trans hx.2))
          (offspringDefect_monotoneOn hc
            ⟨ha.le.trans hz.1, hz.2.trans hx.2⟩ ⟨hx.1.le, hx.2⟩ hz.2))
    simpa [intervalIntegral.integral_const, smul_eq_mul, hsub, hxb.ne'] using hl
  · have hu := intervalIntegral.integral_mono_on hab hi intervalIntegrable_const
      (show ∀ z ∈ Set.Icc (step μ x) x, (offspringDefect μ z)⁻¹ ≤
        (offspringDefect μ (step μ x))⁻¹ from by
        intro z hz
        exact inv_anti₀ (offspringDefect_pos hc hne ha (hab.trans hx.2))
          (offspringDefect_monotoneOn hc
            ⟨ha.le, hab.trans hx.2⟩ ⟨ha.le.trans hz.1, hz.2.trans hx.2⟩ hz.1))
    simpa [intervalIntegral.integral_const, smul_eq_mul, hsub, div_eq_mul_inv] using hu

private theorem tendsto_time_step {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) :
    Tendsto (fun x => survivalTime μ (step μ x) - survivalTime μ x)
      (𝓝[>] 0) (𝓝 1) := by
  apply tendsto_order.mpr
  refine ⟨?_, ?_⟩
  · intro t ht
    filter_upwards [(Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))] with x hx
    exact ht.trans_le (time_step_bounds h.critical h.nondegenerate hx).1
  · intro t ht
    obtain ⟨c, hc, hc1, hct⟩ : ∃ c : ℝ, 0 < c ∧ c < 1 ∧ 1 / t < c ^ α := by
      have hcont : ContinuousAt (fun c : ℝ => c ^ α) 1 :=
        Real.continuousAt_rpow_const 1 α (Or.inl one_ne_zero)
      have hev := (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))).eventually
        (lt_mem_nhds (show 1 / t < (1 : ℝ) ^ α by
          rw [Real.one_rpow, div_lt_one (zero_lt_one.trans ht)]; exact ht))
      have hpos : ∀ᶠ c : ℝ in 𝓝[<] 1, 0 < c :=
        (lt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
      have hlt : ∀ᶠ c : ℝ in 𝓝[<] 1, c < 1 := self_mem_nhdsWithin
      obtain ⟨c, hc, hc1, hct⟩ := (hpos.and (hlt.and hev)).exists
      exact ⟨c, hc, hc1, hct⟩
    have hcdef := (tendsto_offspringDefect_div_self h.critical).eventually
      (gt_mem_nhds (show 0 < 1 - c by linarith))
    have hcr := (tendsto_offspringDefect_ratio_nhdsGT h hc).eventually (lt_mem_nhds hct)
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num), hcdef, hcr] with x hx hd hr
    have hl : c * x ≤ step μ x := by
      rw [step_eq]
      have hd' := (div_lt_iff₀ hx.1).mp hd
      linarith
    have hxu : step μ x ≤ 1 := by
      rw [step_eq]
      exact (sub_le_self _ (offspringDefect_nonneg h.critical hx.1.le hx.2)).trans hx.2
    have hmono := offspringDefect_monotoneOn h.critical
      ⟨(mul_pos hc hx.1).le, hl.trans hxu⟩
      ⟨(step_pos h.critical h.nondegenerate hx).le, hxu⟩ hl
    have hD := offspringDefect_pos h.critical h.nondegenerate hx.1 hx.2
    have hD' := offspringDefect_pos h.critical h.nondegenerate
      (step_pos h.critical h.nondegenerate hx) hxu
    apply (time_step_bounds h.critical h.nondegenerate hx).2.trans_lt
    apply (div_lt_iff₀ hD').mpr
    have hlt := (lt_div_iff₀ hD).mp hr
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ ht0] at hlt
    exact hlt.trans_le (by simpa [mul_comm] using mul_le_mul_of_nonneg_right hmono ht0.le)

private theorem tendsto_time_iterate {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) {x : ℕ → ℝ} (hx : ∀ n, x n ∈ Set.Ioc 0 1)
    (hx0 : Tendsto x atTop (𝓝[>] 0)) :
    Tendsto (fun n : ℕ =>
      (survivalTime μ ((step μ)^[n] (x n)) - survivalTime μ (x n)) / (n : ℝ))
      atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hev := (Metric.tendsto_nhds.mp (tendsto_time_step h)) (ε / 2) (half_pos hε)
  obtain ⟨δ, hδ, hball⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hev
  have hsmall := hx0.eventually ((gt_mem_nhds hδ).filter_mono nhdsWithin_le_nhds)
  filter_upwards [eventually_ge_atTop 1, hsmall] with n hn hnδ
  let F := fun i => survivalTime μ ((step μ)^[i] (x n))
  have hb (i : ℕ) : |F (i + 1) - F i - 1| < ε / 2 := by
    have hi := iterate_step_pos_le h.critical h.nondegenerate (hx n) i
    have hmem : (step μ)^[i] (x n) ∈ Set.Ioc 0 δ := ⟨hi.1, hi.2.trans hnδ.le⟩
    have hnear := hball hmem
    simpa [F, Real.dist_eq, Function.iterate_succ_apply', sub_sub, add_comm] using hnear
  have hsum : ∑ i ∈ Finset.range n, (F (i + 1) - F i - 1) =
      F n - F 0 - (n : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hm := Finset.abs_sum_le_sum_abs
     (fun i => F (i + 1) - F i - 1) (Finset.range n)
  have hu : |F n - F 0 - (n : ℝ)| ≤ (n : ℝ) * (ε / 2) := by
    rw [← hsum]
    exact hm.trans (by
      simpa using Finset.sum_le_sum (s := Finset.range n) (fun i _ => (hb i).le))
  rw [Real.dist_eq]
  change |(F n - F 0) / (n : ℝ) - 1| < ε
  rw [div_sub_one hn0.ne', abs_div, abs_of_pos hn0, div_lt_iff₀ hn0]
  exact hu.trans_lt (by nlinarith)

private theorem tendsto_time_scale {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) {y : ℝ} (hy : 0 < y) :
    Tendsto (fun u => offspringDefect μ u / u * survivalTime μ (y * u))
      (𝓝[>] 0) (𝓝 (y ^ (1 - α) / (α - 1))) := by
  let q := (1 + α) / 2
  have hq : 1 < q := by dsimp [q]; linarith [h.alpha_mem.1]
  obtain ⟨u₀, C, hu₀, _, hC, hpot⟩ :=
    exists_offspringDefect_potter_unit h (p := q) (by linarith)
      (by dsimp [q]; linarith [h.alpha_mem.1])
  let F (u z : ℝ) := (Set.Ioc y (1 / u)).indicator
    (fun z => offspringDefect μ (y * u) / offspringDefect μ (z * u)) z
  let G := (Set.Ioi y).indicator (fun z : ℝ => (z / y) ^ (-α))
  let M := (Set.Ioi y).indicator (fun z : ℝ => (y ^ q / C) * z ^ (-q))
  have hsmall : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u ∧ y * u < min 1 u₀ := by
    have ht : Tendsto (fun u : ℝ => y * u) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := y)).mul
        (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0)))
    have hpos : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u := self_mem_nhdsWithin
    exact hpos.and (ht.eventually (gt_mem_nhds (lt_min one_pos hu₀)))
  have hmeas : ∀ᶠ u in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F u) volume := by
    filter_upwards [hsmall] with u ⟨hu, huy⟩
    dsimp only [F]
    rw [aestronglyMeasurable_indicator_iff measurableSet_Ioc]
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioc
    apply continuousOn_const.div
    · apply (continuousOn_offspringDefect μ).comp (by fun_prop)
      intro z hz
      exact ⟨mul_nonneg (hy.trans hz.1).le hu.le,
        (le_div_iff₀ hu).mp hz.2⟩
    · intro z hz
      exact (offspringDefect_pos h.critical h.nondegenerate
        (mul_pos (hy.trans hz.1) hu) ((le_div_iff₀ hu).mp hz.2)).ne'
  have hmajor : ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ z, ‖F u z‖ ≤ M z := by
    filter_upwards [hsmall] with u ⟨hu, huy⟩ z
    by_cases hz : z ∈ Set.Ioc y (1 / u)
    · have hzu := (le_div_iff₀ hu).mp hz.2
      have hz0 := hy.trans hz.1
      have hD := offspringDefect_pos h.critical h.nondegenerate (mul_pos hy hu)
        (huy.le.trans (min_le_left _ _))
      have hD' := offspringDefect_pos h.critical h.nondegenerate (mul_pos hz0 hu) hzu
      have hpot' := hpot (y * u) (z * u) (mul_pos hy hu)
        (huy.le.trans (min_le_right _ _))
        (mul_le_mul_of_nonneg_right hz.1.le hu.le) hzu
      rw [show z * u / (y * u) = z / y by field_simp] at hpot'
      simp only [F, M, Set.indicator_of_mem hz,
        Set.indicator_of_mem (show z ∈ Set.Ioi y from hz.1), Real.norm_of_nonneg
          (div_nonneg hD.le hD'.le)]
      calc
        offspringDefect μ (y * u) / offspringDefect μ (z * u) ≤
            1 / (C * (z / y) ^ q) := by
          rw [div_le_div_iff₀ hD' (by positivity)]
          simpa [mul_comm (offspringDefect μ (y * u))] using hpot'
        _ = _ := by
          rw [Real.div_rpow hz0.le hy.le, Real.rpow_neg hz0.le]
          field_simp
    · rw [show F u z = 0 from Set.indicator_of_notMem hz _, norm_zero]
      exact Set.indicator_nonneg (fun x hx =>
        mul_nonneg (by positivity) (Real.rpow_nonneg (hy.trans hx).le _)) _
  have hpoint (z : ℝ) : Tendsto (fun u => F u z) (𝓝[>] 0) (𝓝 (G z)) := by
    by_cases hz : y < z
    · have hz0 := hy.trans hz
      have hs : Tendsto (fun u : ℝ => y * u) (𝓝[>] 0) (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · simpa using (tendsto_const_nhds (x := y)).mul
            (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0)))
        · exact (show ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u from self_mem_nhdsWithin).mono
            (fun u hu => mul_pos hy hu)
      have hr := ((tendsto_offspringDefect_ratio_nhdsGT h (div_pos hz0 hy)).comp hs).inv₀
        (Real.rpow_pos_of_pos (div_pos hz0 hy) _).ne'
      rw [← Real.rpow_neg (div_nonneg hz0.le hy.le)] at hr
      simp only [G, Set.indicator_of_mem (show z ∈ Set.Ioi y from hz)]
      apply hr.congr'
      filter_upwards [Ioc_mem_nhdsGT (one_div_pos.mpr hz0)] with u hu
      have hzu : z ≤ 1 / u := by
        rw [le_div_iff₀ hu.1]
        simpa [mul_comm] using (le_div_iff₀ hz0).mp hu.2
      simp only [F, Set.indicator_of_mem (show z ∈ Set.Ioc y (1 / u) from ⟨hz, hzu⟩),
        Function.comp_apply, inv_div]
      rw [show z / y * (y * u) = z * u by field_simp]
    · simp [F, G, Set.mem_Ioc, hz]
  have hMint : Integrable M volume := by
    rw [integrable_indicator_iff measurableSet_Ioi]
    exact (integrableOn_Ioi_rpow_of_lt (by linarith : -q < -1) hy).const_mul _
  have ht := tendsto_integral_filter_of_dominated_convergence M hmeas
    (hmajor.mono fun _ hu => Eventually.of_forall hu) hMint (Eventually.of_forall hpoint)
  have hlim : (∫ z, G z) = y ^ α * (y ^ (1 - α) / (α - 1)) := by
    dsimp [G]
    rw [integral_indicator measurableSet_Ioi]
    calc
      _ = ∫ z in Set.Ioi y, y ^ α * z ^ (-α) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro z hz
        change (z / y) ^ (-α) = y ^ α * z ^ (-α)
        rw [Real.div_rpow (hy.trans hz).le hy.le, Real.rpow_neg hy.le, div_inv_eq_mul]
        ring
      _ = _ := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt
          (by linarith [h.alpha_mem.1] : -α < -1) hy]
        congr 1
        rw [show -α + 1 = -(α - 1) by ring, div_neg, neg_div, neg_neg,
          show -(α - 1) = 1 - α by ring]
  rw [hlim] at ht
  have hratio := tendsto_offspringDefect_ratio_nhdsGT h hy
  have hprod := (hratio.inv₀ (Real.rpow_pos_of_pos hy α).ne').mul ht
  rw [show (y ^ α)⁻¹ * (y ^ α * (y ^ (1 - α) / (α - 1))) =
    y ^ (1 - α) / (α - 1) by field_simp [(Real.rpow_pos_of_pos hy α).ne']] at hprod
  apply hprod.congr'
  filter_upwards [hsmall, Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)]
    with u ⟨hu, huy⟩ hu1
  have hD := offspringDefect_pos h.critical h.nondegenerate (mul_pos hy hu)
    (huy.le.trans (min_le_left _ _))
  have hD' := offspringDefect_pos h.critical h.nondegenerate hu hu1.2
  dsimp only [F]
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le
    ((le_div_iff₀ hu).mpr (huy.le.trans (min_le_left _ _)))]
  simp_rw [div_eq_mul_inv]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_right (fun z => (offspringDefect μ z)⁻¹) hu.ne']
  simp only [smul_eq_mul, survivalTime]
  field_simp [hD.ne', hD'.ne']

private theorem tendsto_time_at_moving_start {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) {x : ℕ → ℝ} (hx : ∀ n, x n ∈ Set.Ioc 0 1)
    {y : ℝ} (hy : 0 < y)
    (hr : Tendsto (fun n => x n / survivalProb μ n) atTop (𝓝 y)) :
    Tendsto (fun n => offspringDefect μ (survivalProb μ n) / survivalProb μ n *
      survivalTime μ (x n)) atTop (𝓝 (y ^ (1 - α) / (α - 1))) := by
  let p := survivalProb μ
  let H := fun y : ℝ => y ^ (1 - α) / (α - 1)
  have hp (n : ℕ) : 0 < p n := survivalProb_pos h.critical h.nondegenerate _
  have hp0 : Tendsto p atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨tendsto_survivalProb_zero h.critical h.nondegenerate, Eventually.of_forall hp⟩
  have hpos : 0 < α - 1 := sub_pos.mpr h.alpha_mem.1
  have hcont : ContinuousAt H y := by
    exact (Real.continuousAt_rpow_const y (1 - α) (Or.inl hy.ne')).div_const _
  have hfix {z : ℝ} (hz : 0 < z) :=
    (tendsto_time_scale h hz).comp hp0
  have hcompare {z : ℝ} (hz : 0 < z) : ∀ᶠ n in atTop,
      z * p n ∈ Set.Ioc 0 1 ∧ 0 ≤ offspringDefect μ (p n) / p n := by
    have ht : Tendsto (fun n => z * p n) atTop (𝓝 0) := by
      simpa [p] using (tendsto_survivalProb_zero h.critical h.nondegenerate).const_mul z
    filter_upwards [ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with n hn
    exact ⟨⟨mul_pos hz (hp n), hn.le⟩, div_nonneg
      (offspringDefect_nonneg h.critical (hp n).le (survivalProb_mem_Icc μ n).2) (hp n).le⟩
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨z, hz, hbz⟩ := (((hcont.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi y))).eventually (lt_mem_nhds hb)).and
      (self_mem_nhdsWithin (s := Set.Ioi y))).exists
    filter_upwards [(hfix (hy.trans hbz)).eventually (lt_mem_nhds hz),
      hr.eventually (gt_mem_nhds hbz), hcompare (hy.trans hbz)] with n hn hxn ⟨hzn, hc⟩
    exact hn.trans_le (mul_le_mul_of_nonneg_left
      (survivalTime_antitoneOn h.critical h.nondegenerate (hx n) hzn
        (le_of_lt ((div_lt_iff₀ (hp n)).mp hxn))) hc)
  · intro b hb
    obtain ⟨z, hz, hzy, hz0⟩ := (((hcont.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Iio y))).eventually (gt_mem_nhds hb)).and
      ((show ∀ᶠ z : ℝ in 𝓝[<] y, z < y from self_mem_nhdsWithin).and
        ((lt_mem_nhds hy).filter_mono nhdsWithin_le_nhds))).exists
    filter_upwards [(hfix hz0).eventually (gt_mem_nhds hz),
      hr.eventually (lt_mem_nhds hzy), hcompare hz0] with n hn hxn ⟨hzn, hc⟩
    exact (mul_le_mul_of_nonneg_left
      (survivalTime_antitoneOn h.critical h.nondegenerate hzn (hx n)
        (le_of_lt ((lt_div_iff₀ (hp n)).mp hxn))) hc).trans_lt hn

private theorem tendsto_iterated_deficit_ratio {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun n => (1 - ((offspringGF μ.toMeasure)^[n]
      (ENNReal.ofReal (Real.exp (-lam * survivalProb μ n)))).toReal) / survivalProb μ n)
      atTop (𝓝 (lam / (1 + lam ^ (α - 1)) ^ (1 / (α - 1)))) := by
  let p := survivalProb μ
  let x := fun n => 1 - Real.exp (-lam * p n)
  let Y := fun n => (step μ)^[n] (x n)
  let A := fun n => offspringDefect μ (p n) / p n
  let r := α - 1
  let L := lam / (1 + lam ^ r) ^ (1 / r)
  have hr : 0 < r := sub_pos.mpr h.alpha_mem.1
  have hL : 0 < L := div_pos hlam (Real.rpow_pos_of_pos (by positivity) _)
  have hp (n : ℕ) : 0 < p n := survivalProb_pos h.critical h.nondegenerate _
  have hp0 : Tendsto p atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨tendsto_survivalProb_zero h.critical h.nondegenerate, Eventually.of_forall hp⟩
  have hx (n : ℕ) : x n ∈ Set.Ioc 0 1 := by
    exact ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [mul_pos hlam (hp n)])),
      sub_le_self _ (Real.exp_pos _).le⟩
  have hx0 : Tendsto x atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n => (hx n).1⟩
    have ht := Real.continuous_exp.continuousAt.tendsto.comp
      ((hp0.mono_right nhdsWithin_le_nhds).const_mul (-lam))
    simpa [x, Function.comp_def] using (tendsto_const_nhds (x := (1 : ℝ))).sub ht
  have hxratio : Tendsto (fun n => x n / p n) atTop (𝓝 lam) := by
    have hd : HasDerivAt (fun s : ℝ => 1 - Real.exp (-lam * s)) lam 0 := by
      convert (((hasDerivAt_id (0 : ℝ)).const_mul (-lam)).exp).const_sub 1 using 1 <;>
        simp only [id_eq, mul_zero, Real.exp_zero, mul_one, one_mul, neg_neg]
    have ht := hasDerivAt_iff_tendsto_slope.mp hd
    simp only [slope_fun_def_field, Real.exp_zero, mul_zero, sub_self, sub_zero] at ht
    exact (ht.mono_left (nhdsWithin_mono _ fun s hs => ne_of_gt hs)).comp hp0
  have halt (n : ℕ) : Y n ∈ Set.Ioc 0 1 :=
    let hY := iterate_step_pos_le h.critical h.nondegenerate (hx n) n
    ⟨hY.1, hY.2.trans (hx n).2⟩
  have hfix (z : ℝ) (hz : 0 < z) : Tendsto (fun n => A n * survivalTime μ (z * p n))
      atTop (𝓝 (z ^ (1 - α) / (α - 1))) := (tendsto_time_scale h hz).comp hp0
  have hcoeff : Tendsto (fun n : ℕ => (n : ℝ) * A n) atTop (𝓝 (1 / r)) := by
    have ht := (hfix 1 one_pos).div (tendsto_survivalTime_div_natCast h) one_ne_zero
    simp only [one_mul, Real.one_rpow, div_one] at ht
    have hpos := (tendsto_survivalTime_div_natCast h).eventually
      (lt_mem_nhds zero_lt_one)
    apply ht.congr'
    filter_upwards [hpos, eventually_ge_atTop 1] with n hn hn1
    have hN : (0 : ℝ) < n := by exact_mod_cast hn1
    have hT : survivalTime μ (p n) ≠ 0 := ((div_pos_iff_of_pos_right hN).mp hn).ne'
    change A n * survivalTime μ (p n) / (survivalTime μ (p n) / (n : ℝ)) = _
    field_simp
  have htime : Tendsto (fun n => A n * survivalTime μ (Y n))
      atTop (𝓝 (L ^ (1 - α) / r)) := by
    have ht := ((tendsto_time_iterate h hx hx0).mul hcoeff).add
      (tendsto_time_at_moving_start h hx hlam hxratio)
    have hLpow : L ^ (1 - α) = 1 + lam ^ (1 - α) := by
      dsimp [L]
      rw [Real.div_rpow hlam.le (by positivity), ← Real.rpow_mul (by positivity),
        show 1 / r * (1 - α) = -1 by
          have he : 1 - α = -r := by dsimp [r]; ring
          rw [he]
          field_simp [hr.ne'],
        Real.rpow_neg_one, div_inv_eq_mul,
        show 1 - α = -r by dsimp [r]; ring, Real.rpow_neg hlam.le]
      field_simp [(Real.rpow_pos_of_pos hlam r).ne']
      ring
    rw [hLpow, add_div]
    simp only [one_mul] at ht
    apply ht.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    change (survivalTime μ (Y n) - survivalTime μ (x n)) / (n : ℝ) *
      ((n : ℝ) * A n) + A n * survivalTime μ (x n) = _
    field_simp
    ring
  have hlim : Tendsto (fun n => Y n / p n) atTop (𝓝 L) := by
    have hstrict : StrictAntiOn (fun z : ℝ => z ^ (1 - α) / r) (Set.Ioi 0) := by
      intro b hb c hc hbc
      exact (div_lt_div_iff_of_pos_right hr).mpr
        (Real.rpow_lt_rpow_of_neg hb hbc (by linarith [h.alpha_mem.1]))
    have hcompare {z : ℝ} (hz : 0 < z) : ∀ᶠ n in atTop,
        z * p n ∈ Set.Ioc 0 1 ∧ 0 ≤ A n := by
      have ht : Tendsto (fun n => z * p n) atTop (𝓝 0) := by
        simpa [p] using (tendsto_survivalProb_zero h.critical h.nondegenerate).const_mul z
      filter_upwards [ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with n hn
      exact ⟨⟨mul_pos hz (hp n), hn.le⟩, div_nonneg
        (offspringDefect_nonneg h.critical (hp n).le (survivalProb_mem_Icc μ n).2) (hp n).le⟩
    apply tendsto_order.mpr
    constructor
    · intro z hz
      by_cases hz0 : 0 < z
      · filter_upwards [htime.eventually_lt (hfix z hz0) (hstrict hz0 hL hz),
          hcompare hz0] with n hn ⟨hzn, hc⟩
        apply (lt_div_iff₀ (hp n)).mpr
        by_contra! hle
        exact hn.not_ge (mul_le_mul_of_nonneg_left
          (survivalTime_antitoneOn h.critical h.nondegenerate (halt n) hzn hle) hc)
      · exact Eventually.of_forall fun n =>
          (le_of_not_gt hz0).trans_lt (div_pos (halt n).1 (hp n))
    · intro z hz
      have hz0 := hL.trans hz
      filter_upwards [(hfix z hz0).eventually_lt htime (hstrict hL hz0 hz),
        hcompare hz0] with n hn ⟨hzn, hc⟩
      apply (div_lt_iff₀ (hp n)).mpr
      by_contra! hle
      exact hn.not_ge (mul_le_mul_of_nonneg_left
        (survivalTime_antitoneOn h.critical h.nondegenerate hzn (halt n) hle) hc)
  apply hlim.congr
  intro n
  dsimp only [Y]
  rw [iterate_step_eq μ ⟨(hx n).1.le, (hx n).2⟩]
  simp [x, p]

end BGW.Spine.SurvivedGenerationTailTime
