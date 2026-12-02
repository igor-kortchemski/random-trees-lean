/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.RandomWalk.NegativeDriftPathTV
import BGW.Probability.RealWalkMaximal
import BGW.StableTrees.IndexOne.BergerLocalLimitAux
import all BGW.StableTrees.IndexOne.LadderTimesAuxCenter
import Mathlib.Analysis.Real.Sqrt

/-!
# Common-centering suffix minima

Uniform centered marginal tightness and Ottaviani's inequality control the minimum of an
independent suffix at the geometric centering scale.
-/

@[expose] public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal BigOperators

namespace BGW.StableTrees.IndexOne

open BGW.Probability.RandomWalk

private noncomputable def centeredRealLaw (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (c : ℝ) : ProbabilityMeasure ℝ :=
  ⟨ν.map (fun z : ℤ => (z : ℝ) - c), inferInstance⟩

private theorem map_infinitePi_centered (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (c : ℝ) :
    (iidStepLaw ν).toMeasure.map (fun ω i => (ω i : ℝ) - c) =
      (BGW.Probability.RealWalk.iidLaw (centeredRealLaw ν c)).toMeasure := by
  rw [iidStepLaw_toMeasure, BGW.Probability.RealWalk.coe_iidLaw]
  change Measure.map _ _ = Measure.infinitePi
    (fun _ : ℕ => ν.map (fun z : ℤ => (z : ℝ) - c))
  exact Measure.infinitePi_map_pi
    (μ := fun _ : ℕ => ν) (f := fun _ : ℕ => fun z : ℤ => (z : ℝ) - c)
    fun _ => by fun_prop

private theorem map_pi_centered (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (c : ℝ) (m : ℕ) :
    (Measure.pi fun _ : Fin m => ν).map (fun y i => (y i : ℝ) - c) =
      Measure.pi (fun _ : Fin m => (centeredRealLaw ν c).toMeasure) := by
  change Measure.map _ _ = Measure.pi
    (fun _ : Fin m => ν.map (fun z : ℤ => (z : ℝ) - c))
  exact Measure.pi_map_pi
    (μ := fun _ : Fin m => ν) (f := fun _ : Fin m => fun z : ℤ => (z : ℝ) - c)
    fun _ => by fun_prop

private theorem partialSum_centered (ω : ℕ → ℤ) (c : ℝ) (k : ℕ) :
    BGW.Probability.RealWalk.partialSum (fun i => (ω i : ℝ) - c) k =
      (walkPath ω k : ℝ) - (k : ℝ) * c := by
  simp [BGW.Probability.RealWalk.partialSum, walkPath, Finset.sum_sub_distrib]

private theorem centered_marginal_tail (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (m : ℕ) (scale t : ℝ) :
    (BGW.Probability.RealWalk.sumLaw (centeredRealLaw ν (truncMean ν scale)) m).toMeasure.real
        {x | t < |x|} =
      (Measure.pi fun _ : Fin m => ν).real
        {y | t < |(∑ i, (y i : ℝ)) - (m : ℝ) * truncMean ν scale|} := by
  let μ := centeredRealLaw ν (truncMean ν scale)
  let f (y : Fin m → ℤ) (i : Fin m) := (y i : ℝ) - truncMean ν scale
  let s (y : Fin m → ℝ) := ∑ i, y i
  have hf : Measurable f := by fun_prop
  have hs : Measurable s := by fun_prop
  have hset : MeasurableSet {x : ℝ | t < |x|} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hpartial : (fun ω => BGW.Probability.RealWalk.partialSum ω m) =
      s ∘ BGW.Probability.RealWalk.prefixVec m := by
    funext ω
    change BGW.Probability.RealWalk.partialSum ω m = ∑ i : Fin m, ω i
    exact (Fin.sum_univ_eq_sum_range (fun i => ω i) m).symm
  rw [BGW.Probability.RealWalk.coe_sumLaw, hpartial,
    ← Measure.map_map hs (BGW.Probability.RealWalk.measurable_prefixVec m),
    BGW.Probability.RealWalk.iidLaw_map_prefix,
    ← map_pi_centered ν (truncMean ν scale) m, Measure.map_map hs hf,
    map_measureReal_apply (hs.comp hf) hset]
  have heq : (s ∘ f) ⁻¹' {x : ℝ | t < |x|} =
      {y : Fin m → ℤ |
        t < |(∑ i, (y i : ℝ)) - (m : ℝ) * truncMean ν scale|} := by
    ext y
    change (t < |∑ i : Fin m, ((y i : ℝ) - truncMean ν scale)|) ↔ _
    rw [Finset.sum_sub_distrib]
    simp
  rw [heq]

private theorem suffix_original_le_maxTail (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (a : ℕ → ℝ) (n : ℕ) (hn : truncCentering ν a n < 0)
    (hη : 0 < Real.sqrt (a n * |truncCentering ν a n|)) :
    (iidStepLaw ν).toMeasure.real
      {ω | ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧
        (walkPath ω k : ℝ) ≤ -|truncCentering ν a n| -
          Real.sqrt (a n * |truncCentering ν a n|)} ≤
    BGW.Probability.RealWalk.maxTail (centeredRealLaw ν (truncMean ν (a n))) n
      (Real.sqrt (a n * |truncCentering ν a n|) / 2) := by
  let c := truncMean ν (a n)
  let b := |truncCentering ν a n|
  let η := Real.sqrt (a n * b)
  let F : (ℕ → ℤ) → ℕ → ℝ := fun ω i => (ω i : ℝ) - c
  have hF : Measurable F := by fun_prop
  have hmap : (iidStepLaw ν).toMeasure.map F =
      (BGW.Probability.RealWalk.iidLaw (centeredRealLaw ν c)).toMeasure :=
    map_infinitePi_centered ν c
  rw [BGW.Probability.RealWalk.maxTail, ← hmap,
    map_measureReal_apply hF (BGW.Probability.RealWalk.measurableSet_maxExceed n (η / 2))]
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro ω ⟨k, hk1, hkn, hk⟩
  refine ⟨k, hkn, ?_⟩
  rw [show F ω = fun i => (ω i : ℝ) - c from rfl, partialSum_centered]
  have hcenter : (n : ℝ) * c = truncCentering ν a n := rfl
  have hkR : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hb : truncCentering ν a n = -b := by
    simp [b, abs_of_neg hn]
  have hn0 : n ≠ 0 := by
    intro hn0
    subst n
    simp [truncCentering] at hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hc : c ≤ 0 := by
    rw [← hcenter] at hb
    nlinarith [abs_nonneg (truncCentering ν a n)]
  have hsub : (walkPath ω k : ℝ) - (k : ℝ) * c ≤ -η := by
    have hkc : (n : ℝ) * c ≤ (k : ℝ) * c := mul_le_mul_of_nonpos_right hkR hc
    rw [hcenter] at hkc
    dsimp [η]
    rw [hb] at hkc
    linarith
  have hnonpos : (walkPath ω k : ℝ) - (k : ℝ) * c ≤ 0 :=
    hsub.trans (neg_nonpos.mpr (Real.sqrt_nonneg _))
  rw [abs_of_nonpos hnonpos]
  dsimp [η] at hsub ⊢
  linarith

private theorem sqrt_centering_div_atTop
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0)
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (a n)) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => Real.sqrt (a n * |truncCentering ν a n|) / a n)
      atTop atTop := by
  have haTop := hν.tendsto_scale_atTop ha
  have hbTop := LadderTimesAux.absCenter_atTop hν hmean ha
  have hq := LadderTimesAux.a_div_absCenter hν hmean ha
  rw [tendsto_atTop]
  intro C
  filter_upwards [haTop.eventually_gt_atTop 0, hbTop.eventually_gt_atTop 0,
    hq.eventually_lt_const (show 0 < (max C 0 + 1)⁻¹ ^ 2 by positivity)] with n ha0 hb0 hqC
  have hinv : (max C 0 + 1) ^ 2 ≤ |truncCentering ν a n| / a n := by
    have hpos : 0 < max C 0 + 1 := by positivity
    have hle : a n / |truncCentering ν a n| ≤ (max C 0 + 1)⁻¹ ^ 2 := hqC.le
    have hrec : (max C 0 + 1) ^ 2 ≤ |truncCentering ν a n| / a n := by
      have hqpos : 0 < a n / |truncCentering ν a n| := div_pos ha0 hb0
      have hle' : (((max C 0 + 1) ^ 2)⁻¹)⁻¹ ≤
          (a n / |truncCentering ν a n|)⁻¹ :=
        (inv_le_inv₀ (by positivity) hqpos).2 (by simpa only [inv_pow] using hle)
      simpa only [inv_inv, inv_div] using hle'
    exact hrec
  have hs : max C 0 + 1 ≤
      Real.sqrt (a n * |truncCentering ν a n|) / a n := by
    rw [show Real.sqrt (a n * |truncCentering ν a n|) / a n =
      Real.sqrt (|truncCentering ν a n| / a n) by
        rw [Real.sqrt_mul ha0.le, Real.sqrt_div' _ ha0.le]
        field_simp [ha0.ne', Real.sqrt_ne_zero'.mpr ha0]
        rw [Real.sq_sqrt ha0.le]
        ring]
    apply (Real.le_sqrt (by positivity) (by positivity)).2
    exact hinv
  exact (le_max_left C 0).trans (by linarith)

private theorem suffix_eventually_le (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hν : IsIndexOneStepLaw ν) (hmean : (∫ z, (z : ℝ) ∂ν) = 0)
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (a n)) atTop (𝓝 1))
    {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ n : ℕ in atTop, (iidStepLaw ν).toMeasure.real
      {ω | ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧
        (walkPath ω k : ℝ) ≤ -|truncCentering ν a n| -
          Real.sqrt (a n * |truncCentering ν a n|)} ≤ 2 * κ := by
  let ε := min κ (1 / 4 : ℝ)
  have hε : 0 < ε := lt_min hκ (by norm_num)
  obtain ⟨K, hK, N, htight⟩ := measureReal_pi_deviation_tight hν ha ε hε
  have hη := sqrt_centering_div_atTop hν hmean ha
  have hbc : (∀ᶠ n : ℕ in atTop, truncCentering ν a n < 0) ∧
      Tendsto (fun n : ℕ => |truncCentering ν a n|) atTop atTop :=
    ⟨(LadderTimesAux.center_calibration_basic hν hmean ha).mono fun _ hn => hn.1,
      LadderTimesAux.absCenter_atTop hν hmean ha⟩
  filter_upwards [eventually_ge_atTop N, hη.eventually_gt_atTop (4 * K), hbc.1,
    hbc.2.eventually_gt_atTop 0, (hν.tendsto_scale_atTop ha).eventually_gt_atTop 0]
      with n hnN hratio hnneg hb ha0
  let c := truncMean ν (a n)
  let μ := centeredRealLaw ν c
  let η := Real.sqrt (a n * |truncCentering ν a n|)
  have hη0 : 0 < η := Real.sqrt_pos.2 (mul_pos ha0 hb)
  have hrK : K * a n < η / 4 := by
    have h := (lt_div_iff₀ ha0).1 hratio
    linarith
  have htail (m : ℕ) (hmn : m ≤ n) :
      (BGW.Probability.RealWalk.sumLaw μ m).toMeasure.real {x | η / 4 < |x|} ≤ ε := by
    change (BGW.Probability.RealWalk.sumLaw
      (centeredRealLaw ν (truncMean ν (a n))) m).toMeasure.real {x | η / 4 < |x|} ≤ ε
    rw [centered_marginal_tail ν m (a n) (η / 4)]
    calc
      _ ≤ (Measure.pi fun _ : Fin m => ν).real
          {y | K * a n < |(∑ i, (y i : ℝ)) - (m : ℝ) * truncMean ν (a n)|} :=
        measureReal_mono (fun _ hy => hrK.trans hy) (measure_ne_top _ _)
      _ ≤ ε := htight n hnN m hmn
  have hsafe (m : ℕ) (hmn : m ≤ n) :
      (1 / 2 : ℝ) ≤ (BGW.Probability.RealWalk.sumLaw μ m).toMeasure.real
        {x | |x| ≤ η / 4} := by
    have hm : MeasurableSet {x : ℝ | η / 4 < |x|} :=
      measurableSet_lt measurable_const (by fun_prop)
    have hcomp : {x : ℝ | |x| ≤ η / 4} = {x : ℝ | η / 4 < |x|}ᶜ := by ext; simp
    rw [hcomp, measureReal_compl hm, probReal_univ]
    have heε : ε ≤ 1 / 4 := min_le_right _ _
    linarith [htail m hmn]
  have hmax := BGW.Probability.RealWalk.maximal_le_two_mul_tail μ n (η / 4) hsafe
  rw [show 2 * (η / 4) = η / 2 by ring] at hmax
  have h2 : 2 * ε ≤ 2 * κ :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
  exact (suffix_original_le_maxTail ν a n hnneg hη0).trans
    (hmax.trans ((mul_le_mul_of_nonneg_left (htail n le_rfl) (by norm_num)).trans h2))

private theorem cauchy_suffix_min_aux
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0)
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (a n)) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => (iidStepLaw ν).toMeasure.real
      {ω | ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧
        (walkPath ω k : ℝ) ≤ -|truncCentering ν a n| -
          Real.sqrt (a n * |truncCentering ν a n|)}) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hbound := suffix_eventually_le ν hν hmean ha (κ := ε / 4) (by positivity)
  filter_upwards [hbound] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact hn.trans_lt (by linarith)

end BGW.StableTrees.IndexOne
