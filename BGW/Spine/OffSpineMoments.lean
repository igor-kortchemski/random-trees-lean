/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Spine.GenerationSizeBias
public import BGW.StableTrees.Scalar.HeightTailCutting

import BGW.StableTrees.Attraction.DomainCriterion
import BGW.StableTrees.Attraction.LaplaceExpansion
import all BGW.Spine.OffSpineMomentsAux
import all BGW.Spine.OffSpineMomentsAuxSmallBall

/-!
# Off-spine moments

Laplace comparisons and reciprocal-normalizer estimates for generations of spinal trees.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace BGW.Spine

open BGW BGW.LocallyFinite BGW.StableTrees BGW.StableTrees.Attraction
open BGW.StableTrees.Scalar

private theorem weighted_laplace_integrable (μ : PMF ℕ) {s : ℝ} (hs : 0 < s) :
    Integrable (fun k : ℕ => (k : ℝ) * Real.exp (-s * ((k : ℝ) - 1))) μ.toMeasure := by
  apply Integrable.of_bound (by fun_prop) (Real.exp s / s)
  filter_upwards [] with k
  rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _))]
  have hk : (k : ℝ) * Real.exp (-s * (k : ℝ)) ≤ 1 / s := by
    apply (le_div_iff₀ hs).2
    calc
      (k : ℝ) * Real.exp (-s * (k : ℝ)) * s =
          (s * (k : ℝ)) * Real.exp (-s * (k : ℝ)) := by ring
      _ ≤ Real.exp (s * (k : ℝ)) * Real.exp (-s * (k : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        linarith [Real.add_one_le_exp (s * (k : ℝ))]
      _ = 1 := by rw [← Real.exp_add]; simp
  calc
    (k : ℝ) * Real.exp (-s * ((k : ℝ) - 1)) =
        Real.exp s * ((k : ℝ) * Real.exp (-s * (k : ℝ))) := by
      rw [show -s * ((k : ℝ) - 1) = s + -s * (k : ℝ) by ring, Real.exp_add]
      ring
    _ ≤ Real.exp s * (1 / s) := mul_le_mul_of_nonneg_left hk (Real.exp_pos _).le
    _ = Real.exp s / s := by ring

private theorem sizeBiased_laplace_eq_weighted (μ : PMF ℕ) (hc : IsCritical μ)
    {s : ℝ} (hs : 0 < s) :
    let hm : offspringMean μ.toMeasure = 1 := (isCritical_iff_offspringMean_eq_one μ).mp hc
    (∫ k : ℕ, Real.exp (-s * ((k : ℝ) - 1)) ∂
      (sizeBiased μ.toMeasure (by rw [hm]; exact one_ne_zero)
        (by rw [hm]; exact ENNReal.one_ne_top)).toMeasure) =
      ∫ k : ℕ, (k : ℝ) * Real.exp (-s * ((k : ℝ) - 1)) ∂μ.toMeasure := by
  dsimp only
  have hm : offspringMean μ.toMeasure = 1 :=
    (isCritical_iff_offspringMean_eq_one μ).mp hc
  have hi : Integrable (fun k : ℕ => Real.exp (-s * ((k : ℝ) - 1)))
      (sizeBiased μ.toMeasure (by rw [hm]; exact one_ne_zero)
        (by rw [hm]; exact ENNReal.one_ne_top)).toMeasure := by
    apply Integrable.of_bound (by fun_prop) (Real.exp s)
    filter_upwards [] with k
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    apply Real.exp_le_exp.mpr
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith [mul_nonneg hs.le hk]
  rw [PMF.integral_eq_tsum _ _ hi, integral_countable (weighted_laplace_integrable μ hs)]
  apply tsum_congr
  intro k
  simp [sizeBiased_apply, (isCritical_iff_offspringMean_eq_one μ).mp hc,
    PMF.toMeasure_apply_singleton, measureReal_def, smul_eq_mul]
  ring

private theorem sizeBiased_laplace_sub_one_eq (μ : PMF ℕ) (hc : IsCritical μ)
    {s : ℝ} (hs : 0 < s) :
    let hm : offspringMean μ.toMeasure = 1 := (isCritical_iff_offspringMean_eq_one μ).mp hc
    1 - (∫ k : ℕ, Real.exp (-s * ((k : ℝ) - 1)) ∂
      (sizeBiased μ.toMeasure (by rw [hm]; exact one_ne_zero)
        (by rw [hm]; exact ENNReal.one_ne_top)).toMeasure) =
      ∫ z : ℤ, ((z : ℝ) + 1) * (1 - Real.exp (-s * (z : ℝ))) ∂stepLaw μ := by
  dsimp only
  rw [sizeBiased_laplace_eq_weighted μ hc hs, stepLaw,
    integral_map (measurable_of_countable _).aemeasurable (by fun_prop)]
  have hi := weighted_laplace_integrable μ hs
  simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one, sub_add_cancel]
  rw [show (fun k : ℕ => (k : ℝ) * (1 - Real.exp (-s * ((k : ℝ) - 1)))) =
      (fun k : ℕ => (k : ℝ) - (k : ℝ) * Real.exp (-s * ((k : ℝ) - 1))) from by
    funext k; ring]
  rw [integral_sub (integrable_offspring hc) hi, Scalar.offspring_integral_eq_one hc]


private theorem one_sub_exp_mul_div_tendsto (z : ℝ) :
    Tendsto (fun s : ℝ => (1 - Real.exp (-s * z)) / s) (𝓝[>] 0) (𝓝 z) := by
  have hd : HasDerivAt (fun s : ℝ => 1 - Real.exp (-s * z)) z 0 := by
    convert (((hasDerivAt_id (0 : ℝ)).neg.mul_const z).exp).const_sub 1 using 1 <;> simp
  have h := hasDerivAt_iff_tendsto_slope.mp hd
  simp only [slope_fun_def_field, Real.exp_zero, zero_mul, neg_zero, sub_self, sub_zero] at h
  exact h.mono_left (nhdsWithin_mono _ fun s hs => ne_of_gt hs)

private theorem sizeBiased_comparison_of_integrable_sq {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a)
    (hsq : Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepLaw μ)) :
    Tendsto (fun s : ℝ =>
      (∫ z : ℤ, ((z : ℝ) + 1) * (1 - Real.exp (-s * (z : ℝ))) ∂stepLaw μ) /
        (s * truncSecondMoment (stepLaw μ) (1 / s)))
      (𝓝[>] 0) (𝓝 (Real.Gamma (3 - α) / (α - 1))) := by
  let ν := stepLaw μ
  let A : ℝ → ℝ := fun s =>
    ∫ z : ℤ, ((z : ℝ) + 1) * (1 - Real.exp (-s * (z : ℝ))) ∂ν
  have hatt := stableDomain_isStableAttracted h
  have hint : Integrable (fun z : ℤ => (z : ℝ)) ν := integrable_stepLaw h.critical
  have hα : α = 2 := DomainCriterion.index_eq_two_of_integrable_sq hatt hint hsq
  have hM : (0 : ℝ) < ∫ z : ℤ, (z : ℝ) ^ 2 ∂ν := by
    have hv := DomainCriterion.variance_pos_of_integrable_sq hatt hint hsq
    change (0 : ℝ) < ∫ z : ℤ, (z : ℝ) ^ 2 ∂stepLaw μ
    rw [BGW.Probability.RandomWalk.variance, mean_stepLaw h.critical] at hv
    simpa only [sub_zero] using hv
  have hbound : Integrable (fun z : ℤ => ((z : ℝ) + 1) * (z : ℝ)) ν := by
    rw [show (fun z : ℤ => ((z : ℝ) + 1) * (z : ℝ)) =
      (fun z : ℤ => (z : ℝ) ^ 2 + (z : ℝ)) from by funext z; ring]
    exact hsq.add hint
  have hA : Tendsto (fun s : ℝ => A s / s) (𝓝[>] 0)
      (𝓝 (∫ z : ℤ, (z : ℝ) ^ 2 ∂ν)) := by
    have hlim : Tendsto (fun s : ℝ => ∫ z : ℤ,
        ((z : ℝ) + 1) * ((1 - Real.exp (-s * (z : ℝ))) / s) ∂ν)
        (𝓝[>] 0) (𝓝 (∫ z : ℤ, ((z : ℝ) + 1) * (z : ℝ) ∂ν)) := by
      apply tendsto_integral_filter_of_dominated_convergence
        (fun z : ℤ => ((z : ℝ) + 1) * (z : ℝ))
      · exact Eventually.of_forall fun s => by fun_prop
      · filter_upwards [self_mem_nhdsWithin] with s hs
        have hnull : ∀ᵐ z : ℤ ∂ν, (-1 : ℤ) ≤ z := by
          rw [ae_iff]
          have heq : {z : ℤ | ¬(-1 : ℤ) ≤ z} = {z : ℤ | z < -1} := by
            ext y
            simp
          rw [heq]
          exact stepLaw_lt_neg_one μ
        filter_upwards [hnull] with z hz
        obtain rfl | hz0 : z = -1 ∨ 0 ≤ z := by omega
        · simp
        have hzreal : (0 : ℝ) ≤ z := by exact_mod_cast hz0
        have hq0 : 0 ≤ (1 - Real.exp (-s * (z : ℝ))) / s := by
          apply div_nonneg _ hs.le
          have he := Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) hzreal)
          linarith
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hq0)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply (div_le_iff₀ hs).2
        have he := Real.add_one_le_exp (-s * (z : ℝ))
        nlinarith [mul_nonneg hs.le hzreal]
      · exact hbound
      · filter_upwards [] with z
        exact (one_sub_exp_mul_div_tendsto (z : ℝ)).const_mul ((z : ℝ) + 1)
    have hlim' : Tendsto (fun s : ℝ => A s / s) (𝓝[>] 0)
        (𝓝 (∫ z : ℤ, ((z : ℝ) + 1) * (z : ℝ) ∂ν)) := by
      apply hlim.congr'
      filter_upwards [] with s
      dsimp only [A]
      rw [← integral_div]
      apply integral_congr_ae
      filter_upwards [] with z
      ring
    have hi : (∫ z : ℤ, ((z : ℝ) + 1) * (z : ℝ) ∂ν) =
        ∫ z : ℤ, (z : ℝ) ^ 2 ∂ν := by
      rw [show (fun z : ℤ => ((z : ℝ) + 1) * (z : ℝ)) =
        (fun z : ℤ => (z : ℝ) ^ 2 + (z : ℝ)) from by funext z; ring]
      rw [integral_add hsq hint]
      have hm : ∫ z : ℤ, (z : ℝ) ∂stepLaw μ = 0 := mean_stepLaw h.critical
      rw [hm]
      simp only [add_zero]
      rfl
    rwa [hi] at hlim' 
  have hK : Tendsto (truncSecondMoment ν) atTop (𝓝 (∫ z : ℤ, (z : ℝ) ^ 2 ∂ν)) := by
    have hlim : Tendsto (fun x : ℝ => ∫ z : ℤ,
        {z : ℤ | |(z : ℝ)| ≤ x}.indicator (fun z : ℤ => (z : ℝ) ^ 2) z ∂ν) atTop
        (𝓝 (∫ z : ℤ, (z : ℝ) ^ 2 ∂ν)) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun z : ℤ => (z : ℝ) ^ 2)
      · exact Eventually.of_forall fun x => (measurable_of_countable _).aestronglyMeasurable
      · filter_upwards [] with x
        filter_upwards [] with z
        by_cases hz : z ∈ {z : ℤ | |(z : ℝ)| ≤ x}
        · simp [Set.indicator_of_mem hz]
        · simp only [Set.indicator_of_notMem hz, norm_zero]
          positivity
      · exact hsq
      · filter_upwards [] with z
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop |(z : ℝ)|] with x hx
        exact (Set.indicator_of_mem (s := {z : ℤ | |(z : ℝ)| ≤ x}) hx
          (fun z : ℤ => (z : ℝ) ^ 2)).symm
    apply hlim.congr'
    filter_upwards [] with x
    rw [integral_indicator MeasurableSet.of_discrete]
    rfl
  have hlim := hA.div (hK.comp tendsto_inv_nhdsGT_zero) hM.ne'
  rw [hα]
  have heq : (fun s : ℝ => A s / (s * truncSecondMoment ν (1 / s))) =
      (fun s : ℝ => (A s / s) / truncSecondMoment ν (1 / s)) := by
    funext s
    ring
  rw [heq]
  have hlim' : Tendsto (fun s : ℝ => (A s / s) / truncSecondMoment ν (1 / s))
      (𝓝[>] 0)
      (𝓝 ((∫ z : ℤ, (z : ℝ) ^ 2 ∂ν) / ∫ z : ℤ, (z : ℝ) ^ 2 ∂ν)) := by
    apply hlim.congr'
    filter_upwards [] with s
    change (A s / s) / truncSecondMoment ν (s⁻¹) = _
    rw [one_div]
  convert hlim' using 1
  norm_num [Real.Gamma_one, hM.ne']



private theorem monotone_dyadic_upper_aux {G : ℝ → ℝ} (hmono : Monotone G)
    {A β : ℝ} (hA : 0 < A) (hβ : 0 ≤ β)
    (hstep : ∀ y, A ≤ y → G (2 * y) ≤ (2 : ℝ) ^ β * G y)
    {x t : ℝ} (hx : A ≤ x) (hGx : 0 < G x) (ht : 0 < t) (ht1 : t ≤ 1) :
    G (x / t) / G x ≤ (2 : ℝ) ^ β * t ^ (-β) := by
  have hx0 := hA.trans_le hx
  have hiter : ∀ n : ℕ, G ((2 : ℝ) ^ n * x) ≤ ((2 : ℝ) ^ β) ^ n * G x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hy : A ≤ (2 : ℝ) ^ n * x := hx.trans
        (le_mul_of_one_le_left hx0.le (one_le_pow₀ (by norm_num)))
      calc
        G ((2 : ℝ) ^ (n + 1) * x) = G (2 * ((2 : ℝ) ^ n * x)) := by
          congr 1
          ring
        _ ≤ (2 : ℝ) ^ β * G ((2 : ℝ) ^ n * x) := hstep _ hy
        _ ≤ (2 : ℝ) ^ β * (((2 : ℝ) ^ β) ^ n * G x) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
        _ = ((2 : ℝ) ^ β) ^ (n + 1) * G x := by ring
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near
    (show 1 ≤ t⁻¹ from (one_le_inv₀ ht).2 ht1) (by norm_num : (1 : ℝ) < 2)
  have harg : x / t ≤ (2 : ℝ) ^ (n + 1) * x := by
    rw [div_eq_mul_inv, mul_comm x]
    exact mul_le_mul_of_nonneg_right hn'.le hx0.le
  have hpoweq : ((2 : ℝ) ^ β) ^ n = ((2 : ℝ) ^ n) ^ β := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ β) n,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_natCast (2 : ℝ) n,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
  have hpow : ((2 : ℝ) ^ β) ^ n ≤ t ^ (-β) := by
    rw [hpoweq, Real.rpow_neg ht.le, ← Real.inv_rpow ht.le]
    exact Real.rpow_le_rpow (by positivity) hn hβ
  apply (div_le_iff₀ hGx).2
  calc
    G (x / t) ≤ ((2 : ℝ) ^ β) ^ (n + 1) * G x :=
      (hmono harg).trans (hiter _)
    _ ≤ (2 : ℝ) ^ β * t ^ (-β) * G x := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (by positivity)) hGx.le

private theorem first_reciprocal_integral_ratio_limit {G : ℝ → ℝ} {ρ : ℝ}
    (hnn : ∀ x, 0 ≤ G x) (hmono : Monotone G)
    (hG : BGW.Analysis.RegularVariation.KaramataTransforms.RegularlyVarying G ρ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Tendsto (fun x : ℝ => ∫ t in Set.Ioo (0 : ℝ) 1, G (x / t) / G x) atTop
      (𝓝 (1 / (1 - ρ))) := by
  let β := (ρ + 1) / 2
  have hβ : 0 ≤ β := by dsimp [β]; linarith
  have hρβ : ρ < β := by dsimp [β]; linarith
  have hβ1 : β < 1 := by dsimp [β]; linarith
  have hlt : (2 : ℝ) ^ ρ < (2 : ℝ) ^ β :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hρβ
  obtain ⟨A₀, hA₀⟩ := eventually_atTop.1
    ((hG.2 2 (by norm_num)).eventually (gt_mem_nhds hlt) |>.and hG.1)
  let A := max A₀ 1
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hstep : ∀ y, A ≤ y → G (2 * y) ≤ (2 : ℝ) ^ β * G y := by
    intro y hy
    obtain ⟨hr, hp⟩ := hA₀ y ((le_max_left _ _).trans hy)
    exact ((div_lt_iff₀ hp).1 hr).le
  have hbound : ∀ᶠ x in atTop, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ‖G (x / t) / G x‖ ≤ (2 : ℝ) ^ β * t ^ (-β) := by
    filter_upwards [eventually_ge_atTop A, hG.1] with x hx hGx t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hnn _) hGx.le)]
    exact monotone_dyadic_upper_aux hmono hA hβ hstep hx hGx ht.1 ht.2.le
  have hlim : Tendsto (fun x : ℝ => ∫ t in Set.Ioo (0 : ℝ) 1, G (x / t) / G x)
      atTop (𝓝 (∫ t in Set.Ioo (0 : ℝ) 1, t ^ (-ρ))) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict (Set.Ioo (0 : ℝ) 1)) (fun t => (2 : ℝ) ^ β * t ^ (-β))
    · exact Eventually.of_forall fun x =>
        ((hmono.measurable.comp (measurable_const.div measurable_id)).div_const
          (G x)).aestronglyMeasurable
    · exact hbound.mono fun x hx =>
        (ae_restrict_mem measurableSet_Ioo).mono fun t ht => hx t ht
    · exact ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2
        (by linarith : -1 < -β)).const_mul _
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have h := hG.2 (1 / t) (one_div_pos.2 ht.1)
      have heq : (1 / t) ^ ρ = t ^ (-ρ) := by
        rw [one_div, Real.inv_rpow ht.1.le, Real.rpow_neg ht.1.le]
      rw [heq] at h
      simpa only [one_div_mul_eq_div] using h
  have hint : (∫ t in Set.Ioo (0 : ℝ) 1, t ^ (-ρ)) = 1 / (1 - ρ) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by linarith : -1 < -ρ)),
      Real.zero_rpow (by linarith : -ρ + 1 ≠ 0)]
    simp only [Real.one_rpow, sub_zero]
    rw [show -ρ + 1 = 1 - ρ by ring]
  rwa [hint] at hlim

private theorem first_exp_integral {s : ℝ} (hs : s ≠ 0) (y : ℝ) :
    (∫ t in Set.Ioo (0 : ℝ) 1, y ^ 2 * Real.exp (-s * t * y)) =
      y * (1 - Real.exp (-s * y)) / s := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  let P : ℝ → ℝ := fun t => -y * Real.exp (-s * t * y) / s
  have hd : ∀ t : ℝ, HasDerivAt P (y ^ 2 * Real.exp (-s * t * y)) t := by
    intro t
    have h₁ := (((hasDerivAt_id t).const_mul (-s)).mul_const y).exp
    convert (h₁.const_mul (-y)).div_const s using 1 <;> dsimp [P]
    all_goals field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  dsimp [P]
  simp only [mul_zero, zero_mul, Real.exp_zero]
  field_simp
  ring



private theorem first_defect_eq_integrated_laplace {ν : Measure ℤ}
    [IsProbabilityMeasure ν] (hint : Integrable (fun z : ℤ => (z : ℝ)) ν)
    {s : ℝ} (hs : 0 < s) :
    (∫ z : ℤ, |(z : ℝ)| * (1 - Real.exp (-s * |(z : ℝ)|)) ∂ν) / s =
      ∫ t in Set.Ioo (0 : ℝ) 1,
        BGW.Analysis.RegularVariation.KaramataTransforms.laplace
          (LaplaceExpansion.secondMomentMeasure ν) (s * t) := by
  let m : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let k : ℤ × ℝ → ℝ := fun p =>
    (p.1 : ℝ) ^ 2 * Real.exp (-s * p.2 * |(p.1 : ℝ)|)
  have hexp : Integrable (fun z : ℤ => Real.exp (-s * |(z : ℝ)|)) ν := by
    refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg (z : ℝ)])
  have hAbsExp : Integrable (fun z : ℤ => |(z : ℝ)| *
      Real.exp (-s * |(z : ℝ)|)) ν := by
    apply Integrable.mono' hint.abs (by fun_prop)
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (abs_nonneg _), abs_of_pos (Real.exp_pos _)]
    calc
      |(z : ℝ)| * Real.exp (-s * |(z : ℝ)|) ≤ |(z : ℝ)| * 1 := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg (z : ℝ)])
      _ = |(z : ℝ)| := mul_one _
  have hR : Integrable (fun z : ℤ => |(z : ℝ)| *
      (1 - Real.exp (-s * |(z : ℝ)|)) / s) ν := by
    apply (hint.abs.sub hAbsExp).div_const s |>.congr
    filter_upwards [] with z
    simp only [Pi.sub_apply]
    ring
  have hki : Integrable k (ν.prod m) := by
    apply (integrable_prod_iff (by fun_prop : AEStronglyMeasurable k (ν.prod m))).2
    constructor
    · exact Eventually.of_forall fun z =>
        (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
          (Continuous.intervalIntegrable (by fun_prop) 0 1)
    · apply hR.congr
      exact Eventually.of_forall fun z => by
        have heq : (∫ t, ‖k (z, t)‖ ∂m) = ∫ t, k (z, t) ∂m := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          dsimp [k]
          rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
        dsimp only
        rw [heq]
        simpa only [k, m, sq_abs] using (first_exp_integral hs.ne' |(z : ℝ)|).symm
  have hswap := integral_integral_swap (f := fun z t => k (z, t)) hki
  have hleft : (∫ z, ∫ t, k (z, t) ∂m ∂ν) =
      (∫ z : ℤ, |(z : ℝ)| * (1 - Real.exp (-s * |(z : ℝ)|)) ∂ν) / s := by
    rw [← integral_div]
    exact integral_congr_ae (Eventually.of_forall fun z => by
      simpa only [k, m, sq_abs] using first_exp_integral hs.ne' |(z : ℝ)|)
  rw [hleft] at hswap
  exact hswap.trans (integral_congr_ae (Eventually.of_forall fun t => by
    dsimp only
    rw [LaplaceExpansion.secondMomentMeasure_laplace]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      dsimp [k]
      ring_nf))



private theorem sizeBiased_comparison_of_infinite {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a)
    (hsq : ¬ Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepLaw μ))
    (hK : BGW.Analysis.RegularVariation.KaramataTransforms.RegularlyVarying
      (truncSecondMoment (stepLaw μ)) (2 - α)) :
    Tendsto (fun s : ℝ =>
      (∫ z : ℤ, ((z : ℝ) + 1) * (1 - Real.exp (-s * (z : ℝ))) ∂stepLaw μ) /
        (s * truncSecondMoment (stepLaw μ) (1 / s)))
      (𝓝[>] 0) (𝓝 (Real.Gamma (3 - α) / (α - 1))) := by
  let ν := stepLaw μ
  let M := LaplaceExpansion.secondMomentMeasure ν
  let K := truncSecondMoment ν
  let L := BGW.Analysis.RegularVariation.KaramataTransforms.laplace M
  let A : ℝ → ℝ := fun s =>
    ∫ z : ℤ, ((z : ℝ) + 1) * (1 - Real.exp (-s * (z : ℝ))) ∂ν
  let B : ℝ → ℝ := fun s =>
    ∫ z : ℤ, |(z : ℝ)| * (1 - Real.exp (-s * |(z : ℝ)|)) ∂ν
  let F : ℝ → ℝ := fun s => ∫ z : ℤ, 1 - Real.exp (-s * |(z : ℝ)|) ∂ν
  let C : ℝ := ∫ z : ℤ, |(z : ℝ)| ∂ν
  have hint : Integrable (fun z : ℤ => (z : ℝ)) ν := integrable_stepLaw h.critical
  have hKinf : Tendsto K atTop atTop := GaussianBranch.truncSecondMoment_tendsto_atTop hsq
  have hU : BGW.Analysis.RegularVariation.KaramataTransforms.RegularlyVarying
      (BGW.Analysis.RegularVariation.KaramataTransforms.cumulative M) (2 - α) := by
    have heq : BGW.Analysis.RegularVariation.KaramataTransforms.cumulative M = K :=
      funext (LaplaceExpansion.secondMomentMeasure_cumulative ν)
    rwa [heq]
  have hfinite : ∀ s : ℝ, 0 < s → IntegrableOn (fun y : ℝ => Real.exp (-s * y))
      (Set.Ici 0) M := fun _ hs => LaplaceExpansion.secondMomentMeasure_laplace_integrable ν hs
  have hD : Tendsto (fun x : ℝ => L (1 / x) / K x) atTop
      (𝓝 (Real.Gamma (3 - α))) := by
    have hd := BGW.Analysis.RegularVariation.KaramataTransforms.laplace_abelian_ratio M
      (by linarith [h.alpha_mem.2] : 0 ≤ 2 - α)
      (by linarith [h.alpha_mem.1] : 2 - α < 1) hfinite hU
    dsimp only [M] at hd
    dsimp only [L, K, M]
    simpa only [LaplaceExpansion.secondMomentMeasure_cumulative,
      show 1 + (2 - α) = 3 - α by ring] using hd
  let G : ℝ → ℝ := fun x => L (1 / max x 1)
  have hmax : ∀ x : ℝ, 0 < max x 1 := fun x => lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hnn : ∀ x, 0 ≤ G x := fun _ => integral_nonneg fun _ => Real.exp_nonneg _
  have hmono : Monotone G := by
    intro x y hxy
    apply setIntegral_mono_on (hfinite _ (by positivity)) (hfinite _ (by positivity))
      measurableSet_Ici
    intro z hz
    apply Real.exp_le_exp.2
    have hinv := one_div_le_one_div_of_le (hmax x) (max_le_max hxy le_rfl)
    have hz0 : 0 ≤ z := hz
    nlinarith
  have hG : BGW.Analysis.RegularVariation.KaramataTransforms.RegularlyVarying G (2 - α) := by
    apply hU.of_ratio (C := Real.Gamma (3 - α))
      (Real.Gamma_pos_of_pos (by linarith [h.alpha_mem.2]))
    apply hD.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    dsimp [G]
    rw [max_eq_left hx, LaplaceExpansion.secondMomentMeasure_cumulative]
  have hInt := first_reciprocal_integral_ratio_limit hnn hmono hG
    (by linarith [h.alpha_mem.2] : 0 ≤ 2 - α)
    (by linarith [h.alpha_mem.1] : 2 - α < 1)
  have hInt' : Tendsto (fun x : ℝ => B (1 / x) / ((1 / x) * L (1 / x))) atTop
      (𝓝 (1 / (1 - (2 - α)))) := by
    apply hInt.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    symm
    calc
      B (1 / x) / ((1 / x) * L (1 / x)) = (B (1 / x) / (1 / x)) / L (1 / x) := by ring
      _ = (∫ t in Set.Ioo (0 : ℝ) 1, G (x / t)) / G x := by
        dsimp [B]
        rw [first_defect_eq_integrated_laplace hint (one_div_pos.2 hx0)]
        dsimp [G]
        rw [max_eq_left hx]
        congr 1
        apply setIntegral_congr_fun measurableSet_Ioo
        intro t ht
        have hxt : 1 ≤ x / t := (le_div_iff₀ ht.1).2 (by simpa using ht.2.le.trans hx)
        dsimp only
        rw [max_eq_left hxt]
        congr 1
        field_simp
      _ = ∫ t in Set.Ioo (0 : ℝ) 1, G (x / t) / G x := by
        rw [integral_div]
  have hprod := hInt'.mul hD
  have hB0 : Tendsto (fun s : ℝ => B s / (s * K (1 / s))) (𝓝[>] 0)
      (𝓝 (Real.Gamma (3 - α) / (α - 1))) := by
    have hp := hprod.comp tendsto_inv_nhdsGT_zero
    have hval : 1 / (1 - (2 - α)) * Real.Gamma (3 - α) =
        Real.Gamma (3 - α) / (α - 1) := by
      rw [show 1 - (2 - α) = α - 1 by ring]
      ring
    rw [hval] at hp
    apply hp.congr'
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      tendsto_inv_nhdsGT_zero.eventually hG.1,
      (hKinf.comp tendsto_inv_nhdsGT_zero).eventually_gt_atTop 0] with s hs hs1 hLs hKs
    change 0 < s at hs
    change s < 1 at hs1
    change 0 < G s⁻¹ at hLs
    change 0 < K s⁻¹ at hKs
    have hsin : 1 ≤ s⁻¹ := (one_le_inv₀ hs).2 hs1.le
    dsimp [G] at hLs
    rw [max_eq_left hsin] at hLs
    simp only [one_div, inv_inv] at hLs
    simp only [Function.comp_def, one_div, inv_inv]
    field_simp [hLs.ne', hKs.ne']
  have hexp (s : ℝ) (hs : 0 < s) :
      Integrable (fun z : ℤ => Real.exp (-s * |(z : ℝ)|)) ν := by
    refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg (z : ℝ)])
  have hAbsExp (s : ℝ) (hs : 0 < s) : Integrable (fun z : ℤ => |(z : ℝ)| *
      Real.exp (-s * |(z : ℝ)|)) ν := by
    apply Integrable.mono' hint.abs (by fun_prop)
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (abs_nonneg _), abs_of_pos (Real.exp_pos _)]
    calc
      |(z : ℝ)| * Real.exp (-s * |(z : ℝ)|) ≤ |(z : ℝ)| * 1 := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg (z : ℝ)])
      _ = |(z : ℝ)| := mul_one _
  have hnull : ∀ᵐ z : ℤ ∂ν, (-1 : ℤ) ≤ z := by
    rw [ae_iff]
    have heq : {z : ℤ | ¬(-1 : ℤ) ≤ z} = {z : ℤ | z < -1} := by
      ext y
      simp
    rw [heq]
    exact stepLaw_lt_neg_one μ
  have herror : ∀ s : ℝ, 0 < s → s < 1 → |A s - B s| ≤ 2 * s * C := by
    intro s hs hs1
    have hplus : Integrable (fun z : ℤ => (z : ℝ) + 1) ν :=
      hint.add (integrable_const 1)
    have hplusExp : Integrable (fun z : ℤ => ((z : ℝ) + 1) *
        Real.exp (-s * (z : ℝ))) ν := by
      apply Integrable.mono' hplus.abs (by fun_prop)
      filter_upwards [hnull] with z hz
      obtain rfl | hz0 : z = -1 ∨ 0 ≤ z := by omega
      · simp
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc
        |(z : ℝ) + 1| * Real.exp (-s * (z : ℝ)) ≤ |(z : ℝ) + 1| * 1 := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          exact Real.exp_le_one_iff.2 (by
            have hzreal : (0 : ℝ) ≤ z := by exact_mod_cast hz0
            nlinarith [mul_nonneg hs.le hzreal])
        _ = |(z : ℝ) + 1| := mul_one _
    have hA : Integrable (fun z : ℤ => ((z : ℝ) + 1) *
        (1 - Real.exp (-s * (z : ℝ)))) ν := by
      apply (hplus.sub hplusExp).congr
      filter_upwards [] with z
      simp only [Pi.sub_apply]
      ring
    have hB : Integrable (fun z : ℤ => |(z : ℝ)| *
        (1 - Real.exp (-s * |(z : ℝ)|))) ν := by
      apply (hint.abs.sub (hAbsExp s hs)).congr
      filter_upwards [] with z
      simp only [Pi.sub_apply]
      ring
    dsimp only [A, B, C]
    rw [← integral_sub hA hB]
    calc
      |∫ z : ℤ, ((z : ℝ) + 1) * (1 - Real.exp (-s * (z : ℝ))) -
          |(z : ℝ)| * (1 - Real.exp (-s * |(z : ℝ)|)) ∂ν| ≤
          ∫ z : ℤ, |((z : ℝ) + 1) * (1 - Real.exp (-s * (z : ℝ))) -
            |(z : ℝ)| * (1 - Real.exp (-s * |(z : ℝ)|))| ∂ν :=
        abs_integral_le_integral_abs
      _ ≤ ∫ z : ℤ, 2 * s * |(z : ℝ)| ∂ν := by
        refine integral_mono_ae (hA.sub hB).abs (hint.abs.const_mul (2 * s)) ?_
        filter_upwards [hnull] with z hz
        obtain rfl | hz0 : z = -1 ∨ 0 ≤ z := by omega
        · simp only [Int.cast_neg, Int.cast_one, abs_neg, abs_one]
          ring_nf
          have heTop := Real.exp_lt_one_iff.mpr (show -s < 0 by linarith)
          rw [abs_of_neg (by linarith [Real.add_one_le_exp (-s)] :
            -1 + Real.exp (-s) < 0)]
          have he := Real.add_one_le_exp (-s)
          linarith
        have hzreal : (0 : ℝ) ≤ z := by exact_mod_cast hz0
        rw [abs_of_nonneg hzreal]
        have he : 0 ≤ 1 - Real.exp (-s * (z : ℝ)) := by
          have := Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) hzreal)
          linarith
        have he' := Real.add_one_le_exp (-s * (z : ℝ))
        rw [show ((z : ℝ) + 1) * (1 - Real.exp (-s * (z : ℝ))) -
          (z : ℝ) * (1 - Real.exp (-s * (z : ℝ))) =
            1 - Real.exp (-s * (z : ℝ)) by ring, abs_of_nonneg he]
        nlinarith [mul_nonneg hs.le hzreal]
      _ = 2 * s * ∫ z : ℤ, |(z : ℝ)| ∂ν := integral_const_mul _ _
  have hKtop : Tendsto (fun s : ℝ => K (1 / s)) (𝓝[>] 0) atTop := by
    simpa only [Function.comp_def, one_div] using hKinf.comp tendsto_inv_nhdsGT_zero
  have hC0 : Tendsto (fun s : ℝ => (2 * C) / K (1 / s)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hKtop
  have hE0 : Tendsto (fun s : ℝ => (A s - B s) / (s * K (1 / s)))
      (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero_norm' _ hC0
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      hKtop.eventually_gt_atTop 0] with s hs hs1 hKs
    change 0 < s at hs
    change s < 1 at hs1
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hs hKs)]
    apply (div_le_iff₀ (mul_pos hs hKs)).2
    calc
      |A s - B s| ≤ 2 * s * C := herror s hs hs1
      _ = ((2 * C) / K (1 / s)) * (s * K (1 / s)) := by
        field_simp [hs.ne', hKs.ne']
  have hsum := hB0.add hE0
  have heq : (fun s : ℝ => A s / (s * K (1 / s))) = fun s =>
      B s / (s * K (1 / s)) + (A s - B s) / (s * K (1 / s)) := by
    funext s
    ring
  rw [heq]
  convert hsum using 1
  simp only [add_zero]



/-- [Kortchemski2017], Laplace form of `eq:equiv3`, including finite and infinite variance
at `α=2`. As `s↓0`, `1-E[exp(-s(X*-1))]` divided by `s * K(1/s)` tends to
`Γ(3-α)/(α-1)`, where `K` is the truncated second moment of the offspring step law.
For `s>0`, `sizeBiased_zero` makes `k=0` negligible, so the integrand is almost everywhere
at most one and the Bochner integral is genuine. -/
theorem sizeBiasedLaplace_sub_one_comparison {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) :
    let hm : offspringMean μ.toMeasure = 1 :=
      (isCritical_iff_offspringMean_eq_one μ).mp h.critical
    Tendsto (fun s : ℝ =>
      (1 - ∫ k : ℕ, Real.exp (-s * ((k : ℝ) - 1)) ∂
        (sizeBiased μ.toMeasure (by rw [hm]; exact one_ne_zero)
          (by rw [hm]; exact ENNReal.one_ne_top)).toMeasure) /
        (s * truncSecondMoment (stepLaw μ) (1 / s)))
      (𝓝[>] 0) (𝓝 (Real.Gamma (3 - α) / (α - 1))) := by
  dsimp only
  by_cases hsq : Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepLaw μ)
  · apply (sizeBiased_comparison_of_integrable_sq h hsq).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [sizeBiased_laplace_sub_one_eq μ h.critical hs]
  · have hatt : IsStableAttracted (stepLaw μ) α
        (Probability.RandomWalk.mean (stepLaw μ)) a := by
      rw [mean_stepLaw h.critical]
      exact stableDomain_isStableAttracted h
    have hint : Integrable (fun z : ℤ => (z : ℝ)) (stepLaw μ) := integrable_stepLaw h.critical
    rcases lt_or_eq_of_le h.alpha_mem.2 with hα | hα
    · have hT := DomainCriterion.rightTail_regularlyVarying hatt (stepLaw_lt_neg_one μ)
        hint hsq hα
      have hK := LaplaceExpansion.truncatedMoment_regularlyVarying (stepLaw_lt_neg_one μ)
        h.alpha_mem.1 hα hT
      apply (sizeBiased_comparison_of_infinite h hsq hK).congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [sizeBiased_laplace_sub_one_eq μ h.critical hs]
    · subst α
      have hKs := DomainCriterion.truncSecondMoment_slowlyVarying_unbounded hatt hint hsq
      have hK : BGW.Analysis.RegularVariation.KaramataTransforms.RegularlyVarying
          (truncSecondMoment (stepLaw μ)) (2 - 2) := by
        rw [sub_self]
        apply BGW.Analysis.RegularVariation.KaramataTransforms.regularlyVarying_zero_iff.mpr
        exact ⟨hKs.2.eventually_gt_atTop 0, hKs.1⟩
      apply (sizeBiased_comparison_of_infinite h hsq hK).congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [sizeBiased_laplace_sub_one_eq μ h.critical hs]


private theorem spineBranchingLaw_chernoff {μ : PMF ℕ} (hc : IsCritical μ)
    (g : ℕ) {s b : ℝ} (hs : 0 ≤ s) :
    (spineBranchingLaw μ hc g).real {k | (k : ℝ) ≤ b} ≤
      Real.exp (s * b) *
        (∫ k : ℕ, Real.exp (-s * ((k : ℝ) - 1)) ∂
          (sizeBiased μ.toMeasure
            ((isCritical_iff_offspringMean_eq_one μ).mp hc ▸ one_ne_zero)
            ((isCritical_iff_offspringMean_eq_one μ).mp hc ▸
              ENNReal.one_ne_top)).toMeasure) ^ g := by
  let hm : offspringMean μ.toMeasure = 1 := (isCritical_iff_offspringMean_eq_one μ).mp hc
  have hzero : (sizeBiased μ.toMeasure (by rw [hm]; exact one_ne_zero)
      (by rw [hm]; exact ENNReal.one_ne_top)).toMeasure {0} = 0 := by
    rw [PMF.toMeasure_apply_singleton, sizeBiased_zero]
    simp
  unfold spineBranchingLaw
  dsimp only
  simpa only [hm] using OffSpineAux.pi_natSum_chernoff
    (sizeBiased μ.toMeasure (by rw [hm]; exact one_ne_zero)
      (by rw [hm]; exact ENNReal.one_ne_top)).toMeasure hzero hs

private theorem exists_sizeBiased_laplace_defect_lower_bound {μ : PMF ℕ} {α : ℝ}
    {a : ℕ → ℝ} (h : StableDomain μ α a) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ s : ℝ in 𝓝[>] 0,
      c * s * truncSecondMoment (stepLaw μ) (1 / s) ≤
        1 - ∫ k : ℕ, Real.exp (-s * ((k : ℝ) - 1)) ∂
          (sizeBiased μ.toMeasure
            ((isCritical_iff_offspringMean_eq_one μ).mp h.critical ▸ one_ne_zero)
            ((isCritical_iff_offspringMean_eq_one μ).mp h.critical ▸
              ENNReal.one_ne_top)).toMeasure := by
  let hm : offspringMean μ.toMeasure = 1 :=
    (isCritical_iff_offspringMean_eq_one μ).mp h.critical
  let L : ℝ := Real.Gamma (3 - α) / (α - 1)
  have hL : 0 < L := div_pos
    (Real.Gamma_pos_of_pos (by linarith [h.alpha_mem.2])) (by linarith [h.alpha_mem.1])
  have hlim := sizeBiasedLaplace_sub_one_comparison h
  have hpos : ∀ᶠ s : ℝ in 𝓝[>] 0,
      0 < s * truncSecondMoment (stepLaw μ) (1 / s) := by
    filter_upwards [self_mem_nhdsWithin,
      hlim.eventually (Ioi_mem_nhds (half_lt_self hL))] with s hs hratio
    have hnn : 0 ≤ s * truncSecondMoment (stepLaw μ) (1 / s) :=
      mul_nonneg hs.le (by
        unfold truncSecondMoment
        exact setIntegral_nonneg MeasurableSet.of_discrete fun z _ => sq_nonneg (z : ℝ))
    have hne : s * truncSecondMoment (stepLaw μ) (1 / s) ≠ 0 := by
      intro hz
      rw [hz, div_zero] at hratio
      linarith
    exact lt_of_le_of_ne hnn (Ne.symm hne)
  refine ⟨L / 2, half_pos hL, ?_⟩
  filter_upwards [hlim.eventually (Ioi_mem_nhds (half_lt_self hL)), hpos] with s hratio hden
  simpa only [L, mul_assoc] using (lt_div_iff₀ hden).mp hratio |>.le



private theorem exists_spine_chernoff_moment {μ : PMF ℕ} {α : ℝ}
    {a : ℕ → ℝ} (h : StableDomain μ α a) :
    ∃ c η : ℝ, 0 < c ∧ 0 < η ∧ ∀ (g : ℕ) (s b : ℝ), 0 < s → s < η →
      (spineBranchingLaw μ h.critical g).real {k | (k : ℝ) ≤ b} ≤
        Real.exp (s * b - (g : ℝ) * c * s * truncSecondMoment (stepLaw μ) (1 / s)) := by
  obtain ⟨c, hc, hdef⟩ := exists_sizeBiased_laplace_defect_lower_bound h
  obtain ⟨η, hη, hηdef⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hdef)
  refine ⟨c, η, hc, hη, fun g s b hs hsmall => ?_⟩
  have hball : s ∈ Metric.ball (0 : ℝ) η := by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hs] using hsmall
  have hbound := hηdef hball (show s ∈ Set.Ioi (0 : ℝ) from hs)
  let D := c * s * truncSecondMoment (stepLaw μ) (1 / s)
  let L := ∫ k : ℕ, Real.exp (-s * ((k : ℝ) - 1)) ∂
    (sizeBiased μ.toMeasure
      ((isCritical_iff_offspringMean_eq_one μ).mp h.critical ▸ one_ne_zero)
      ((isCritical_iff_offspringMean_eq_one μ).mp h.critical ▸ ENNReal.one_ne_top)).toMeasure
  have hL : 0 ≤ L := integral_nonneg fun _ => Real.exp_nonneg _
  have hLD : L ≤ Real.exp (-D) := by
    change D ≤ 1 - L at hbound
    linarith only [hbound, Real.add_one_le_exp (-D)]
  calc
    _ ≤ Real.exp (s * b) * L ^ g := spineBranchingLaw_chernoff h.critical g hs.le
    _ ≤ Real.exp (s * b) * (Real.exp (-D)) ^ g :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL hLD _) (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      dsimp [D]
      ring


/-- [Kortchemski2017], `lem:inflame`: the integer technical core at the exact generation
`g` determined by `2*g*a n = u*n`. For fixed `c₀,C₀>0` and `α₁>α`, one positive
`γ,C₁,C₂` works throughout the paper's lower-window condition and the complete
inverse-norming interval for `t`. -/
theorem exists_offSpineCount_smallBall_bound {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) {δ : ℝ} (hδ : 1 < δ) (hδα : δ < α)
    {c₀ C₀ α₁ : ℝ} (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hα₁ : α < α₁) :
    ∃ γ C₁ C₂ : ℝ, 0 < γ ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (n g : ℕ) (u t : ℝ), 1 ≤ n → 2 ≤ u → u ≤ a n →
        (2 * g : ℝ) * a n = u * n →
        c₀ * u * n / a n ≤ u ^ (δ - 1) * a n →
        1 ≤ t →
        t ≤ (BGW.StableTrees.Scalar.inverseNorming a (u ^ (δ - 1) * a n) : ℝ) /
          (BGW.StableTrees.Scalar.inverseNorming a (c₀ * u * n / a n) : ℝ) →
        (spineBranchingLaw μ h.critical g).real
          {k | (k : ℝ) ≤ C₀ * u ^ (δ - 1) * a n / t ^ (1 / α₁)} ≤
            C₁ * Real.exp (-C₂ * u ^ δ * t ^ γ) := by
  obtain ⟨c, η, hc, hη, hchern⟩ := exists_spine_chernoff_moment h
  exact OffSpineAux.exists_smallBall_bound h hδ hδα hα₁ hc₀ hC₀ hc hη
    (fun _ _ => measureReal_le_one) hchern

/-- [Kortchemski2017], `lem:exp`. Multiplying by `n`, the capped reciprocal inverse-norming
`lintegral` at the integer generation `g` is at most `C₁ exp(-C₂u^δ)`. The cap is the
large-branching threshold; there is no lower-window premise in this assembled estimate. -/
theorem exists_offSpine_inverseNorming_bound {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) {δ : ℝ} (hδ : 1 < δ) (hδα : δ < α) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (n g : ℕ) (u : ℝ), 1 ≤ n → 2 ≤ u → u ≤ a n →
        (2 * g : ℝ) * a n = u * n →
        (n : ℝ≥0∞) * (∫⁻ k : ℕ,
          (if (k : ℝ) ≤ u ^ (δ - 1) * a n then
            ENNReal.ofReal (1 / (BGW.StableTrees.Scalar.inverseNorming a (k : ℝ) : ℝ)) else 0)
          ∂spineBranchingLaw μ h.critical g) ≤
            ENNReal.ofReal (C₁ * Real.exp (-C₂ * u ^ δ)) := by
  let b := α + 1
  have hb : α < b := by dsimp [b]; linarith
  have hb0 : 0 < b := by linarith [h.alpha_mem.1]
  obtain ⟨c, η, hc, hη, hchern⟩ := exists_spine_chernoff_moment h
  obtain ⟨c₀, B₁, d₁, hc₀, hB₁, hd₁, hlo⟩ :=
    OffSpineAux.exists_offSpine_low_window h hδ hδα hc hη hchern
  obtain ⟨K, hK, hpot⟩ := OffSpineAux.exists_inverseNorming_ratio_le h hb
  obtain ⟨γ, C, d, hγ, hC, hd, hsmall⟩ :=
    exists_offSpineCount_smallBall_bound h hδ hδα hc₀
      (Real.rpow_pos_of_pos hK (1 / b)) hb
  obtain ⟨A, hA, hdyadic⟩ := OffSpineAux.exists_exp_dyadic_bound hd hγ
  obtain ⟨L, hL, hI⟩ := exists_le_inverseNorming_norming h
  let B₂ := (1 / L) * (4 * (C * A))
  let d₂ := d / 2
  let D := min d₁ d₂
  have hB₂ : 0 < B₂ := by dsimp [B₂]; positivity
  have hD : 0 < D := lt_min hd₁ (half_pos hd)
  refine ⟨B₁ + B₂, D, add_pos hB₁ hB₂, hD, ?_⟩
  intro n g u hn hu hua hg
  let X := u ^ (δ - 1) * a n
  let Y := c₀ * u * n / a n
  let ν := spineBranchingLaw μ h.critical g
  have hu0 : 0 < u := by linarith
  have han := h.pos n hn
  have hY : 0 < Y := by dsimp [Y]; positivity
  have huδ := Real.one_le_rpow (show 1 ≤ u by linarith) (show 0 ≤ δ by linarith)
  have hnaX : a n ≤ X :=
    le_mul_of_one_le_left han.le (Real.one_le_rpow (by linarith) (by linarith))
  have hmon : (inverseNorming a (a n) : ℝ) ≤ (inverseNorming a X : ℝ) := by
    exact_mod_cast OffSpineAux.inverseNorming_mono h hnaX
  have hIX : (n : ℝ) ≤ (1 / L) * (inverseNorming a X : ℝ) := by
    rw [one_div_mul_eq_div]
    apply (le_div_iff₀ hL).2
    simpa only [mul_comm] using (hI n hn).trans hmon
  have hmid := OffSpineAux.offSpine_middle_lintegral h hb0 hK hpot (ν := ν) hY
    (show 0 ≤ (C * A) * Real.exp (-d₂ * u ^ δ) by positivity)
    (one_div_nonneg.mpr hL.le) hIX
    (fun j hw ht => by
      have ht₁ : 1 ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have hp := hsmall n g u ((2 : ℝ) ^ j) hn hu hua hg hw ht₁ ht
      have hh := hdyadic (u ^ δ) huδ j
      change ν.real {k | (k : ℝ) ≤ K ^ (1 / b) * X / ((2 : ℝ) ^ j) ^ (1 / b)} ≤ _
      have hx : K ^ (1 / b) * u ^ (δ - 1) * a n = K ^ (1 / b) * X := by dsimp [X]; ring
      rw [hx] at hp
      exact hp.trans ((mul_le_mul_of_nonneg_left hh hC.le).trans_eq (by
        dsimp [d₂]
        ring)))
  have heq : (1 / L) * (4 * ((C * A) * Real.exp (-d₂ * u ^ δ))) =
      B₂ * Real.exp (-d₂ * u ^ δ) := by dsimp [B₂]; ring
  rw [heq] at hmid
  refine (OffSpineAux.offSpine_split_lintegral ν n X Y (by positivity) (by positivity)
    (hlo n g u hn hu hua hg) hmid).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [add_mul]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ hB₁.le
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (min_le_left _ _)) (Real.rpow_nonneg hu0.le _))
  · apply mul_le_mul_of_nonneg_left _ hB₂.le
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (min_le_right _ _)) (Real.rpow_nonneg hu0.le _))

end BGW.Spine
