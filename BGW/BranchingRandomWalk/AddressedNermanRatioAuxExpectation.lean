/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.AddressedNermanRatioAuxRegroup
public import BGW.BranchingRandomWalk.AddressedNermanRatioAuxConstruction
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Discounted expectations of crossing characteristics

The mean reproduction measure reduces the discounted root expectation to a
single kernel integral over the birth ages.
-/

public section

noncomputable section

open BGW.LocallyFinite Function Filter MeasureTheory
open scoped ENNReal BigOperators

namespace BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess

open scoped Classical in
/-- The contribution to a characteristic at local time `t` from a child born at age `a`. -/
@[expose] def crossingKernel (K : ℝ → ℝ) (t a : ℝ) : ℝ≥0∞ :=
  if t < a then ENNReal.ofReal (K (t - a)) else 0

private theorem measurable_crossingKernel {K : ℝ → ℝ} (hK : Measurable K) :
    Measurable (uncurry (crossingKernel K)) :=
  ((hK.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal).ite
    (measurableSet_lt measurable_fst measurable_snd) measurable_const

/-- At nonnegative times a finite weighted crossing sum is the integral over its litter. -/
theorem weightedCrossing_eq_litterIntegral (ω : ReproductionField) (u : Address)
    (K : ℝ → ℝ) (hK : Measurable K) (hKpos : ∀ x < 0, 0 ≤ K x)
    (hf : (ladderChildren ω u).Finite) (t : ℝ) (ht : 0 ≤ t) :
    weightedCrossing ω K u t =
      (∫⁻ a, crossingKernel K t a ∂AddressedReproduction.litterMeasure
        (ladderReproduction u ω)).toReal := by
  classical
  let S := ladderChildren ω u
  let l := hf.toFinset.sort (· ≤ ·)
  let A : ℝ → ℝ≥0∞ := crossingKernel K t
  let f (v : Address) := A (ladderAge u v ω)
  have hm : Measurable A := (measurable_crossingKernel hK).comp measurable_prodMk_left
  have hsum : ∑ i : Fin l.length, f (l.get i) = ∑ v ∈ hf.toFinset, f v := by
    refine Finset.sum_bij (fun i _ => l.get i) ?_ ?_ ?_ (by simp)
    · intro i _
      exact (Finset.mem_sort _).mp (List.get_mem l i)
    · intro i _ j _ hij
      exact (Finset.sort_nodup _ _).injective_get hij
    · intro v hv
      have hv' : v ∈ l := (Finset.mem_sort (· ≤ ·)).mpr hv
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp hv'
      exact ⟨i, Finset.mem_univ _, hi⟩
  rw [ladderReproduction, ladderChildrenList, dite_eq_left hf,
    AddressedReproduction.litterMeasure_eq]
  change weightedCrossing ω K u t =
    (∫⁻ a, A a ∂∑ i : Fin l.length,
      (Measure.dirac (active (ofActive l.length (fun j => ladderAge u (l.get j) ω)) i))).toReal
  rw [lintegral_finsetSum_measure]
  simp_rw [lintegral_dirac' _ hm, active_ofActive]
  rw [hsum, weightedCrossing, ite_eq_left ht]
  have hs : (∑' v : Address, {v | v ∈ S ∧ t < ladderAge u v ω}.indicator (fun v =>
      K (t - ladderAge u v ω)) v) = ∑ v ∈ hf.toFinset, (f v).toReal := by
    rw [sum_eq_tsum_indicator]
    apply tsum_congr
    intro v
    by_cases hv : v ∈ S
    · by_cases ha : t < ladderAge u v ω
      · simp [f, A, crossingKernel, S, hv, ha, hf.coe_toFinset,
          ENNReal.toReal_ofReal (hKpos _ (sub_neg.mpr ha))]
      · simp [f, A, crossingKernel, ha, Set.indicator_apply]
    · simp [S, hv, hf.coe_toFinset]
  rw [hs, ENNReal.toReal_sum]
  intro v _
  simp only [f, A, crossingKernel]
  split <;> simp

/-- Tonelli's formula for the discounted expectation, expressed through the mean litter law. -/
theorem discountedExpectation_eq_kernel {Ω : Type*} [MeasurableSpace Ω]
    (M : AddressedReproduction Ω) (χ : AddressedReproduction.Characteristic Ω)
    (hm : ∀ t : ℝ, Measurable (fun p => χ p [] t)) (h0 : ∀ p t, 0 ≤ χ p [] t)
    (hr : Measurable (M.reproduction [])) (hi : M.HasReproductionIntensity)
    (hfin : M.intensity Set.univ ≠ ⊤)
    (K : ℝ → ℝ) (hK : Measurable K) (hKle : ∀ x < 0, K x ≤ 1)
    (hχ : ∀ᵐ p ∂M.law, ∀ t : ℝ, 0 ≤ t →
      χ p [] t = (∫⁻ a, crossingKernel K t a
        ∂AddressedReproduction.litterMeasure (M.reproduction [] p)).toReal) :
    M.discountedExpectation χ =
      (∫⁻ a, (∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-t)) * crossingKernel K t a ∂volume)
          ∂M.intensity).toReal := by
  let L (p : Ω) := AddressedReproduction.litterMeasure (M.reproduction [] p)
  let V (t : ℝ) := ∫⁻ a, crossingKernel K t a ∂M.intensity
  have hL : Measurable L := Measure.measurable_of_measurable_coe _ fun _ hA =>
    (measurable_litterMeasure_apply hA).comp hr
  have hbind : M.law.bind L = M.intensity := by
    apply Measure.ext
    intro A hA
    rw [Measure.bind_apply hA hL.aemeasurable]
    exact ((hasReproductionIntensity_iff M).mp hi A hA).symm
  have hk (t : ℝ) : Measurable (crossingKernel K t) :=
    (measurable_crossingKernel hK).comp measurable_prodMk_left
  have hle (t a : ℝ) : crossingKernel K t a ≤ 1 := by
    unfold crossingKernel
    split
    · rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (hKle _ (sub_neg.mpr ‹t < a›))
    · exact zero_le
  have hV (t : ℝ) : V t ≠ ⊤ :=
    ne_top_of_le_ne_top hfin ((lintegral_mono (hle t)).trans_eq (by simp))
  have hmean {t : ℝ} (ht : 0 ≤ t) : (∫ p, χ p [] t ∂M.law) = (V t).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun p => h0 p t)
      (hm t).aestronglyMeasurable]
    apply congrArg ENNReal.toReal
    change (∫⁻ p, ENNReal.ofReal (χ p [] t) ∂M.law) = V t
    rw [show V t = ∫⁻ p, ∫⁻ a, crossingKernel K t a ∂L p ∂M.law by
      change (∫⁻ a, crossingKernel K t a ∂M.intensity) = _
      rw [← hbind, Measure.lintegral_bind hL.aemeasurable (hk t).aemeasurable]]
    apply lintegral_congr_ae
    filter_upwards [hχ] with p hp
    rw [hp t ht, ENNReal.ofReal_toReal]
    exact ne_top_of_le_ne_top (by simp [AddressedReproduction.litterMeasure_eq])
      (lintegral_mono (hle t))
  let vol := volume.restrict (Set.Ioi (0 : ℝ))
  let : IsFiniteMeasure M.intensity := ⟨lt_top_iff_ne_top.mpr hfin⟩
  let g (t : ℝ) := Real.exp (-t) * (V t).toReal
  have hg : Measurable g := by
    exact (measurable_id.neg.exp).mul
      ((measurable_crossingKernel hK).lintegral_prod_right').ennreal_toReal
  rw [M.discountedExpectation_eq]
  calc
    _ = ∫ t, g t ∂vol := by
      apply integral_congr_ae
      filter_upwards [self_mem_ae_restrict (μ := volume) measurableSet_Ioi] with t ht
      rw [hmean (le_of_lt ht)]
    _ = _ := by
      rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => by positivity)
        hg.aestronglyMeasurable]
      apply congrArg ENNReal.toReal
      calc
        _ = ∫⁻ t, ∫⁻ a, ENNReal.ofReal (Real.exp (-t)) * crossingKernel K t a
            ∂M.intensity ∂vol := by
          apply lintegral_congr
          intro t
          change ENNReal.ofReal (Real.exp (-t) * (V t).toReal) = _
          rw [ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.ofReal_toReal (hV t),
            lintegral_const_mul _ (hk t)]
        _ = _ := lintegral_lintegral_swap
          (((measurable_fst.neg.exp).ennreal_ofReal.mul
            (measurable_crossingKernel hK)).aemeasurable)


/-- Integrate the crossing contribution of a child over positive discounted local ages. -/
@[expose] def discountedKernel (K : ℝ → ℝ) (a : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) * crossingKernel K t a ∂volume

private theorem discountedKernel_eq_interval {K : ℝ → ℝ} (a : ℝ) :
    discountedKernel K a = ∫⁻ t in Set.Ioo 0 a,
      ENNReal.ofReal (Real.exp (-t) * K (t - a)) ∂volume := by
  have h : (fun t : ℝ => ENNReal.ofReal (Real.exp (-t)) * crossingKernel K t a) =
      (Set.Iio a).indicator (fun t => ENNReal.ofReal (Real.exp (-t) * K (t - a))) := by
    funext t
    by_cases ht : t < a <;>
      simp [crossingKernel, ht, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rw [discountedKernel, h, lintegral_indicator measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio, Set.inter_comm, Set.Ioi_inter_Iio]

private theorem lintegral_Ioo_eq_of_interval {a r : ℝ} (ha : 0 < a)
    {f : ℝ → ℝ} (hf : Measurable f) (h0 : ∀ t ∈ Set.Ioo 0 a, 0 ≤ f t)
    (hi : (∫ t in 0..a, f t) = r) (hr : 0 < r) :
    (∫⁻ t in Set.Ioo 0 a, ENNReal.ofReal (f t) ∂volume) = ENNReal.ofReal r := by
  have hpos : 0 ≤ᵐ[volume.restrict (Set.Ioo 0 a)] f := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
    exact h0 t ht
  rw [intervalIntegral.integral_of_le ha.le, integral_Ioc_eq_integral_Ioo,
    integral_eq_lintegral_of_nonneg_ae hpos hf.aestronglyMeasurable] at hi
  have htop : (∫⁻ t in Set.Ioo 0 a, ENNReal.ofReal (f t) ∂volume) ≠ ⊤ := by
    intro h
    rw [h, ENNReal.toReal_top] at hi
    exact hr.ne' hi.symm
  exact (ENNReal.ofReal_toReal htop).symm.trans (congrArg ENNReal.ofReal hi)

private theorem discountedKernel_count {a : ℝ} (ha : 0 < a) :
    discountedKernel (fun _ => 1) a = 1 - ENNReal.ofReal (Real.exp (-a)) := by
  have hle : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)
  rw [discountedKernel_eq_interval a]
  simp only [mul_one]
  rw [lintegral_Ioo_eq_of_interval ha (by fun_prop) (fun _ _ => Real.exp_nonneg _) ?_
    (sub_pos.mpr hle), ENNReal.ofReal_sub _ (Real.exp_nonneg _), ENNReal.ofReal_one]
  rw [intervalIntegral.integral_comp_neg, integral_exp, neg_zero, Real.exp_zero]

private theorem discountedKernel_exponential (a : ℝ) :
    discountedKernel Real.exp a = ENNReal.ofReal a * ENNReal.ofReal (Real.exp (-a)) := by
  rw [discountedKernel_eq_interval a]
  have he (t : ℝ) : Real.exp (-t) * Real.exp (t - a) = Real.exp (-a) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [he, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
    mul_comm (ENNReal.ofReal (Real.exp (-a)))]

private theorem discountedKernel_remainder {a : ℝ} (ha : 0 < a) :
    discountedKernel (fun x => -x * Real.exp x) a =
      ENNReal.ofReal (a ^ 2 / 2) * ENNReal.ofReal (Real.exp (-a)) := by
  rw [discountedKernel_eq_interval a]
  have h (t : ℝ) : Real.exp (-t) * (-(t - a) * Real.exp (t - a)) =
      (a - t) * Real.exp (-a) := by
    rw [neg_sub, ← mul_left_comm, ← Real.exp_add]
    have he : -t + (t - a) = -a := by ring
    rw [he]
  simp_rw [h, mul_comm (a - _) (Real.exp (-a)), ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rw [lintegral_const_mul _ (by fun_prop), mul_comm (ENNReal.ofReal (Real.exp (-a))),
    lintegral_Ioo_eq_of_interval (r := a ^ 2 / 2) ha (by fun_prop)
      (fun t ht => sub_nonneg.mpr ht.2.le) ?_ (by positivity)]
  have hm : IntervalIntegrable (fun t : ℝ => t) volume 0 a :=
    continuous_id.intervalIntegrable 0 a
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 a) hm,
    intervalIntegral.integral_const, integral_id]
  ring

/-- The count contribution integrated against the strict-ladder intensity. -/
theorem critical_discounted_count_kernel :
    (∫⁻ a, discountedKernel (fun _ => 1) a ∂intensity).toReal = 1 + Real.sqrt 2 := by
  have hp := intensity_ae_positive
  rw [lintegral_congr_ae (hp.mono fun _ ha => discountedKernel_count ha),
    lintegral_sub (by fun_prop) ?_
      (hp.mono fun _ ha => by simpa using
        ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha.le))),
    lintegral_const, one_mul, intensity_mass_eq]
  all_goals
    have hd : (∫⁻ a, ENNReal.ofReal (Real.exp (-a)) ∂intensity) = 1 := by
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
        intensity, withDensity_exp_neg_cancel]
      exact ageLaw_mass
    rw [hd]
    first
    | exact ENNReal.one_ne_top
    | have hsub : 0 ≤ 2 + Real.sqrt 2 - 1 := by linarith [Real.sqrt_nonneg 2]
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num : (0 : ℝ) ≤ 1),
        ENNReal.toReal_ofReal hsub]
      ring

/-- The exponential contribution integrated against the strict-ladder intensity. -/
theorem critical_discounted_exponential_kernel :
    (∫⁻ a, discountedKernel Real.exp a ∂intensity).toReal = Real.sqrt 2 / 2 := by
  rw [lintegral_congr_ae (Filter.Eventually.of_forall discountedKernel_exponential),
    discounted_lintegral_of_measurable _ (by fun_prop)]
  have h := ageLaw_lintegral_pow 1
  simp only [pow_one, Nat.factorial_one, Nat.cast_one] at h
  rw [h, ENNReal.toReal_ofReal (by positivity)]
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hs]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- The remainder contribution integrated against the strict-ladder intensity. -/
theorem critical_discounted_remainder_kernel :
    (∫⁻ a, discountedKernel (fun x => -x * Real.exp x) a ∂intensity).toReal = 1 / 2 := by
  rw [lintegral_congr_ae (intensity_ae_positive.mono fun _ ha => discountedKernel_remainder ha),
    discounted_lintegral_of_measurable _ (by fun_prop)]
  simp_rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h : ∀ a : ℝ, ENNReal.ofReal (a ^ 2) / ENNReal.ofReal 2 =
      (ENNReal.ofReal 2)⁻¹ * ENNReal.ofReal (a ^ 2) := fun a => by rw [div_eq_mul_inv, mul_comm]
  simp_rw [h]
  rw [lintegral_const_mul _ (by fun_prop), ageLaw_lintegral_pow 2]
  norm_num [Nat.factorial, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

end BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess
