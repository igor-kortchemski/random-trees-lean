/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.StableTrees.StableJumpCompensation

/-! Physical-jump counting and stable Lévy intensity through the supplier's public imports. -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open BGW.Skorokhod BGW.StableTrees BGW.Probability.Stable

private noncomputable def step (a : ℝ≥0) : DLoc :=
  ⟨fun s => if s < a then 0 else 1, by
    constructor
    · intro s
      by_cases h : s < a
      · apply tendsto_const_nhds.congr'
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with u hu
        simp [h, show u < a from hu]
      · apply tendsto_const_nhds.congr'
        filter_upwards [self_mem_nhdsWithin] with u hu
        simp [h, not_lt_of_ge ((le_of_not_gt h).trans (show s < u from hu).le)]
    · intro s
      by_cases h : s ≤ a
      · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [self_mem_nhdsWithin] with u hu
        simp [(show u < s from hu).trans_le h]
      · refine ⟨1, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (lt_of_not_ge h))] with u hu
        simp [not_lt_of_ge (show a < u from hu).le]⟩

private theorem jump_step {a s : ℝ≥0} (ha : 0 < a) :
    physicalJumpSize (step a) s = if s = a then 1 else 0 := by
  rcases lt_trichotomy s a with h | rfl | h
  · have hc : ContinuousAt (step a).1 s := by
      apply tendsto_const_nhds.congr'
      filter_upwards [Iio_mem_nhds h] with u hu
      simp [step, h, show u < a from hu]
    simp [physicalJumpSize, hc.continuousWithinAt.leftLim_eq, h.ne]
  · let : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ha⟩
    have hleft : Function.leftLim (step s).1 s = 0 := by
      apply leftLim_eq_of_tendsto
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with u hu
      simp [step, show u < s from hu]
    rw [physicalJumpSize, hleft]
    simp [step]
  · have hc : ContinuousAt (step a).1 s := by
      apply tendsto_const_nhds.congr'
      filter_upwards [Ioi_mem_nhds h] with u hu
      simp [step, not_lt_of_ge h.le, not_lt_of_ge (show a < u from hu).le]
    simp [physicalJumpSize, hc.continuousWithinAt.leftLim_eq, h.ne']

private noncomputable def twoSteps : DLoc :=
  ⟨fun s => (step 1).1 s - (step 2).1 s, (step 1).2.sub (step 2).2⟩

private theorem jump_twoSteps (s : ℝ≥0) :
    physicalJumpSize twoSteps s = (if s = 1 then 1 else 0) - (if s = 2 then 1 else 0) := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ s) with hs | hs
  · subst s
    norm_num [physicalJumpSize, leftLim_eq_of_isBot isBot_zero]
  have h : physicalJumpSize twoSteps s =
      physicalJumpSize (step 1) s - physicalJumpSize (step 2) s := by
    let : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩
    have hleft : Function.leftLim twoSteps.1 s =
        Function.leftLim (step 1).1 s - Function.leftLim (step 2).1 s :=
      leftLim_eq_of_tendsto (((step 1).2.tendsto_nhdsLT_leftLim s).sub
        ((step 2).2.tendsto_nhdsLT_leftLim s))
    unfold physicalJumpSize
    rw [hleft]
    change (_ - _) - _ = _
    ring
  rw [h, jump_step zero_lt_one, jump_step (by norm_num : (0 : ℝ≥0) < 2)]

private theorem measure_one_jump {f : DLoc} {s : ℝ≥0}
    (h : ∀ t, t ∈ physicalJumpSet f ↔ t = s) {C : Set (ℝ≥0 × ℝ)}
    (hC : MeasurableSet C) (hs : (s, physicalJumpSize f s) ∈ C) :
    physicalJumpMeasure f C = 1 := by
  classical
  let p : physicalJumpSet f := ⟨s, (h s).mpr rfl⟩
  rw [physicalJumpMeasure_apply f hC, tsum_eq_single p]
  · exact indicator_of_mem hs _
  · intro t ht
    exact (ht (Subtype.ext ((h t).mp t.2))).elim

example (f : DLoc) (hf : Continuous f.1) {C : Set (ℝ≥0 × ℝ)} (hC : MeasurableSet C) :
    physicalJumpMeasure f C = 0 := by
  have h : IsEmpty (physicalJumpSet f) := by
    refine ⟨fun s => ?_⟩
    have hj := (mem_physicalJumpSet f s).mp s.2
    simp [physicalJumpSize, (hf.continuousAt (x := (s : ℝ≥0))).continuousWithinAt.leftLim_eq] at hj
  rw [physicalJumpMeasure_apply f hC, tsum_empty]

example : physicalJumpMeasure (step 1) ({(1, 1)} : Set (ℝ≥0 × ℝ)) = 1 := by
  refine measure_one_jump (s := 1) ?_ (measurableSet_singleton _) ?_
  · intro t
    rw [mem_physicalJumpSet, jump_step zero_lt_one]
    by_cases ht : t = 1 <;> simp [ht]
  · simp [jump_step zero_lt_one]

example (T : ℝ≥0) (hT : 2 ≤ T) :
    physicalJumpMeasure twoSteps (Icc 0 T ×ˢ univ) = 1 := by
  refine measure_one_jump (s := 1) ?_ (measurableSet_Icc.prod MeasurableSet.univ) ?_
  · intro t
    rw [mem_physicalJumpSet, jump_twoSteps]
    by_cases h₁ : t = 1
    · subst t
      norm_num
    · by_cases h₂ : t = 2 <;> simp [h₁, h₂]
  · exact ⟨⟨zero_le, (by norm_num : (1 : ℝ≥0) ≤ 2).trans hT⟩, mem_univ _⟩

example : physicalJumpMeasure twoSteps ({0} ×ˢ (univ : Set ℝ)) = 0 :=
  physicalJumpMeasure_zero_prod twoSteps

example : physicalJumpMeasure twoSteps ((univ : Set ℝ≥0) ×ˢ Iic 0) = 0 :=
  physicalJumpMeasure_prod_Iic_zero twoSteps

example {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) (n : ℕ) :
    (stableLevyMeasure θ).restrict (Ioi (truncLevel n)) = (levyPowTrunc θ n : Measure ℝ) :=
  stableLevyMeasure_restrict_truncLevel hθ n

example {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    (stableLevyMeasure θ).restrict (Ioi 1) = (levyPowTrunc θ 0 : Measure ℝ) := by
  simpa [truncLevel] using stableLevyMeasure_restrict_truncLevel hθ 0

example {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    stableLevyMeasure θ (Ioi 1) = ENNReal.ofReal (levyConst θ / θ) := by
  simpa using stableLevyMeasure_Ioi hθ (u := 1) one_pos

example (θ : ℝ) {F : ℝ≥0 × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ t, ∫⁻ x, F (t, x) ∂stableLevyMeasure θ ∂lebNN =
      ∫⁻ x, ∫⁻ t, F (t, x) ∂lebNN ∂stableLevyMeasure θ := by
  let := sigmaFinite_lebNN
  let := sigmaFinite_stableLevyMeasure θ
  exact lintegral_lintegral_swap (f := fun t x => F (t, x)) hF.aemeasurable

private noncomputable abbrev θ : ℝ := 3 / 2

private theorem hθ : 1 < θ ∧ θ < 2 := by norm_num [θ]

private def past : Set DLoc := {f | f.1 1 ≤ 0}

private theorem past_measurable : MeasurableSet[DLoc.filtration 1] past :=
  DLoc.adapted_eval 1 measurableSet_Iic

private theorem past_probability : 0 < (stableLocalLaw θ : Measure DLoc) past ∧
    (stableLocalLaw θ : Measure DLoc) past < 1 := by
  let P : Measure DLoc := stableLocalLaw θ
  have hP : P.map (DLoc.eval 1) = (stableLaw θ : Measure ℝ) := by
    rw [map_eval_stableLocalLaw ⟨hθ.1, hθ.2.le⟩ (show (0 : ℝ≥0) < 1 by norm_num)]
    simp [stableLawAt]
  have hA : P past = (stableLaw θ : Measure ℝ) (Iic 0) := by
    rw [← hP, Measure.map_apply (DLoc.measurable_eval 1) measurableSet_Iic]
    rfl
  let g := fun x : ℝ => ENNReal.ofReal (Scalar.stableDensity θ x)
  have hg : Measurable g :=
    (Scalar.continuous_stableDensity ⟨hθ.1, hθ.2.le⟩).measurable.ennreal_ofReal
  have hsupport : Function.support g = univ := by
    ext x
    have hx : 0 < g x := ENNReal.ofReal_pos.mpr (stableDensity_pos ⟨hθ.1, hθ.2.le⟩ x)
    simp [Function.mem_support, hx.ne']
  have hmass {S : Set ℝ} (hS : MeasurableSet S) (hpos : 0 < volume S) :
      0 < (stableLaw θ : Measure ℝ) S := by
    rw [stableLaw_eq_withDensity ⟨hθ.1, hθ.2.le⟩, withDensity_apply _ hS]
    exact (setLIntegral_pos_iff hg).mpr (by rwa [hsupport, univ_inter])
  rw [hA]
  constructor
  · exact hmass measurableSet_Iic (by simp)
  · have hp := hmass measurableSet_Ioi (S := Ioi (0 : ℝ)) (by simp)
    have h := measure_add_measure_compl (μ := (stableLaw θ : Measure ℝ))
      (s := Iic (0 : ℝ)) measurableSet_Iic
    rw [compl_Iic, measure_univ] at h
    exact lt_of_lt_of_le (ENNReal.lt_add_right (measure_ne_top _ _) hp.ne') h.le

private noncomputable def windowFactor : ℝ≥0∞ :=
  ENNReal.ofReal (levyConst θ / θ)

example : 0 < windowFactor ∧ windowFactor < ⊤ :=
  ⟨ENNReal.ofReal_pos.mpr (div_pos (levyConst_pos hθ.1 hθ.2) (by norm_num [θ])),
    ENNReal.ofReal_lt_top⟩

example :
    ∫⁻ f, past.indicator 1 f * physicalJumpMeasure f (Ioc 1 2 ×ˢ Ioi 1)
        ∂(stableLocalLaw θ : Measure DLoc) =
      (stableLocalLaw θ : Measure DLoc) past * windowFactor := by
  have hlen : (2 - 1 : ℝ≥0) = 1 := tsub_eq_of_eq_add (by norm_num)
  simpa [windowFactor, hlen] using lintegral_indicator_mul_physicalJumpMeasure_window
    hθ (u := 1) one_pos 1 2 past_measurable

example {u : ℝ} (hu : 0 < u) (a b : ℝ≥0) :
    ∫⁻ f, physicalJumpMeasure f (Ioc a b ×ˢ Ioi u) ∂(stableLocalLaw θ : Measure DLoc) =
      ((b - a : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (levyConst θ * u ^ (-θ) / θ) := by
  have h := lintegral_indicator_mul_physicalJumpMeasure_window hθ hu a b
    (A := univ) MeasurableSet.univ
  simpa using h

example {u : ℝ} (hu : 0 < u) (a b : ℝ≥0) (hab : b ≤ a) :
    ∫⁻ f, physicalJumpMeasure f (Ioc a b ×ˢ Ioi u) ∂(stableLocalLaw θ : Measure DLoc) = 0 := by
  rw [lintegral_physicalJumpMeasure_window hθ hu, tsub_eq_zero_of_le hab]
  simp

example :
    ∫⁻ f, past.indicator 1 f * physicalJumpMeasure f (Ioc 1 2 ×ˢ Ioi 1)
        ∂(stableLocalLaw θ : Measure DLoc) =
      (stableLocalLaw θ : Measure DLoc) past * windowFactor := by
  let H : (ℝ≥0 × DLoc) × ℝ → ℝ≥0∞ := ((Ioc 1 2 ×ˢ past) ×ˢ Ioi 1).indicator 1
  have hH : @Measurable _ _ (DLoc.filtration.predictable.prod inferInstance) _ H :=
    measurable_const.indicator ((measurableSet_predictable_Ioc_prod _ _ past_measurable).prod
      measurableSet_Ioi)
  have hL (f : DLoc) :
      (∫⁻ p, H ((p.1, f), p.2) ∂physicalJumpMeasure f) =
        past.indicator 1 f * physicalJumpMeasure f (Ioc 1 2 ×ˢ Ioi 1) := by
    by_cases hf : f ∈ past
    · have he : (fun p : ℝ≥0 × ℝ => H ((p.1, f), p.2)) = (Ioc 1 2 ×ˢ Ioi 1).indicator 1 := by
        funext p
        simp [H, indicator, hf]
      rw [he, lintegral_indicator_one (measurableSet_Ioc.prod measurableSet_Ioi)]
      simp [hf]
    · simp [H, indicator, hf]
  have hR (f : DLoc) :
      (∫⁻ s, ∫⁻ x, H ((s, f), x) ∂stableLevyMeasure θ ∂lebNN) =
        past.indicator 1 f * windowFactor := by
    by_cases hf : f ∈ past
    · have he (s : ℝ≥0) :
          (∫⁻ x, H ((s, f), x) ∂stableLevyMeasure θ) =
            (Ioc (1 : ℝ≥0) 2).indicator (fun _ => windowFactor) s := by
        by_cases hs : s ∈ Ioc (1 : ℝ≥0) 2
        · have hx : (fun x : ℝ => H ((s, f), x)) = (Ioi 1).indicator 1 := by
            funext x
            simp [H, indicator, hs, hf]
          rw [hx, lintegral_indicator_one measurableSet_Ioi, indicator_of_mem hs,
            stableLevyMeasure_Ioi hθ one_pos]
          simp [windowFactor]
        · simp [H, indicator, hs, hf]
      simp_rw [he]
      rw [lintegral_indicator_const measurableSet_Ioc, lebNN_Ioc]
      have hlen : (2 - 1 : ℝ≥0) = 1 := tsub_eq_of_eq_add (by norm_num)
      simp [hf, hlen]
    · simp [H, indicator, hf]
  have h := physicalJump_compensation_predictable hθ hH
  simp_rw [hL, hR] at h
  refine h.trans ?_
  have hm : MeasurableSet past := DLoc.filtration.le 1 _ past_measurable
  calc
    _ = (∫⁻ f, past.indicator 1 f ∂(stableLocalLaw θ : Measure DLoc)) * windowFactor :=
      lintegral_mul_const _ (measurable_const.indicator hm)
    _ = _ := by rw [lintegral_indicator_one hm]
