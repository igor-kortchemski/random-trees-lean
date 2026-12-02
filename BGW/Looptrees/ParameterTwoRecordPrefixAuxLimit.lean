/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Looptrees.ParameterTwoRecordPrefixAuxSimple

/-!
# Dominated approximation of finite-rate record scores

This module passes finite-rate record-score moments to the zero amplitude cutoff by dominated
approximation.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators ProbabilityTheory MeasureTheory
open BGW.Skorokhod BGW.StableTrees BGW.Probability

namespace BGW.Looptrees.LooptreeBrownianLimit.RecordPrefixAux

private theorem integrable_window_mark {θ : ℝ} (hθ : 1 < θ ∧ θ < 2)
    (A : Set (ℝ × ℝ)) (hA : MeasurableSet A)
    (hfin : ladderMarkMeasure θ A < ⊤) (F : (ℝ × ℝ) → ℝ) (hF : Measurable F)
    (hFA : ∀ z ∉ A, F z = 0) {c : ℝ} (hFc : ∀ z, ‖F z‖ ≤ c)
    {s t : ℝ≥0} (hst : s ≤ t) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc),
      Integrable (fun p => F p.2)
        (BGW.Probability.windowRestrict s t (supremumJumpPointMeasure θ f)) := by
  let ξ := supremumJumpPointMeasure θ
  let B := Ioc s t ×ˢ A
  have hrate := isFiniteRate_supremumJumpPointMeasure hθ hA hfin
  filter_upwards [ae_finite_box hrate hst] with f hf
  let μ := BGW.Probability.windowRestrict s t (ξ f)
  let C : Set (ℝ≥0 × (ℝ × ℝ)) := univ ×ˢ A
  have hμC : μ C < ⊤ := by
    dsimp only [μ, C, BGW.Probability.windowRestrict]
    rw [Measure.restrict_apply' (measurableSet_Ioc.prod MeasurableSet.univ)]
    have hset : (univ ×ˢ A) ∩ (Ioc s t ×ˢ (univ : Set (ℝ × ℝ))) = B := by
      ext p
      simp [B, and_comm]
    rw [hset]
    exact hf
  have hsupp : Function.support (fun p => F p.2) ⊆ C := by
    intro p hp
    exact ⟨trivial, by_contra fun hpa => hp (hFA p.2 hpa)⟩
  rw [← integrableOn_iff_integrable_of_support_subset hsupp]
  exact IntegrableOn.of_bound hμC (hF.comp measurable_snd).aestronglyMeasurable.restrict c
    (Filter.Eventually.of_forall fun p => hFc p.2)

private theorem bounded_simpleWindow_mark {θ : ℝ} (hθ : 1 < θ ∧ θ < 2)
    (A : Set (ℝ × ℝ)) (hA : MeasurableSet A)
    (hfin : ladderMarkMeasure θ A < ⊤) (g : SimpleFunc (ℝ × ℝ) ℝ)
    (hg : ∀ z ∉ A, g z = 0) {c : ℝ} (hgc : ∀ z, ‖g z‖ ≤ c)
    {s t : ℝ≥0} (hst : s ≤ t) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc),
      Integrable (fun p => g p.2)
        (BGW.Probability.windowRestrict s t (supremumJumpPointMeasure θ f)) ∧
      |simpleWindowScore θ s t g f| ≤ c *
        (BGW.Probability.natCount (supremumJumpPointMeasure θ f)
          (Ioc s t ×ˢ A) : ℝ) := by
  let ξ := supremumJumpPointMeasure θ
  let B := Ioc s t ×ˢ A
  have hB : MeasurableSet B := measurableSet_Ioc.prod hA
  have hrate := isFiniteRate_supremumJumpPointMeasure hθ hA hfin
  have hbox : ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), ξ f B < ⊤ :=
    ae_finite_box hrate hst
  filter_upwards [integrable_window_mark hθ A hA hfin g g.measurable hg hgc hst, hbox,
    ae_natCount_cast (isTimeSimpleLevy_supremumJumpPointMeasure hθ) hB hbox]
    with f hint hfinf hcount
  refine ⟨hint, ?_⟩
  let μ := BGW.Probability.windowRestrict s t (ξ f)
  let C : Set (ℝ≥0 × (ℝ × ℝ)) := univ ×ˢ A
  have hC : MeasurableSet C := MeasurableSet.univ.prod hA
  have hμC : μ C = ξ f B := by
    dsimp only [μ, C, BGW.Probability.windowRestrict]
    rw [Measure.restrict_apply' (measurableSet_Ioc.prod MeasurableSet.univ)]
    congr 1
    ext p
    simp [B, and_comm]
  rw [simpleWindowScore, integratedMark_eq_integral hint]
  calc
    |(∫ p, g p.2 ∂μ)| ≤ ∫ p, |g p.2| ∂μ := abs_integral_le_integral_abs
    _ = ∫ p in C, |g p.2| ∂μ := by
      rw [← integral_indicator hC]
      apply integral_congr_ae
      filter_upwards [] with p
      by_cases hp : p ∈ C
      · rw [Set.indicator_of_mem hp]
      · rw [Set.indicator_of_notMem hp]
        have hpa : p.2 ∉ A := fun h => hp ⟨trivial, h⟩
        simp [hg p.2 hpa]
    _ ≤ ∫ _p in C, c ∂μ := by
      apply setIntegral_mono_on hint.norm.integrableOn (integrableOn_const (hμC.trans_lt hfinf).ne)
        hC fun p _ => hgc p.2
    _ = c * μ.real C := by
      rw [integral_const, measureReal_def, Measure.restrict_apply_univ, measureReal_def]
      ring
    _ = c * (BGW.Probability.natCount (ξ f) B : ℝ) := by
      rw [Measure.real, hμC, ← hcount, ENNReal.toReal_natCast]

private theorem simpleWindow_moments_of_integrals {θ : ℝ} (hθ : 1 < θ ∧ θ < 2)
    {s t : ℝ≥0} (hst : s ≤ t) (A : Set (ℝ × ℝ))
    (hfin : ladderMarkMeasure θ A < ⊤) (g : SimpleFunc (ℝ × ℝ) ℝ)
    (hg : ∀ z ∉ A, g z = 0) (mean second : ℝ)
    (hmean : (∫ z, g z ∂ladderMarkMeasure θ) = mean)
    (hsecond : (∫ z, (g z) ^ 2 ∂ladderMarkMeasure θ) = second) :
    MemLp (simpleWindowScore θ s t g) 2 (stableLocalLaw θ : Measure DLoc) ∧
      (∫ f, simpleWindowScore θ s t g f ∂(stableLocalLaw θ : Measure DLoc)) =
        ((t - s : ℝ≥0) : ℝ) * mean ∧
      Var[simpleWindowScore θ s t g; (stableLocalLaw θ : Measure DLoc)] =
        ((t - s : ℝ≥0) : ℝ) * second := by
  have hpre (y : {y // y ∈ g.range.filter (fun z => z ≠ 0)}) :
      g ⁻¹' {y.1} ⊆ A := by
    intro z hz
    by_contra hzA
    have hzero := hg z hzA
    change g z = y.1 at hz
    exact (Finset.mem_filter.1 y.2).2 (hzero.symm.trans hz).symm
  have hfin' : ∀ y : {y // y ∈ g.range.filter (fun z => z ≠ 0)},
      IsFiniteRate (stableLocalLaw θ : Measure DLoc) (supremumJumpPointMeasure θ)
        (g ⁻¹' {y.1}) := by
    intro y
    apply isFiniteRate_supremumJumpPointMeasure hθ (g.measurableSet_preimage {y.1})
    exact (measure_mono (hpre y)).trans_lt hfin
  have hν : ∀ y : {y // y ∈ g.range.filter (fun z => z ≠ 0)},
      ladderMarkMeasure θ (g ⁻¹' {y.1}) < ⊤ := by
    intro y
    exact (measure_mono (hpre y)).trans_lt hfin
  rw [← hmean, ← hsecond]
  exact simpleWindowScore_moments_integral hθ g hst hfin' hν

private theorem simpleWindowScore_limit_moments {θ : ℝ} (hθ : 1 < θ ∧ θ < 2)
    {s t : ℝ≥0} (hst : s ≤ t) (G : (ℝ × ℝ) → ℝ) (hG : Measurable G)
    (A : Set (ℝ × ℝ)) (hA : MeasurableSet A) (hGA : ∀ z ∉ A, G z = 0)
    {c C : ℝ} (hc : 0 ≤ c) (hGc : ∀ z, ‖G z‖ ≤ c)
    (hfin : ladderMarkMeasure θ A < ⊤)
    (mean : ℝ) (hmean : (∫ z, G z ∂ladderMarkMeasure θ) = mean)
    (hsecond : (∫ z, (G z) ^ 2 ∂ladderMarkMeasure θ) ≤ C) :
    MemLp (simpleWindowScore θ s t G) 2 (stableLocalLaw θ : Measure DLoc) ∧
      (∫ f, simpleWindowScore θ s t G f ∂(stableLocalLaw θ : Measure DLoc)) =
        ((t - s : ℝ≥0) : ℝ) * mean ∧
      Var[simpleWindowScore θ s t G; (stableLocalLaw θ : Measure DLoc)] ≤
        ((t - s : ℝ≥0) : ℝ) * C := by
  let g := fun n => SimpleFunc.piecewise A hA
    (SimpleFunc.approxOn G hG (Set.range G ∪ {0}) 0 (by simp) n) 0
  let X := fun n => simpleWindowScore θ s t (g n)
  let Xlim := simpleWindowScore θ s t G
  let P : Measure DLoc := stableLocalLaw θ
  let ξ := supremumJumpPointMeasure θ
  let N := fun f => BGW.Probability.natCount (ξ f) (Ioc s t ×ˢ A)
  let Y := fun f => 2 * c * (N f : ℝ)
  have hgA (n : ℕ) (z : ℝ × ℝ) (hz : z ∉ A) : g n z = 0 := by
    simp [g, hz]
  have hgc (n : ℕ) (z : ℝ × ℝ) : ‖g n z‖ ≤ 2 * c := by
    calc
      ‖g n z‖ ≤ ‖SimpleFunc.approxOn G hG (Set.range G ∪ {0}) 0 (by simp) n z‖ := by
        by_cases hz : z ∈ A <;> simp [g, hz]
      _ ≤ 2 * ‖G z‖ := by
        simpa only [two_mul] using SimpleFunc.norm_approxOn_zero_le hG
          (Set.mem_union_right (Set.range G) (Set.mem_singleton 0)) z n
      _ ≤ 2 * c := mul_le_mul_of_nonneg_left (hGc z) (by norm_num)
  have hXi (n : ℕ) : ∀ᵐ f ∂P, Integrable (fun p => g n p.2)
      (BGW.Probability.windowRestrict s t (ξ f)) :=
    integrable_window_mark hθ A hA hfin (g n) (g n).measurable (hgA n)
      (hgc n) hst
  have hGi : ∀ᵐ f ∂P, Integrable (fun p => G p.2)
      (BGW.Probability.windowRestrict s t (ξ f)) :=
    integrable_window_mark hθ A hA hfin G hG hGA hGc hst
  have hconv : ∀ᵐ f ∂P, Tendsto (fun n => X n f) atTop (𝓝 (Xlim f)) := by
    have hrate := isFiniteRate_supremumJumpPointMeasure hθ hA hfin
    have hXi' : ∀ᵐ f ∂P, ∀ n, Integrable (fun p => g n p.2)
        (BGW.Probability.windowRestrict s t (ξ f)) := ae_all_iff.2 hXi
    filter_upwards [hGi, hXi', ae_finite_box hrate hst] with f hGi hXi hbox
    let μ := BGW.Probability.windowRestrict s t (ξ f)
    let C : Set (ℝ≥0 × (ℝ × ℝ)) := univ ×ˢ A
    have hC : MeasurableSet C := MeasurableSet.univ.prod hA
    have hμC : μ C < ⊤ := by
      dsimp only [μ, C, BGW.Probability.windowRestrict]
      rw [Measure.restrict_apply' (measurableSet_Ioc.prod MeasurableSet.univ)]
      convert hbox using 1
      congr 1
      ext p
      simp [and_comm]
    change Tendsto (fun n => integratedMark (g n) μ) atTop (𝓝 (integratedMark G μ))
    rw [integratedMark_eq_integral hGi]
    have heq : (fun n => integratedMark (g n) μ) = fun n => ∫ p, g n p.2 ∂μ :=
      funext fun n => integratedMark_eq_integral (hXi n)
    rw [heq]
    apply tendsto_integral_of_dominated_convergence (C.indicator (fun _ => 2 * c))
    · exact fun n => ((g n).measurable.comp measurable_snd).aestronglyMeasurable
    · rw [integrable_indicator_iff hC]
      exact integrableOn_const hμC.ne
    · intro n
      filter_upwards [] with p
      by_cases hp : p.2 ∈ A
      · have hpC : p ∈ C := ⟨trivial, hp⟩
        simpa [Set.indicator_of_mem hpC] using hgc n p.2
      · have hpC : p ∉ C := fun h => hp h.2
        simp [Set.indicator_of_notMem hpC, hgA n p.2 hp]
    · filter_upwards [] with p
      by_cases hz : p.2 ∈ A
      · simp only [g, SimpleFunc.coe_piecewise, Set.piecewise, ite_eq_left hz]
        apply SimpleFunc.tendsto_approxOn hG
          (Set.mem_union_right _ (Set.mem_singleton 0))
        apply subset_closure
        exact Set.mem_union_left {0} ⟨p.2, rfl⟩
      · simp [g, hz, hGA p.2 hz]
  have hdom (n : ℕ) : ∀ᵐ f ∂P, ‖X n f‖ ≤ Y f := by
    filter_upwards [bounded_simpleWindow_mark hθ A hA hfin (g n) (hgA n)
      (hgc n) hst] with f hf
    simpa only [Real.norm_eq_abs, Y, mul_assoc] using hf.2
  have hN : MemLp (fun f => (N f : ℝ)) 2 P := by
    let one : Unit → Set (ℝ × ℝ) := fun _ => A
    have hpair : Pairwise (Function.onFun Disjoint fun i : Unit => Ioc s t ×ˢ one i) := by
      intro i j hij
      exact (hij (Subsingleton.elim i j)).elim
    have h := weightedCount_moments_fintype hθ one (fun _ => hA) (fun _ => hfin)
      s t hst (fun _ => 1) hpair
    simpa only [N, one, Fintype.sum_unique, one_mul] using h.1
  have hY : MemLp Y 2 P := hN.const_mul (2 * c)
  have hgm (n : ℕ) := simpleWindow_moments_of_integrals hθ hst A hfin (g n)
    (hgA n) (∫ z, g n z ∂ladderMarkMeasure θ)
      (∫ z, (g n z) ^ 2 ∂ladderMarkMeasure θ) rfl rfl
  have hXmeas : AEStronglyMeasurable Xlim P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hgm n).1.aestronglyMeasurable) hconv
  have hY0 (f : DLoc) : 0 ≤ Y f := mul_nonneg (mul_nonneg (by norm_num) hc) (by positivity)
  have hdomsq (n : ℕ) : ∀ᵐ f ∂P, ‖(X n f) ^ 2‖ ≤ (Y f) ^ 2 := by
    filter_upwards [hdom n] with f hf
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hf 2
  have hsecondInt : Integrable (fun f => (Xlim f) ^ 2) P := by
    refine ⟨hXmeas.pow 2, ?_⟩
    exact hasFiniteIntegral_of_dominated_convergence hY.integrable_sq.2 hdomsq
      (hconv.mono fun f hf => hf.pow 2)
  have hmem : MemLp Xlim 2 P := (memLp_two_iff_integrable_sq hXmeas).2 hsecondInt
  have hmeanLim : Tendsto (fun n => ∫ f, X n f ∂P) atTop (𝓝 (∫ f, Xlim f ∂P)) := by
    apply tendsto_integral_of_dominated_convergence Y
    · exact fun n => (hgm n).1.aestronglyMeasurable
    · exact hY.integrable (by norm_num)
    · exact hdom
    · exact hconv
  have hsecondLim : Tendsto (fun n => ∫ f, (X n f) ^ 2 ∂P) atTop
      (𝓝 (∫ f, (Xlim f) ^ 2 ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun f => (Y f) ^ 2)
    · exact fun n => (hgm n).1.aestronglyMeasurable.pow 2
    · exact hY.integrable_sq
    · exact hdomsq
    · exact hconv.mono fun f hf => hf.pow 2
  have hdetBound : Integrable (A.indicator (fun _ => 2 * c)) (ladderMarkMeasure θ) := by
    rw [integrable_indicator_iff hA]
    exact integrableOn_const hfin.ne
  have hdetMean : Tendsto (fun n => ∫ z, g n z ∂ladderMarkMeasure θ) atTop
      (𝓝 (∫ z, G z ∂ladderMarkMeasure θ)) := by
    apply tendsto_integral_of_dominated_convergence (A.indicator (fun _ => 2 * c))
    · exact fun n => (g n).aestronglyMeasurable
    · exact hdetBound
    · intro n
      filter_upwards [] with z
      by_cases hz : z ∈ A
      · simpa [Set.indicator_of_mem hz] using hgc n z
      · simp [Set.indicator_of_notMem hz, hgA n z hz]
    · filter_upwards [] with z
      by_cases hz : z ∈ A
      · simp only [g, SimpleFunc.coe_piecewise, Set.piecewise, ite_eq_left hz]
        apply SimpleFunc.tendsto_approxOn hG
          (Set.mem_union_right _ (Set.mem_singleton 0))
        apply subset_closure
        exact Set.mem_union_left {0} ⟨z, rfl⟩
      · simp [g, hz, hGA z hz]
  have hdetSecond : Tendsto (fun n => ∫ z, (g n z) ^ 2 ∂ladderMarkMeasure θ) atTop
      (𝓝 (∫ z, (G z) ^ 2 ∂ladderMarkMeasure θ)) := by
    apply tendsto_integral_of_dominated_convergence
      (A.indicator (fun _ => (2 * c) ^ 2))
    · exact fun n => (g n).aestronglyMeasurable.pow 2
    · rw [integrable_indicator_iff hA]
      exact integrableOn_const hfin.ne
    · intro n
      filter_upwards [] with z
      by_cases hz : z ∈ A
      · rw [Set.indicator_of_mem hz, norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hgc n z) 2
      · simp [Set.indicator_of_notMem hz, hgA n z hz]
    · filter_upwards [] with z
      apply Tendsto.pow _ 2
      by_cases hz : z ∈ A
      · simp only [g, SimpleFunc.coe_piecewise, Set.piecewise, ite_eq_left hz]
        apply SimpleFunc.tendsto_approxOn hG
          (Set.mem_union_right _ (Set.mem_singleton 0))
        apply subset_closure
        exact Set.mem_union_left {0} ⟨z, rfl⟩
      · simp [g, hz, hGA z hz]
  have hsimpleMean : Tendsto (fun n => ∫ f, X n f ∂P) atTop
      (𝓝 (((t - s : ℝ≥0) : ℝ) * mean)) := by
    have hm := hdetMean.const_mul (((t - s : ℝ≥0) : ℝ))
    have heq : (fun n => ∫ f, X n f ∂P) = fun n => ((t - s : ℝ≥0) : ℝ) *
        ∫ z, g n z ∂ladderMarkMeasure θ := funext fun n => (hgm n).2.1
    rw [heq]
    simpa only [hmean] using hm
  have hmeanVal : (∫ f, Xlim f ∂P) = ((t - s : ℝ≥0) : ℝ) * mean :=
    tendsto_nhds_unique hmeanLim hsimpleMean
  have hsecondEq : (∫ f, (Xlim f) ^ 2 ∂P) =
      ((t - s : ℝ≥0) : ℝ) * (∫ z, (G z) ^ 2 ∂ladderMarkMeasure θ) +
        (((t - s : ℝ≥0) : ℝ) * mean) ^ 2 := by
    apply tendsto_nhds_unique hsecondLim
    have hs (n : ℕ) : ((t - s : ℝ≥0) : ℝ) *
          (∫ z, (g n z) ^ 2 ∂ladderMarkMeasure θ) + (∫ f, X n f ∂P) ^ 2 =
        ∫ f, (X n f) ^ 2 ∂P := by
      rw [← (hgm n).2.2, variance_eq_sub (hgm n).1]
      change (∫ f, (X n f) ^ 2 ∂P) - (∫ f, X n f ∂P) ^ 2 +
        (∫ f, X n f ∂P) ^ 2 = ∫ f, (X n f) ^ 2 ∂P
      ring
    have ht := (hdetSecond.const_mul (((t - s : ℝ≥0) : ℝ))).add (hsimpleMean.pow 2)
    have heq : (fun n => ∫ f, (X n f) ^ 2 ∂P) = fun n =>
        ((t - s : ℝ≥0) : ℝ) * (∫ z, (g n z) ^ 2 ∂ladderMarkMeasure θ) +
          (∫ f, X n f ∂P) ^ 2 := funext fun n => (hs n).symm
    rw [heq]
    exact ht
  have hsecondBound : ((t - s : ℝ≥0) : ℝ) *
      (∫ z, (G z) ^ 2 ∂ladderMarkMeasure θ) ≤ ((t - s : ℝ≥0) : ℝ) * C :=
    mul_le_mul_of_nonneg_left hsecond (by positivity)
  refine ⟨hmem, hmeanVal, ?_⟩
  rw [variance_eq_sub hmem, hmeanVal]
  change (∫ f, (Xlim f) ^ 2 ∂P) - (((t - s : ℝ≥0) : ℝ) * mean) ^ 2 ≤ _
  rw [hsecondEq]
  simpa only [add_sub_cancel_right] using hsecondBound

end BGW.Looptrees.LooptreeBrownianLimit.RecordPrefixAux
