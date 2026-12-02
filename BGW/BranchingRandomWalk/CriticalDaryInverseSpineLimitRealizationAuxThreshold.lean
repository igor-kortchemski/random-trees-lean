/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxExtension
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxGoodness
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxExhaustion
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxWindowMeasurability
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxWindowInterface

/-! # Bounded marked goodness thresholds on the limiting spine -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology Classical

namespace BGW.BranchingRandomWalk.CriticalDaryInverseSpineRealization

local instance thresholdReverseSpineExtensionProbability (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (Λ : Measure ReverseSpinePath)
  [IsProbabilityMeasure Λ] :
    IsProbabilityMeasure (reverseSpineExtension _d₀ _hd₀ Λ) := reverseSpineExtension_probability _d₀
      _hd₀ Λ

private def reverseSpineTime (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (p : ReverseSpinePath) : ℝ :=
  (reverseExitLimitObservation 0 p).1

private theorem reverseSpineTime_eq (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (p : ReverseSpinePath) :
    reverseSpineTime _d₀ _hd₀ p = p.1 * criticalLastNewMinimumHeight p.2 := by
  simp only [reverseSpineTime, reverseExitLimitObservation_eq_height]

private theorem measurable_reverseSpineTime (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) : Measurable
  (reverseSpineTime
  _d₀ _hd₀) :=
  measurable_fst.comp (measurable_reverseSpineObservation _d₀ _hd₀ 0)

private def markedThreshold (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (q : ReverseSpineData) (k : ℕ) : ℝ :=
  reverseSpineThreshold _d₀ _hd₀ (reverseSpineTime _d₀ _hd₀ q.1) q.1.2 q.2.1 k (q.2.1 k).2

private theorem prefix_time (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (p : ReverseSpinePath) (K : ℕ) (a :
  ReverseSpineFieldData) :
    (reverseSpineAssemblePrefix _d₀ _hd₀ p K a).1.1 = K := by
  simp only [reverseSpineAssemblePrefix, criticalReverseWindowAssemble_def]

private theorem windowGoodEdge_prefix (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {K : ℕ} (q : ReverseSpineData) (i :
  Fin K) (j : ℕ)
    {c : ℝ} (hc : 0 < c) :
    criticalDaryReverseWindowGoodEdge _d₀ _hd₀ c K (reverseExitLimitObservation K q.1)
      (reverseSpineAssemblePrefix _d₀ _hd₀ q.1 K q.2).1 j i ↔
    reverseSpineThreshold _d₀ _hd₀ (reverseSpineTime _d₀ _hd₀ q.1) q.1.2 q.2.1 i.val j ≤ c := by
  have hi := i.isLt
  have hk : K - (i.val + 1) < K := by omega
  have hrev : K - (K - (i.val + 1) + 1) = i.val := by omega
  have hlitter : ((reverseSpineAssemblePrefix _d₀ _hd₀ q.1 K q.2).1.2.2 (K - (i.val + 1))).1 =
      (q.2.1 i.val).1 := by
    simp only [reverseSpineAssemblePrefix, criticalReverseWindowAssemble_def, dite_eq_left
      hk,
      hrev]
  simp only [criticalDaryReverseWindowGoodEdge_iff _d₀ _hd₀, reverseExitLimitObservation_eq_height]
  rw [prefix_time _d₀ _hd₀, ← reverseSpineTime_eq _d₀ _hd₀ q.1]
  change windowSiblingWeight _d₀ _hd₀
    ((reverseSpineAssemblePrefix _d₀ _hd₀ q.1 K q.2).1.2.2 (K - (i.val + 1))).1 j ≤
      Real.exp (Real.log c + sharedShiftCriticalTilt _d₀ * (q.1.2 (i.val + 1) -
        reverseSpineTime _d₀ _hd₀ q.1) / 2) ↔ _
  rw [hlitter, Real.exp_add, Real.exp_log hc]
  unfold reverseSpineThreshold
  rw [show sharedShiftCriticalTilt _d₀ * (q.1.2 (i.val + 1) - reverseSpineTime _d₀ _hd₀ q.1) / 2 =
      -(sharedShiftCriticalTilt _d₀ * (reverseSpineTime _d₀ _hd₀ q.1 - q.1.2 (i.val + 1)) / 2) by
        ring,
    Real.exp_neg, ← div_eq_mul_inv]
  exact le_div_iff₀ (Real.exp_pos _)

private theorem windowSelected_prefix (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {K : ℕ} (q : ReverseSpineData) (i :
  Fin K) :
    (reverseSpineAssemblePrefix _d₀ _hd₀ q.1 K q.2).1.2.1 (K - (i.val + 1)) = (q.2.1 i.val).2 := by
  have hi := i.isLt
  have hk : K - (i.val + 1) < K := by omega
  have hrev : K - (K - (i.val + 1) + 1) = i.val := by omega
  simp only [reverseSpineAssemblePrefix, criticalReverseWindowAssemble_def, dite_eq_left
    hk,
    hrev]

private theorem windowGoodFrom_prefix (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {K r : ℕ} (q : ReverseSpineData)
  {c :
  ℝ}
    (hc : 0 < c) :
    criticalDaryReverseWindowGoodFrom _d₀ _hd₀ c K (reverseExitLimitObservation K q.1)
      (reverseSpineAssemblePrefix _d₀ _hd₀ q.1 K q.2).1 r ↔
      ∀ k, r ≤ k → k < K → markedThreshold _d₀ _hd₀ q k ≤ c := by
  rw [criticalDaryReverseWindowGoodFrom_iff _d₀ _hd₀]
  constructor
  · intro h k hr hk
    have he := h (⟨k, hk⟩ : Fin K) hr
    change criticalDaryReverseWindowGoodEdge _d₀ _hd₀ c K _ _ _ _ at he
    rw [prefix_time _d₀ _hd₀, windowSelected_prefix _d₀ _hd₀] at he
    exact (windowGoodEdge_prefix _d₀ _hd₀ q ⟨k, hk⟩ _ hc).mp he
  · intro h i hi
    rw [prefix_time _d₀ _hd₀, windowSelected_prefix _d₀ _hd₀]
    exact (windowGoodEdge_prefix _d₀ _hd₀ q i _ hc).mpr (h i.val hi i.isLt)

private theorem integral_windowSpineBad_eq_measure (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (Λ : Measure
  ReverseSpinePath)
    [IsProbabilityMeasure Λ] (K r : ℕ) :
    (∫ p, windowSpineBadTest _d₀ _hd₀ K r (reverseExitLimitObservation K p) ∂Λ) =
      (reverseSpineExtension _d₀ _hd₀ Λ
        {q | ∃ i, r ≤ i ∧ i < K ∧ 1 < markedThreshold _d₀ _hd₀ q i}).toReal := by
  let A : Set ReverseSpineData := {q | ∃ i, r ≤ i ∧ i < K ∧ 1 < markedThreshold _d₀ _hd₀ q i}
  have eq (q : ReverseSpineData) :
      q ∈ A ↔ ¬criticalDaryReverseWindowGoodFrom _d₀ _hd₀ 1 K (reverseExitLimitObservation K q.1)
        (reverseSpineAssemblePrefix _d₀ _hd₀ q.1 K q.2).1 r := by
    rw [windowGoodFrom_prefix _d₀ _hd₀ q zero_lt_one]
    push Not
    rfl
  have hm : MeasurableSet A := by
    have h := ((measurableSet_goodFrom_joint _d₀ _hd₀ 1 K r).preimage
      (((measurable_reverseSpineObservation _d₀ _hd₀ K).comp measurable_fst).prodMk
        (measurable_fst.comp (measurable_reverseSpineAssemblePrefix _d₀ _hd₀ K)))).compl
    convert h using 1
    ext q
    exact eq q
  unfold windowSpineBadTest
  rw [← integral_reverseSpine_prefix _d₀ _hd₀ Λ K _ (measurable_windowSpineBad _d₀ _hd₀ K r) 1
    (fun q => by unfold windowSpineBad; split_ifs <;> simp)]
  change _ = (reverseSpineExtension _d₀ _hd₀ Λ).real A
  rw [← integral_indicator_one hm]
  apply integral_congr_ae
  filter_upwards with q
  by_cases hq : q ∈ A
  · simp [windowSpineBad, Set.indicator_of_mem hq, (eq q).mp hq]
  · have hgood := not_not.mp (mt (eq q).mpr hq)
    simp [windowSpineBad, Set.indicator_of_notMem hq, hgood]

private def earlyMarkedFatalityEvent (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (L x : ℝ) (r : ℕ) : Set
  CriticalMarkedField :=
  {m | ∃ k : ℕ, k + r < criticalUpperSpineTime L x m ∧
    ¬GoodSiblingPath (sharedShiftCriticalTilt _d₀) L x m.1 (criticalSpineAddress m.2 (k + 1))}

private theorem setIntegral_windowSpineBad_le (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {L : ℝ} (hL : 0 < L) (K r :
  ℕ) :
    (∫ m in markedStrictAboveHistoryEvent L 0 K,
      windowSpineBadTest _d₀ _hd₀ K r (markedStrictAboveReverseExit L 0 K m)
      ∂criticalDaryPositiveMarkedFieldLaw _d₀ _hd₀ 0) ≤
      (criticalDaryPositiveMarkedFieldLaw _d₀ _hd₀ 0 (earlyMarkedFatalityEvent _d₀ _hd₀ L 0
        r)).toReal +
        (1 - (criticalDaryPositiveMarkedFieldLaw _d₀ _hd₀ 0 (markedStrictAboveHistoryEvent L 0
          K)).toReal) := by
  let _ := criticalDaryPositiveMarkedFieldLaw_probability _d₀ _hd₀ (le_refl (0 : ℝ))
  let Q := criticalDaryPositiveMarkedFieldLaw _d₀ _hd₀ 0
  let H := markedStrictAboveHistoryEvent L 0 K
  let X := markedStrictAboveReverseExit L 0 K
  let g := windowSpineBad _d₀ _hd₀ K r
  let G (z : ℝ × (Fin K → ℝ)) :=
    ∫ w, g (z, w) ∂criticalDaryReverseWindowSiblingMarkMeasure _d₀ _hd₀ L K z
  have hG (z) : G z = windowSpineBadTest _d₀ _hd₀ K r z := by
    have hm : Measurable (fun w => windowSpineBad _d₀ _hd₀ K r (z, w)) :=
      (measurable_windowSpineBad _d₀ _hd₀ K r).comp (measurable_const.prodMk measurable_id)
    simp only [G, g, windowSpineBadTest, criticalDaryReverseWindowSiblingMarkMeasure_def
      _d₀
      _hd₀]
    rw [integral_map (measurable_criticalReverseWindowAssemble _d₀ _hd₀ L K z).aemeasurable
      hm.aestronglyMeasurable, integral_map
      (measurable_criticalReverseWindowAssemble _d₀ _hd₀ 1 K z).aemeasurable
      hm.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with p
    simp only [windowSpineBad, criticalReverseWindowAssemble_def]
  let E := earlyMarkedFatalityEvent _d₀ _hd₀ L 0 r
  let C : Set CriticalMarkedField :=
    {m | ¬criticalDaryReverseWindowGoodFrom _d₀ _hd₀ 1 K (X m)
      (criticalReverseWindowRetain L K (X m) (criticalReverseWindowData L 0 m)).1 r}
  have hmX := measurable_markedStrictAboveReverseExit L 0 K
  have hmH : MeasurableSet H := measurableSet_markedStrictAboveHistoryEvent L 0 K
  have hmC : MeasurableSet C :=
    ((measurableSet_goodFrom_joint _d₀ _hd₀ 1 K r).preimage
      (hmX.prodMk (measurable_fst.comp ((measurable_criticalReverseWindowRetain_uncurry _d₀ _hd₀ L
        K).comp
        (hmX.prodMk (measurable_criticalReverseWindowData L 0)))))).compl
  have hsub : H ∩ C ≤ᵐ[Q] E := by
    filter_upwards [ae_criticalDaryUpperSpineTime_eq_firstStrictAbove _d₀ _hd₀ (le_refl (0 : ℝ)) hL]
      with m ⟨hfin, htime⟩ hm
    have hK : K < criticalUpperSpineTime L 0 m := by
      have hk : (K : ℕ∞) < firstStrictAbove L (criticalMarkedPath 0 m) :=
        (mem_markedStrictAboveHistoryEvent L 0 K m).mp hm.1
      rwa [← ENat.natCast_toNat_eq_self.mpr hfin, ENat.natCast_lt_natCast, htime] at hk
    exact windowSpineBad_implies_early _d₀ _hd₀ K r m hfin htime hK hm.2
  let R := fun m => g (X m, criticalReverseWindowRetain L K (X m)
    (criticalReverseWindowData L 0 m))
  have hR (m) : ENNReal.ofReal (R m) = C.indicator 1 m := by
    by_cases hm : m ∈ C
    · have hn : ¬criticalDaryReverseWindowGoodFrom _d₀ _hd₀ 1 K (X m)
          (criticalReverseWindowRetain L K (X m) (criticalReverseWindowData L 0 m)).1 r := hm
      simp [R, g, windowSpineBad, Set.indicator_of_mem hm, hn]
    · have hn : criticalDaryReverseWindowGoodFrom _d₀ _hd₀ 1 K (X m)
          (criticalReverseWindowRetain L K (X m) (criticalReverseWindowData L 0 m)).1 r :=
        not_not.mp hm
      simp [R, g, windowSpineBad, hn, Set.indicator_of_notMem hm]
  have hcond (z) : Integrable (fun w => g (z, w)) (criticalDaryReverseWindowSiblingMarkMeasure _d₀
    _hd₀ L K z) :=
    by
      let _ : IsProbabilityMeasure (criticalDaryReverseWindowSiblingMarkMeasure _d₀ _hd₀ L K z) :=
        by
        simp only [criticalDaryReverseWindowSiblingMarkMeasure_def _d₀ _hd₀,
          selectedIncrementSiblingKernel]
        infer_instance
      exact Integrable.of_bound ((measurable_windowSpineBad _d₀ _hd₀ K r).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
        (Eventually.of_forall fun w => by dsimp [g, windowSpineBad]; split_ifs <;> simp)
  have hnon (q) : 0 ≤ g q := by dsimp [g, windowSpineBad]; split_ifs <;> norm_num
  have htest := (reverseExitTest_iff K _).mp (reverseExitTest_windowSpineBadTest _d₀ _hd₀ K r)
  obtain ⟨B, hB⟩ := htest.2.1
  have hI : Integrable (fun m => windowSpineBadTest _d₀ _hd₀ K r (X m)) (Q.restrict H) :=
    Integrable.of_bound (htest.1.comp hmX).aestronglyMeasurable B
      (Eventually.of_forall fun m => by simpa only [Real.norm_eq_abs] using hB (X m))
  have hnon' (m) : 0 ≤ windowSpineBadTest _d₀ _hd₀ K r (X m) := by
    rw [← hG]
    exact integral_nonneg fun w => hnon (X m, w)
  have hmass : ENNReal.ofReal (∫ m in H, windowSpineBadTest _d₀ _hd₀ K r (X m) ∂Q) ≤
      Q E + Q Hᶜ := by
    rw [ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hnon'),
      ← lintegral_map htest.1.ennreal_ofReal hmX]
    calc
      _ = ∫⁻ z, ∫⁻ w, ENNReal.ofReal (g (z, w))
          ∂criticalDaryReverseWindowSiblingMarkMeasure _d₀ _hd₀ L K z ∂(Q.restrict H).map X := by
        apply lintegral_congr_ae
        filter_upwards with z
        rw [← hG, ofReal_integral_eq_lintegral_ofReal (hcond z)
          (Eventually.of_forall fun w => hnon (z, w))]
      _ ≤ ∫⁻ m, ENNReal.ofReal (R m) ∂Q := lintegral_window_average_le _d₀ _hd₀ (le_refl _) L K _
        (measurable_windowSpineBad _d₀ _hd₀ K r).ennreal_ofReal
      _ = Q C := by simp_rw [hR, lintegral_indicator_one hmC]
      _ ≤ Q (E ∪ Hᶜ) := by
        apply measure_mono_ae
        filter_upwards [hsub] with m hm hc
        by_cases h : m ∈ H
        · exact Or.inl (hm ⟨h, hc⟩)
        · exact Or.inr h
      _ ≤ _ := measure_union_le E Hᶜ
  have hfin := ENNReal.add_ne_top.mpr ⟨measure_ne_top Q E, measure_ne_top Q Hᶜ⟩
  have h := (ENNReal.ofReal_le_iff_le_toReal hfin).mp hmass
  rwa [ENNReal.toReal_add (measure_ne_top Q E) (measure_ne_top Q Hᶜ),
    measure_compl hmH (measure_ne_top Q H), measure_univ,
    ENNReal.toReal_sub_of_le (prob_le_one) ENNReal.one_ne_top, ENNReal.toReal_one] at h

private theorem ae_bddAbove_markedThreshold (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (Λ : Measure
  ReverseSpinePath)
    [IsProbabilityMeasure Λ]
    (hlim : ∀ (K : ℕ) (F : ℝ × (Fin K → ℝ) → ℝ), ReverseExitTest K F →
      Tendsto (fun L : ℝ => criticalDaryMarkedReverseExitConditionalExpectation _d₀ _hd₀ L 0 K F)
        atTop (𝓝 (∫ p, F (reverseExitLimitObservation K p) ∂Λ)))
    (hLhut : Tendsto (fun r : ℕ => limsup (fun L : ℝ =>
      (criticalDaryPositiveMarkedFieldLaw _d₀ _hd₀ 0 (earlyMarkedFatalityEvent _d₀ _hd₀ L 0
        r)).toReal)
      atTop) atTop (𝓝 0)) :
    ∀ᵐ q ∂reverseSpineExtension _d₀ _hd₀ Λ, BddAbove (Set.range (markedThreshold _d₀ _hd₀ q)) := by
  let _ := criticalDaryPositiveMarkedFieldLaw_probability _d₀ _hd₀ (le_refl (0 : ℝ))
  let Q := criticalDaryPositiveMarkedFieldLaw _d₀ _hd₀ 0
  let U (r : ℕ) (L : ℝ) := (Q (earlyMarkedFatalityEvent _d₀ _hd₀ L 0 r)).toReal
  let b (r : ℕ) := ENNReal.ofReal (limsup (U r) atTop)
  have hb : Tendsto b atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal hLhut
  have hm := ae_eventually_absent_of_window_bounds _d₀ _hd₀ (reverseSpineExtension _d₀ _hd₀ Λ)
    (fun i q => 1 < markedThreshold _d₀ _hd₀ q i) b hb ?_
  · filter_upwards [hm] with q hq
    exact bddAbove_range_of_eventually_le _d₀ _hd₀ 1 (by simpa only [not_lt] using hq)
  · intro r K
    let A : Set ReverseSpineData := {q | ∃ i, r ≤ i ∧ i < K ∧ 1 < markedThreshold _d₀ _hd₀ q i}
    let T := windowSpineBadTest _d₀ _hd₀ K r
    let H (L : ℝ) := markedStrictAboveHistoryEvent L 0 K
    let I (L : ℝ) := ∫ m in H L, T (markedStrictAboveReverseExit L 0 K m) ∂Q
    have ht := (hlim K T (reverseExitTest_windowSpineBadTest _d₀ _hd₀ K r)).mul
      (tendsto_criticalDaryMarkedStrictAboveHistoryMass _d₀ _hd₀ (le_refl (0 : ℝ)) K)
    rw [mul_one, integral_windowSpineBad_eq_measure _d₀ _hd₀ Λ K r] at ht
    have hI : Tendsto I atTop (𝓝 ((reverseSpineExtension _d₀ _hd₀ Λ A).toReal)) := by
      refine ht.congr' ?_
      filter_upwards [eventually_criticalDaryMarkedStrictAboveHistoryMass_pos _d₀ _hd₀ (le_refl (0 :
        ℝ)) K]
        with L hL
      have htT := (reverseExitTest_iff K _).mp (reverseExitTest_windowSpineBadTest _d₀ _hd₀ K r)
      obtain ⟨B, hB⟩ := htT.2.1
      exact (integral_eq_criticalDaryMarkedReverseExitConditionalExpectation_mul _d₀ _hd₀ hL
        (measure_ne_top _ _)
        (Integrable.of_bound (htT.1.comp (measurable_markedStrictAboveReverseExit L 0 K)
          ).aestronglyMeasurable B (Eventually.of_forall fun m => by
            simpa only [Real.norm_eq_abs, Function.comp_apply] using hB _)).integrableOn).symm
    have hconst : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hdiff : Tendsto (fun L => I L - (1 - (Q (H L)).toReal)) atTop
        (𝓝 ((reverseSpineExtension _d₀ _hd₀ Λ A).toReal)) := by
      simpa only [sub_self, sub_zero] using
        hI.sub (hconst.sub (tendsto_criticalDaryMarkedStrictAboveHistoryMass _d₀ _hd₀ (le_refl (0 :
          ℝ)) K))
    have hle : (reverseSpineExtension _d₀ _hd₀ Λ A).toReal ≤ limsup (U r) atTop := by
      rw [← hdiff.limsup_eq]
      refine limsup_le_limsup ?_ hdiff.isCoboundedUnder_le ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
        exact sub_le_iff_le_add.mpr (setIntegral_windowSpineBad_le _d₀ _hd₀ hL K r)
      · refine ⟨1, eventually_map.mpr (Eventually.of_forall fun L => ?_)⟩
        exact (measureReal_le_one (μ := Q) (s := earlyMarkedFatalityEvent _d₀ _hd₀ L 0 r))
    change reverseSpineExtension _d₀ _hd₀ Λ A ≤ b r
    rw [← ENNReal.ofReal_toReal (measure_ne_top (reverseSpineExtension _d₀ _hd₀ Λ) A)]
    exact ENNReal.ofReal_le_ofReal hle

end BGW.BranchingRandomWalk.CriticalDaryInverseSpineRealization
