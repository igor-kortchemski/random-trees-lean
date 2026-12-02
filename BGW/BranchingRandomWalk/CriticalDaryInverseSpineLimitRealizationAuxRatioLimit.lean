/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxWindowLimit
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxMass
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxSample
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxThreshold
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxExtension
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxExhaustion
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxJointMeasurability
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxWindowBounds
import BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxWindowInterface

/-! # Full and good ratios on the common limiting sample law -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology Classical

namespace BGW.BranchingRandomWalk.CriticalDaryInverseSpineRealization

private def selectSampleMeasure (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (κ : Option ℝ) (p :
  CriticalHighBarrierInverseSpineSample) :
    Measure ℝ :=
  match κ with
  | none => p.1.1
  | some c => p.1.2.1 c

private theorem measurable_selectSampleMeasure (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (κ : Option ℝ) :
    Measurable (selectSampleMeasure _d₀ _hd₀ κ) := by
  cases κ with
  | none => exact measurable_fst.comp measurable_fst
  | some c =>
    exact (measurable_pi_apply c).comp
      (measurable_subtype_coe.comp (measurable_snd.comp measurable_fst))

private def sampleRatio (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (κ : Option ℝ) (f : ℝ → ℝ)
    (p : CriticalHighBarrierInverseSpineSample) : ℝ :=
  Real.exp (-∫ y, f y ∂selectSampleMeasure _d₀ _hd₀ κ p) * p.2⁻¹

private theorem measurable_sampleRatio (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (κ : Option ℝ) (f : ℝ → ℝ) (hf :
  Measurable f)
    (hn : ∀ y, 0 ≤ f y) : Measurable (sampleRatio _d₀ _hd₀ κ f) := by
  unfold sampleRatio
  simp_rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hn) hf.aestronglyMeasurable]
  exact (((Measure.measurable_lintegral hf.ennreal_ofReal).comp
    (measurable_selectSampleMeasure _d₀ _hd₀ κ)).ennreal_toReal.neg.exp).mul measurable_snd.inv

private theorem selectSampleMeasure_spineSample (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (κ : Option ℝ)
    (hκ : ∀ c, κ = some c → 1 ≤ c) (q : ReverseSpineData) :
    selectSampleMeasure _d₀ _hd₀ κ (spineSample _d₀ _hd₀ q) = spineMeasure _d₀ _hd₀ κ q := by
  cases κ with
  | none => rfl
  | some c => simp [selectSampleMeasure, spineSample, max_eq_right (hκ c rfl)]

private theorem tendsto_spineWindowRatio (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (q : ReverseSpineData)
    (hT : 0 < reverseSpineTime _d₀ _hd₀ q.1) (hS : ∀ k : ℕ, 0 ≤ q.1.2 (k + 1))
    (hfin : reverseSpineSiblingExpMass _d₀ _hd₀ (reverseSpineTime _d₀ _hd₀ q.1) q.1.2 q.2.1 q.2.2 ≠
      ⊤)
    (κ : Option ℝ) (hκ : ∀ c, κ = some c → 1 ≤ c)
    (f : ℝ → ℝ) (hf : Continuous f) (hC : HasCompactSupport f) (hn : ∀ y, 0 ≤ f y) :
    Tendsto (fun K => criticalDaryInfiniteWindowRatio _d₀ _hd₀ κ 1 K f
      (reverseExitLimitObservation K q.1) (reverseSpineAssemblePrefix _d₀ _hd₀ q.1 K q.2))
      atTop (𝓝 (sampleRatio _d₀ _hd₀ κ f (spineSample _d₀ _hd₀ q))) := by
  let z := fun K => reverseExitLimitObservation K q.1
  let w := fun K => reverseSpineAssemblePrefix _d₀ _hd₀ q.1 K q.2
  let N := fun K => criticalDaryReverseWindowNumeratorMass _d₀ _hd₀ κ 1 K f (z K) (w K)
  let D := fun K => criticalDaryReverseWindowDenominatorMass _d₀ _hd₀ 1 K (z K) (w K)
  let I (μ : Measure ℝ) := ∫⁻ y, ENNReal.ofReal (f y) ∂μ
  let J (μ : Measure ℝ) := ∫⁻ y, ENNReal.ofReal (spineExp _d₀ _hd₀ y) ∂μ
  have hκpos : ∀ c, κ = some c → 0 < c := fun c hc => zero_lt_one.trans_le (hκ c hc)
  obtain ⟨hμ, hMass, _, _⟩ := spineSample_fullMass _d₀ _hd₀ q hT hfin
  let _ : IsFiniteMeasure (spineMeasure _d₀ _hd₀ none q) := hμ
  have hJ : J (spineMeasure _d₀ _hd₀ none q) ≠ ⊤ := spineMeasure_expMass_ne_top _d₀ _hd₀ q hfin
  have hI : I (spineMeasure _d₀ _hd₀ none q) ≠ ⊤ := by
    obtain ⟨B, hB⟩ := hf.bddAbove_range_of_hasCompactSupport hC
    have h : I (spineMeasure _d₀ _hd₀ none q) ≤
        ENNReal.ofReal B * spineMeasure _d₀ _hd₀ none q Set.univ := by
      rw [← lintegral_const]
      exact lintegral_mono fun y => ENNReal.ofReal_le_ofReal (hB (Set.mem_range_self y))
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top _ _)) h
  have hIκ : I (spineMeasure _d₀ _hd₀ κ q) ≠ ⊤ := by
    cases κ with
    | none => exact hI
    | some c =>
      exact ne_top_of_le_ne_top hI (lintegral_mono' (reverseSpineMeasure_good_le _d₀ _hd₀ _ _ _ _ c)
        le_rfl)
  have finitePrefix (κ : Option ℝ) (g : ℝ → ℝ≥0∞) (hg : Measurable g)
      (hgfin : (∫⁻ y, g y ∂spineMeasure _d₀ _hd₀ none q) ≠ ⊤) (K : ℕ) :
      (∑' u, prefixAtomMass _d₀ _hd₀ q κ g K u) ≠ ⊤ := by
    apply ne_top_of_le_ne_top hgfin
    rw [lintegral_spineMeasure_atoms _d₀ _hd₀ q none g hg]
    apply ENNReal.tsum_le_tsum
    intro u
    by_cases h : reverseSpineExit _d₀ _hd₀ (reverseSpineTime _d₀ _hd₀ q.1) q.1.2 q.2.1 q.2.2 u
    · simp only [h, true_and, reduceCtorEq, false_implies, implies_true, ite_true, prefixAtomMass]
      split_ifs <;> simp
    · simp [prefixAtomMass, h]
  have hN K : N K ≠ ⊤ := by
    rw [show N K = _ from windowNumeratorMass_eq _d₀ _hd₀ q K κ hκpos f hf.measurable]
    exact finitePrefix κ _ hf.measurable.ennreal_ofReal hI K
  have hD K : D K ≠ ⊤ := by
    rw [show D K = _ from windowDenominatorMass_eq _d₀ _hd₀ q K]
    exact finitePrefix none _ (measurable_spineExp _d₀ _hd₀).ennreal_ofReal hJ K
  have hNlim : Tendsto N atTop (𝓝 (I (spineMeasure _d₀ _hd₀ κ q))) := by
    simpa only [N, z, w, windowNumeratorMass_eq _d₀ _hd₀ q _ κ hκpos f hf.measurable] using
      tendsto_prefixAtomMass _d₀ _hd₀ q κ _ hf.measurable.ennreal_ofReal hI
  have hDlim : Tendsto D atTop (𝓝 (J (spineMeasure _d₀ _hd₀ none q))) := by
    simpa only [D, z, w, windowDenominatorMass_eq _d₀ _hd₀] using
      tendsto_prefixAtomMass _d₀ _hd₀ q none _ (measurable_spineExp _d₀ _hd₀).ennreal_ofReal hJ
  have hp2 : (spineSample _d₀ _hd₀ q).2 ≠ 0 := (zero_lt_one.trans_le hMass).ne'
  have ht := (((ENNReal.continuousAt_toReal hIκ).tendsto.comp hNlim).neg.rexp).div
    ((ENNReal.continuousAt_toReal hJ).tendsto.comp hDlim) hp2
  unfold sampleRatio
  rw [selectSampleMeasure_spineSample _d₀ _hd₀ κ hκ q,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hn)
      hf.measurable.aestronglyMeasurable, ← div_eq_mul_inv]
  apply ht.congr'
  filter_upwards with K
  have hOK : criticalDaryReverseWindowDataOK _d₀ _hd₀ κ 1 K f (z K) (w K) :=
    (criticalDaryReverseWindowDataOK_iff _d₀ _hd₀ _ _ _ _ _ _).mpr
      ⟨zero_lt_one,
        by simpa only [z, reverseExitLimitObservation_eq_height, reverseSpineTime_eq _d₀ _hd₀] using
          hT,
        fun i => by simpa only [z, reverseExitLimitObservation_eq_height] using hS i.val,
        hN K, hD K⟩
  change Real.exp (-(N K).toReal) / (D K).toReal =
    criticalDaryInfiniteWindowRatio _d₀ _hd₀ κ 1 K f (z K) (w K)
  have hN' : criticalDaryReverseWindowNumeratorMass _d₀ _hd₀ κ 1 K f (z K) (w K) ≠ ⊤ := hN K
  simp only [criticalDaryInfiniteWindowRatio_def _d₀ _hd₀, ite_eq_left hOK,
    criticalDaryReverseWindowNumerator_def _d₀ _hd₀, ite_eq_right hN',
      criticalDaryReverseWindowDenominator_def _d₀ _hd₀, N,
    D]

local instance ratioLimitReverseSpineExtensionProbability (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (Λ : Measure ReverseSpinePath)
  [IsProbabilityMeasure Λ] :
    IsProbabilityMeasure (reverseSpineExtension _d₀ _hd₀ Λ) := reverseSpineExtension_probability _d₀
      _hd₀ Λ

private theorem tendsto_integral_spineWindowRatio (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀)
    (Λ : Measure ReverseSpinePath) [IsProbabilityMeasure Λ]
    (h : ∀ᵐ q ∂reverseSpineExtension _d₀ _hd₀ Λ, 0 < reverseSpineTime _d₀ _hd₀ q.1 ∧
      (∀ k : ℕ, 0 ≤ q.1.2 (k + 1)) ∧
      reverseSpineSiblingExpMass _d₀ _hd₀ (reverseSpineTime _d₀ _hd₀ q.1) q.1.2 q.2.1 q.2.2 ≠ ⊤)
    (κ : Option ℝ) (hκ : ∀ c, κ = some c → 1 ≤ c)
    (f : ℝ → ℝ) (hf : Continuous f) (hc : HasCompactSupport f) (hn : ∀ y, 0 ≤ f y) :
    Tendsto (fun K => ∫ p, criticalDaryInfiniteWindowFunctional _d₀ _hd₀ κ 1 K f
      (reverseExitLimitObservation K p) ∂Λ) atTop
      (𝓝 (∫ p, sampleRatio _d₀ _hd₀ κ f p ∂spineLaw _d₀ _hd₀ Λ)) := by
  let R (K : ℕ) (a : (ℝ × (Fin K → ℝ)) × CriticalReverseWindowData) :=
    criticalDaryInfiniteWindowRatio _d₀ _hd₀ κ 1 K f a.1 a.2
  have hm K : Measurable (R K) := measurableDaryInfiniteWindowRatio_joint _d₀ _hd₀ κ 1 K f
    hf.measurable
  have hb (K : ℕ) (p) : ‖R K p‖ ≤ 1 :=
    critical_infiniteWindowRatio_norm_le_one _d₀ _hd₀ κ 1 K f p.1 p.2
  rw [spineLaw, integral_map (measurable_spineSample _d₀ _hd₀).aemeasurable
    (measurable_sampleRatio _d₀ _hd₀ κ f hf.measurable hn).aestronglyMeasurable]
  let G (K : ℕ) (q : ReverseSpineData) :=
    R K (reverseExitLimitObservation K q.1, reverseSpineAssemblePrefix _d₀ _hd₀ q.1 K q.2)
  refine (tendsto_integral_of_dominated_convergence (fun _ : ReverseSpineData => (1 : ℝ))
    (μ := reverseSpineExtension _d₀ _hd₀ Λ) (F := G)
    (fun K => ((hm K).comp (((measurable_reverseSpineObservation _d₀ _hd₀ K).comp
      measurable_fst).prodMk
      (measurable_reverseSpineAssemblePrefix _d₀ _hd₀ K))).aestronglyMeasurable)
    (integrable_const _) (fun K => Eventually.of_forall fun q => hb K _) ?_).congr' ?_
  · filter_upwards [h] with q ⟨hT, hS, hfin⟩
    exact tendsto_spineWindowRatio _d₀ _hd₀ q hT hS hfin κ hκ f hf hc hn
  · exact Eventually.of_forall fun K => (integral_reverseSpine_prefix _d₀ _hd₀ Λ K _ (hm K) 1 (hb
    K)).trans
      (by simp only [R, criticalDaryInfiniteWindowFunctional])

end BGW.BranchingRandomWalk.CriticalDaryInverseSpineRealization
