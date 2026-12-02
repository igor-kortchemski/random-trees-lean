/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitRealizationAuxWindowLimit
import all BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitRealizationAuxMass
import all BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitRealizationAuxSample
import all BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitRealizationAuxThreshold
import all BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitRealizationAuxExtension
import all BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitRealizationAuxExhaustion
import all BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitJointMeasurability
import all BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitWindowFunctionals

/-! # Full and good ratios on the common limiting sample law -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology Classical

namespace BGW.BranchingRandomWalk.CriticalBinaryInverseSpineRealization

private def selectSampleMeasure (κ : Option ℝ) (p : CriticalHighBarrierInverseSpineSample) :
    Measure ℝ :=
  match κ with
  | none => p.1.1
  | some c => p.1.2.1 c

private theorem measurable_selectSampleMeasure (κ : Option ℝ) :
    Measurable (selectSampleMeasure κ) := by
  cases κ with
  | none => exact measurable_fst.comp measurable_fst
  | some c =>
    exact (measurable_pi_apply c).comp
      (measurable_subtype_coe.comp (measurable_snd.comp measurable_fst))

private def sampleRatio (κ : Option ℝ) (f : ℝ → ℝ)
    (p : CriticalHighBarrierInverseSpineSample) : ℝ :=
  Real.exp (-∫ y, f y ∂selectSampleMeasure κ p) * p.2⁻¹

private theorem measurable_sampleRatio (κ : Option ℝ) (f : ℝ → ℝ) (hf : Measurable f)
    (hn : ∀ y, 0 ≤ f y) : Measurable (sampleRatio κ f) := by
  unfold sampleRatio
  simp_rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hn) hf.aestronglyMeasurable]
  exact (((Measure.measurable_lintegral hf.ennreal_ofReal).comp
    (measurable_selectSampleMeasure κ)).ennreal_toReal.neg.exp).mul measurable_snd.inv

private theorem selectSampleMeasure_spineSample (κ : Option ℝ)
    (hκ : ∀ c, κ = some c → 1 ≤ c) (q : ReverseSpineData) :
    selectSampleMeasure κ (spineSample q) = spineMeasure κ q := by
  cases κ with
  | none => rfl
  | some c => simp [selectSampleMeasure, spineSample, max_eq_right (hκ c rfl)]

private theorem tendsto_spineWindowRatio (q : ReverseSpineData)
    (hT : 0 < reverseSpineTime q.1) (hS : ∀ k : ℕ, 0 ≤ q.1.2 (k + 1))
    (hfin : reverseSpineSiblingExpMass (reverseSpineTime q.1) q.1.2 q.2.1 q.2.2 ≠ ⊤)
    (κ : Option ℝ) (hκ : ∀ c, κ = some c → 1 ≤ c)
    (f : ℝ → ℝ) (hf : Continuous f) (hC : HasCompactSupport f) (hn : ∀ y, 0 ≤ f y) :
    Tendsto (fun K => criticalInfiniteWindowRatio κ 1 K f
      (reverseExitLimitObservation K q.1) (reverseSpineAssemblePrefix q.1 K q.2))
      atTop (𝓝 (sampleRatio κ f (spineSample q))) := by
  let z := fun K => reverseExitLimitObservation K q.1
  let w := fun K => reverseSpineAssemblePrefix q.1 K q.2
  let N := fun K => criticalReverseWindowNumeratorMass κ 1 K f (z K) (w K)
  let D := fun K => criticalReverseWindowDenominatorMass 1 K (z K) (w K)
  let I (μ : Measure ℝ) := ∫⁻ y, ENNReal.ofReal (f y) ∂μ
  let J (μ : Measure ℝ) := ∫⁻ y, ENNReal.ofReal (spineExp y) ∂μ
  have hκpos : ∀ c, κ = some c → 0 < c := fun c hc => zero_lt_one.trans_le (hκ c hc)
  obtain ⟨hμ, hMass, _, _⟩ := spineSample_fullMass q hT hfin
  let _ : IsFiniteMeasure (spineMeasure none q) := hμ
  have hJ : J (spineMeasure none q) ≠ ⊤ := spineMeasure_expMass_ne_top q hfin
  have hI : I (spineMeasure none q) ≠ ⊤ := by
    obtain ⟨B, hB⟩ := hf.bddAbove_range_of_hasCompactSupport hC
    have h : I (spineMeasure none q) ≤
        ENNReal.ofReal B * spineMeasure none q Set.univ := by
      rw [← lintegral_const]
      exact lintegral_mono fun y => ENNReal.ofReal_le_ofReal (hB (Set.mem_range_self y))
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top _ _)) h
  have hIκ : I (spineMeasure κ q) ≠ ⊤ := by
    cases κ with
    | none => exact hI
    | some c =>
      exact ne_top_of_le_ne_top hI (lintegral_mono' (reverseSpineMeasure_good_le _ _ _ _ c) le_rfl)
  have finitePrefix (κ : Option ℝ) (g : ℝ → ℝ≥0∞) (hg : Measurable g)
      (hgfin : (∫⁻ y, g y ∂spineMeasure none q) ≠ ⊤) (K : ℕ) :
      (∑' u, prefixAtomMass q κ g K u) ≠ ⊤ := by
    apply ne_top_of_le_ne_top hgfin
    rw [lintegral_spineMeasure_atoms q none g hg]
    apply ENNReal.tsum_le_tsum
    intro u
    by_cases h : reverseSpineExit (reverseSpineTime q.1) q.1.2 q.2.1 q.2.2 u
    · simp only [h, true_and, reduceCtorEq, false_implies, implies_true, ite_true, prefixAtomMass]
      split_ifs <;> simp
    · simp [prefixAtomMass, h]
  have hN K : N K ≠ ⊤ := by
    rw [show N K = _ from windowNumeratorMass_eq q K κ hκpos f hf.measurable]
    exact finitePrefix κ _ hf.measurable.ennreal_ofReal hI K
  have hD K : D K ≠ ⊤ := by
    rw [show D K = _ from windowDenominatorMass_eq q K]
    exact finitePrefix none _ measurable_spineExp.ennreal_ofReal hJ K
  have hNlim : Tendsto N atTop (𝓝 (I (spineMeasure κ q))) := by
    simpa only [N, z, w, windowNumeratorMass_eq q _ κ hκpos f hf.measurable] using
      tendsto_prefixAtomMass q κ _ hf.measurable.ennreal_ofReal hI
  have hDlim : Tendsto D atTop (𝓝 (J (spineMeasure none q))) := by
    simpa only [D, z, w, windowDenominatorMass_eq] using
      tendsto_prefixAtomMass q none _ measurable_spineExp.ennreal_ofReal hJ
  have hp2 : (spineSample q).2 ≠ 0 := (zero_lt_one.trans_le hMass).ne'
  have ht := (((ENNReal.continuousAt_toReal hIκ).tendsto.comp hNlim).neg.rexp).div
    ((ENNReal.continuousAt_toReal hJ).tendsto.comp hDlim) hp2
  unfold sampleRatio
  rw [selectSampleMeasure_spineSample κ hκ q,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hn)
      hf.measurable.aestronglyMeasurable, ← div_eq_mul_inv]
  apply ht.congr'
  filter_upwards with K
  have hOK : criticalReverseWindowDataOK κ 1 K f (z K) (w K) :=
    (criticalReverseWindowDataOK_iff _ _ _ _ _ _).mpr
      ⟨zero_lt_one,
        by simpa only [z, reverseExitLimitObservation_eq_height, reverseSpineTime_eq] using hT,
        fun i => by simpa only [z, reverseExitLimitObservation_eq_height] using hS i.val,
        hN K, hD K⟩
  change Real.exp (-(N K).toReal) / (D K).toReal =
    criticalInfiniteWindowRatio κ 1 K f (z K) (w K)
  have hN' : criticalReverseWindowNumeratorMass κ 1 K f (z K) (w K) ≠ ⊤ := hN K
  simp only [criticalInfiniteWindowRatio_def, ite_eq_left hOK,
    criticalReverseWindowNumerator_def, ite_eq_right hN', criticalReverseWindowDenominator_def, N,
    D]

local instance (Λ : Measure ReverseSpinePath) [IsProbabilityMeasure Λ] :
    IsProbabilityMeasure (reverseSpineExtension Λ) := reverseSpineExtension_probability Λ

private theorem tendsto_integral_spineWindowRatio
    (Λ : Measure ReverseSpinePath) [IsProbabilityMeasure Λ]
    (h : ∀ᵐ q ∂reverseSpineExtension Λ, 0 < reverseSpineTime q.1 ∧
      (∀ k : ℕ, 0 ≤ q.1.2 (k + 1)) ∧
      reverseSpineSiblingExpMass (reverseSpineTime q.1) q.1.2 q.2.1 q.2.2 ≠ ⊤)
    (κ : Option ℝ) (hκ : ∀ c, κ = some c → 1 ≤ c)
    (f : ℝ → ℝ) (hf : Continuous f) (hc : HasCompactSupport f) (hn : ∀ y, 0 ≤ f y) :
    Tendsto (fun K => ∫ p, criticalInfiniteWindowFunctional κ 1 K f
      (reverseExitLimitObservation K p) ∂Λ) atTop
      (𝓝 (∫ p, sampleRatio κ f p ∂spineLaw Λ)) := by
  let R (K : ℕ) (a : (ℝ × (Fin K → ℝ)) × CriticalReverseWindowData) :=
    criticalInfiniteWindowRatio κ 1 K f a.1 a.2
  have hm K : Measurable (R K) := measurableInfiniteWindowRatio_joint κ 1 K f hf.measurable
  have hb (K : ℕ) (p) : ‖R K p‖ ≤ 1 :=
    critical_infiniteWindowRatio_norm_le_one κ 1 K f p.1 p.2
  rw [spineLaw, integral_map measurable_spineSample.aemeasurable
    (measurable_sampleRatio κ f hf.measurable hn).aestronglyMeasurable]
  let G (K : ℕ) (q : ReverseSpineData) :=
    R K (reverseExitLimitObservation K q.1, reverseSpineAssemblePrefix q.1 K q.2)
  refine (tendsto_integral_of_dominated_convergence (fun _ : ReverseSpineData => (1 : ℝ))
    (μ := reverseSpineExtension Λ) (F := G)
    (fun K => ((hm K).comp (((measurable_reverseSpineObservation K).comp measurable_fst).prodMk
      (measurable_reverseSpineAssemblePrefix K))).aestronglyMeasurable)
    (integrable_const _) (fun K => Eventually.of_forall fun q => hb K _) ?_).congr' ?_
  · filter_upwards [h] with q ⟨hT, hS, hfin⟩
    exact tendsto_spineWindowRatio q hT hS hfin κ hκ f hf hc hn
  · exact Eventually.of_forall fun K => (integral_reverseSpine_prefix Λ K _ (hm K) 1 (hb K)).trans
      (by simp only [R, criticalInfiniteWindowFunctional_def])

end BGW.BranchingRandomWalk.CriticalBinaryInverseSpineRealization
