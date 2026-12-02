/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxPushforward
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxRatioLimit
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxMass
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxSample
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxThreshold
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxExtension
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxOccupation
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxGoodness
import BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxWindowInterface

/-! # Inner and outer continuity on the common sample law -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace BGW.BranchingRandomWalk.CriticalDaryInverseSpineRealization

local instance outerReverseSpineExtensionProbability (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (Λ : Measure ReverseSpinePath)
  [IsProbabilityMeasure Λ] :
    IsProbabilityMeasure (reverseSpineExtension _d₀ _hd₀ Λ) := reverseSpineExtension_probability _d₀
      _hd₀ Λ

local instance outerReverseSpineFieldKernelMarkov (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) : IsMarkovKernel (reverseSpineFieldKernel
  _d₀
  _hd₀) :=
  reverseSpineFieldKernel_markov _d₀ _hd₀

private theorem tendsto_setIntegral_spineInner (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀)
    (Λ : Measure ReverseSpinePath) {x : ℝ} (hx : 0 ≤ x)
    (hlim : ∀ (K : ℕ) (F : ℝ × (Fin K → ℝ) → ℝ), ReverseExitTest K F →
      Tendsto (fun L : ℝ => criticalDaryMarkedReverseExitConditionalExpectation _d₀ _hd₀ L x K F)
        atTop (𝓝 (∫ p, F (reverseExitLimitObservation K p) ∂Λ)))
    (κ : Option ℝ) (K : ℕ) (f : ℝ → ℝ) (hf : Continuous f) (hn : ∀ y, 0 ≤ f y) :
    Tendsto (fun L : ℝ =>
      ∫ m in markedStrictAboveHistoryEvent L x K,
        criticalDaryInfiniteWindowFunctional _d₀ _hd₀ κ L K f (markedStrictAboveReverseExit L x K m)
        ∂criticalDaryPositiveMarkedFieldLaw _d₀ _hd₀ x) atTop
      (𝓝 (∫ p, criticalDaryInfiniteWindowFunctional _d₀ _hd₀ κ 1 K f
        (reverseExitLimitObservation K p) ∂Λ)) :=
  tendsto_setIntegral_infiniteWindowFunctional_of_countable _d₀ _hd₀ Λ hx hlim κ K f hf.measurable
    ((reverseExitTest_iff K _).mp (reverseExitTest_infiniteWindowFunctional_one _d₀ _hd₀ κ K f hf
      hn)).2.2

private theorem reverseSpine_common_continuity (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀)
    (hLhut : Tendsto (fun r : ℕ => limsup (fun L : ℝ =>
      (criticalDaryPositiveMarkedFieldLaw _d₀ _hd₀ 0 {m | ∃ k : ℕ,
        k + r < criticalUpperSpineTime L 0 m ∧ ¬GoodSiblingPath (sharedShiftCriticalTilt _d₀) L 0
          m.1
          (criticalSpineAddress m.2 (k + 1))}).toReal)
      atTop) atTop (𝓝 0)) :
    ∃ Q : Measure CriticalHighBarrierInverseSpineSample, IsProbabilityMeasure Q ∧
      (∀ᵐ p ∂Q, 1 ≤ p.2) ∧
      ((∀ᵐ p ∂Q,
        p.1.1 (Set.Iic 0) = 0 ∧ IsLocallyFiniteMeasure p.1.1 ∧
        (∀ A : Set ℝ, MeasurableSet A →
          (∃ n : ℕ, p.1.1 A = (n : ℝ≥0∞)) ∨ p.1.1 A = ⊤) ∧
        (∀ κ : ℝ, 1 ≤ κ →
          p.1.2.1 κ (Set.Iic 0) = 0 ∧ p.1.2.1 κ ≤ p.1.1) ∧
        (∀ A : Set ℝ, MeasurableSet A →
          Tendsto (fun κ : ℝ => p.1.2.1 κ A) atTop (𝓝 (p.1.1 A))) ∧
        0 < p.2 ∧ Integrable (fun z : ℝ => Real.exp (sharedShiftCriticalTilt _d₀ * z)) p.1.1 ∧
        p.2 = ∫ z, Real.exp (sharedShiftCriticalTilt _d₀ * z) ∂p.1.1) ∧
        (∀ κ : ℝ, 1 ≤ κ → ∀ᵐ p ∂Q, ∀ A : Set ℝ, MeasurableSet A →
          (∃ n : ℕ, p.1.2.1 κ A = (n : ℝ≥0∞)) ∨ p.1.2.1 κ A = ⊤)) ∧
      ∀ (κ : Option ℝ), (∀ c, κ = some c → 1 ≤ c) → ∀ {x : ℝ}, 0 ≤ x →
        ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f → (∀ y, 0 ≤ f y) →
        ∃ a : ℕ → ℝ,
          (∀ K, Tendsto (fun L : ℝ =>
            ∫ m in markedStrictAboveHistoryEvent L x K,
              criticalDaryInfiniteWindowFunctional _d₀ _hd₀ κ L K f (markedStrictAboveReverseExit L
                x
                K m)
              ∂criticalDaryPositiveMarkedFieldLaw _d₀ _hd₀ x) atTop (𝓝 (a K))) ∧
          Tendsto a atTop (𝓝 (∫ p, Real.exp (-∫ y, f y ∂(match κ with
            | none => p.1.1
            | some c => p.1.2.1 c)) * p.2⁻¹ ∂Q)) := by
  obtain ⟨Λ, hΛ, hU, _, _, hpath, _, _, hlim⟩ := exists_criticalDaryReverseExitLimitLaw _d₀ _hd₀
  let _ := hΛ
  let h0 := hlim 0 (le_refl _)
  have hB := ae_bddAbove_markedThreshold _d₀ _hd₀ Λ h0 hLhut
  have hT := ae_spine_positive_time _d₀ _hd₀ Λ hU (hpath.mono fun p hp => by
    rw [criticalLastNewMinimumHeight_eq_of_last_minimum p.2 _ hp.2.2.2.2.1 (fun j hj => by
      by_cases hjτ : j ≤ lastNewMinimumTime p.2
      · exact hp.2.2.2.2.2.1 j hj hjτ
      · exact (hp.2.2.2.2.2.2.1 j (lt_of_not_ge hjτ)).le) hp.2.2.2.2.2.2.1]
    exact hp.2.2.2.2.2.2.2.1)
  have hS : ∀ᵐ p ∂Λ, ∀ k : ℕ, 0 ≤ p.2 (k + 1) :=
    hpath.mono fun _ hp k => (hp.2.2.2.2.2.2.2.2 k).le
  have hS' : ∀ᵐ q ∂reverseSpineExtension _d₀ _hd₀ Λ, ∀ k : ℕ, 0 ≤ q.1.2 (k + 1) := by
    apply Measure.ae_compProd_of_ae_fst _ _ hS
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun k => measurableSet_le measurable_const (by fun_prop)
  have hρ : 0 < sharedShiftCriticalTilt _d₀ / 2 := half_pos ((criticalDaryLaw_isCriticalLaw _d₀
    _hd₀).params.rho_pos)
  have hocc := ae_reverseSpine_occupation_summable _d₀ _hd₀ Λ h0 hS hρ
  have hfin := ae_spine_siblingExp_finite _d₀ _hd₀ Λ hB hocc
  have hMass : ∀ᵐ p ∂spineLaw _d₀ _hd₀ Λ, 1 ≤ p.2 := by
    apply (ae_map_iff (measurable_spineSample _d₀ _hd₀).aemeasurable
      (measurableSet_le measurable_const measurable_snd)).mpr
    filter_upwards [hT, hfin] with q hT hfin
    exact (spineSample_fullMass _d₀ _hd₀ q hT hfin).2.1
  have hprop : sampleProperties _d₀ _hd₀ (spineLaw _d₀ _hd₀ Λ) (spineExp _d₀ _hd₀) := by
    apply sampleProperties_map _d₀ _hd₀ (reverseSpineExtension _d₀ _hd₀ Λ) (spineSample _d₀ _hd₀)
      (measurable_spineSample _d₀ _hd₀) (spineExp _d₀ _hd₀)
      (measurable_spineExp _d₀ _hd₀) (fun y => Real.exp_nonneg _)
    filter_upwards [hT, hB, hfin] with q ht hb hf
    obtain ⟨hs, _, hc, hg, he, hp⟩ := spineSample_source_properties _d₀ _hd₀ q ht hb hf
    exact ⟨(spineSample_fullMass _d₀ _hd₀ q ht hf).1, hs, hc,
      fun c hc => (hg c hc).2, he _ .univ, hp⟩
  refine ⟨spineLaw _d₀ _hd₀ Λ, spineLaw_probability _d₀ _hd₀ Λ, hMass, hprop, ?_⟩
  intro κ hκ x hx f hf hc hn
  refine ⟨fun K => ∫ p, criticalDaryInfiniteWindowFunctional _d₀ _hd₀ κ 1 K f
      (reverseExitLimitObservation K p) ∂Λ,
    fun K => tendsto_setIntegral_spineInner _d₀ _hd₀ Λ hx (hlim x hx) κ K f hf hn, ?_⟩
  exact tendsto_integral_spineWindowRatio _d₀ _hd₀ Λ (hT.and (hS'.and hfin)) κ hκ f hf hc hn

end BGW.BranchingRandomWalk.CriticalDaryInverseSpineRealization
