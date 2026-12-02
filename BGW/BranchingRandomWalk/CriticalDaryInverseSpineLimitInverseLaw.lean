/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalDaryReverseExitWindowFunctionals
public import BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitFiniteComputations
public import BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitReverseCoordinates
import BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxAcceptance
import BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxZero
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxGoodness
import BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxExhaustion
import BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxOccupation
import BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxExtension
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxOuter
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxBias
import BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxDensity
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxScaled
import BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxComparison
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxTruncation
import BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxWindowInterface

/-!
# Critical `d`-ary inverse-spine realization and Laplace limits

The critical `d`-ary inverse-spine realization interface, its two fixed-window continuity
properties, and the public finite-barrier Laplace and hitting-probability consequences.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

/-- Full `lemcontinuity`: every fixed-window unnormalized marked expectation has an inner
`L`-limit, and those limits have the stated outer `K`-limit under this particular `Q`. -/
private def criticalDaryFullLemContinuity (d : ℕ) (hd : 2 ≤ d)
    (Q : Measure CriticalHighBarrierInverseSpineSample) : Prop :=
  ∀ {x : ℝ} (_hx : 0 ≤ x), ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
    (∀ y, 0 ≤ f y) →
    ∃ a : ℕ → ℝ,
      (∀ K : ℕ, Tendsto (fun L : ℝ =>
        ∫ m in markedStrictAboveHistoryEvent L x K,
          criticalDaryFullReverseWindowFunctional d hd f L K
            (markedStrictAboveReverseExit L x K m)
          ∂criticalDaryPositiveMarkedFieldLaw d hd x) atTop (𝓝 (a K))) ∧
      Tendsto a atTop
        (𝓝 (∫ p, Real.exp (-∫ y, f y ∂p.1.1) * p.2⁻¹ ∂Q))

/-- Good `lemcontinuity` for every `κ ≥ 1`, with the full window denominator and the same
`Q`. -/
private def criticalDaryGoodLemContinuity (d : ℕ) (hd : 2 ≤ d)
    (Q : Measure CriticalHighBarrierInverseSpineSample) : Prop :=
  ∀ κ : ℝ, 1 ≤ κ → ∀ {x : ℝ} (_hx : 0 ≤ x),
    ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
      (∀ y, 0 ≤ f y) →
      ∃ a : ℕ → ℝ,
        (∀ K : ℕ, Tendsto (fun L : ℝ =>
          ∫ m in markedStrictAboveHistoryEvent L x K,
            criticalDaryGoodReverseWindowFunctional d hd κ f L K
              (markedStrictAboveReverseExit L x K m)
            ∂criticalDaryPositiveMarkedFieldLaw d hd x) atTop (𝓝 (a K))) ∧
        Tendsto a atTop
          (𝓝 (∫ p, Real.exp (-∫ y, f y ∂p.1.2.1 κ) * p.2⁻¹ ∂Q))


open CriticalDaryInverseSpineRealization in
private theorem exists_criticalDaryHighBarrierInverseSpineLaw_with_lemcontinuity_obligation (_d₀ :
  ℕ) (_hd₀ : 2 ≤ _d₀) :
    ∃ Q : Measure CriticalHighBarrierInverseSpineSample,
      IsProbabilityMeasure Q ∧
      IsProbabilityMeasure (criticalDaryHighBarrierInverseSpineBiasedLaw _d₀ _hd₀ Q) ∧
      criticalDaryFullLemContinuity _d₀ _hd₀ Q ∧
      criticalDaryGoodLemContinuity _d₀ _hd₀ Q ∧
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
      (∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
        (∀ y, 0 ≤ f y) →
        criticalDaryHighBarrierLaplace _d₀ _hd₀ f =
          (∫ p, Real.exp (-∫ y, f y ∂p.1.1) * p.2⁻¹ ∂Q) /
            criticalDaryHighBarrierCR _d₀) ∧
      criticalDaryHighBarrierLaplace _d₀ _hd₀ (0 : ℝ → ℝ) =
        (∫ p, p.2⁻¹ ∂Q) / criticalDaryHighBarrierCR _d₀ ∧
      0 < criticalDaryHighBarrierLaplace _d₀ _hd₀ (0 : ℝ → ℝ) ∧
      (∀ {x : ℝ}, 0 ≤ x → ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
        (∀ y, 0 ≤ f y) →
        Tendsto (fun L : ℝ =>
          (L * Real.exp (sharedShiftCriticalTilt _d₀ * L)) *
            criticalDaryHighBarrierJointLaplace _d₀ _hd₀ L x f) atTop
          (𝓝 (criticalDaryHighBarrierStartWeight _d₀ _hd₀ x * criticalDaryHighBarrierLaplace _d₀
            _hd₀
            f))) ∧
      (∀ κ : ℝ, 1 ≤ κ → ∀ {x : ℝ}, 0 ≤ x →
        ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
          (∀ y, 0 ≤ f y) →
          Tendsto (fun L : ℝ =>
            (L * Real.exp (sharedShiftCriticalTilt _d₀ * L)) *
              criticalDaryHighBarrierGoodJointLaplace _d₀ _hd₀ κ L x f) atTop
            (𝓝 (criticalDaryHighBarrierStartWeight _d₀ _hd₀ x *
              ((∫ p, Real.exp (-∫ y, f y ∂p.1.2.1 κ) * p.2⁻¹ ∂Q) /
                criticalDaryHighBarrierCR _d₀)))) ∧
      (∀ {x : ℝ}, 0 ≤ x → ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
        (∀ y, 0 ≤ f y) →
        Tendsto (fun L : ℝ => criticalDaryHighBarrierConditionalLaplace _d₀ _hd₀ L x f) atTop
          (𝓝 (∫ p, Real.exp (-∫ y, f y ∂p.1.1)
            ∂criticalDaryHighBarrierInverseSpineBiasedLaw _d₀ _hd₀ Q))) ∧
      (∀ κ : ℝ, 1 ≤ κ → ∀ {x : ℝ}, 0 ≤ x →
        ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
          (∀ y, 0 ≤ f y) →
          Tendsto (fun L : ℝ => criticalDaryHighBarrierGoodConditionalLaplace _d₀ _hd₀ κ L x f)
            atTop
            (𝓝 (∫ p, Real.exp (-∫ y, f y ∂p.1.2.1 κ)
              ∂criticalDaryHighBarrierInverseSpineBiasedLaw _d₀ _hd₀ Q))) ∧
      criticalDaryHighBarrierInverseMassNormalizer _d₀ _hd₀ *
        (∫ p, p.2 ∂criticalDaryHighBarrierInverseSpineBiasedLaw _d₀ _hd₀ Q) = 1 := by
  suffices h : (Tendsto (fun r : ℕ => limsup (fun L : ℝ =>
      (criticalDaryPositiveMarkedFieldLaw _d₀ _hd₀ 0 {m | ∃ k : ℕ,
        k + r < criticalUpperSpineTime L 0 m ∧ ¬GoodSiblingPath (sharedShiftCriticalTilt _d₀) L 0
          m.1
          (criticalSpineAddress m.2 (k + 1))}).toReal) atTop) atTop (𝓝 0)) ∧
      truncationBound _d₀ _hd₀ by
    have hcmp := finiteWindowComparison_of_truncationBound _d₀ _hd₀ h.2
    obtain ⟨Q, hQ, hMass, hprop, hw⟩ := reverseSpine_common_continuity _d₀ _hd₀ h.1
    let _ := hQ
    have hfull : criticalDaryFullLemContinuity _d₀ _hd₀ Q := by
      intro x hx f hf hc hn
      simpa only [criticalDaryFullReverseWindowFunctional] using hw none (by simp) hx f hf hc hn
    have hgood : criticalDaryGoodLemContinuity _d₀ _hd₀ Q := by
      intro c hc x hx f hf hC hn
      simpa only [criticalDaryGoodReverseWindowFunctional] using
        hw (some c) (by rintro d hd; simpa only [← Option.some.inj hd] using hc) hx f hf hC hn
    have hsFull {x : ℝ} (hx : 0 ≤ x) (f : ℝ → ℝ) (hf : Continuous f)
        (hc : HasCompactSupport f) (hn : ∀ y, 0 ≤ f y) :
        Tendsto (fun L : ℝ => L * Real.exp (sharedShiftCriticalTilt _d₀ * L) *
          criticalDaryHighBarrierJointLaplace _d₀ _hd₀ L x f) atTop (𝓝
            (criticalDaryHighBarrierStartWeight _d₀ _hd₀ x *
            ((∫ p, Real.exp (-∫ y, f y ∂p.1.1) * p.2⁻¹ ∂Q) / criticalDaryHighBarrierCR _d₀))) := by
      obtain ⟨a, hi, ho⟩ := hfull hx f hf hc hn
      exact scaled_jointLimit_of_windowComparison _d₀ _hd₀ hcmp none (by simp) hx f hf hc hn
        (fun K => by
          unfold infiniteMean
          simpa only [criticalDaryFullReverseWindowFunctional] using hi K)
        ho
    have hsGood (c : ℝ) (hc : 1 ≤ c) {x : ℝ} (hx : 0 ≤ x) (f : ℝ → ℝ)
        (hf : Continuous f) (hC : HasCompactSupport f) (hn : ∀ y, 0 ≤ f y) :
        Tendsto (fun L : ℝ => L * Real.exp (sharedShiftCriticalTilt _d₀ * L) *
          criticalDaryHighBarrierGoodJointLaplace _d₀ _hd₀ c L x f) atTop (𝓝
            (criticalDaryHighBarrierStartWeight _d₀ _hd₀ x *
            ((∫ p, Real.exp (-∫ y, f y ∂p.1.2.1 c) * p.2⁻¹ ∂Q) / criticalDaryHighBarrierCR _d₀))) :=
              by
      obtain ⟨a, hi, ho⟩ := hgood c hc hx f hf hC hn
      exact scaled_jointLimit_of_windowComparison _d₀ _hd₀ hcmp (some c)
        (by rintro d hd; simpa only [← Option.some.inj hd] using hc) hx f hf hC hn
        (fun K => by
          unfold infiniteMean
          simpa only [criticalDaryGoodReverseWindowFunctional] using hi K)
        ho
    have hLap (f : ℝ → ℝ) (hf : Continuous f) (hc : HasCompactSupport f)
        (hn : ∀ y, 0 ≤ f y) := criticalHighBarrierLaplace_eq_of_jointLimit _d₀ _hd₀ Q f
          (by simpa only [criticalDaryHighBarrierStartWeight_zero _d₀ _hd₀, one_mul] using
                hsFull (le_refl 0) f hf hc hn)
    have hz {x : ℝ} (hx : 0 ≤ x) := hsFull hx 0 continuous_const HasCompactSupport.zero
      (fun _ => le_refl 0)
    simp only [Pi.zero_apply, integral_zero, neg_zero, Real.exp_zero, one_mul] at hz
    have hA := normalizer_eq_of_jointLimit_zero _d₀ _hd₀ Q (by simpa using hz (le_refl 0))
    have hzero := hLap 0 continuous_const HasCompactSupport.zero (fun _ => le_refl 0)
    simp only [Pi.zero_apply, integral_zero, neg_zero, Real.exp_zero, one_mul] at hzero
    have hpos := (inverseMass_integrable_and_pos _d₀ _hd₀ Q hMass).2
    have hHit {x : ℝ} (hx : 0 ≤ x) := hz hx
    simp only [criticalDaryHighBarrierJointLaplace_zero _d₀ _hd₀] at hHit
    refine ⟨Q, hQ, isProbabilityMeasure_criticalBiasedLaw _d₀ _hd₀ Q hMass hA, hfull, hgood,
      hprop, hLap, hzero, hzero ▸ div_pos hpos (criticalDaryHighBarrierCR_pos _d₀ _hd₀), ?_,
      (by intro c hc x hx f hf hC hn; exact hsGood c hc hx f hf hC hn), ?_, ?_,
      criticalBiasedLaw_integral_mass _d₀ _hd₀ Q hMass hA⟩
    · intro x hx f hf hc hn
      rw [hLap f hf hc hn]
      exact hsFull hx f hf hc hn
    · intro x hx f hf hc hn
      exact tendsto_conditional_of_scaled_joint _d₀ _hd₀ hx Q hMass hA _ _ (hsFull hx f hf hc hn)
        (hHit hx)
    · intro c hκ x hx f hf hc hn
      exact tendsto_conditional_of_scaled_joint _d₀ _hd₀ hx Q hMass hA _ _ (hsGood c hκ hx f hf hc
        hn)
        (hHit hx)
  exact ⟨expanded_criticalDaryLhut0_spine _d₀ _hd₀ (le_refl (0 : ℝ)), truncationBound_holds _d₀
    _hd₀⟩

private theorem exists_criticalDaryHighBarrierInverseSpineLaw_obligation (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀)
  :
    ∃ Q : Measure CriticalHighBarrierInverseSpineSample,
      IsProbabilityMeasure Q ∧
      IsProbabilityMeasure (criticalDaryHighBarrierInverseSpineBiasedLaw _d₀ _hd₀ Q) ∧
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
      (∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
        (∀ y, 0 ≤ f y) →
        criticalDaryHighBarrierLaplace _d₀ _hd₀ f =
          (∫ p, Real.exp (-∫ y, f y ∂p.1.1) * p.2⁻¹ ∂Q) /
            criticalDaryHighBarrierCR _d₀) ∧
      criticalDaryHighBarrierLaplace _d₀ _hd₀ (0 : ℝ → ℝ) =
        (∫ p, p.2⁻¹ ∂Q) / criticalDaryHighBarrierCR _d₀ ∧
      0 < criticalDaryHighBarrierLaplace _d₀ _hd₀ (0 : ℝ → ℝ) ∧
      (∀ {x : ℝ}, 0 ≤ x → ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
        (∀ y, 0 ≤ f y) →
        Tendsto (fun L : ℝ =>
          (L * Real.exp (sharedShiftCriticalTilt _d₀ * L)) *
            criticalDaryHighBarrierJointLaplace _d₀ _hd₀ L x f) atTop
          (𝓝 (criticalDaryHighBarrierStartWeight _d₀ _hd₀ x * criticalDaryHighBarrierLaplace _d₀
            _hd₀
            f))) ∧
      (∀ κ : ℝ, 1 ≤ κ → ∀ {x : ℝ}, 0 ≤ x →
        ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
          (∀ y, 0 ≤ f y) →
          Tendsto (fun L : ℝ =>
            (L * Real.exp (sharedShiftCriticalTilt _d₀ * L)) *
              criticalDaryHighBarrierGoodJointLaplace _d₀ _hd₀ κ L x f) atTop
            (𝓝 (criticalDaryHighBarrierStartWeight _d₀ _hd₀ x *
              ((∫ p, Real.exp (-∫ y, f y ∂p.1.2.1 κ) * p.2⁻¹ ∂Q) /
                criticalDaryHighBarrierCR _d₀)))) ∧
      (∀ {x : ℝ}, 0 ≤ x → ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
        (∀ y, 0 ≤ f y) →
        Tendsto (fun L : ℝ => criticalDaryHighBarrierConditionalLaplace _d₀ _hd₀ L x f) atTop
          (𝓝 (∫ p, Real.exp (-∫ y, f y ∂p.1.1)
            ∂criticalDaryHighBarrierInverseSpineBiasedLaw _d₀ _hd₀ Q))) ∧
      (∀ κ : ℝ, 1 ≤ κ → ∀ {x : ℝ}, 0 ≤ x →
        ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
          (∀ y, 0 ≤ f y) →
          Tendsto (fun L : ℝ => criticalDaryHighBarrierGoodConditionalLaplace _d₀ _hd₀ κ L x f)
            atTop
            (𝓝 (∫ p, Real.exp (-∫ y, f y ∂p.1.2.1 κ)
              ∂criticalDaryHighBarrierInverseSpineBiasedLaw _d₀ _hd₀ Q))) ∧
      criticalDaryHighBarrierInverseMassNormalizer _d₀ _hd₀ *
        (∫ p, p.2 ∂criticalDaryHighBarrierInverseSpineBiasedLaw _d₀ _hd₀ Q) = 1 := by
  obtain ⟨Q, hQ, hbiased, _, _, hrest⟩ :=
    exists_criticalDaryHighBarrierInverseSpineLaw_with_lemcontinuity_obligation _d₀ _hd₀
  exact ⟨Q, hQ, hbiased, hrest⟩

/-- [AidekonHuZindy2013]: the common construction, `lemcontinuity`, `eqkey-Yaglom`, and
`pyaglom` for the critical `d`-ary law. One probability space carries the full counting
measure, the good submeasures and the positive integrable exponential mass. Almost surely the full
measure is counting-valued and the good family is dominated by it and exhausts it setwise; for
each fixed `κ ≥ 1`, the good measure is counting-valued almost surely. Counting simultaneously in
`κ` is incompatible, under the product σ-algebra on the family, with the good Laplace limits
required below. The unconditioned full transform has the renewal asymptotic; all full and
good all-hit conditional transforms converge to their `𝓡⁻¹`-biased limits. At zero,
`C_R Λ(0) = E_Q[𝓡⁻¹] > 0`, and the biased expectation of
`𝓡` recovers the reciprocal normalization. -/
theorem exists_criticalDaryHighBarrierInverseSpineLaw (d : ℕ) (hd : 2 ≤ d) :
    ∃ Q : Measure CriticalHighBarrierInverseSpineSample,
      IsProbabilityMeasure Q ∧
      IsProbabilityMeasure (criticalDaryHighBarrierInverseSpineBiasedLaw d hd Q) ∧
      ((∀ᵐ p ∂Q,
        p.1.1 (Set.Iic 0) = 0 ∧ IsLocallyFiniteMeasure p.1.1 ∧
        (∀ A : Set ℝ, MeasurableSet A →
          (∃ n : ℕ, p.1.1 A = (n : ℝ≥0∞)) ∨ p.1.1 A = ⊤) ∧
        (∀ κ : ℝ, 1 ≤ κ →
          p.1.2.1 κ (Set.Iic 0) = 0 ∧ p.1.2.1 κ ≤ p.1.1) ∧
        (∀ A : Set ℝ, MeasurableSet A →
          Tendsto (fun κ : ℝ => p.1.2.1 κ A) atTop (𝓝 (p.1.1 A))) ∧
        0 < p.2 ∧ Integrable (fun z : ℝ => Real.exp (sharedShiftCriticalTilt d * z)) p.1.1 ∧
        p.2 = ∫ z, Real.exp (sharedShiftCriticalTilt d * z) ∂p.1.1) ∧
        (∀ κ : ℝ, 1 ≤ κ → ∀ᵐ p ∂Q, ∀ A : Set ℝ, MeasurableSet A →
          (∃ n : ℕ, p.1.2.1 κ A = (n : ℝ≥0∞)) ∨ p.1.2.1 κ A = ⊤)) ∧
      (∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
        (∀ y, 0 ≤ f y) →
        criticalDaryHighBarrierLaplace d hd f =
          (∫ p, Real.exp (-∫ y, f y ∂p.1.1) * p.2⁻¹ ∂Q) /
            criticalDaryHighBarrierCR d) ∧
      criticalDaryHighBarrierLaplace d hd (0 : ℝ → ℝ) =
        (∫ p, p.2⁻¹ ∂Q) / criticalDaryHighBarrierCR d ∧
      0 < criticalDaryHighBarrierLaplace d hd (0 : ℝ → ℝ) ∧
      (∀ {x : ℝ}, 0 ≤ x → ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
        (∀ y, 0 ≤ f y) →
        Tendsto (fun L : ℝ =>
          (L * Real.exp (sharedShiftCriticalTilt d * L)) *
            criticalDaryHighBarrierJointLaplace d hd L x f) atTop
          (𝓝 (criticalDaryHighBarrierStartWeight d hd x *
        criticalDaryHighBarrierLaplace d hd f))) ∧
      (∀ κ : ℝ, 1 ≤ κ → ∀ {x : ℝ}, 0 ≤ x →
        ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
          (∀ y, 0 ≤ f y) →
          Tendsto (fun L : ℝ =>
            (L * Real.exp (sharedShiftCriticalTilt d * L)) *
              criticalDaryHighBarrierGoodJointLaplace d hd κ L x f) atTop
            (𝓝 (criticalDaryHighBarrierStartWeight d hd x *
              ((∫ p, Real.exp (-∫ y, f y ∂p.1.2.1 κ) * p.2⁻¹ ∂Q) /
                criticalDaryHighBarrierCR d)))) ∧
      (∀ {x : ℝ}, 0 ≤ x → ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
        (∀ y, 0 ≤ f y) →
        Tendsto (fun L : ℝ => criticalDaryHighBarrierConditionalLaplace d hd L x f) atTop
          (𝓝 (∫ p, Real.exp (-∫ y, f y ∂p.1.1)
            ∂criticalDaryHighBarrierInverseSpineBiasedLaw d hd Q))) ∧
      (∀ κ : ℝ, 1 ≤ κ → ∀ {x : ℝ}, 0 ≤ x →
        ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
          (∀ y, 0 ≤ f y) →
          Tendsto (fun L : ℝ => criticalDaryHighBarrierGoodConditionalLaplace d hd κ L x f) atTop
            (𝓝 (∫ p, Real.exp (-∫ y, f y ∂p.1.2.1 κ)
              ∂criticalDaryHighBarrierInverseSpineBiasedLaw d hd Q))) ∧
      criticalDaryHighBarrierInverseMassNormalizer d hd *
        (∫ p, p.2 ∂criticalDaryHighBarrierInverseSpineBiasedLaw d hd Q) = 1 :=
  exists_criticalDaryHighBarrierInverseSpineLaw_obligation d hd


/-- The private realization carries both `lemcontinuity` conclusions on the same witness `Q` as
every public construction clause. The public theorem is its projection. -/
private theorem exists_criticalDaryHighBarrierInverseSpineLaw_with_lemcontinuity
    (d : ℕ) (hd : 2 ≤ d) :
    ∃ Q : Measure CriticalHighBarrierInverseSpineSample,
      IsProbabilityMeasure Q ∧
      IsProbabilityMeasure (criticalDaryHighBarrierInverseSpineBiasedLaw d hd Q) ∧
      criticalDaryFullLemContinuity d hd Q ∧
      criticalDaryGoodLemContinuity d hd Q ∧
      ((∀ᵐ p ∂Q,
        p.1.1 (Set.Iic 0) = 0 ∧ IsLocallyFiniteMeasure p.1.1 ∧
        (∀ A : Set ℝ, MeasurableSet A →
          (∃ n : ℕ, p.1.1 A = (n : ℝ≥0∞)) ∨ p.1.1 A = ⊤) ∧
        (∀ κ : ℝ, 1 ≤ κ →
          p.1.2.1 κ (Set.Iic 0) = 0 ∧ p.1.2.1 κ ≤ p.1.1) ∧
        (∀ A : Set ℝ, MeasurableSet A →
          Tendsto (fun κ : ℝ => p.1.2.1 κ A) atTop (𝓝 (p.1.1 A))) ∧
        0 < p.2 ∧ Integrable (fun z : ℝ => Real.exp (sharedShiftCriticalTilt d * z)) p.1.1 ∧
        p.2 = ∫ z, Real.exp (sharedShiftCriticalTilt d * z) ∂p.1.1) ∧
        (∀ κ : ℝ, 1 ≤ κ → ∀ᵐ p ∂Q, ∀ A : Set ℝ, MeasurableSet A →
          (∃ n : ℕ, p.1.2.1 κ A = (n : ℝ≥0∞)) ∨ p.1.2.1 κ A = ⊤)) ∧
      (∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
        (∀ y, 0 ≤ f y) →
        criticalDaryHighBarrierLaplace d hd f =
          (∫ p, Real.exp (-∫ y, f y ∂p.1.1) * p.2⁻¹ ∂Q) /
            criticalDaryHighBarrierCR d) ∧
      criticalDaryHighBarrierLaplace d hd (0 : ℝ → ℝ) =
        (∫ p, p.2⁻¹ ∂Q) / criticalDaryHighBarrierCR d ∧
      0 < criticalDaryHighBarrierLaplace d hd (0 : ℝ → ℝ) ∧
      (∀ {x : ℝ}, 0 ≤ x → ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
        (∀ y, 0 ≤ f y) →
        Tendsto (fun L : ℝ =>
          (L * Real.exp (sharedShiftCriticalTilt d * L)) *
            criticalDaryHighBarrierJointLaplace d hd L x f) atTop
          (𝓝 (criticalDaryHighBarrierStartWeight d hd x *
        criticalDaryHighBarrierLaplace d hd f))) ∧
      (∀ κ : ℝ, 1 ≤ κ → ∀ {x : ℝ}, 0 ≤ x →
        ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
          (∀ y, 0 ≤ f y) →
          Tendsto (fun L : ℝ =>
            (L * Real.exp (sharedShiftCriticalTilt d * L)) *
              criticalDaryHighBarrierGoodJointLaplace d hd κ L x f) atTop
            (𝓝 (criticalDaryHighBarrierStartWeight d hd x *
              ((∫ p, Real.exp (-∫ y, f y ∂p.1.2.1 κ) * p.2⁻¹ ∂Q) /
                criticalDaryHighBarrierCR d)))) ∧
      (∀ {x : ℝ}, 0 ≤ x → ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
        (∀ y, 0 ≤ f y) →
        Tendsto (fun L : ℝ => criticalDaryHighBarrierConditionalLaplace d hd L x f) atTop
          (𝓝 (∫ p, Real.exp (-∫ y, f y ∂p.1.1)
            ∂criticalDaryHighBarrierInverseSpineBiasedLaw d hd Q))) ∧
      (∀ κ : ℝ, 1 ≤ κ → ∀ {x : ℝ}, 0 ≤ x →
        ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
          (∀ y, 0 ≤ f y) →
          Tendsto (fun L : ℝ => criticalDaryHighBarrierGoodConditionalLaplace d hd κ L x f) atTop
            (𝓝 (∫ p, Real.exp (-∫ y, f y ∂p.1.2.1 κ)
              ∂criticalDaryHighBarrierInverseSpineBiasedLaw d hd Q))) ∧
      criticalDaryHighBarrierInverseMassNormalizer d hd *
        (∫ p, p.2 ∂criticalDaryHighBarrierInverseSpineBiasedLaw d hd Q) = 1 :=
  exists_criticalDaryHighBarrierInverseSpineLaw_with_lemcontinuity_obligation d hd


/-- The unconditioned `eqkey-Yaglom` limit. -/
theorem tendsto_criticalDaryHighBarrierJointLaplace (d : ℕ) (hd : 2 ≤ d)
    {x : ℝ} (hx : 0 ≤ x)
    {f : ℝ → ℝ} (hfcont : Continuous f) (hfcompact : HasCompactSupport f)
    (hfnonneg : ∀ y, 0 ≤ f y) :
    Tendsto (fun L : ℝ =>
      (L * Real.exp (sharedShiftCriticalTilt d * L)) *
        criticalDaryHighBarrierJointLaplace d hd L x f) atTop
      (𝓝 (criticalDaryHighBarrierStartWeight d hd x *
        criticalDaryHighBarrierLaplace d hd f)) := by
  exact (Classical.choose_spec
    (exists_criticalDaryHighBarrierInverseSpineLaw d hd)).2.2.2.2.2.2.1
      hx f hfcont hfcompact hfnonneg

/-- The limiting coefficient at the zero test is strictly positive. -/
theorem criticalDaryHighBarrierLaplace_zero_pos (d : ℕ) (hd : 2 ≤ d) :
    0 < criticalDaryHighBarrierLaplace d hd (0 : ℝ → ℝ) := by
  exact (Classical.choose_spec
    (exists_criticalDaryHighBarrierInverseSpineLaw d hd)).2.2.2.2.2.1

/-- The normalized all-hit probability has the critical `d`-ary high-barrier asymptotic. -/
theorem tendsto_criticalDaryHighBarrierHittingProbability (d : ℕ) (hd : 2 ≤ d)
    {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun L : ℝ =>
      (L * Real.exp (sharedShiftCriticalTilt d * L)) *
        criticalDaryHighBarrierHittingProbability d hd L x) atTop
      (𝓝 (criticalDaryHighBarrierStartWeight d hd x *
          criticalDaryHighBarrierLaplace d hd (0 : ℝ → ℝ))) := by
  convert (tendsto_criticalDaryHighBarrierJointLaplace d hd hx (f := (0 : ℝ → ℝ))
    continuous_const HasCompactSupport.zero (fun _ => le_refl 0)) using 1;
    simp only [criticalDaryHighBarrierJointLaplace_zero]


/-! ## Inner reverse-exit test -/

/-- For every permitted `κ`, the averaged nonkilled infinite-window functional at absolute
barrier one is a reverse-exit test. Translation invariance identifies this with every positive
absolute barrier, and the history-mass conversion is discharged in the realization proof.
Source: [AidekonHuZindy2013] §9.4, inner limit. The ruled goodness premise and compact
support are retained for the source statement as anonymous binders; the proof uses
neither. -/
@[nolint unusedArguments]
theorem reverseExitTest_criticalDaryInfiniteWindowFunctional_one (d : ℕ) (hd : 2 ≤ d)
    (κ : Option ℝ) (_ : κ = none ∨ ∃ c : ℝ, κ = some c ∧ 1 ≤ c)
    (K : ℕ) (f : ℝ → ℝ) (hfcont : Continuous f)
    (_ : HasCompactSupport f)
    (hfnonneg : ∀ y, 0 ≤ f y) :
    ReverseExitTest K (criticalDaryInfiniteWindowFunctional d hd κ 1 K f) :=
  CriticalDaryInverseSpineRealization.reverseExitTest_infiniteWindowFunctional_one d hd κ K f hfcont hfnonneg


end BGW.BranchingRandomWalk
