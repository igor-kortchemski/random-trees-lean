/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitWindowFunctionals
public import BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitRealizationAuxZero
import all BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitRealizationAuxGoodness
import BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitRealizationAuxExhaustion
import BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitRealizationAuxOccupation
import BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitRealizationAuxExtension
import all BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitRealizationAuxOuter
import all BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitRealizationAuxBias
import BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitRealizationAuxDensity
import all BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitRealizationAuxScaled
import BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitRealizationAuxComparison
import all BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitRealizationAuxTruncation

/-!
# Inverse-spine realization and Laplace limits

The common inverse-spine realization interface, its two fixed-window continuity properties, and
the public finite-barrier Laplace and hitting-probability consequences.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

/-- The barrier-one infinite-window functional is a reverse-exit test.
The goodness restriction and compact support are retained for the source statement.
The continuity proof applies to every parameter and continuous nonnegative test. -/
@[nolint unusedArguments]
theorem reverseExitTest_criticalInfiniteWindowFunctional_one
    (κ : Option ℝ) (_ : κ = none ∨ ∃ c : ℝ, κ = some c ∧ 1 ≤ c)
    (K : ℕ) (f : ℝ → ℝ) (hfcont : Continuous f)
    (_ : HasCompactSupport f)
    (hfnonneg : ∀ y, 0 ≤ f y) :
    ReverseExitTest K (criticalInfiniteWindowFunctional κ 1 K f) :=
  CriticalBinaryInverseSpineRealization.reverseExitTest_infiniteWindowFunctional_one κ K f hfcont hfnonneg

/-- Full `lemcontinuity`: fixed-window expectations have inner limits and an outer limit. -/
private def criticalFullLemContinuity
    (Q : Measure CriticalHighBarrierInverseSpineSample) : Prop :=
  ∀ {x : ℝ} (_hx : 0 ≤ x), ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
    (∀ y, 0 ≤ f y) →
    ∃ a : ℕ → ℝ,
      (∀ K : ℕ, Tendsto (fun L : ℝ =>
        ∫ m in markedStrictAboveHistoryEvent L x K,
          criticalFullReverseWindowFunctional f L K
            (markedStrictAboveReverseExit L x K m)
          ∂criticalPositiveMarkedFieldLaw x) atTop (𝓝 (a K))) ∧
      Tendsto a atTop
        (𝓝 (∫ p, Real.exp (-∫ y, f y ∂p.1.1) * p.2⁻¹ ∂Q))

/-- Good `lemcontinuity` for every `κ ≥ 1`, with the full window denominator and same `Q`. -/
private def criticalGoodLemContinuity
    (Q : Measure CriticalHighBarrierInverseSpineSample) : Prop :=
  ∀ κ : ℝ, 1 ≤ κ → ∀ {x : ℝ} (_hx : 0 ≤ x),
    ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
      (∀ y, 0 ≤ f y) →
      ∃ a : ℕ → ℝ,
        (∀ K : ℕ, Tendsto (fun L : ℝ =>
          ∫ m in markedStrictAboveHistoryEvent L x K,
            criticalGoodReverseWindowFunctional κ f L K
              (markedStrictAboveReverseExit L x K m)
            ∂criticalPositiveMarkedFieldLaw x) atTop (𝓝 (a K))) ∧
        Tendsto a atTop
          (𝓝 (∫ p, Real.exp (-∫ y, f y ∂p.1.2.1 κ) * p.2⁻¹ ∂Q))

open CriticalBinaryInverseSpineRealization in
private theorem exists_criticalHighBarrierInverseSpineLaw_with_lemcontinuity_obligation :
    ∃ Q : Measure CriticalHighBarrierInverseSpineSample,
      IsProbabilityMeasure Q ∧
      IsProbabilityMeasure (criticalHighBarrierInverseSpineBiasedLaw Q) ∧
      criticalFullLemContinuity Q ∧
      criticalGoodLemContinuity Q ∧
      ((∀ᵐ p ∂Q,
        p.1.1 (Set.Iic 0) = 0 ∧ IsLocallyFiniteMeasure p.1.1 ∧
        (∀ A : Set ℝ, MeasurableSet A →
          (∃ n : ℕ, p.1.1 A = (n : ℝ≥0∞)) ∨ p.1.1 A = ⊤) ∧
        (∀ κ : ℝ, 1 ≤ κ →
          p.1.2.1 κ (Set.Iic 0) = 0 ∧ p.1.2.1 κ ≤ p.1.1) ∧
        (∀ A : Set ℝ, MeasurableSet A →
          Tendsto (fun κ : ℝ => p.1.2.1 κ A) atTop (𝓝 (p.1.1 A))) ∧
        0 < p.2 ∧ Integrable (fun z : ℝ => Real.exp (sharedShiftCriticalTilt 2 * z)) p.1.1 ∧
        p.2 = ∫ z, Real.exp (sharedShiftCriticalTilt 2 * z) ∂p.1.1) ∧
        (∀ κ : ℝ, 1 ≤ κ → ∀ᵐ p ∂Q, ∀ A : Set ℝ, MeasurableSet A →
          (∃ n : ℕ, p.1.2.1 κ A = (n : ℝ≥0∞)) ∨ p.1.2.1 κ A = ⊤)) ∧
      (∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
        (∀ y, 0 ≤ f y) →
        criticalHighBarrierLaplace f =
          (∫ p, Real.exp (-∫ y, f y ∂p.1.1) * p.2⁻¹ ∂Q) /
            criticalHighBarrierCR) ∧
      criticalHighBarrierLaplace (0 : ℝ → ℝ) =
        (∫ p, p.2⁻¹ ∂Q) / criticalHighBarrierCR ∧
      0 < criticalHighBarrierLaplace (0 : ℝ → ℝ) ∧
      (∀ {x : ℝ}, 0 ≤ x → ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
        (∀ y, 0 ≤ f y) →
        Tendsto (fun L : ℝ =>
          (L * Real.exp (sharedShiftCriticalTilt 2 * L)) *
            criticalHighBarrierJointLaplace L x f) atTop
          (𝓝 (criticalHighBarrierStartWeight x * criticalHighBarrierLaplace f))) ∧
      (∀ κ : ℝ, 1 ≤ κ → ∀ {x : ℝ}, 0 ≤ x →
        ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
          (∀ y, 0 ≤ f y) →
          Tendsto (fun L : ℝ =>
            (L * Real.exp (sharedShiftCriticalTilt 2 * L)) *
              criticalHighBarrierGoodJointLaplace κ L x f) atTop
            (𝓝 (criticalHighBarrierStartWeight x *
              ((∫ p, Real.exp (-∫ y, f y ∂p.1.2.1 κ) * p.2⁻¹ ∂Q) /
                criticalHighBarrierCR)))) ∧
      (∀ {x : ℝ}, 0 ≤ x → ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
        (∀ y, 0 ≤ f y) →
        Tendsto (fun L : ℝ => criticalHighBarrierConditionalLaplace L x f) atTop
          (𝓝 (∫ p, Real.exp (-∫ y, f y ∂p.1.1)
            ∂criticalHighBarrierInverseSpineBiasedLaw Q))) ∧
      (∀ κ : ℝ, 1 ≤ κ → ∀ {x : ℝ}, 0 ≤ x →
        ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
          (∀ y, 0 ≤ f y) →
          Tendsto (fun L : ℝ => criticalHighBarrierGoodConditionalLaplace κ L x f) atTop
            (𝓝 (∫ p, Real.exp (-∫ y, f y ∂p.1.2.1 κ)
              ∂criticalHighBarrierInverseSpineBiasedLaw Q))) ∧
      criticalHighBarrierInverseMassNormalizer *
        (∫ p, p.2 ∂criticalHighBarrierInverseSpineBiasedLaw Q) = 1 := by
  suffices h : (Tendsto (fun r : ℕ => limsup (fun L : ℝ =>
      (criticalPositiveMarkedFieldLaw 0 {m | ∃ k : ℕ,
        k + r < criticalUpperSpineTime L 0 m ∧ ¬GoodSiblingPath criticalBinaryTilt L 0 m.1
          (criticalSpineAddress m.2 (k + 1))}).toReal) atTop) atTop (𝓝 0)) ∧
      truncationBound by
    have hcmp := finiteWindowComparison_of_truncationBound h.2
    obtain ⟨Q, hQ, hMass, hprop, hw⟩ := reverseSpine_common_continuity h.1
    let _ := hQ
    have hfull : criticalFullLemContinuity Q := by
      intro x hx f hf hc hn
      simpa only [criticalFullReverseWindowFunctional_def] using hw none (by simp) hx f hf hc hn
    have hgood : criticalGoodLemContinuity Q := by
      intro c hc x hx f hf hC hn
      simpa only [criticalGoodReverseWindowFunctional_def] using
        hw (some c) (by rintro d hd; simpa only [← Option.some.inj hd] using hc) hx f hf hC hn
    have hsFull {x : ℝ} (hx : 0 ≤ x) (f : ℝ → ℝ) (hf : Continuous f)
        (hc : HasCompactSupport f) (hn : ∀ y, 0 ≤ f y) :
        Tendsto (fun L : ℝ => L * Real.exp (sharedShiftCriticalTilt 2 * L) *
          criticalHighBarrierJointLaplace L x f) atTop (𝓝 (criticalHighBarrierStartWeight x *
            ((∫ p, Real.exp (-∫ y, f y ∂p.1.1) * p.2⁻¹ ∂Q) / criticalHighBarrierCR))) := by
      obtain ⟨a, hi, ho⟩ := hfull hx f hf hc hn
      exact scaled_jointLimit_of_windowComparison hcmp none (by simp) hx f hf hc hn
        (fun K => by
          unfold infiniteMean
          simpa only [criticalFullReverseWindowFunctional_def] using hi K)
        ho
    have hsGood (c : ℝ) (hc : 1 ≤ c) {x : ℝ} (hx : 0 ≤ x) (f : ℝ → ℝ)
        (hf : Continuous f) (hC : HasCompactSupport f) (hn : ∀ y, 0 ≤ f y) :
        Tendsto (fun L : ℝ => L * Real.exp (sharedShiftCriticalTilt 2 * L) *
          criticalHighBarrierGoodJointLaplace c L x f) atTop (𝓝 (criticalHighBarrierStartWeight x *
            ((∫ p, Real.exp (-∫ y, f y ∂p.1.2.1 c) * p.2⁻¹ ∂Q) / criticalHighBarrierCR))) := by
      obtain ⟨a, hi, ho⟩ := hgood c hc hx f hf hC hn
      exact scaled_jointLimit_of_windowComparison hcmp (some c)
        (by rintro d hd; simpa only [← Option.some.inj hd] using hc) hx f hf hC hn
        (fun K => by
          unfold infiniteMean
          simpa only [criticalGoodReverseWindowFunctional_def] using hi K)
        ho
    have hLap (f : ℝ → ℝ) (hf : Continuous f) (hc : HasCompactSupport f)
        (hn : ∀ y, 0 ≤ f y) := criticalHighBarrierLaplace_eq_of_jointLimit Q f
          (by simpa only [criticalHighBarrierStartWeight_zero, one_mul] using
                hsFull (le_refl 0) f hf hc hn)
    have hz {x : ℝ} (hx : 0 ≤ x) := hsFull hx 0 continuous_const HasCompactSupport.zero
      (fun _ => le_refl 0)
    simp only [Pi.zero_apply, integral_zero, neg_zero, Real.exp_zero, one_mul] at hz
    have hA := normalizer_eq_of_jointLimit_zero Q (by simpa using hz (le_refl 0))
    have hzero := hLap 0 continuous_const HasCompactSupport.zero (fun _ => le_refl 0)
    simp only [Pi.zero_apply, integral_zero, neg_zero, Real.exp_zero, one_mul] at hzero
    have hpos := (inverseMass_integrable_and_pos Q hMass).2
    have hHit {x : ℝ} (hx : 0 ≤ x) := hz hx
    simp only [criticalHighBarrierJointLaplace_zero] at hHit
    refine ⟨Q, hQ, isProbabilityMeasure_criticalBiasedLaw Q hMass hA, hfull, hgood,
      hprop, hLap, hzero, hzero ▸ div_pos hpos criticalHighBarrierCR_pos, ?_,
      (by intro c hc x hx f hf hC hn; exact hsGood c hc hx f hf hC hn), ?_, ?_,
      criticalBiasedLaw_integral_mass Q hMass hA⟩
    · intro x hx f hf hc hn
      rw [hLap f hf hc hn]
      exact hsFull hx f hf hc hn
    · intro x hx f hf hc hn
      exact tendsto_conditional_of_scaled_joint hx Q hMass hA _ _ (hsFull hx f hf hc hn) (hHit hx)
    · intro c hκ x hx f hf hc hn
      exact tendsto_conditional_of_scaled_joint hx Q hMass hA _ _ (hsGood c hκ hx f hf hc hn)
        (hHit hx)
  exact ⟨expanded_lhut0_spine (le_refl (0 : ℝ)), truncationBound_holds⟩

private theorem exists_criticalHighBarrierInverseSpineLaw_obligation :
    ∃ Q : Measure CriticalHighBarrierInverseSpineSample,
      IsProbabilityMeasure Q ∧
      IsProbabilityMeasure (criticalHighBarrierInverseSpineBiasedLaw Q) ∧
      ((∀ᵐ p ∂Q,
        p.1.1 (Set.Iic 0) = 0 ∧ IsLocallyFiniteMeasure p.1.1 ∧
        (∀ A : Set ℝ, MeasurableSet A →
          (∃ n : ℕ, p.1.1 A = (n : ℝ≥0∞)) ∨ p.1.1 A = ⊤) ∧
        (∀ κ : ℝ, 1 ≤ κ →
          p.1.2.1 κ (Set.Iic 0) = 0 ∧ p.1.2.1 κ ≤ p.1.1) ∧
        (∀ A : Set ℝ, MeasurableSet A →
          Tendsto (fun κ : ℝ => p.1.2.1 κ A) atTop (𝓝 (p.1.1 A))) ∧
        0 < p.2 ∧ Integrable (fun z : ℝ => Real.exp (sharedShiftCriticalTilt 2 * z)) p.1.1 ∧
        p.2 = ∫ z, Real.exp (sharedShiftCriticalTilt 2 * z) ∂p.1.1) ∧
        (∀ κ : ℝ, 1 ≤ κ → ∀ᵐ p ∂Q, ∀ A : Set ℝ, MeasurableSet A →
          (∃ n : ℕ, p.1.2.1 κ A = (n : ℝ≥0∞)) ∨ p.1.2.1 κ A = ⊤)) ∧
      (∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
        (∀ y, 0 ≤ f y) →
        criticalHighBarrierLaplace f =
          (∫ p, Real.exp (-∫ y, f y ∂p.1.1) * p.2⁻¹ ∂Q) /
            criticalHighBarrierCR) ∧
      criticalHighBarrierLaplace (0 : ℝ → ℝ) =
        (∫ p, p.2⁻¹ ∂Q) / criticalHighBarrierCR ∧
      0 < criticalHighBarrierLaplace (0 : ℝ → ℝ) ∧
      (∀ {x : ℝ}, 0 ≤ x → ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
        (∀ y, 0 ≤ f y) →
        Tendsto (fun L : ℝ =>
          (L * Real.exp (sharedShiftCriticalTilt 2 * L)) *
            criticalHighBarrierJointLaplace L x f) atTop
          (𝓝 (criticalHighBarrierStartWeight x * criticalHighBarrierLaplace f))) ∧
      (∀ κ : ℝ, 1 ≤ κ → ∀ {x : ℝ}, 0 ≤ x →
        ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
          (∀ y, 0 ≤ f y) →
          Tendsto (fun L : ℝ =>
            (L * Real.exp (sharedShiftCriticalTilt 2 * L)) *
              criticalHighBarrierGoodJointLaplace κ L x f) atTop
            (𝓝 (criticalHighBarrierStartWeight x *
              ((∫ p, Real.exp (-∫ y, f y ∂p.1.2.1 κ) * p.2⁻¹ ∂Q) /
                criticalHighBarrierCR)))) ∧
      (∀ {x : ℝ}, 0 ≤ x → ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
        (∀ y, 0 ≤ f y) →
        Tendsto (fun L : ℝ => criticalHighBarrierConditionalLaplace L x f) atTop
          (𝓝 (∫ p, Real.exp (-∫ y, f y ∂p.1.1)
            ∂criticalHighBarrierInverseSpineBiasedLaw Q))) ∧
      (∀ κ : ℝ, 1 ≤ κ → ∀ {x : ℝ}, 0 ≤ x →
        ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
          (∀ y, 0 ≤ f y) →
          Tendsto (fun L : ℝ => criticalHighBarrierGoodConditionalLaplace κ L x f) atTop
            (𝓝 (∫ p, Real.exp (-∫ y, f y ∂p.1.2.1 κ)
              ∂criticalHighBarrierInverseSpineBiasedLaw Q))) ∧
      criticalHighBarrierInverseMassNormalizer *
        (∫ p, p.2 ∂criticalHighBarrierInverseSpineBiasedLaw Q) = 1 := by
  obtain ⟨Q, hQ, hbiased, _, _, hrest⟩ :=
    exists_criticalHighBarrierInverseSpineLaw_with_lemcontinuity_obligation
  exact ⟨Q, hQ, hbiased, hrest⟩

/-- The common construction, `lemcontinuity`, `eqkey-Yaglom`, and `pyaglom`. -/
theorem exists_criticalHighBarrierInverseSpineLaw :
    ∃ Q : Measure CriticalHighBarrierInverseSpineSample,
      IsProbabilityMeasure Q ∧
      IsProbabilityMeasure (criticalHighBarrierInverseSpineBiasedLaw Q) ∧
      ((∀ᵐ p ∂Q,
        p.1.1 (Set.Iic 0) = 0 ∧ IsLocallyFiniteMeasure p.1.1 ∧
        (∀ A : Set ℝ, MeasurableSet A →
          (∃ n : ℕ, p.1.1 A = (n : ℝ≥0∞)) ∨ p.1.1 A = ⊤) ∧
        (∀ κ : ℝ, 1 ≤ κ →
          p.1.2.1 κ (Set.Iic 0) = 0 ∧ p.1.2.1 κ ≤ p.1.1) ∧
        (∀ A : Set ℝ, MeasurableSet A →
          Tendsto (fun κ : ℝ => p.1.2.1 κ A) atTop (𝓝 (p.1.1 A))) ∧
        0 < p.2 ∧ Integrable (fun z : ℝ => Real.exp (sharedShiftCriticalTilt 2 * z)) p.1.1 ∧
        p.2 = ∫ z, Real.exp (sharedShiftCriticalTilt 2 * z) ∂p.1.1) ∧
        (∀ κ : ℝ, 1 ≤ κ → ∀ᵐ p ∂Q, ∀ A : Set ℝ, MeasurableSet A →
          (∃ n : ℕ, p.1.2.1 κ A = (n : ℝ≥0∞)) ∨ p.1.2.1 κ A = ⊤)) ∧
      (∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
        (∀ y, 0 ≤ f y) →
        criticalHighBarrierLaplace f =
          (∫ p, Real.exp (-∫ y, f y ∂p.1.1) * p.2⁻¹ ∂Q) /
            criticalHighBarrierCR) ∧
      criticalHighBarrierLaplace (0 : ℝ → ℝ) =
        (∫ p, p.2⁻¹ ∂Q) / criticalHighBarrierCR ∧
      0 < criticalHighBarrierLaplace (0 : ℝ → ℝ) ∧
      (∀ {x : ℝ}, 0 ≤ x → ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
        (∀ y, 0 ≤ f y) →
        Tendsto (fun L : ℝ =>
          (L * Real.exp (sharedShiftCriticalTilt 2 * L)) *
            criticalHighBarrierJointLaplace L x f) atTop
          (𝓝 (criticalHighBarrierStartWeight x * criticalHighBarrierLaplace f))) ∧
      (∀ κ : ℝ, 1 ≤ κ → ∀ {x : ℝ}, 0 ≤ x →
        ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
          (∀ y, 0 ≤ f y) →
          Tendsto (fun L : ℝ =>
            (L * Real.exp (sharedShiftCriticalTilt 2 * L)) *
              criticalHighBarrierGoodJointLaplace κ L x f) atTop
            (𝓝 (criticalHighBarrierStartWeight x *
              ((∫ p, Real.exp (-∫ y, f y ∂p.1.2.1 κ) * p.2⁻¹ ∂Q) /
                criticalHighBarrierCR)))) ∧
      (∀ {x : ℝ}, 0 ≤ x → ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
        (∀ y, 0 ≤ f y) →
        Tendsto (fun L : ℝ => criticalHighBarrierConditionalLaplace L x f) atTop
          (𝓝 (∫ p, Real.exp (-∫ y, f y ∂p.1.1)
            ∂criticalHighBarrierInverseSpineBiasedLaw Q))) ∧
      (∀ κ : ℝ, 1 ≤ κ → ∀ {x : ℝ}, 0 ≤ x →
        ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
          (∀ y, 0 ≤ f y) →
          Tendsto (fun L : ℝ => criticalHighBarrierGoodConditionalLaplace κ L x f) atTop
            (𝓝 (∫ p, Real.exp (-∫ y, f y ∂p.1.2.1 κ)
              ∂criticalHighBarrierInverseSpineBiasedLaw Q))) ∧
      criticalHighBarrierInverseMassNormalizer *
        (∫ p, p.2 ∂criticalHighBarrierInverseSpineBiasedLaw Q) = 1 :=
  exists_criticalHighBarrierInverseSpineLaw_obligation

/-- The private realization carries both `lemcontinuity` conclusions on the same witness. -/
private theorem exists_criticalHighBarrierInverseSpineLaw_with_lemcontinuity :
    ∃ Q : Measure CriticalHighBarrierInverseSpineSample,
      IsProbabilityMeasure Q ∧
      IsProbabilityMeasure (criticalHighBarrierInverseSpineBiasedLaw Q) ∧
      criticalFullLemContinuity Q ∧
      criticalGoodLemContinuity Q ∧
      ((∀ᵐ p ∂Q,
        p.1.1 (Set.Iic 0) = 0 ∧ IsLocallyFiniteMeasure p.1.1 ∧
        (∀ A : Set ℝ, MeasurableSet A →
          (∃ n : ℕ, p.1.1 A = (n : ℝ≥0∞)) ∨ p.1.1 A = ⊤) ∧
        (∀ κ : ℝ, 1 ≤ κ →
          p.1.2.1 κ (Set.Iic 0) = 0 ∧ p.1.2.1 κ ≤ p.1.1) ∧
        (∀ A : Set ℝ, MeasurableSet A →
          Tendsto (fun κ : ℝ => p.1.2.1 κ A) atTop (𝓝 (p.1.1 A))) ∧
        0 < p.2 ∧ Integrable (fun z : ℝ => Real.exp (sharedShiftCriticalTilt 2 * z)) p.1.1 ∧
        p.2 = ∫ z, Real.exp (sharedShiftCriticalTilt 2 * z) ∂p.1.1) ∧
        (∀ κ : ℝ, 1 ≤ κ → ∀ᵐ p ∂Q, ∀ A : Set ℝ, MeasurableSet A →
          (∃ n : ℕ, p.1.2.1 κ A = (n : ℝ≥0∞)) ∨ p.1.2.1 κ A = ⊤)) ∧
      (∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
        (∀ y, 0 ≤ f y) →
        criticalHighBarrierLaplace f =
          (∫ p, Real.exp (-∫ y, f y ∂p.1.1) * p.2⁻¹ ∂Q) /
            criticalHighBarrierCR) ∧
      criticalHighBarrierLaplace (0 : ℝ → ℝ) =
        (∫ p, p.2⁻¹ ∂Q) / criticalHighBarrierCR ∧
      0 < criticalHighBarrierLaplace (0 : ℝ → ℝ) ∧
      (∀ {x : ℝ}, 0 ≤ x → ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
        (∀ y, 0 ≤ f y) →
        Tendsto (fun L : ℝ =>
          (L * Real.exp (sharedShiftCriticalTilt 2 * L)) *
            criticalHighBarrierJointLaplace L x f) atTop
          (𝓝 (criticalHighBarrierStartWeight x * criticalHighBarrierLaplace f))) ∧
      (∀ κ : ℝ, 1 ≤ κ → ∀ {x : ℝ}, 0 ≤ x →
        ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
          (∀ y, 0 ≤ f y) →
          Tendsto (fun L : ℝ =>
            (L * Real.exp (sharedShiftCriticalTilt 2 * L)) *
              criticalHighBarrierGoodJointLaplace κ L x f) atTop
            (𝓝 (criticalHighBarrierStartWeight x *
              ((∫ p, Real.exp (-∫ y, f y ∂p.1.2.1 κ) * p.2⁻¹ ∂Q) /
                criticalHighBarrierCR)))) ∧
      (∀ {x : ℝ}, 0 ≤ x → ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
        (∀ y, 0 ≤ f y) →
        Tendsto (fun L : ℝ => criticalHighBarrierConditionalLaplace L x f) atTop
          (𝓝 (∫ p, Real.exp (-∫ y, f y ∂p.1.1)
            ∂criticalHighBarrierInverseSpineBiasedLaw Q))) ∧
      (∀ κ : ℝ, 1 ≤ κ → ∀ {x : ℝ}, 0 ≤ x →
        ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
          (∀ y, 0 ≤ f y) →
          Tendsto (fun L : ℝ => criticalHighBarrierGoodConditionalLaplace κ L x f) atTop
            (𝓝 (∫ p, Real.exp (-∫ y, f y ∂p.1.2.1 κ)
              ∂criticalHighBarrierInverseSpineBiasedLaw Q))) ∧
      criticalHighBarrierInverseMassNormalizer *
        (∫ p, p.2 ∂criticalHighBarrierInverseSpineBiasedLaw Q) = 1 :=
  exists_criticalHighBarrierInverseSpineLaw_with_lemcontinuity_obligation

/-- The unconditioned `eqkey-Yaglom` limit. -/
theorem tendsto_criticalHighBarrierJointLaplace {x : ℝ} (hx : 0 ≤ x)
    {f : ℝ → ℝ} (hfcont : Continuous f) (hfcompact : HasCompactSupport f)
    (hfnonneg : ∀ y, 0 ≤ f y) :
    Tendsto (fun L : ℝ =>
      (L * Real.exp (sharedShiftCriticalTilt 2 * L)) *
        criticalHighBarrierJointLaplace L x f) atTop
      (𝓝 (criticalHighBarrierStartWeight x * criticalHighBarrierLaplace f)) := by
  exact (Classical.choose_spec
    exists_criticalHighBarrierInverseSpineLaw).2.2.2.2.2.2.1 hx f hfcont hfcompact hfnonneg

/-- The limiting coefficient at the zero test is strictly positive. -/
theorem criticalHighBarrierLaplace_zero_pos :
    0 < criticalHighBarrierLaplace (0 : ℝ → ℝ) := by
  exact (Classical.choose_spec exists_criticalHighBarrierInverseSpineLaw).2.2.2.2.2.1

/-- The normalized all-hit probability has the critical binary high-barrier asymptotic. -/
theorem tendsto_criticalHighBarrierHittingProbability {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun L : ℝ =>
      (L * Real.exp (sharedShiftCriticalTilt 2 * L)) *
        criticalHighBarrierHittingProbability L x) atTop
      (𝓝 (criticalHighBarrierStartWeight x * criticalHighBarrierLaplace (0 : ℝ → ℝ))) := by
  convert (tendsto_criticalHighBarrierJointLaplace hx (f := (0 : ℝ → ℝ))
    continuous_const HasCompactSupport.zero (fun _ => le_refl 0)) using 1 ;
    simp only [criticalHighBarrierJointLaplace_zero]

/-! ## Tests of the imported inverse-law results

The conditional-kernel identity at `(x, L, K) = (0, 1, 0)` and both conditional averages for
every `κ : Option ℝ`; the common realization uses `exists_criticalBinaryReverseExitLimitLaw`. -/

example : ∀ᵐ z ∂((criticalPositiveMarkedFieldLaw 0).restrict
      (markedStrictAboveHistoryEvent 1 0 0)).map (markedStrictAboveReverseExit 1 0 0),
      (criticalReverseWindowConditionalKernel 1 0 le_rfl 0 z).map
          (criticalReverseWindowRetain 1 0 z) =
        criticalReverseWindowSiblingMarkMeasure 1 0 z :=
  ae_criticalReverseWindowConditionalKernel_eq_product 1 0 le_rfl 0

example (κ : Option ℝ) (L x : ℝ) (hx : 0 ≤ x) (K : ℕ) (f : ℝ → ℝ) (hf : Measurable f) :
    ∀ᵐ z ∂((criticalPositiveMarkedFieldLaw x).restrict
      (markedStrictAboveHistoryEvent L x K)).map (markedStrictAboveReverseExit L x K),
      (∫ w, criticalFiniteWindowRatio κ L K f z (criticalReverseWindowRetain L K z w)
        ∂criticalReverseWindowConditionalKernel L x hx K z) =
      criticalFiniteWindowFunctional κ L K f z :=
  ae_criticalFiniteWindowFunctional_eq_conditional κ L x hx K f hf

example (κ : Option ℝ) (L x : ℝ) (hx : 0 ≤ x) (K : ℕ) (f : ℝ → ℝ) (hf : Measurable f) :
    ∀ᵐ z ∂((criticalPositiveMarkedFieldLaw x).restrict
      (markedStrictAboveHistoryEvent L x K)).map (markedStrictAboveReverseExit L x K),
      (∫ w, criticalInfiniteWindowRatio κ L K f z (criticalReverseWindowRetain L K z w)
        ∂criticalReverseWindowConditionalKernel L x hx K z) =
      criticalInfiniteWindowFunctional κ L K f z :=
  ae_criticalInfiniteWindowFunctional_eq_conditional κ L x hx K f hf

/-! ## Positive-barrier and history-event tests -/

example (κ : Option ℝ) (f : ℝ → ℝ) (hf : Measurable f)
    (z : ℝ × (Fin 0 → ℝ)) :
    criticalInfiniteWindowFunctional κ 2 0 f z =
      criticalInfiniteWindowFunctional κ 1 0 f z :=
  CriticalBinaryInverseSpineRealization.infiniteWindowFunctional_eq_of_pos κ (by norm_num) 0 f hf z

example (t : ℝ) (ht : 0 < t) :
    criticalInfiniteWindowFunctional none 0 0 (0 : ℝ → ℝ) (t, fun i => Fin.elim0 i) = 0 ∧
    criticalInfiniteWindowFunctional none 1 0 (0 : ℝ → ℝ)
      (CriticalBinaryInverseSpineRealization.zeroWindowObservation t) = Real.exp (-criticalBinaryTilt * t) := by
  constructor
  · let _ : IsProbabilityMeasure (criticalMarkedTiltedFieldLaw 0) :=
      criticalMarkedTiltedFieldLaw_probability 0
    let _ : IsMarkovKernel criticalSelectedIncrementSiblingKernel := by
      dsimp [criticalSelectedIncrementSiblingKernel]
      infer_instance
    let z : ℝ × (Fin 0 → ℝ) := (t, fun i => Fin.elim0 i)
    let w₀ := criticalReverseWindowAssemble 0 0 z
      (fun i => Fin.elim0 i) (fun _ => criticalEmptyField)
    have hassemble : (fun p :
        (Fin 0 → Reproduction × ℕ) × ((ℕ × ℕ) → ReproductionField) =>
          criticalReverseWindowAssemble 0 0 z p.1 p.2) = fun _ => w₀ := by
      funext p
      simp [criticalReverseWindowAssemble_def, criticalReverseWindowDataSibling_iff,
        criticalReverseWindowOffSpineSibling_iff, w₀]
    change criticalInfiniteWindowFunctional none 0 0 (0 : ℝ → ℝ) z = 0
    simp only [criticalInfiniteWindowFunctional_def, criticalReverseWindowSiblingMarkMeasure_def]
    rw [hassemble, Measure.map_const, measure_univ]
    simp only [one_smul]
    rw [integral_dirac' _ _ (measurable_criticalInfiniteWindowRatio none 0 0 (0 : ℝ → ℝ)
      continuous_const.measurable z).stronglyMeasurable]
    simp [criticalInfiniteWindowRatio_def, criticalReverseWindowDataOK_iff]
  · rw [CriticalBinaryInverseSpineRealization.infiniteWindowFunctional_zeroWindow none (0 : ℝ → ℝ)
      continuous_const (fun _ => le_rfl) t ht]
    simp only [Pi.zero_apply, neg_zero, Real.exp_zero]
    rw [show -criticalBinaryTilt * t = -(criticalBinaryTilt * t) by ring, Real.exp_neg]
    exact one_div (Real.exp (criticalBinaryTilt * t))

example {L x : ℝ} (hx : 0 ≤ x) (hxL : x < L) :
    ∀ᵐ m ∂criticalPositiveMarkedFieldLaw x,
      firstStrictAbove L (criticalMarkedPath x m) ≠ ⊤ ∧
      (firstStrictAbove L (criticalMarkedPath x m)).toNat = criticalUpperSpineTime L x m :=
  ae_criticalUpperSpineTime_eq_firstStrictAbove hx hxL

example (L x : ℝ) (m : CriticalMarkedField)
    (h : ∀ n, criticalMarkedPosition x m n ≤ L)
    (htop : firstStrictAbove L (criticalMarkedPath x m) = ⊤) :
    criticalUpperSpineTime L x m = 0 ∧ firstStrictAbove L (criticalMarkedPath x m) = ⊤ := by
  constructor
  · unfold criticalUpperSpineTime
    have he : {n : ℕ | L < criticalMarkedPosition x m n} = ∅ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.notMem_empty, iff_false]
      exact not_lt_of_ge (h n)
    simp [he]
  · exact htop

example {L : ℝ} (hL : 0 < L) :
    ∀ᵐ m ∂criticalPositiveMarkedFieldLaw 0, ∃ n : ℕ, L < criticalMarkedPosition 0 m n :=
  ae_criticalPositiveMarkedFieldLaw_crossing le_rfl hL

example : Tendsto (fun L : ℝ => (criticalPositiveMarkedFieldLaw 0
    {m | 0 < criticalUpperSpineTime L 0 m}).toReal) atTop (𝓝 1) := by
  apply (tendsto_markedStrictAboveHistoryMass (le_refl (0 : ℝ)) 0).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  congr 1
  apply measure_congr
  filter_upwards [ae_criticalUpperSpineTime_eq_firstStrictAbove (le_refl (0 : ℝ)) hL]
    with m hm
  have he : firstStrictAbove L (criticalMarkedPath 0 m) =
      (criticalUpperSpineTime L 0 m : ℕ∞) := by
    rw [← hm.2, ENat.natCast_toNat_eq_self.mpr hm.1]
  rw [mem_markedStrictAboveHistoryEvent, he]
  simp

example : Tendsto (fun L : ℝ => (criticalPositiveMarkedFieldLaw 0
    (criticalNoReturningExitEvent L 0 0)).toReal) atTop (𝓝 1) :=
  tendsto_criticalNoReturningExitEvent_probability le_rfl 0

example (L x : ℝ) :
    criticalNoReturningExitEvent L x 0 ⊆ criticalNonkilledWindowEvent L x 0 :=
  criticalNoReturningExitEvent_subset_nonkilledWindowEvent L x 0

example {x : ℝ} (hx : 0 ≤ x) : Tendsto (fun L : ℝ => (criticalPositiveMarkedFieldLaw x
    (criticalNonkilledWindowEvent L x 0)ᶜ).toReal) atTop (𝓝 0) :=
  tendsto_criticalNonkilledWindow_compl hx 0

end BGW.BranchingRandomWalk
