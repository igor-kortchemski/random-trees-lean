/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinaryReverseExitCoordinates
import all BGW.BranchingRandomWalk.CriticalBinaryReversePathLimitAux

/-!
# Critical binary reverse-path limit

Fixed-window limits of the strict-exit overshoot and the last `K` reversed increments for
the ordinary critical binary walk from zero and for positive-walk transforms from every
nonnegative start. The limit law is the product of `volume.restrict (Set.Ioo 0 1)` and
`criticalRenewalBiasedPathLaw`, observed by `reverseExitLimitObservation K`.
The statement includes `K = 0`, obtained from `K = 1` by projection.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk

/--
[AidekonHuZindy2013] Lemma 4(i), extended to `K = 0`: for the iid
`criticalBinaryStepLaw` walk started at `0`, the history-normalized strict-exit expectation
converges to the integral against `(volume.restrict (Set.Ioo 0 1)).prod
criticalRenewalBiasedPathLaw`.
-/
theorem tendsto_criticalBinaryReverseExit_ordinary (K : ℕ)
    (F : ℝ × (Fin K → ℝ) → ℝ) (hF : ReverseExitTest K F) :
    Tendsto (fun L : ℝ => strictAboveReverseExitConditionalExpectation
      (Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw)) L 0 K F) atTop
      (𝓝 (∫ p, F (reverseExitLimitObservation K p)
        ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)).prod criticalRenewalBiasedPathLaw)) := by
  cases K with
  | zero =>
    let _ : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
    exact tendsto_strictAboveReverseExitConditionalExpectation_zero_of_one
      criticalBinaryPathLaw inferInstance 0 _
      (tendsto_strictAboveHistoryMass_ordinary (le_refl 0) 0)
      (tendsto_strictAboveHistoryMass_ordinary (le_refl 0) 1)
      (tendsto_criticalBinaryReverseExit_ordinary_window 1) F hF
  | succ K =>
    exact tendsto_criticalBinaryReverseExit_ordinary_window (K + 1) F hF

/--
[AidekonHuZindy2013] Lemma 4(ii), extended to `K = 0`: at every `x ≥ 0` and every
`IsCriticalPositiveWalkTransform Q x`, the history-normalized strict-exit expectation converges
to the same integral against `(volume.restrict (Set.Ioo 0 1)).prod
criticalRenewalBiasedPathLaw`.
-/
theorem tendsto_criticalBinaryReverseExit_positive {x : ℝ} (hx : 0 ≤ x)
    (Q : Measure (ℕ → ℝ)) (hQ : IsCriticalPositiveWalkTransform Q x) (K : ℕ)
    (F : ℝ × (Fin K → ℝ) → ℝ) (hF : ReverseExitTest K F) :
    Tendsto (fun L : ℝ => strictAboveReverseExitConditionalExpectation Q L x K F) atTop
      (𝓝 (∫ p, F (reverseExitLimitObservation K p)
        ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)).prod criticalRenewalBiasedPathLaw)) := by
  cases K with
  | zero =>
    exact tendsto_strictAboveReverseExitConditionalExpectation_zero_of_one Q hQ.1 x _
      (tendsto_strictAboveHistoryMass_positive hx Q hQ 0)
      (tendsto_strictAboveHistoryMass_positive hx Q hQ 1)
      (tendsto_criticalBinaryReverseExit_positive_window hx Q hQ 1) F hF
  | succ K =>
    exact tendsto_criticalBinaryReverseExit_positive_window hx Q hQ (K + 1) F hF

/- This is the public reverse-path limit statement. -/

/-- One law supplies the ordinary, positive-walk, and marked fixed-window limits. -/
theorem exists_criticalBinaryReverseExitLimitLaw :
    ∃ Λ : Measure (ℝ × (ℕ → ℝ)), IsProbabilityMeasure Λ ∧
      Λ.map Prod.fst = volume.restrict (Set.Ioo (0 : ℝ) 1) ∧
      IndepFun Prod.fst Prod.snd Λ ∧
      Λ.map Prod.snd = criticalRenewalBiasedPathLaw ∧
      (∀ᵐ p ∂Λ, 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2 0 = 0 ∧ Tendsto p.2 atTop atTop ∧
        1 ≤ lastNewMinimumTime p.2 ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ lastNewMinimumTime p.2 →
          p.2 (lastNewMinimumTime p.2) ≤ p.2 i) ∧
        (∀ n : ℕ, lastNewMinimumTime p.2 < n →
          p.2 (lastNewMinimumTime p.2) < p.2 n) ∧
        0 < p.2 (lastNewMinimumTime p.2) ∧ ∀ n : ℕ, 0 < p.2 (n + 1)) ∧
      (∀ K : ℕ, ∀ F : ℝ × (Fin K → ℝ) → ℝ, ReverseExitTest K F →
        Tendsto (fun L : ℝ => strictAboveReverseExitConditionalExpectation
          (Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw)) L 0 K F) atTop
          (𝓝 (∫ p, F (reverseExitLimitObservation K p) ∂Λ))) ∧
      (∀ x : ℝ, 0 ≤ x → ∀ Q : Measure (ℕ → ℝ),
        IsCriticalPositiveWalkTransform Q x →
        ∀ K : ℕ, ∀ F : ℝ × (Fin K → ℝ) → ℝ, ReverseExitTest K F →
        Tendsto (fun L : ℝ => strictAboveReverseExitConditionalExpectation Q L x K F)
          atTop (𝓝 (∫ p, F (reverseExitLimitObservation K p) ∂Λ))) ∧
      ∀ x : ℝ, 0 ≤ x → ∀ K : ℕ, ∀ F : ℝ × (Fin K → ℝ) → ℝ,
        ReverseExitTest K F →
        Tendsto (fun L : ℝ => criticalMarkedReverseExitConditionalExpectation L x K F)
          atTop (𝓝 (∫ p, F (reverseExitLimitObservation K p) ∂Λ)) := by
  obtain ⟨hprob, hfst, hindep, hsnd, hrecords⟩ := criticalReverseExitProductLaw_spec
  refine ⟨criticalReverseExitProductLaw, hprob, hfst, hindep, hsnd, hrecords,
    tendsto_criticalBinaryReverseExit_ordinary, ?_, ?_⟩
  · intro x hx Q hQ K F hF
    exact tendsto_criticalBinaryReverseExit_positive hx Q hQ K F hF
  · intro x hx K F hF
    refine (tendsto_criticalBinaryReverseExit_positive hx _
      (criticalPositiveMarkedFieldLaw_walkTransform hx) K F hF).congr'
        (markedReverseExit_eq_walk hx K hF ?_).symm
    intro L m
    exact markedStrictAboveReverseExit_eq_strictAboveReverseExit L x K m

end BGW.BranchingRandomWalk
