/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.LaplaceReverseExitCoordinates
import all BGW.BranchingRandomWalk.LaplaceReverseExitPathLimitAuxWindow
import all BGW.BranchingRandomWalk.LaplaceReverseExitPathLimitAuxLastMinimum

/-!
# Reverse-exit limits for symmetric Laplace walks

Fixed-window limits of the strict-exit overshoot and the last `K` reversed increments for the
ordinary symmetric Laplace walk of a positive rate from zero and for its affine positive-walk
transforms from every nonnegative start (AHZ Lemma 4, extended to `K = 0`). The limit law is the
product of `volume.restrict (Set.Ioo 0 1)` and `laplaceRenewalBiasedPathLaw`, observed by
`reverseExitLimitObservation K`. The proofs adapt the corresponding binary path-limit arguments.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite
open BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAux

section RenewalRecords

variable {rate : ℝ} [IsProbabilityMeasure (laplaceLaw rate)]

private theorem ae_laplaceRenewalBiased_records :
    ∀ᵐ S ∂(laplaceRenewalBiasedPathLaw (ratePos rate)), S 0 = 0 ∧ Tendsto S atTop atTop ∧
      1 ≤ lastNewMinimumTime S ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ lastNewMinimumTime S → S (lastNewMinimumTime S) ≤ S i) ∧
      (∀ n : ℕ, lastNewMinimumTime S < n → S (lastNewMinimumTime S) < S n) ∧
      0 < S (lastNewMinimumTime S) ∧ ∀ n : ℕ, 0 < S (n + 1) := by
  let _ := laplaceRenewalBiasedPathLaw_probability (ratePos rate)
  have hac : (laplaceRenewalBiasedPathLaw (ratePos rate)) ≪
      (laplaceZeroStartPositivePathLaw (ratePos rate)) := by
    apply Measure.AbsolutelyContinuous.mk
    intro A hA hnull
    apply (measureReal_eq_zero_iff (μ := (laplaceRenewalBiasedPathLaw (ratePos rate)))).mp
    rw [biasedPath_measureReal A hA, Measure.restrict_eq_zero.mpr hnull,
      integral_zero_measure, zero_div]
  have hnegative : ∀ᵐ ξ ∂(laplacePathLaw rate), ∃ n, walkPositions 0 ξ n < 0 := by
    filter_upwards [laplace_firstNegative_ne_top (rate := rate)] with ξ hξ
    exact ⟨_, MeasureTheory.hittingAfter_mem_set_of_ne_top hξ⟩
  have htrans := p3_ae_positiveWalk_tendsto_atTop_of_negative
    (laplaceZeroIncrementLaw_transform (rate := rate)) (ratePos rate).le
      (fun _ hy => criticalPositiveWeight_affine (rate := rate) hy) hnegative
  have hzero : ∀ᵐ S ∂(laplaceZeroStartPositivePathLaw (ratePos rate)), S 0 = 0 := by
    have hset : MeasurableSet {S : ℕ → ℝ | S 0 = 0} :=
      (measurable_pi_apply 0) (measurableSet_singleton 0)
    rw [← laplaceZeroIncrementLaw_path,
      ae_map_iff (Measurable.of_eval (measurable_walkPositions 0)).aemeasurable hset]
    exact ae_of_all _ (walkPositions_zero 0)
  let A := {S | criticalLastNewMinimumHeight S ≤ 0}
  have hA : MeasurableSet A :=
    measurableSet_le (measurable_snd.comp (measurable_positiveJoint 0)) measurable_const
  have hnull : (laplaceRenewalBiasedPathLaw (ratePos rate)) A = 0 := by
    apply (measureReal_eq_zero_iff (μ := (laplaceRenewalBiasedPathLaw (ratePos rate)))).mp
    apply le_antisymm _ measureReal_nonneg
    rw [biasedPath_measureReal A hA]
    exact div_nonpos_of_nonpos_of_nonneg (setIntegral_nonpos hA fun _ hs => hs)
      (laplaceFirstLadderHeightMean_pos (ratePos rate)).le
  have hpos := measure_eq_zero_iff_ae_notMem.mp hnull
  rw [laplaceZeroIncrementLaw_path] at htrans
  filter_upwards [hac.ae_le hzero, hac.ae_le htrans, hpos] with S hS0 hS hs
  have htime : lastNewMinimumTime S = sSup (p3_weakRecordSet S) :=
    lastNewMinimumTime_eq_sSup S
  have hb := p3_bddAbove_weakRecordSet_of_tendsto hS
  have hlast : lastNewMinimumTime S ∈ p3_weakRecordSet S :=
    htime ▸ (Nat.sSup_mem (p3_weakRecordSet_nonempty S) hb)
  have hmin (i : ℕ) (hi : 1 ≤ i) : S (lastNewMinimumTime S) ≤ S i := by
    rw [htime]
    exact p3_last_minimum_le_all_of_bdd S hb i hi
  have hstrict (n : ℕ) (hn : lastNewMinimumTime S < n) :
      S (lastNewMinimumTime S) < S n := by
    by_contra! hle
    have hr : n ∈ p3_weakRecordSet S := ⟨hlast.1.trans hn.le, fun i hi _ => hle.trans (hmin i hi)⟩
    exact hn.not_ge (htime ▸ le_csSup hb hr)
  have hheight := criticalLastNewMinimumHeight_eq_of_last_minimum S _ hlast.1 hmin hstrict
  have hpos : 0 < S (lastNewMinimumTime S) := hheight ▸ lt_of_not_ge hs
  exact ⟨hS0, hS, hlast.1, hlast.2, hstrict, hpos, fun n => hpos.trans_le (hmin _ (by omega))⟩
private def laplaceReverseExitProductLaw (rate : ℝ) [IsProbabilityMeasure (laplaceLaw rate)] :
    Measure (ℝ × (ℕ → ℝ)) :=
  (volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (laplaceRenewalBiasedPathLaw (ratePos rate))
private theorem laplaceReverseExitProductLaw_spec :
    IsProbabilityMeasure (laplaceReverseExitProductLaw rate) ∧
      (laplaceReverseExitProductLaw rate).map Prod.fst = volume.restrict (Set.Ioo (0 : ℝ) 1) ∧
      IndepFun Prod.fst Prod.snd (laplaceReverseExitProductLaw rate) ∧
      (laplaceReverseExitProductLaw rate).map Prod.snd =
        laplaceRenewalBiasedPathLaw (ratePos rate) ∧
      (∀ᵐ p ∂(laplaceReverseExitProductLaw rate),
        0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2 0 = 0 ∧ Tendsto p.2 atTop atTop ∧
        1 ≤ lastNewMinimumTime p.2 ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ lastNewMinimumTime p.2 →
          p.2 (lastNewMinimumTime p.2) ≤ p.2 i) ∧
        (∀ n : ℕ, lastNewMinimumTime p.2 < n →
          p.2 (lastNewMinimumTime p.2) < p.2 n) ∧
        0 < p.2 (lastNewMinimumTime p.2) ∧ ∀ n : ℕ, 0 < p.2 (n + 1)) := by
  let μ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let _ : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Ioo]⟩
  let _ : IsProbabilityMeasure (laplaceRenewalBiasedPathLaw (ratePos rate)) :=
    laplaceRenewalBiasedPathLaw_probability (ratePos rate)
  have hU : ∀ᵐ u ∂μ, u ∈ Set.Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  refine ⟨(inferInstance :
      IsProbabilityMeasure (μ.prod (laplaceRenewalBiasedPathLaw (ratePos rate)))),
    (measurePreserving_fst (μ := μ)).map_eq, ?_,
    (measurePreserving_snd (ν := (laplaceRenewalBiasedPathLaw (ratePos rate)))).map_eq, ?_⟩
  · exact indepFun_prod (X := id) (Y := id) measurable_id measurable_id
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hU,
      Measure.quasiMeasurePreserving_snd.ae (ae_laplaceRenewalBiased_records (rate := rate))]
      with p hU hp
    exact ⟨hU.1.le, hU.2.le, hp⟩

end RenewalRecords

/-- [AidekonHuZindy2013] Lemma 4(i), extended to `K=0`: the ordinary Laplace reverse-exit
expectation converges to the unit-interval/renewal-path product integral. The window consists of
reversed position differences (increments read backwards from the exit). Twin:
`tendsto_criticalBinaryReverseExit_ordinary`. -/
theorem tendsto_laplaceReverseExit_ordinary {a : ℝ} (ha : 0 < a) (K : ℕ)
    (F : ℝ × (Fin K → ℝ) → ℝ) (hF : ReverseExitTest K F) :
    letI : IsProbabilityMeasure (laplaceLaw a) := laplaceLaw_probability ha
    Tendsto (fun L : ℝ => strictAboveReverseExitConditionalExpectation
      (Measure.infinitePi (fun _ : ℕ => laplaceLaw a)) L 0 K F) atTop
      (𝓝 (∫ p, F (reverseExitLimitObservation K p)
        ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (laplaceRenewalBiasedPathLaw ha))) := by
  let _ : IsProbabilityMeasure (laplaceLaw a) := laplaceLaw_probability ha
  cases K with
  | zero =>
    exact tendsto_strictAboveReverseExitConditionalExpectation_zero_of_one
      (laplacePathLaw a) inferInstance 0 _
      (tendsto_laplaceStrictAboveHistoryMass_ordinary ha (le_refl 0) 0)
      (tendsto_laplaceStrictAboveHistoryMass_ordinary ha (le_refl 0) 1)
      (tendsto_laplaceReverseExit_ordinary_window 1) F hF
  | succ K =>
    exact tendsto_laplaceReverseExit_ordinary_window (K + 1) F hF

/-- [AidekonHuZindy2013] Lemma 4(ii), extended to `K=0`: every affine positive transform has the
same reverse-exit limit. The window consists of reversed position differences (increments read
backwards from the exit). Twin: `tendsto_criticalBinaryReverseExit_positive`, successor
`e8241748`. -/
theorem tendsto_laplaceReverseExit_positive {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : 0 ≤ x)
    (Q : Measure (ℕ → ℝ))
    (hQ : letI : IsProbabilityMeasure (laplaceLaw a) := laplaceLaw_probability ha
      IsPositiveWalkTransform (laplaceLaw a) (laplacePositiveWalkWeight a) Q x)
    (K : ℕ) (F : ℝ × (Fin K → ℝ) → ℝ) (hF : ReverseExitTest K F) :
    Tendsto (fun L : ℝ => strictAboveReverseExitConditionalExpectation Q L x K F) atTop
      (𝓝 (∫ p, F (reverseExitLimitObservation K p)
        ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (laplaceRenewalBiasedPathLaw ha))) := by
  let _ : IsProbabilityMeasure (laplaceLaw a) := laplaceLaw_probability ha
  cases K with
  | zero =>
    exact tendsto_strictAboveReverseExitConditionalExpectation_zero_of_one Q hQ.1 x _
      (tendsto_laplaceStrictAboveHistoryMass_positive ha hx Q hQ 0)
      (tendsto_laplaceStrictAboveHistoryMass_positive ha hx Q hQ 1)
      (tendsto_laplaceReverseExit_positive_window hx Q hQ 1) F hF
  | succ K =>
    exact tendsto_laplaceReverseExit_positive_window hx Q hQ (K + 1) F hF

/-- One product law supplies the ordinary and positive fixed-window limits and all record
clauses. The marked-field version extends this same witness with its marked-field clause, rather
than choosing a second limit law. Twin: binary `exists_criticalBinaryReverseExitLimitLaw`, with the
last conjunct supplying the marked field. -/
theorem exists_laplaceReverseExitLimitLaw {a : ℝ} (ha : 0 < a) :
    letI : IsProbabilityMeasure (laplaceLaw a) := laplaceLaw_probability ha
    ∃ Λ : Measure (ℝ × (ℕ → ℝ)), IsProbabilityMeasure Λ ∧
      Λ.map Prod.fst = volume.restrict (Set.Ioo (0 : ℝ) 1) ∧
      IndepFun Prod.fst Prod.snd Λ ∧
      Λ.map Prod.snd = laplaceRenewalBiasedPathLaw ha ∧
      (∀ᵐ p ∂Λ, 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2 0 = 0 ∧ Tendsto p.2 atTop atTop ∧
        1 ≤ lastNewMinimumTime p.2 ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ lastNewMinimumTime p.2 →
          p.2 (lastNewMinimumTime p.2) ≤ p.2 i) ∧
        (∀ n : ℕ, lastNewMinimumTime p.2 < n →
          p.2 (lastNewMinimumTime p.2) < p.2 n) ∧
        0 < p.2 (lastNewMinimumTime p.2) ∧ ∀ n : ℕ, 0 < p.2 (n + 1)) ∧
      (∀ K : ℕ, ∀ F : ℝ × (Fin K → ℝ) → ℝ, ReverseExitTest K F →
        Tendsto (fun L : ℝ => strictAboveReverseExitConditionalExpectation
          (Measure.infinitePi (fun _ : ℕ => laplaceLaw a)) L 0 K F) atTop
          (𝓝 (∫ p, F (reverseExitLimitObservation K p) ∂Λ))) ∧
      ∀ x : ℝ, 0 ≤ x → ∀ Q : Measure (ℕ → ℝ),
        IsPositiveWalkTransform (laplaceLaw a) (laplacePositiveWalkWeight a) Q x →
        ∀ K : ℕ, ∀ F : ℝ × (Fin K → ℝ) → ℝ, ReverseExitTest K F →
        Tendsto (fun L : ℝ => strictAboveReverseExitConditionalExpectation Q L x K F)
          atTop (𝓝 (∫ p, F (reverseExitLimitObservation K p) ∂Λ)) := by
  let _ : IsProbabilityMeasure (laplaceLaw a) := laplaceLaw_probability ha
  obtain ⟨hprob, hfst, hindep, hsnd, hrecords⟩ := laplaceReverseExitProductLaw_spec (rate := a)
  refine ⟨laplaceReverseExitProductLaw a, hprob, hfst, hindep, hsnd, hrecords,
    tendsto_laplaceReverseExit_ordinary ha, ?_⟩
  intro x hx Q hQ K F hF
  exact tendsto_laplaceReverseExit_positive ha hx Q hQ K F hF

end BGW.BranchingRandomWalk
