/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.BranchingRandomWalk.LaplaceReverseExitCoordinates
import BGW.BranchingRandomWalk.LaplaceReverseExitPathLimit
import BGW.BranchingRandomWalk.LaplaceReverseExitLhut
import BGW.BranchingRandomWalk.CriticalDaryField
import BGW.BranchingRandomWalk.TiltedSpinalChange
import BGW.BranchingRandomWalk.PositiveSpinalChange
import BGW.BranchingRandomWalk.CriticalBinaryReverseExitCoordinates
import BGW.BranchingRandomWalk.CriticalBinaryReversePathLimit
import BGW.BranchingRandomWalk.CriticalBinaryReverseExitLhutEstimates

/-!
# Ordinary-import test for the Laplace reverse-exit interfaces

Narrow consumer of the Laplace reverse-exit modules
(`LaplaceReverseExitCoordinates`, `LaplaceReverseExitPathLimit`,
`LaplaceReverseExitLhut`), with ordinary imports only. At `d = 2` it sets
`a = 2 - √2 = 1 - sharedShiftCriticalTilt 2` and recovers the binary step law, weight, transform
predicate, chosen laws (propositionally), ladder mean, ordinary and positive limits (`K = 0, 1`),
crossing and history-mass twins, ordinary survival, the record clauses, the restart gap and the
occupation bound of the binary modules. At
`d = 3` it sets `a = 3 - √6 = 1 - sharedShiftCriticalTilt 3`, identifies the `d`-ary step law,
constructs a positive transform from start one and exercises the limits, ladder positivity,
restart, occupation, survival and history masses.
-/

noncomputable section

open BGW.BranchingRandomWalk BGW.LocallyFinite Filter MeasureTheory ProbabilityTheory
open BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAux
open scoped ENNReal Topology

private def clip (s : ℝ) : ℝ := min 1 (max 0 s)

private theorem continuous_clip : Continuous clip :=
  continuous_const.min (continuous_const.max continuous_id)

private theorem clip_nonneg (s : ℝ) : 0 ≤ clip s :=
  le_min zero_le_one (le_max_left _ _)

private theorem clip_le_one (s : ℝ) : clip s ≤ 1 := min_le_left _ _

private def overshootTest (K : ℕ) (p : ℝ × (Fin K → ℝ)) : ℝ := clip p.1

private def windowTest (p : ℝ × (Fin 1 → ℝ)) : ℝ := clip p.1 * clip (p.2 0)

private def halfLineTest (p : ℝ × (Fin 1 → ℝ)) : ℝ := if p.1 ≤ 1 / 2 then 1 else 0

private def FixtureConditions (K : ℕ) (F : ℝ × (Fin K → ℝ) → ℝ) : Prop :=
  Measurable F ∧ (∃ C : ℝ, ∀ p, |F p| ≤ C) ∧
    ∀ z : Fin K → ℝ, (∀ j, 0 ≤ z j) →
      {t : ℝ | 0 < t ∧ ¬ContinuousAt (fun t => F (t, z)) t}.Countable

private theorem overshoot_conditions (K : ℕ) : FixtureConditions K (overshootTest K) := by
  refine ⟨continuous_clip.measurable.comp measurable_fst, ⟨1, ?_⟩, ?_⟩
  · intro p
    exact (abs_of_nonneg (clip_nonneg p.1)).trans_le (clip_le_one p.1)
  · intro _ _
    simp [overshootTest, continuous_clip.continuousAt]

private theorem window_conditions : FixtureConditions 1 windowTest := by
  refine ⟨(continuous_clip.measurable.comp measurable_fst).mul
    (continuous_clip.measurable.comp ((measurable_pi_apply 0).comp measurable_snd)),
    ⟨1, ?_⟩, ?_⟩
  · intro p
    change |clip p.1 * clip (p.2 0)| ≤ 1
    rw [abs_of_nonneg (mul_nonneg (clip_nonneg _) (clip_nonneg _))]
    calc
      clip p.1 * clip (p.2 0) ≤ 1 * clip (p.2 0) :=
        mul_le_mul_of_nonneg_right (clip_le_one _) (clip_nonneg _)
      _ ≤ 1 := by
        rw [one_mul]
        exact clip_le_one _
  · intro z _
    change {t : ℝ | 0 < t ∧ ¬ContinuousAt (fun s => clip s * clip (z 0)) t}.Countable
    have h : Continuous (fun t => clip t * clip (z 0)) :=
      continuous_clip.mul continuous_const
    simp [h.continuousAt]

private theorem halfLine_conditions : FixtureConditions 1 halfLineTest := by
  refine ⟨measurable_const.piecewise (measurableSet_le measurable_fst measurable_const)
    measurable_const, ⟨1, ?_⟩, ?_⟩
  · intro p
    unfold halfLineTest
    split <;> norm_num
  · intro z _
    apply (Set.countable_singleton (1 / 2 : ℝ)).mono
    intro t ht
    by_contra hne
    change t ≠ (1 / 2 : ℝ) at hne
    apply ht.2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · apply Filter.EventuallyEq.continuousAt (y := 1)
      filter_upwards [gt_mem_nhds hlt] with s hs
      exact ite_eq_left hs.le
    · apply Filter.EventuallyEq.continuousAt (y := 0)
      filter_upwards [lt_mem_nhds hgt] with s hs
      exact ite_eq_right (not_le_of_gt hs)

private theorem rt_overshoot (K : ℕ) : ReverseExitTest K (overshootTest K) :=
  (reverseExitTest_iff K _).2 (overshoot_conditions K)

private theorem rt_window : ReverseExitTest 1 windowTest :=
  (reverseExitTest_iff 1 _).2 window_conditions

private theorem rt_halfLine : ReverseExitTest 1 halfLineTest :=
  (reverseExitTest_iff 1 _).2 halfLine_conditions

/-! ## `d = 2`: the critical binary rate -/

local notation "a₂" => (1 - sharedShiftCriticalTilt 2 : ℝ)

private theorem two_rate : (2 : ℝ) - Real.sqrt 2 = a₂ := by
  unfold sharedShiftCriticalTilt
  rw [show ((2 : ℝ≥0∞)).toReal = 2 by norm_num, show (2 : ℝ) * (2 - 1) = 2 by norm_num]
  ring

private theorem rate_two_pos : 0 < a₂ := sub_pos.mpr (sharedShiftCriticalTilt_lt_one (by norm_num))

private theorem step_two : criticalBinaryStepLaw = laplaceLaw a₂ :=
  criticalBinaryStepLaw_eq_laplaceLaw

private theorem weight_two : criticalPositiveWalkWeight = laplacePositiveWalkWeight a₂ :=
  funext criticalPositiveWalkWeight_eq_laplacePositiveWalkWeight

private theorem transform_two (Q : Measure (ℕ → ℝ)) (x : ℝ) :
    letI : IsProbabilityMeasure (laplaceLaw a₂) := laplaceLaw_probability rate_two_pos
    IsCriticalPositiveWalkTransform Q x ↔
      IsPositiveWalkTransform (laplaceLaw a₂) (laplacePositiveWalkWeight a₂) Q x :=
  isCriticalPositiveWalkTransform_iff_isPositiveWalkTransform Q x

/-- The chosen zero-start increment laws agree propositionally (no `rfl`). -/
private theorem zeroWalk_two :
    criticalZeroStartPositiveWalkLaw = laplaceZeroStartPositiveWalkLaw rate_two_pos := by
  let _ : IsProbabilityMeasure (laplaceLaw a₂) := laplaceLaw_probability rate_two_pos
  exact isPositiveWalkTransform_unique (laplaceLaw a₂)
    ((transform_two _ 0).mp isCriticalPositiveWalkTransform_zeroStart)
    (isPositiveWalkTransform_laplaceZeroStart rate_two_pos)

/-- The marked zero-start increments are the Laplace zero-start increment law. -/
private theorem markedZero_two :
    (criticalPositiveMarkedFieldLaw 0).map (criticalMarkedIncrements 0) =
      laplaceZeroStartPositiveWalkLaw rate_two_pos := by
  let _ : IsProbabilityMeasure (laplaceLaw a₂) := laplaceLaw_probability rate_two_pos
  exact isPositiveWalkTransform_unique (laplaceLaw a₂)
    ((transform_two _ 0).mp (isCriticalPositiveWalkTransform_criticalMarkedLaw_map_increments
      le_rfl))
    (isPositiveWalkTransform_laplaceZeroStart rate_two_pos)

private theorem measurable_criticalMarkedIncrements (x : ℝ) :
    Measurable (criticalMarkedIncrements x) :=
  Measurable.of_eval fun n =>
    (LhutTransform.measurable_markedPosition x (n + 1)).sub
      (LhutTransform.measurable_markedPosition x n)

/-- The chosen zero-start path laws agree propositionally. -/
private theorem zeroPath_two :
    criticalZeroStartPositivePathLaw = laplaceZeroStartPositivePathLaw rate_two_pos := by
  rw [← criticalPositiveMarkedFieldLaw_map_markedPath_zero,
    laplaceZeroStartPositivePathLaw_eq_map, ← markedZero_two,
    Measure.map_map (Measurable.of_eval (measurable_walkPositions 0))
      (measurable_criticalMarkedIncrements 0)]
  congr 1
  funext m
  exact (walkPositions_criticalMarkedIncrements 0 m).symm

/-- The ladder-height means agree. -/
private theorem ladderMean_two :
    criticalFirstLadderHeightMean = laplaceFirstLadderHeightMean a₂ := by
  rw [← integral_criticalLastNewMinimumHeight, zeroPath_two]
  exact integral_laplaceLastNewMinimumHeight rate_two_pos

/-- The renewal-biased path laws agree propositionally. -/
private theorem biased_two :
    criticalRenewalBiasedPathLaw = laplaceRenewalBiasedPathLaw rate_two_pos := by
  let _ := criticalRenewalBiasedPathLaw_probability
  let _ := laplaceRenewalBiasedPathLaw_probability rate_two_pos
  ext A hA
  let f : (ℕ → ℝ) → ℝ := A.indicator fun _ => 1
  have hf : Measurable f := measurable_const.indicator hA
  have hb : ∃ C : ℝ, ∀ S, |f S| ≤ C := ⟨1, fun S => by by_cases hS : S ∈ A <;> simp [f, hS]⟩
  have h1 := integral_criticalRenewalBiasedPathLaw hf hb
  have h2 := integral_laplaceRenewalBiasedPathLaw rate_two_pos hf hb
  rw [zeroPath_two, ladderMean_two, ← h2] at h1
  simp only [f, integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one] at h1
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h1

/-! ### Recovered binary crossing, ordinary survival and history mass -/

/-- The binary ordinary strict-crossing theorem (and its private supplier's stated type). -/
private theorem ordinarySurvival_two {x : ℝ} (hx : 0 ≤ x) (L : ℝ) :
    type_of% (ae_firstStrictAbove_ne_top_ordinary hx L) := by
  have h := ae_firstStrictAbove_ne_top_laplace_ordinary rate_two_pos hx L
  rw [step_two]
  exact h

/-- The binary positive-transform strict-crossing theorem. -/
private theorem positiveCrossing_two {x : ℝ} (hx : 0 ≤ x) (Q : Measure (ℕ → ℝ))
    (hQ : IsCriticalPositiveWalkTransform Q x) {L : ℝ} (hxL : x < L) :
    type_of% (ae_firstStrictAbove_ne_top_positive hx Q hQ hxL) := by
  exact ae_firstStrictAbove_ne_top_laplace_positive rate_two_pos hx Q
    ((transform_two Q x).mp hQ) hxL

/-- The binary ordinary history-mass theorem. -/
private theorem ordinaryHistoryMass_two {x : ℝ} (hx : 0 ≤ x) (K : ℕ) :
    type_of% (tendsto_strictAboveHistoryMass_ordinary hx K) := by
  have h := tendsto_laplaceStrictAboveHistoryMass_ordinary rate_two_pos hx K
  rw [step_two]
  exact h

/-- The binary positive-transform history-mass theorem. -/
private theorem positiveHistoryMass_two {x : ℝ} (hx : 0 ≤ x) (Q : Measure (ℕ → ℝ))
    (hQ : IsCriticalPositiveWalkTransform Q x) (K : ℕ) :
    type_of% (tendsto_strictAboveHistoryMass_positive hx Q hQ K) := by
  exact tendsto_laplaceStrictAboveHistoryMass_positive rate_two_pos hx Q
    ((transform_two Q x).mp hQ) K

/-! ### Recovered binary limits (`K = 0, 1`) -/

private theorem ordinary_two (K : ℕ) (F : ℝ × (Fin K → ℝ) → ℝ) (hF : ReverseExitTest K F) :
    type_of% (tendsto_criticalBinaryReverseExit_ordinary K F hF) := by
  have h := tendsto_laplaceReverseExit_ordinary rate_two_pos K F hF
  rw [step_two, biased_two]
  exact h

private theorem positive_two {x : ℝ} (hx : 0 ≤ x) (Q : Measure (ℕ → ℝ))
    (hQ : IsCriticalPositiveWalkTransform Q x) (K : ℕ) (F : ℝ × (Fin K → ℝ) → ℝ)
    (hF : ReverseExitTest K F) :
    type_of% (tendsto_criticalBinaryReverseExit_positive hx Q hQ K F hF) := by
  have h := tendsto_laplaceReverseExit_positive rate_two_pos hx Q ((transform_two Q x).mp hQ) K F hF
  rw [biased_two]
  exact h

private theorem limits_two :
    type_of% (tendsto_criticalBinaryReverseExit_ordinary 0 _ (rt_overshoot 0)) ∧
    type_of% (tendsto_criticalBinaryReverseExit_ordinary 1 _ (rt_overshoot 1)) ∧
    type_of% (tendsto_criticalBinaryReverseExit_ordinary 1 _ rt_window) ∧
    type_of% (tendsto_criticalBinaryReverseExit_ordinary 1 _ rt_halfLine) ∧
    type_of% (tendsto_criticalBinaryReverseExit_positive le_rfl _
      isCriticalPositiveWalkTransform_zeroStart 0 _ (rt_overshoot 0)) ∧
    type_of% (tendsto_criticalBinaryReverseExit_positive le_rfl _
      isCriticalPositiveWalkTransform_zeroStart 1 _ rt_window) :=
  ⟨ordinary_two 0 _ (rt_overshoot 0), ordinary_two 1 _ (rt_overshoot 1),
    ordinary_two 1 _ rt_window, ordinary_two 1 _ rt_halfLine,
    positive_two le_rfl _ isCriticalPositiveWalkTransform_zeroStart 0 _ (rt_overshoot 0),
    positive_two le_rfl _ isCriticalPositiveWalkTransform_zeroStart 1 _ rt_window⟩

/-- The binary record clauses and both limits, through the Laplace product witness. -/
private theorem records_two :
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
      ∀ x : ℝ, 0 ≤ x → ∀ Q : Measure (ℕ → ℝ), IsCriticalPositiveWalkTransform Q x →
        ∀ K : ℕ, ∀ F : ℝ × (Fin K → ℝ) → ℝ, ReverseExitTest K F →
        Tendsto (fun L : ℝ => strictAboveReverseExitConditionalExpectation Q L x K F)
          atTop (𝓝 (∫ p, F (reverseExitLimitObservation K p) ∂Λ)) := by
  obtain ⟨Λ, hprob, hfst, hind, hsnd, hrec, hord, hpos⟩ :=
    exists_laplaceReverseExitLimitLaw rate_two_pos
  refine ⟨Λ, hprob, hfst, hind, hsnd.trans biased_two.symm, hrec, ?_, ?_⟩
  · intro K F hF
    rw [step_two]
    exact hord K F hF
  · intro x hx Q hQ K F hF
    exact hpos x hx Q ((transform_two Q x).mp hQ) K F hF

/-! ### Recovered binary restart and occupation (marked clock through the walk clock) -/

private theorem firstStrictAbove_eq_coe_iff' (S : ℕ → ℝ) (L : ℝ) (n : ℕ) :
    firstStrictAbove L S = (n : ℕ∞) ↔ L < S n ∧ ∀ j < n, S j ≤ L := by
  rw [firstStrictAbove_eq_hittingAfter]
  constructor
  · intro h
    have hne : MeasureTheory.hittingAfter (fun j (_ : Unit) => S j) (Set.Ioi L) 0 () ≠
        ⊤ := h.trans_ne WithTop.coe_ne_top
    have hmem := MeasureTheory.hittingAfter_mem_set_of_ne_top hne
    rw [h] at hmem
    refine ⟨by simpa using hmem, fun j hj => le_of_not_gt fun hj' => ?_⟩
    have hle := MeasureTheory.hittingAfter_le_of_mem
      (u := fun k (_ : Unit) => S k) (s := Set.Ioi L) (n := 0) (ω := ())
      (Nat.zero_le j) hj'
    rw [h] at hle
    have hjn : n ≤ j := WithTop.coe_le_coe.mp hle
    omega
  · rintro ⟨hn, hbefore⟩
    refine le_antisymm (MeasureTheory.hittingAfter_le_of_mem (Nat.zero_le n) hn) ?_
    apply le_of_not_gt
    intro h
    obtain ⟨j, ⟨_, hj⟩, hmem⟩ := MeasureTheory.hittingAfter_lt_iff.mp h
    exact (not_lt_of_ge (hbefore j (by exact_mod_cast hj))) hmem

private theorem measurable_firstStrictAbove_walk (L x : ℝ) :
    Measurable (fun ξ : ℕ → ℝ => firstStrictAbove L (walkPositions x ξ)) := by
  refine ENat.measurable_iff.mpr fun n => ?_
  have hset : (fun ξ : ℕ → ℝ => firstStrictAbove L (walkPositions x ξ)) ⁻¹' {(n : ℕ∞)} =
      {ξ | L < walkPositions x ξ n} ∩
        ⋂ j : ℕ, ⋂ (_ : j < n), {ξ | walkPositions x ξ j ≤ L} := by
    ext ξ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq]
    exact firstStrictAbove_eq_coe_iff' _ L n
  rw [hset]
  exact (measurableSet_lt measurable_const (measurable_walkPositions x n)).inter
    (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_le (measurable_walkPositions x j) measurable_const)

/-- The binary restart gap, recovered from the Laplace walk-clock bound at `a = 2 - √2`. -/
private theorem restart_two {x r : ℝ} (hx : 0 ≤ x) (hr : 0 < r) (K : ℕ) :
    type_of% (eventually_measure_criticalUpperSpineTime_gap_le hx hr K) := by
  let _ : IsProbabilityMeasure (laplaceLaw a₂) := laplaceLaw_probability rate_two_pos
  let μ := criticalPositiveMarkedFieldLaw x
  let Q := μ.map (criticalMarkedIncrements x)
  have hQ := (transform_two Q x).mp
    (isCriticalPositiveWalkTransform_criticalMarkedLaw_map_increments hx)
  have hL := laplaceRestart_gap_bound rate_two_pos hx hr Q hQ K
  rw [← step_two] at hL
  filter_upwards [hL, eventually_gt_atTop (x + r)] with L hL hxL
  have hxB : x < L - r := by linarith
  have hcover : ∀ᵐ m ∂μ,
      m ∈ {m | criticalUpperSpineTime (L - r) x m + K < criticalUpperSpineTime L x m} →
        m ∈ criticalMarkedIncrements x ⁻¹' {ξ |
          (firstStrictAbove (L - r) (walkPositions x ξ)).toNat + K <
            (firstStrictAbove L (walkPositions x ξ)).toNat} := by
    filter_upwards [ae_criticalUpperSpineTime_eq_firstStrictAbove hx hxB,
      ae_criticalUpperSpineTime_eq_firstStrictAbove hx (show x < L by linarith)]
      with m hB hT hm
    change (firstStrictAbove (L - r) (walkPositions x (criticalMarkedIncrements x m))).toNat +
      K < (firstStrictAbove L (walkPositions x (criticalMarkedIncrements x m))).toNat
    rw [walkPositions_criticalMarkedIncrements, hB.2, hT.2]
    exact hm
  calc
    _ ≤ μ (criticalMarkedIncrements x ⁻¹' {ξ |
          (firstStrictAbove (L - r) (walkPositions x ξ)).toNat + K <
            (firstStrictAbove L (walkPositions x ξ)).toNat}) := measure_mono_ae hcover
    _ ≤ Q {ξ | (firstStrictAbove (L - r) (walkPositions x ξ)).toNat + K <
            (firstStrictAbove L (walkPositions x ξ)).toNat} :=
      Measure.le_map_apply (measurable_criticalMarkedIncrements x).aemeasurable _
    _ ≤ _ := hL

/-- The binary marked occupation bound, recovered from the Laplace walk-clock bound. -/
private theorem occupation_two {x κ : ℝ} (hx : 0 ≤ x) (hκ : 0 < κ) :
    type_of% (exists_criticalMarkedOccupation_bound hx hκ) := by
  let _ : IsProbabilityMeasure (laplaceLaw a₂) := laplaceLaw_probability rate_two_pos
  let μ := criticalPositiveMarkedFieldLaw x
  let Q := μ.map (criticalMarkedIncrements x)
  have hQ := (transform_two Q x).mp
    (isCriticalPositiveWalkTransform_criticalMarkedLaw_map_increments hx)
  obtain ⟨C, hC, hev⟩ := exists_laplacePositiveOccupation_bound rate_two_pos hx hκ Q hQ
  refine ⟨C, hC, ?_⟩
  filter_upwards [hev, eventually_gt_atTop x] with L hL hxL
  let g : ℕ → (ℕ → ℝ) → ℝ≥0∞ := fun k ξ =>
    if k < (firstStrictAbove L (walkPositions x ξ)).toNat then
      ENNReal.ofReal (Real.exp (κ * (walkPositions x ξ k - L))) else 0
  let G : (ℕ → ℝ) → ℝ≥0∞ := fun ξ => ∑' k : ℕ, g k ξ
  have hτ := (measurable_of_countable ENat.toNat).comp (measurable_firstStrictAbove_walk L x)
  have hg (k : ℕ) : Measurable (g k) :=
    Measurable.ite (measurableSet_lt measurable_const hτ)
      (ENNReal.measurable_ofReal.comp
        (((measurable_walkPositions x k).sub measurable_const).const_mul κ |>.exp))
      measurable_const
  have hG : Measurable G := by
    have hsup : G = fun ξ => ⨆ s : Finset ℕ, ∑ k ∈ s, g k ξ := by
      funext ξ
      exact ENNReal.tsum_eq_iSup_sum
    rw [hsup]
    exact Measurable.iSup fun s => Finset.measurable_fun_sum s fun k _ => hg k
  have hmap : (∫⁻ ξ, G ξ ∂Q) = ∫⁻ m, G (criticalMarkedIncrements x m) ∂μ :=
    lintegral_map hG (measurable_criticalMarkedIncrements x)
  calc
    _ = ∫⁻ m, G (criticalMarkedIncrements x m) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [ae_criticalUpperSpineTime_eq_firstStrictAbove hx hxL] with m hm
      simp only [G, g, LhutWalk.walkPositions_criticalMarkedIncrements]
      rw [walkPositions_criticalMarkedIncrements, hm.2]
    _ = ∫⁻ ξ, G ξ ∂Q := hmap.symm
    _ ≤ C := hL

/-! ## `d = 3`: a non-binary rate -/

local notation "a₃" => (1 - sharedShiftCriticalTilt 3 : ℝ)

private theorem three_rate : (3 : ℝ) - Real.sqrt 6 = a₃ := by
  unfold sharedShiftCriticalTilt
  rw [show ((3 : ℝ≥0∞)).toReal = 3 by norm_num, show (3 : ℝ) * (3 - 1) = 6 by norm_num]
  ring

private theorem rate_three_pos : 0 < a₃ :=
  sub_pos.mpr (sharedShiftCriticalTilt_lt_one (by norm_num))

private theorem step_three : criticalDaryStepLaw 3 (by norm_num) = laplaceLaw a₃ :=
  criticalDaryStepLaw_eq_laplaceLaw 3 (by norm_num)

private theorem fixtures_three :
    letI : IsProbabilityMeasure (laplaceLaw a₃) := laplaceLaw_probability rate_three_pos
    ∃ Q : Measure (ℕ → ℝ),
      IsPositiveWalkTransform (laplaceLaw a₃) (laplacePositiveWalkWeight a₃) Q 1 ∧
      Tendsto (fun L : ℝ => strictAboveReverseExitConditionalExpectation
        (Measure.infinitePi (fun _ : ℕ => laplaceLaw a₃)) L 0 0 (overshootTest 0)) atTop
        (𝓝 (∫ p, overshootTest 0 (reverseExitLimitObservation 0 p)
          ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
            (laplaceRenewalBiasedPathLaw rate_three_pos))) ∧
      Tendsto (fun L : ℝ => strictAboveReverseExitConditionalExpectation
        (Measure.infinitePi (fun _ : ℕ => laplaceLaw a₃)) L 0 1 windowTest) atTop
        (𝓝 (∫ p, windowTest (reverseExitLimitObservation 1 p)
          ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
            (laplaceRenewalBiasedPathLaw rate_three_pos))) ∧
      Tendsto (fun L : ℝ => strictAboveReverseExitConditionalExpectation Q L 1 0
        (overshootTest 0)) atTop
        (𝓝 (∫ p, overshootTest 0 (reverseExitLimitObservation 0 p)
          ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
            (laplaceRenewalBiasedPathLaw rate_three_pos))) ∧
      Tendsto (fun L : ℝ => strictAboveReverseExitConditionalExpectation Q L 1 1
        halfLineTest) atTop
        (𝓝 (∫ p, halfLineTest (reverseExitLimitObservation 1 p)
          ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
            (laplaceRenewalBiasedPathLaw rate_three_pos))) ∧
      0 < laplaceFirstLadderHeightMean a₃ ∧
      (∀ᶠ L : ℝ in atTop,
        Q {ξ | (firstStrictAbove (L - 1) (walkPositions 1 ξ)).toNat + 1 <
            (firstStrictAbove L (walkPositions 1 ξ)).toNat} ≤
          2 * (Measure.infinitePi fun _ : ℕ => laplaceLaw a₃)
            {ξ | ∀ n ≤ 1, walkPositions 0 ξ n ≤ 1}) ∧
      (∃ C : ℝ≥0∞, C < ∞ ∧ ∀ᶠ L : ℝ in atTop,
        (∫⁻ ξ, ∑' k : ℕ, if k < (firstStrictAbove L (walkPositions 1 ξ)).toNat then
          ENNReal.ofReal (Real.exp (1 * (walkPositions 1 ξ k - L))) else 0 ∂Q) ≤ C) ∧
      (∀ᵐ ξ ∂Measure.infinitePi (fun _ : ℕ => laplaceLaw a₃),
        firstStrictAbove 2 (walkPositions 0 ξ) ≠ ⊤) ∧
      Tendsto (fun L : ℝ => (Q (strictAboveHistoryEvent L 1 1)).toReal) atTop (𝓝 1) ∧
      ∀ᶠ L : ℝ in atTop, 0 < ((Measure.infinitePi (fun _ : ℕ => laplaceLaw a₃))
        (strictAboveHistoryEvent L 0 1)).toReal := by
  let _ : IsProbabilityMeasure (laplaceLaw a₃) := laplaceLaw_probability rate_three_pos
  obtain ⟨Q, hQ⟩ := exists_laplacePositiveWalkTransform rate_three_pos (x := 1) zero_le_one
  exact ⟨Q, hQ,
    tendsto_laplaceReverseExit_ordinary rate_three_pos 0 _ (rt_overshoot 0),
    tendsto_laplaceReverseExit_ordinary rate_three_pos 1 _ rt_window,
    tendsto_laplaceReverseExit_positive rate_three_pos zero_le_one Q hQ 0 _ (rt_overshoot 0),
    tendsto_laplaceReverseExit_positive rate_three_pos zero_le_one Q hQ 1 _ rt_halfLine,
    laplaceFirstLadderHeightMean_pos rate_three_pos,
    laplaceRestart_gap_bound rate_three_pos zero_le_one zero_lt_one Q hQ 1,
    exists_laplacePositiveOccupation_bound rate_three_pos zero_le_one zero_lt_one Q hQ,
    ae_firstStrictAbove_ne_top_laplace_ordinary rate_three_pos le_rfl 2,
    tendsto_laplaceStrictAboveHistoryMass_positive rate_three_pos zero_le_one Q hQ 1,
    eventually_laplaceStrictAboveHistoryMass_pos_ordinary rate_three_pos le_rfl 1⟩

/-! ## Test summary -/

/-- The two critical-rate formulas, both step-law equalities, and the binary weight, chosen-walk,
chosen-path, ladder-mean and renewal-biased-law equalities. -/
theorem laplaceReverseExit_narrow_acceptance :
    (2 : ℝ) - Real.sqrt 2 = 1 - sharedShiftCriticalTilt 2 ∧
      (3 : ℝ) - Real.sqrt 6 = 1 - sharedShiftCriticalTilt 3 ∧
      criticalBinaryStepLaw = laplaceLaw (1 - sharedShiftCriticalTilt 2) ∧
      criticalDaryStepLaw 3 (by norm_num) = laplaceLaw (1 - sharedShiftCriticalTilt 3) ∧
      criticalPositiveWalkWeight = laplacePositiveWalkWeight (1 - sharedShiftCriticalTilt 2) ∧
      criticalZeroStartPositiveWalkLaw = laplaceZeroStartPositiveWalkLaw rate_two_pos ∧
      criticalZeroStartPositivePathLaw = laplaceZeroStartPositivePathLaw rate_two_pos ∧
      criticalFirstLadderHeightMean =
        laplaceFirstLadderHeightMean (1 - sharedShiftCriticalTilt 2) ∧
      criticalRenewalBiasedPathLaw = laplaceRenewalBiasedPathLaw rate_two_pos :=
  ⟨two_rate, three_rate, step_two, step_three, weight_two, zeroWalk_two, zeroPath_two,
    ladderMean_two, biased_two⟩

end
