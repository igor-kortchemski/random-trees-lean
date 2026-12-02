/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxExitFiniteness
import all BGW.BranchingRandomWalk.CriticalProgenyMoments

/-!
# Returning exits of a binary sibling field

The first negative prefix separates a returning upper exit into a lower exit and a subsequent
nonkilled upper exit. The lower-exit profile and the exponential intensity bound give a bound
uniform in the sibling's initial position.
-/

noncomputable section

open MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology Classical

namespace BGW.BranchingRandomWalk.CriticalProgenyMoments

open BGW.LocallyFinite

private def returningExit (L y : ℝ) (ω : ReproductionField) : Prop :=
  ∃ n : ℕ, ∃ u : Address, u ∈ generation (tree ω) n ∧
    (∀ k < u.length, position y ω (u.take k) ≤ L) ∧
    L < position y ω u ∧ ∃ k < u.length, position y ω (u.take k) < 0

private theorem badExitAt_nonneg_iff (L y : ℝ) (ω : ReproductionField) (u : Address) :
    BadExitAt (Iic L) (Ioi L) (fun z _ _ => 0 ≤ z) y ω u ↔
      ExitAt (Iic L) (Ioi L) (fun _ _ _ => True) y ω u ∧
        ∃ k < u.length, position y ω (u.take k) < 0 := by
  simp only [BadExitAt, ExitAt, implies_true, and_true]
  constructor
  · rintro ⟨h, hb⟩
    refine ⟨h, ?_⟩
    by_contra! hnonneg
    exact hb ⟨h.1, h.2, fun k => hnonneg k.val k.isLt⟩
  · rintro ⟨h, k, hk, hneg⟩
    exact ⟨h, fun hgood => (not_le_of_gt hneg) (hgood.2.2 ⟨k, hk⟩)⟩

private theorem measurableSet_badExitAt_nonneg (L : ℝ) (u : Address) :
    MeasurableSet {p : ℝ × ReproductionField |
      BadExitAt (Iic L) (Ioi L) (fun z _ _ => 0 ≤ z) p.1 p.2 u} := by
  simp_rw [badExitAt_nonneg_iff]
  apply (measurableSet_nonkilledExit_at L u).inter
  change MeasurableSet {p : ℝ × ReproductionField | ∃ k < u.length,
    position p.1 p.2 (u.take k) < 0}
  rw [show {p : ℝ × ReproductionField | ∃ k < u.length, position p.1 p.2 (u.take k) < 0} =
    ⋃ k : Fin u.length, {p | position p.1 p.2 (u.take k.val) < 0} by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Fin.exists_iff, exists_prop]]
  exact MeasurableSet.iUnion fun k =>
    measurableSet_lt (measurable_position_joint (u.take k.val)) measurable_const

private theorem measurableSet_returningExit (L : ℝ) :
    MeasurableSet {p : ℝ × ReproductionField | returningExit L p.1 p.2} := by
  rw [show {p : ℝ × ReproductionField | returningExit L p.1 p.2} =
      ⋃ n : ℕ, ⋃ u : Address, {p | u ∈ generation (tree p.2) n} ∩
        {p | BadExitAt (Iic L) (Ioi L) (fun z _ _ => 0 ≤ z) p.1 p.2 u} by
    ext p
    simp [returningExit, badExitAt_nonneg_iff, ExitAt, and_assoc]]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun u =>
    ((MeasurableSet.of_discrete (s := {s : Finset Address | u ∈ s})).preimage
      ((measurable_generation n).comp (measurable_tree.comp measurable_snd))).inter
      (measurableSet_badExitAt_nonneg L u)

private theorem measurable_badExitCount_nonneg (L : ℝ) (n : ℕ) :
    Measurable (fun p : ℝ × ReproductionField =>
      badExitCount (Iic L) (Ioi L) (fun z _ _ => 0 ≤ z) n p.1 p.2) := by
  unfold badExitCount
  exact Finset.measurable_fun_sum _ fun k _ =>
    measurable_card_filteredGeneration _ (measurableSet_badExitAt_nonneg L) k

private theorem lintegral_exitCount_iic_le (L : ℝ) (n : ℕ) (y : ℝ) :
    (∫⁻ ω, exitCount (Iic L) (Ioi L) (fun _ _ _ => True) n y ω ∂P) ≤
      ENNReal.ofReal (Real.exp (ρ * (y - L))) := by
  refine lintegral_exitCount_unmarked_le
    (F := fun z => ENNReal.ofReal (Real.exp (ρ * (z - L))))
    (disjoint_left.mpr fun _ hz hz' => (not_lt_of_ge hz) hz') ?_
    (by fun_prop) ?_ ?_ n y
  · intro k
    unfold exitCount
    exact Finset.measurable_fun_sum _ fun j _ =>
      measurable_card_filteredGeneration _ (measurableSet_nonkilledExit_at L) j
  · intro z hz
    change L < z at hz
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal
      (Real.one_le_exp (mul_nonneg rho_pos.le (sub_nonneg.mpr hz.le)))
  · intro z _
    simp_rw [show ∀ u : ℝ, z + u - L = z - L + u by intro u; ring]
    let _ := isProbabilityMeasure_tiltedStepLaw_of_eq_one _ exponentialIntensity_binary
    simpa using (lintegral_tilted_step (z - L) (g := fun _ => (1 : ℝ≥0∞)) measurable_const).le

private theorem lintegral_badExitCount_nonneg_le (L : ℝ) (n : ℕ) (y : ℝ) :
    (∫⁻ ω, badExitCount (Iic L) (Ioi L) (fun z _ _ => 0 ≤ z) n y ω ∂P) ≤
      ENNReal.ofReal (Real.exp (-ρ * L)) * lowerMeanBound L y := by
  let B := badExitCount (Iic L) (Ioi L) (fun z _ _ => 0 ≤ z)
  let c := ENNReal.ofReal (Real.exp (-ρ * L))
  induction n generalizing y with
  | zero => simp [badExitCount, badAtRoot]
  | succ n ih =>
    by_cases hy : y ∈ Icc 0 L
    · have hrec : (fun ω => B (n + 1) y ω) =ᵐ[P] fun ω =>
          ∑ i : Fin 2, B n (y + (ω []).2 i.val) (subfield ω (i.val + 1)) := by
        filter_upwards [ae_binary] with ω hω
        simp only [B, badExitCount_succ n y ω (hω []), hy.1, hy.2, mem_Iic, ite_true]
      rw [lintegral_congr_ae hrec, lintegral_children_sum (measurable_badExitCount_nonneg L n)]
      refine (lintegral_mono fun r => Finset.sum_le_sum fun i _ => ih (y + r.2 i.val)).trans ?_
      have hm : Measurable (fun u => lowerMeanBound L (y + u)) :=
        (measurable_lowerMeanBound L).comp (measurable_const.add measurable_id)
      have hroot := lintegral_root_two
        (show Measurable (fun u : ℝ => c * lowerMeanBound L (y + u)) from measurable_const.mul hm)
      refine hroot.le.trans ?_
      rw [lintegral_const_mul c hm, lintegral_lowerMeanBound hy]
    · by_cases hn : y < 0
      · refine (lintegral_mono fun ω => ?_).trans
          ((lintegral_exitCount_iic_le L (n + 1) y).trans ?_)
        · unfold badExitCount exitCount
          apply Finset.sum_le_sum
          intro k _
          exact_mod_cast (Finset.card_le_card (by
            intro u hu
            obtain ⟨hgen, htest⟩ := Finset.mem_filter.mp hu
            exact Finset.mem_filter.mpr ⟨hgen, htest.1⟩))
        · rw [lowerMeanBound_of_neg hn, mul_one]
          apply ENNReal.ofReal_le_ofReal
          apply Real.exp_le_exp.mpr
          nlinarith only [mul_nonpos_of_nonneg_of_nonpos rho_pos.le hn.le]
      · have hnot : y ∉ Iic L := fun h => hy ⟨le_of_not_gt hn, h⟩
        have hzero : (fun ω => B (n + 1) y ω) =ᵐ[P] fun _ => 0 := by
          filter_upwards [ae_binary] with ω hω
          simp only [B, badExitCount_succ n y ω (hω []), hnot, ite_false]
        rw [lintegral_congr_ae hzero, lintegral_zero]
        exact bot_le

private def returningExitCount (L y : ℝ) (ω : ReproductionField) : ℝ≥0∞ :=
  ∑' n, ((testedGeneration ω (BadExitAt (Iic L) (Ioi L) (fun z _ _ => 0 ≤ z) y ω) n).card :
    ℝ≥0∞)

private theorem one_le_returningExitCount {L y : ℝ} {ω : ReproductionField}
    (h : returningExit L y ω) : 1 ≤ returningExitCount L y ω := by
  obtain ⟨n, u, hu, hle, hup, hk⟩ := h
  let test := BadExitAt (Iic L) (Ioi L) (fun z _ _ => 0 ≤ z) y ω
  have hmem : u ∈ testedGeneration ω test n := Finset.mem_filter.mpr
    ⟨hu, (badExitAt_nonneg_iff L y ω u).mpr ⟨⟨hle, hup, fun _ => trivial⟩, hk⟩⟩
  have hone : 1 ≤ (testedGeneration ω test n).card := Finset.one_le_card.mpr ⟨u, hmem⟩
  calc
    _ ≤ ((testedGeneration ω test n).card : ℝ≥0∞) := by exact_mod_cast hone
    _ ≤ _ := ENNReal.le_tsum (f := fun k => ((testedGeneration ω test k).card : ℝ≥0∞)) n

private theorem lintegral_returningExitCount_le (L y : ℝ) :
    (∫⁻ ω, returningExitCount L y ω ∂P) ≤
      ENNReal.ofReal (Real.exp (-ρ * L)) * lowerMeanBound L y := by
  have hinput : Measurable (fun ω : ReproductionField => (y, ω)) :=
    measurable_const.prodMk measurable_id
  have hm (n : ℕ) : Measurable (badExitCount (Iic L) (Ioi L) (fun z _ _ => 0 ≤ z) n y) := by
    have h := (measurable_badExitCount_nonneg L n).comp hinput
    simpa only [Function.comp_def] using h
  exact lintegral_tsum_bad_le y hm (fun n => lintegral_badExitCount_nonneg_le L n y)

private theorem measure_returningExit_le_profile (L y : ℝ) :
    P {ω | returningExit L y ω} ≤
      ENNReal.ofReal (Real.exp (-ρ * L)) * lowerMeanBound L y := by
  let A : Set ReproductionField := {ω | returningExit L y ω}
  have hm : MeasurableSet A :=
    (measurableSet_returningExit L).preimage (measurable_const.prodMk measurable_id)
  have hdom : A.indicator (fun _ => (1 : ℝ≥0∞)) ≤ returningExitCount L y := by
    intro ω
    by_cases h : ω ∈ A
    · rw [Set.indicator_of_mem h]
      exact one_le_returningExitCount h
    · rw [Set.indicator_of_notMem h]
      exact bot_le
  change P A ≤ _
  rw [← lintegral_indicator_one hm]
  exact (lintegral_mono hdom).trans (lintegral_returningExitCount_le L y)

private def returningExitBound (L : ℝ) : ℝ :=
  Real.exp (-ρ * L) + overshootFactor * (1 + a / ρ) / (2 + a * L)

private theorem measure_returningExit_le {L : ℝ} (hL : 0 ≤ L) (y : ℝ) :
    (fieldLaw sharedShiftCriticalBinaryLaw) {ω | returningExit L y ω} ≤
      ENNReal.ofReal (returningExitBound L) := by
  refine (measure_returningExit_le_profile L y).trans ?_
  have ha := a_pos
  have hr := rho_pos
  have hden : 0 < 2 + a * L := by positivity
  by_cases hy : y ∈ Icc 0 L
  · rw [lowerMeanBound_of_mem hy, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hd : 0 ≤ L - y := sub_nonneg.mpr hy.2
    have h₁ : Real.exp (-(ρ * (L - y))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr.le hd))
    have h₂ : (L - y) * Real.exp (-(ρ * (L - y))) ≤ ρ⁻¹ := by
      rw [Real.exp_neg, ← div_eq_mul_inv, inv_eq_one_div]
      rw [div_le_div_iff₀ (Real.exp_pos _) hr]
      nlinarith [Real.add_one_le_exp (ρ * (L - y))]
    calc
      _ = Real.exp (-(ρ * (L - y))) * lowerProfile L y := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ overshootFactor * (1 + a / ρ) / (2 + a * L) := by
        unfold lowerProfile upperProfile
        simp only [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ hden.le
        have hb : Real.exp (-(ρ * (L - y))) * (1 + a * (L - y)) ≤ 1 + a / ρ := by
          calc
            _ = Real.exp (-(ρ * (L - y))) + a * ((L - y) * Real.exp (-(ρ * (L - y)))) := by
              ring
            _ ≤ 1 + a * ρ⁻¹ := add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ ha.le)
            _ = _ := by rw [div_eq_mul_inv]
        rw [show Real.exp (-(ρ * (L - y))) * (overshootFactor * (1 + a * (L - y))) =
          overshootFactor * (Real.exp (-(ρ * (L - y))) * (1 + a * (L - y))) by ring]
        exact mul_le_mul_of_nonneg_left hb overshootFactor_pos.le
      _ ≤ returningExitBound L := le_add_of_nonneg_left (Real.exp_nonneg _)
  · by_cases hn : y < 0
    · rw [lowerMeanBound_of_neg hn, mul_one]
      apply ENNReal.ofReal_le_ofReal
      unfold returningExitBound
      exact le_add_of_nonneg_right (by
        have := overshootFactor_pos
        positivity)
    · rw [lowerMeanBound, lowerBoundary, ite_eq_right hy,
        ite_eq_right (not_lt.mpr (le_of_not_gt hn)), mul_zero, mul_zero]
      exact bot_le

private theorem tendsto_returningExitBound : Tendsto returningExitBound atTop (𝓝 0) := by
  have hmul : Tendsto (fun L : ℝ => ρ * L) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos rho_pos).2 tendsto_id
  have hExp : Tendsto (fun L : ℝ => Real.exp (-ρ * L)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul] using
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hmul)
  have hDen : Tendsto (fun L : ℝ => 2 + a * L) atTop atTop :=
    tendsto_const_nhds.add_atTop ((tendsto_const_mul_atTop_of_pos a_pos).2 tendsto_id)
  change Tendsto (fun L : ℝ =>
    Real.exp (-ρ * L) + overshootFactor * (1 + a / ρ) / (2 + a * L)) atTop (𝓝 0)
  simpa only [zero_add] using hExp.add
    (tendsto_const_nhds.div_atTop hDen : Tendsto
      (fun L : ℝ => overshootFactor * (1 + a / ρ) / (2 + a * L)) atTop (𝓝 0))

end BGW.BranchingRandomWalk.CriticalProgenyMoments
