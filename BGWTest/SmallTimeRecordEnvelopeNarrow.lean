/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.StableTrees.SmallTimeRecordEnvelope

/-! Numerical and degenerate checks for small-time records and envelopes. -/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal
open BGW.Skorokhod BGW.StableTrees

private noncomputable def singleRecordValue (t : ℝ≥0) : ℝ :=
  if t < 1 then -(t : ℝ) / 2 else 1 / 2

private theorem singleRecordValue_tendsto_left (s : ℝ≥0) (hs : s ≤ 1) :
    Tendsto singleRecordValue (𝓝[<] s) (𝓝 (-(s : ℝ) / 2)) := by
  apply ((NNReal.continuous_coe.neg.div_const 2).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact ite_eq_left (hu.trans_le hs) |>.symm

/-- One signed jump of size one and one strict record of height one half. -/
private noncomputable def singleRecord : DLoc :=
  ⟨singleRecordValue, fun s => by
    by_cases hs : s < 1
    · change Tendsto singleRecordValue (𝓝[>] s) (𝓝 (singleRecordValue s))
      rw [show singleRecordValue s = -(s : ℝ) / 2 from ite_eq_left hs]
      apply ((NNReal.continuous_coe.neg.div_const 2).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).congr'
      filter_upwards [(eventually_lt_nhds hs).filter_mono nhdsWithin_le_nhds] with u hu
      exact (ite_eq_left hu).symm
    · change Tendsto singleRecordValue (𝓝[>] s) (𝓝 (singleRecordValue s))
      rw [singleRecordValue, ite_eq_right hs]
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact (ite_eq_right (not_lt_of_ge ((le_of_not_gt hs).trans hu.le))).symm,
    fun s => by
      by_cases hs : s ≤ 1
      · exact ⟨_, singleRecordValue_tendsto_left s hs⟩
      · refine ⟨(1 / 2 : ℝ), tendsto_const_nhds.congr' ?_⟩
        filter_upwards [(eventually_gt_nhds (lt_of_not_ge hs)).filter_mono
          nhdsWithin_le_nhds] with u hu
        exact (ite_eq_right (not_lt_of_ge hu.le)).symm⟩

private theorem singleRecord_sup (s : ℝ≥0) :
    supRunning singleRecord s = if s < 1 then 0 else 1 / 2 := by
  apply le_antisymm
  · apply supRunning_le
    rintro ⟨u, hu⟩
    change singleRecordValue u ≤ _
    by_cases hs : s < 1
    · rw [ite_eq_left hs, singleRecordValue, ite_eq_left ((show u ≤ s from hu).trans_lt hs)]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr u.2) (by norm_num)
    · rw [ite_eq_right hs, singleRecordValue]
      split_ifs
      · exact (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr u.2) (by norm_num)).trans
          (by norm_num)
      · exact le_rfl
  · split_ifs with hs
    · have h := eval_le_supRunning singleRecord (u := 0) (t := s) zero_le
      change singleRecordValue 0 ≤ _ at h
      norm_num [singleRecordValue] at h
      exact h
    · have h := eval_le_supRunning singleRecord (u := 1) (t := s) (le_of_not_gt hs)
      change singleRecordValue 1 ≤ _ at h
      norm_num [singleRecordValue] at h ⊢
      exact h

private theorem singleRecord_sup_left (s : ℝ≥0) :
    Function.leftLim (supRunning singleRecord) s = if s ≤ 1 then 0 else 1 / 2 := by
  by_cases hs0 : s = 0
  · subst s
    simp [leftLim_eq_of_isBot isBot_zero, singleRecord_sup]
  · let _ : (𝓝[<] s).NeBot :=
      nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.mpr hs0⟩
    apply leftLim_eq_of_tendsto
    by_cases hs : s ≤ 1
    · rw [ite_eq_left hs]
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with u hu
      rw [singleRecord_sup, ite_eq_left ((show u < s from hu).trans_le hs)]
    · rw [ite_eq_right hs]
      apply tendsto_const_nhds.congr'
      filter_upwards [(eventually_gt_nhds (lt_of_not_ge hs)).filter_mono
        nhdsWithin_le_nhds] with u hu
      rw [singleRecord_sup, ite_eq_right (not_lt_of_ge hu.le)]

private theorem singleRecord_set : recordJumpSet singleRecord = {1} := by
  ext s
  change 0 < supremumRecordIncrement singleRecord s ↔ s = 1
  rw [supremumRecordIncrement, singleRecord_sup, singleRecord_sup_left]
  rcases lt_trichotomy s 1 with hs | rfl | hs
  · simp [ite_eq_left hs, ite_eq_left hs.le, ne_of_lt hs]
  · norm_num
  · simp [ite_eq_right (not_lt_of_ge hs.le), ite_eq_right (not_le_of_gt hs), ne_of_gt hs]

private theorem singleRecord_jump : supremumJumpSize singleRecord 1 = 1 := by
  have hleft : Function.leftLim singleRecord.1 1 = -(1 : ℝ) / 2 := by
    let _ : (𝓝[<] (1 : ℝ≥0)).NeBot :=
      nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
    exact leftLim_eq_of_tendsto (singleRecordValue_tendsto_left 1 le_rfl)
  rw [supremumJumpSize, hleft]
  change singleRecordValue 1 - -(1 : ℝ) / 2 = 1
  norm_num [singleRecordValue]

private theorem singleRecord_increment : supremumRecordIncrement singleRecord 1 = 1 / 2 := by
  norm_num [supremumRecordIncrement, singleRecord_sup, singleRecord_sup_left]

private theorem singleRecord_mark : supremumJumpMark singleRecord 1 = (1, 1 / 2) := by
  have hs : (1 : ℝ≥0) ∈ recordJumpSet singleRecord := by simp [singleRecord_set]
  rw [supremumJumpMark, ite_eq_left hs, singleRecord_jump, singleRecord_increment, div_one]

private theorem singleRecord_occupation {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) :
    supOccupation δ singleRecord 1 = 2 := by
  have he : {s : ℝ | 0 ≤ s ∧ s ≤ ((1 : ℝ≥0) : ℝ) ∧
      supReflected singleRecord s.toNNReal < δ} = Ico 0 (2 * δ) ∪ {1} := by
    ext s
    simp only [mem_ofPred_eq, mem_union, mem_Ico, mem_singleton_iff, NNReal.coe_one]
    by_cases hs0 : 0 ≤ s
    · have hcast := Real.coe_toNNReal _ hs0
      have heq : s.toNNReal < (1 : ℝ≥0) ↔ s < 1 := by
        change (s.toNNReal : ℝ) < ((1 : ℝ≥0) : ℝ) ↔ _
        rw [hcast, NNReal.coe_one]
      simp only [supReflected, singleRecord_sup, hs0, true_and]
      change (s ≤ 1 ∧ (if s.toNNReal < 1 then 0 else 1 / 2) -
        singleRecordValue s.toNNReal < δ) ↔ s < 2 * δ ∨ s = 1
      rw [singleRecordValue, hcast]
      simp only [heq]
      by_cases hs : s < 1
      · simp only [hs, ite_true, hs.le, true_and, hs.ne, or_false]
        constructor <;> intro h <;> linarith
      · simp only [hs, ite_false, sub_self, hδ, and_true]
        constructor <;> intro h
        · exact Or.inr (le_antisymm h (le_of_not_gt hs))
        · rcases h with h | rfl
          · exfalso
            linarith [le_of_not_gt hs]
          · exact le_rfl
    · have hn : s ≠ 1 := by intro h; exact hs0 (h ▸ zero_le_one)
      simp [hs0, hn]
  have hv : volume (Ico 0 (2 * δ) ∪ {1}) = volume (Ico 0 (2 * δ)) := by
    apply le_antisymm _ (measure_mono subset_union_left)
    simpa only [measure_singleton, add_zero] using
      (measure_union_le (μ := (volume : Measure ℝ)) (Ico 0 (2 * δ)) {1})
  rw [supOccupation, he, hv, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal (by positivity)]
  field_simp [hδ.ne']

private theorem singleRecord_clock :
    supLocalTime (3 / 2) singleRecord 1 = 2 := by
  have hθ : 1 < (3 / 2 : ℝ) ∧ (3 / 2 : ℝ) ≤ 2 := by norm_num
  have hcut := (isSupOccupationSeq_supEps hθ).2.2.1
  have he : (fun k => supOccupation (supEps (3 / 2) k) singleRecord 1) =ᶠ[atTop]
      fun _ => (2 : ℝ) := by
    filter_upwards [hcut.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with k hk
    exact singleRecord_occupation (supEps_pos _ _) hk
  exact (tendsto_const_nhds.congr' he.symm).limsup_eq

example : supremumJumpMark singleRecord 1 = (1, 1 / 2) := singleRecord_mark

private theorem singleRecord_measure :
    supremumJumpPointMeasure (3 / 2) singleRecord = Measure.dirac (2, (1, 1 / 2)) := by
  ext A hA
  rw [supremumJumpPointMeasure_apply _ _ hA, Measure.dirac_apply' _ hA]
  let s : recordJumpSet singleRecord := ⟨1, by simp [singleRecord_set]⟩
  rw [tsum_eq_single s]
  · simp [s, singleRecord_clock, singleRecord_mark]
  · intro r hr
    exact (hr (Subtype.ext (by simpa [singleRecord_set] using r.2))).elim

private theorem split_example_mark : ((1, 1 / 2) : ℝ × ℝ) ∈ ladderSplitSet (1 / 2) := by
  norm_num [ladderSplitSet]

example : supremumJumpPointMeasure (3 / 2) singleRecord
    (Ioc 0 2 ×ˢ ladderSplitSet (1 / 2)) = 1 := by
  rw [singleRecord_measure, Measure.dirac_apply' _
    (measurableSet_Ioc.prod (measurableSet_ladderSplitSet _))]
  have hm : ((2, (1, 1 / 2)) : ℝ≥0 × (ℝ × ℝ)) ∈ Ioc 0 2 ×ˢ ladderSplitSet (1 / 2) :=
    ⟨by norm_num [mem_Ioc], split_example_mark⟩
  exact indicator_of_mem hm _

example (t : ℝ≥0) : supremumJumpPointMeasure (3 / 2) singleRecord
    (Ioc 2 t ×ˢ ladderSplitSet (1 / 2)) = 0 := by
  rw [singleRecord_measure, Measure.dirac_apply' _
    (measurableSet_Ioc.prod (measurableSet_ladderSplitSet _))]
  exact indicator_of_notMem (fun h => (lt_irrefl _ h.1.1)) _



example : singleRecord ∈ ladderStrictTimeSplitEvent 1 (1 / 4) := by
  refine ⟨1, le_rfl, ?_, ?_, ?_⟩
  · rw [singleRecord_increment]
    norm_num
  · rw [singleRecord_increment]
    norm_num
  · rw [singleRecord_jump, singleRecord_increment]
    norm_num

example : singleRecord ∉ ladderStrictTimeSplitEvent 1 (1 / 2) := by
  rintro ⟨s, hs, hpos, hleft, hright⟩
  have hrec : s ∈ recordJumpSet singleRecord := hpos
  rw [singleRecord_set] at hrec
  have hs1 : s = 1 := hrec
  subst s
  rw [singleRecord_increment] at hleft
  norm_num at hleft

private theorem zero_supRunning (t : ℝ≥0) : supRunning DLoc.zero t = 0 := by
  apply le_antisymm (supRunning_le _ _ fun _ => le_rfl)
  exact eval_le_supRunning DLoc.zero (u := t) le_rfl

private theorem zero_leftLim_supRunning (t : ℝ≥0) :
    Function.leftLim (supRunning DLoc.zero) t = 0 := by
  rw [funext zero_supRunning]
  exact continuous_const.continuousWithinAt.leftLim_eq

example (T : ℝ≥0) (a : ℝ) : DLoc.zero ∉ ladderTimeSplitEvent T a := by
  rintro ⟨s, hs, hpos, ha, hb⟩
  simp [supremumRecordIncrement, zero_supRunning, zero_leftLim_supRunning] at hpos

example (T : ℝ≥0) (a : ℝ) : DLoc.zero ∉ ladderStrictTimeSplitEvent T a := by
  rintro ⟨s, hs, hpos, ha, hb⟩
  simp [supremumRecordIncrement, zero_supRunning, zero_leftLim_supRunning] at hpos

private theorem theta_example' : 1 < (3 / 2 : ℝ) ∧ (3 / 2 : ℝ) < 2 := by norm_num

private theorem exponent_example' : descentSplitExponent (3 / 2) (1 / 2) = 1 / 8 := by
  norm_num [descentSplitExponent]

example : ∃ C : ℝ, 0 < C ∧
    (stableLocalLaw (3 / 2) : Measure DLoc).real
      (ladderTimeSplitEvent (2⁻¹ : ℝ≥0)
        (((2⁻¹ : ℝ≥0) : ℝ) ^ (1 / (3 / 2 : ℝ) + 1 / 2)))ᶜ ≤
        C * (((2⁻¹ : ℝ≥0) : ℝ) ^ (1 / 8 : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := measure_ladderSplit_compl_le theta_example'
    (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨C, hC, ?_⟩
  simpa only [exponent_example'] using
    (hbound (2⁻¹ : ℝ≥0) (by norm_num) (by norm_num))

example : ∀ᵐ f ∂(stableLocalLaw (3 / 2) : Measure DLoc), ∃ k : ℕ,
    f ∈ ladderTimeSplitEvent ((2⁻¹ : ℝ≥0) ^ k)
      (((((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ)) ^ (1 / (3 / 2 : ℝ) + 1 / 2)) := by
  filter_upwards [ae_eventually_dyadic_ladderSplit (η := 1 / 2) theta_example' (by norm_num)]
    with f hf
  exact hf.exists

example : (1 / (3 / 2 : ℝ) + 1 / 2) = 7 / 6 := by norm_num

example : ∀ᵐ f ∂(stableLocalLaw (3 / 2) : Measure DLoc), ∃ k : ℕ,
    f ∈ ladderStrictTimeSplitEvent ((2⁻¹ : ℝ≥0) ^ k)
      (((((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ)) ^ (7 / 6 : ℝ)) := by
  have h := ae_eventually_dyadic_strictRecordSplit (η := 1 / 2) theta_example' (by norm_num)
  have he : 1 / (3 / 2 : ℝ) + 1 / 2 = 7 / 6 := by norm_num
  rw [he] at h
  filter_upwards [h] with f hf
  exact hf.exists

example : (((2⁻¹ : ℝ≥0) : ℝ) ^ (1 / (3 / 2 : ℝ) + 1 / 2)) <
    (((2⁻¹ : ℝ≥0) : ℝ) ^ (1 / (3 / 2 : ℝ) + 1 / 4)) := by
  apply Real.rpow_lt_rpow_of_exponent_gt <;> norm_num

example : ∀ᵐ f ∂(stableLocalLaw (3 / 2) : Measure DLoc), ∀ᶠ k : ℕ in atTop,
    f ∈ ladderStrictTimeSplitEvent ((2⁻¹ : ℝ≥0) ^ k)
      (((((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ)) ^ (1 / (3 / 2 : ℝ) + 1 / 2)) := by
  filter_upwards [ae_eventually_dyadic_ladderSplit theta_example'
    (show (0 : ℝ) < 1 / 4 by norm_num)] with f hf
  filter_upwards [hf, eventually_ge_atTop (1 : ℕ)] with k hk hk1
  let ε : ℝ≥0 := (2⁻¹ : ℝ≥0) ^ k
  have hε : 0 < (ε : ℝ) := by dsimp [ε]; positivity
  have hε' : (ε : ℝ) < 1 := by
    simp only [ε, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat]
    exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hm : (ε : ℝ) ^ (1 / (3 / 2 : ℝ) + 1 / 2) <
      (ε : ℝ) ^ (1 / (3 / 2 : ℝ) + 1 / 4) :=
    Real.rpow_lt_rpow_of_exponent_gt hε hε' (by norm_num)
  obtain ⟨s, hs, hpos, hleft, hright⟩ := hk
  exact ⟨s, hs, hpos, hm.trans_le hleft, hm.trans_le hright⟩

example : ∀ᵐ f ∂(stableLocalLaw (3 / 2) : Measure DLoc), ∃ ε : ℝ≥0, 0 < ε ∧
    supRunning f (ε / 2) ≤
      (2 : ℝ) ^ (1 / 2 : ℝ) * ((ε / 2 : ℝ≥0) : ℝ) ^ (1 / 2 : ℝ) := by
  filter_upwards [ae_smallTime_supRunning_le_rpow (θ := 3 / 2) (κ := 1 / 2)
    (by norm_num) (by norm_num)] with f hf
  obtain ⟨ε, hε, hbound⟩ := hf
  refine ⟨ε, hε, hbound (ε / 2) (by positivity) ?_⟩
  rw [div_le_iff₀ (by norm_num : (0 : ℝ≥0) < 2)]
  exact le_mul_of_one_le_right hε.le (by norm_num)

example (κ : ℝ) (t : ℝ≥0) :
    supRunning DLoc.zero t ≤ (2 : ℝ) ^ κ * (t : ℝ) ^ κ := by
  rw [zero_supRunning]
  positivity
