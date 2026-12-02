/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.StableTrees.LadderJumpEstimate

/-! Concrete record paths and numerical specializations of the ladder-jump estimate. -/

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open BGW.Skorokhod BGW.StableTrees
open BGW.Probability (markRate)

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

private theorem zeroRecord_measure (θ : ℝ) : supremumJumpPointMeasure θ DLoc.zero = 0 := by
  have hsup (s : ℝ≥0) : supRunning DLoc.zero s = 0 := by
    apply le_antisymm (supRunning_le _ _ fun _ => le_rfl)
    exact eval_le_supRunning DLoc.zero (u := s) le_rfl
  have hset : recordJumpSet DLoc.zero = ∅ := by
    ext s
    have hleft : Function.leftLim (supRunning DLoc.zero) s = 0 := by
      rw [funext hsup]
      exact continuous_const.continuousWithinAt.leftLim_eq
    simp [recordJumpSet, supremumRecordIncrement, hsup, hleft]
  ext A hA
  rw [supremumJumpPointMeasure_apply _ _ hA]
  have : IsEmpty (recordJumpSet DLoc.zero) := by rw [hset]; infer_instance
  simp only [tsum_empty, Measure.coe_zero, Pi.zero_apply]

example (θ : ℝ) : supremumJumpPointMeasure θ DLoc.zero ({0} ×ˢ univ) = 0 := by
  simp [zeroRecord_measure]

example (θ : ℝ) (t : ℝ≥0) :
    supremumJumpPointMeasure θ DLoc.zero (Ioc 0 t ×ˢ univ) = 0 := by
  simp [zeroRecord_measure]

private theorem theta_example : 1 < (3 / 2 : ℝ) ∧ (3 / 2 : ℝ) < 2 := by norm_num

private theorem split_mass_example : ladderSplitMass (3 / 2) (1 / 2) = 1 / √Real.pi := by
  have h : (2 : ℝ) - 3 / 2 = 1 / 2 := by norm_num
  rw [ladderSplitMass, h, Real.Gamma_one_half_eq]
  norm_num

example : ladderSplitMass (3 / 2) (1 / 2) = 1 / √Real.pi := split_mass_example

example : 0 < ladderSplitMass (3 / 2) (1 / 2) :=
  ladderSplitMass_pos theta_example.2 (by norm_num)

example : markRate (stableLocalLaw (3 / 2) : Measure DLoc)
    (supremumJumpPointMeasure (3 / 2)) (ladderSplitSet (1 / 2)) =
      ENNReal.ofReal (1 / √Real.pi) := by
  rw [markRate_supremumJump_split theta_example (by norm_num), split_mass_example]

example : (stableLocalLaw (3 / 2) : Measure DLoc)
    {f | supremumJumpPointMeasure (3 / 2) f (Ioc 0 1 ×ˢ ladderSplitSet (1 / 2)) = 0} =
      ENNReal.ofReal (Real.exp (-1 / √Real.pi)) := by
  rw [prob_noMark_supremumJump_split theta_example (by norm_num), split_mass_example]
  simp only [NNReal.coe_one, one_mul, neg_div]

example : 0 < Real.exp (-1 / √Real.pi) ∧ Real.exp (-1 / √Real.pi) < 1 := by
  exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (by norm_num) (Real.sqrt_pos.mpr Real.pi_pos))⟩

private theorem tailBound_example : ladderTimeTailBound (3 / 2) 1 16 < 1 := by
  unfold ladderTimeTailBound
  have hpow : (16 : ℝ) ^ (-(1 - 1 / (3 / 2 : ℝ))) < 1 / 2 := by
    calc
      _ < (8 : ℝ) ^ (-(1 - 1 / (3 / 2 : ℝ))) :=
        Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num) (by norm_num)
      _ = 1 / 2 := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          show (3 : ℝ) * -(1 - 1 / (3 / 2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
        norm_num
  have hexp : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, ← inv_eq_one_div]
    exact inv_strictAnti₀ (by norm_num) (by
      simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using
        Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0))
  rw [NNReal.coe_one, one_mul]
  exact (div_lt_one (by linarith)).mpr (by linarith)

example : ladderTimeTailBound (3 / 2) 1 16 < 1 := tailBound_example

example : (stableLocalLaw (3 / 2) : Measure DLoc).real
    {f | 16 < (supLadderTime (3 / 2) 1 f : ℝ)} < 1 :=
  (measure_supLadderTime_gt_le theta_example 1 (by norm_num)).trans_lt tailBound_example

private theorem exponent_example : descentSplitExponent (3 / 2) (1 / 2) = 1 / 8 := by
  norm_num [descentSplitExponent]

example : descentSplitExponent (3 / 2) (1 / 2) = 1 / 8 := exponent_example

example : ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ≥0, 0 < ε → ε ≤ 1 →
    (stableLocalLaw (3 / 2) : Measure DLoc).real
      (localDescentSplitEvent ε ((ε : ℝ) ^ (1 / (3 / 2 : ℝ) + 1 / 2)))ᶜ ≤
        C * (ε : ℝ) ^ (1 / 8 : ℝ) := by
  simpa only [exponent_example] using
    measure_descentSplit_compl_le theta_example (show (0 : ℝ) < 1 / 2 by norm_num)

example : Summable (fun k : ℕ => ((2⁻¹ : ℝ) ^ k) ^ (1 / 8 : ℝ)) := by
  have hbase : (0 : ℝ) ≤ 2⁻¹ := by norm_num
  have he (k : ℕ) : ((2⁻¹ : ℝ) ^ k) ^ (1 / 8 : ℝ) =
      ((2⁻¹ : ℝ) ^ (1 / 8 : ℝ)) ^ k := by
    rw [← Real.rpow_natCast_mul hbase, mul_comm (k : ℝ), Real.rpow_mul_natCast hbase]
  simp_rw [he]
  exact summable_geometric_of_lt_one (Real.rpow_nonneg hbase _)
    (Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num))

example : ∀ᵐ f ∂(stableLocalLaw (3 / 2) : Measure DLoc), ∀ᶠ k : ℕ in atTop,
    f ∈ localDescentSplitEvent ((2⁻¹ : ℝ≥0) ^ k)
      (((((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ)) ^ (1 / (3 / 2 : ℝ) + 1 / 2)) :=
  ae_eventually_dyadic_descentSplit theta_example (by norm_num)

example : ∀ᵐ f ∂(stableLocalLaw (3 / 2) : Measure DLoc), ∀ᶠ k : ℕ in atTop,
    f ∈ localStrictDescentSplitEvent ((2⁻¹ : ℝ≥0) ^ k)
      (((((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ)) ^ (1 / (3 / 2 : ℝ) + 1 / 2)) :=
  ae_eventually_dyadic_strictDescentSplit theta_example (by norm_num)

example : ∀ᵐ f ∂(stableLocalLaw (3 / 2) : Measure DLoc), ∀ᶠ k : ℕ in atTop,
    f ∈ localStrictDescentSplitEvent ((2⁻¹ : ℝ≥0) ^ k)
      (((((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ)) ^ (1 / (3 / 2 : ℝ) + 1 / 2)) := by
  filter_upwards [ae_eventually_dyadic_descentSplit theta_example
    (show (0 : ℝ) < 1 / 8 by norm_num)] with f hf
  filter_upwards [hf, eventually_ge_atTop (1 : ℕ)] with k hk hk1
  let ε : ℝ≥0 := (2⁻¹ : ℝ≥0) ^ k
  have hε : 0 < (ε : ℝ) := by dsimp [ε]; positivity
  have hε' : (ε : ℝ) < 1 := by
    simp only [ε, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat]
    exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hm : (ε : ℝ) ^ (1 / (3 / 2 : ℝ) + 1 / 2) <
      (ε : ℝ) ^ (1 / (3 / 2 : ℝ) + 1 / 8) :=
    Real.rpow_lt_rpow_of_exponent_gt hε hε' (by norm_num)
  obtain ⟨s, hs, hanc, hleft, hright⟩ := (mem_localDescentSplitEvent _ _ _).mp hk
  exact (mem_localStrictDescentSplitEvent _ _ _).mpr
    ⟨s, hs, hanc, hm.trans_le hleft, hm.trans_le hright⟩

example {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ε ^ (1 / (3 / 2 : ℝ) + 1 / 2) < ε ^ (1 / (3 / 2 : ℝ) + 1 / 8) :=
  Real.rpow_lt_rpow_of_exponent_gt hε hε' (by norm_num)

example (θ : ℝ) : BGW.StableTrees.stableLevyMeasure θ (Iic 0) = 0 :=
  stableLevyMeasure_Iic_zero θ
