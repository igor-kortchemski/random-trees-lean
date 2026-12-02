/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.StableTrees.LargeJumpAmplitude

/-! Narrow checks for the public large-jump amplitude API and its boundary cases. -/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Topology
open BGW.Skorokhod BGW.StableTrees BGW.Probability BGW.Probability.Stable

private noncomputable def acceptanceTent : DLoc :=
  extendToDLoc 1 (BGW.Skorokhod.ofContinuous
    ⟨fun t => 1 - |2 * (t : ℝ) - 1|, by fun_prop⟩)

private noncomputable def acceptanceStepAt (a : ℝ≥0) : DLoc :=
  ⟨fun s => if s < a then 0 else 1, by
    constructor
    · intro s
      by_cases h : s < a
      · apply tendsto_const_nhds.congr'
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with u hu
        simp [h, show u < a from hu]
      · apply tendsto_const_nhds.congr'
        filter_upwards [self_mem_nhdsWithin] with u hu
        have hu' : ¬u < a := not_lt_of_ge ((le_of_not_gt h).trans hu.le)
        simp [h, hu']
    · intro s
      by_cases h : s ≤ a
      · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [self_mem_nhdsWithin] with u hu
        simp [(show u < s from hu).trans_le h]
      · refine ⟨1, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (lt_of_not_ge h))] with u hu
        have hu' : ¬u < a := not_lt_of_ge hu.le
        simp [hu']⟩

private noncomputable def acceptanceStep : DLoc :=
  acceptanceStepAt (1 / 2 : ℝ≥0)

private lemma tent_eval (t : ℝ≥0) :
    acceptanceTent.1 t = 1 - |2 * min (t : ℝ) 1 - 1| := rfl

private lemma tent_jump (t : ℝ≥0) : physicalJumpSize acceptanceTent t = 0 := by
  have hc : Continuous acceptanceTent.1 := by
    change Continuous (fun t : ℝ≥0 => 1 - |2 * min (t : ℝ) 1 - 1|)
    fun_prop
  unfold physicalJumpSize
  by_cases ht : t = 0
  · subst t
    rw [leftLim_eq_of_isBot isBot_zero, sub_self]
  · have : NeBot (𝓝[<] t) := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.mpr ht⟩
    rw [leftLim_eq_of_tendsto (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds),
      sub_self]

private lemma tent_count : largeJumpCount acceptanceTent (1 / 4) 1 = 0 := by
  have he : largeJumpTimeSet acceptanceTent (1 / 4) 1 = ∅ := by
    ext s
    simp [tent_jump]
  rw [largeJumpCount, he, Set.ncard_empty]

private lemma tent_mid : acceptanceTent.1 (1 / 2) = 1 := by
  rw [tent_eval]
  norm_num

private lemma tent_amplitude : intervalAmplitude acceptanceTent.1 0 1 = 1 := by
  have hzero : acceptanceTent.1 0 = 0 := by rw [tent_eval]; norm_num
  apply le_antisymm
  · unfold intervalAmplitude
    apply Metric.diam_le_of_forall_dist_le zero_le_one
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    have hval {r : ℝ≥0} (hr : r ∈ Ico (0 : ℝ≥0) 1) :
        0 ≤ acceptanceTent.1 r ∧ acceptanceTent.1 r ≤ 1 := by
      have hr₀ : 0 ≤ (r : ℝ) := NNReal.coe_nonneg r
      have hr₁ : (r : ℝ) ≤ 1 := by exact_mod_cast hr.2.le
      rw [tent_eval, min_eq_left hr₁]
      rw [sub_nonneg, abs_le, sub_le_self_iff]
      exact ⟨⟨by linarith, by linarith⟩, abs_nonneg _⟩
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [(hval hs).1, (hval hs).2, (hval ht).1, (hval ht).2]
  · have h := abs_sub_le_intervalAmplitude acceptanceTent
      (s := 1 / 2) (t := 0) (a := 0) (b := 1) (by norm_num [mem_Ico]) (by norm_num)
    rw [tent_mid, hzero, sub_zero, abs_one] at h
    exact h

private lemma tent_block : largeJumpBlockAmplitude acceptanceTent (1 / 4) 1 0 = 1 := by
  have hlast : (0 : Fin (largeJumpCount acceptanceTent (1 / 4) 1 + 1)) = Fin.last _ :=
    Fin.ext tent_count.symm
  rw [hlast, largeJumpBlockAmplitude_last (by norm_num : (0 : ℝ) < 1 / 4)]
  have hi : (Fin.last (largeJumpCount acceptanceTent (1 / 4) 1)).castSucc =
      (0 : Fin (largeJumpCount acceptanceTent (1 / 4) 1 + 2)) :=
    Fin.ext tent_count
  rw [hi, largeJumpPartition_zero, tent_amplitude]

private lemma step_jump {a : ℝ≥0} (ha : 0 < a) (s : ℝ≥0) :
    physicalJumpSize (acceptanceStepAt a) s = if s = a then 1 else 0 := by
  unfold physicalJumpSize
  by_cases hs₀ : s = 0
  · subst s
    simp [leftLim_eq_of_isBot isBot_zero, ha.ne]
  have : NeBot (𝓝[<] s) := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.mpr hs₀⟩
  have heval (t : ℝ≥0) : (acceptanceStepAt a).1 t = if t < a then 0 else 1 := rfl
  rcases lt_trichotomy s a with h | rfl | h
  · have hl : Function.leftLim (acceptanceStepAt a).1 s = 0 := by
      apply leftLim_eq_of_tendsto
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp [heval, (show t < s from ht).trans h]
    simp [heval, h, h.ne, hl]
  · have hl : Function.leftLim (acceptanceStepAt s).1 s = 0 := by
      apply leftLim_eq_of_tendsto
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp [heval, show t < s from ht]
    simp [heval, hl]
  · have hl : Function.leftLim (acceptanceStepAt a).1 s = 1 := by
      apply leftLim_eq_of_tendsto
      apply tendsto_const_nhds.congr'
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with t ht
      rw [heval, ite_eq_right (not_lt_of_ge (show a < t from ht).le)]
    simp [heval, not_lt_of_ge h.le, h.ne', hl]

private lemma step_timeSet {a : ℝ≥0} (ha : 0 < a) (ha₁ : a ≤ 1) :
    largeJumpTimeSet (acceptanceStepAt a) (1 / 4) 1 = {a} := by
  ext s
  by_cases hs : s = a
  · subst s
    norm_num [ha, ha₁, step_jump ha]
  · simp [hs, step_jump ha]

private lemma step_count {a : ℝ≥0} (ha : 0 < a) (ha₁ : a ≤ 1) :
    largeJumpCount (acceptanceStepAt a) (1 / 4) 1 = 1 := by
  rw [largeJumpCount, step_timeSet ha ha₁, Set.ncard_singleton]

private lemma step_first {a : ℝ≥0} (ha : 0 < a) :
    largeJumpTime (acceptanceStepAt a) (1 / 4) 1 = (a : ℝ≥0∞) := by
  rw [largeJumpTime_succ, largeJumpTime_zero]
  unfold nextLargeJumpTime
  have he : {s : ℝ≥0 | (0 : ℝ≥0∞) < (s : ℝ≥0∞) ∧
        (1 / 4 : ℝ) < physicalJumpSize (acceptanceStepAt a) s} = {a} := by
    ext s
    by_cases hs : s = a
    · subst s
      norm_num [ha, step_jump ha]
    · simp [hs, step_jump ha]
  rw [he]
  simp

private lemma step_interior {a : ℝ≥0} (ha : 0 < a) (ha₁ : a ≤ 1) :
    largeJumpPartition (acceptanceStepAt a) (1 / 4) 1 1 = a := by
  let N := largeJumpCount (acceptanceStepAt a) (1 / 4) 1
  let i : Fin N := ⟨0, by simp [N, step_count ha ha₁]⟩
  have hi : i.castSucc.succ = (1 : Fin (N + 2)) := by
    apply Fin.ext
    simp [i]
  have h := largeJumpPartition_interior_eq (by norm_num : (0 : ℝ) < 1 / 4)
    (acceptanceStepAt a) 1 i
  rw [hi, show (i : ℕ) + 1 = 1 from rfl, step_first ha] at h
  exact ENNReal.coe_injective h

private lemma step_amplitude_const (a x y : ℝ≥0) (c : ℝ)
    (h : ∀ t ∈ Ico x y, (acceptanceStepAt a).1 t = c) :
    intervalAmplitude (acceptanceStepAt a).1 x y = 0 := by
  apply le_antisymm _ (intervalAmplitude_nonneg _ _ _)
  unfold intervalAmplitude
  apply Metric.diam_le_of_forall_dist_le le_rfl
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  rw [h s hs, h t ht, dist_self]

private lemma step_initial_block {a : ℝ≥0} (ha : 0 < a) (ha₁ : a ≤ 1) :
    largeJumpBlockAmplitude (acceptanceStepAt a) (1 / 4) 1 0 = 0 := by
  unfold largeJumpBlockAmplitude
  rw [show (0 : Fin (largeJumpCount (acceptanceStepAt a) (1 / 4) 1 + 1)).castSucc = 0
      from Fin.ext rfl, largeJumpPartition_zero,
    show (0 : Fin (largeJumpCount (acceptanceStepAt a) (1 / 4) 1 + 1)).succ = 1
      from Fin.ext (by simp), step_interior ha ha₁]
  exact step_amplitude_const a 0 a 0 fun t ht => ite_eq_left ht.2

private lemma step_terminal_block {a : ℝ≥0} (ha : 0 < a) (ha₁ : a ≤ 1) :
    largeJumpBlockAmplitude (acceptanceStepAt a) (1 / 4) 1 (Fin.last _) = 0 := by
  rw [largeJumpBlockAmplitude_last (by norm_num : (0 : ℝ) < 1 / 4)]
  rw [show (Fin.last (largeJumpCount (acceptanceStepAt a) (1 / 4) 1)).castSucc = 1
      from Fin.ext (by simpa only [Fin.val_last, Fin.val_castSucc, Fin.val_one] using
        (step_count ha ha₁)), step_interior ha ha₁]
  exact step_amplitude_const a a 1 1 fun t ht => ite_eq_right (not_lt_of_ge ht.1)

example :
    acceptanceTent.1 (1 / 2 : ℝ≥0) = 1 ∧
      largeJumpCount acceptanceTent (1 / 4) 1 = 0 ∧
      largeJumpBlockAmplitude acceptanceTent (1 / 4) 1 0 = 1 ∧
      largeJumpPartition acceptanceTent (1 / 4) 1 0 = 0 ∧
      largeJumpPartition acceptanceTent (1 / 4) 1
        (Fin.last (largeJumpCount acceptanceTent (1 / 4) 1 + 1)) = 1 := by
  exact ⟨tent_mid, tent_count, tent_block, largeJumpPartition_zero _ _ _,
    largeJumpPartition_last _ _ _ (largeJumpTimeSet_finite (by norm_num) _ _)⟩

example :
    largeJumpCount acceptanceStep (1 / 4) 1 = 1 ∧
      largeJumpBlockAmplitude acceptanceStep (1 / 4) 1 0 = 0 ∧
      largeJumpBlockAmplitude acceptanceStep (1 / 4) 1 1 = 0 ∧
      largeJumpPartition acceptanceStep (1 / 4) 1 0 = 0 ∧
      largeJumpPartition acceptanceStep (1 / 4) 1 1 = 1 / 2 ∧
      largeJumpPartition acceptanceStep (1 / 4) 1
        (Fin.last (largeJumpCount acceptanceStep (1 / 4) 1 + 1)) = 1 := by
  have ha : (0 : ℝ≥0) < 1 / 2 := by norm_num
  have ha₁ : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
  have hlast : (1 : Fin (largeJumpCount acceptanceStep (1 / 4) 1 + 1)) = Fin.last _ := by
    apply Fin.ext
    change 1 % (largeJumpCount (acceptanceStepAt (1 / 2)) (1 / 4) 1 + 1) =
      largeJumpCount (acceptanceStepAt (1 / 2)) (1 / 4) 1
    rw [step_count ha ha₁]
  exact ⟨step_count ha ha₁, step_initial_block ha ha₁,
    by rw [hlast]; exact step_terminal_block ha ha₁, largeJumpPartition_zero _ _ _,
    step_interior ha ha₁,
    largeJumpPartition_last _ _ _ (largeJumpTimeSet_finite (by norm_num) _ _)⟩

example :
    largeJumpCount acceptanceStep 1 1 = 0 ∧
      largeJumpCount (acceptanceStepAt 1) (1 / 4) 1 = 1 ∧
      largeJumpPartition (acceptanceStepAt 1) (1 / 4) 1 0 = 0 ∧
      largeJumpPartition (acceptanceStepAt 1) (1 / 4) 1 1 = 1 ∧
      largeJumpPartition (acceptanceStepAt 1) (1 / 4) 1
        (Fin.last (largeJumpCount (acceptanceStepAt 1) (1 / 4) 1 + 1)) = 1 ∧
      largeJumpBlockAmplitude (acceptanceStepAt 1) (1 / 4) 1 (Fin.last _) = 0 := by
  have he : largeJumpTimeSet acceptanceStep 1 1 = ∅ := by
    ext s
    rw [mem_largeJumpTimeSet, acceptanceStep, step_jump (by norm_num : (0 : ℝ≥0) < 1 / 2)]
    split_ifs <;> simp
  exact ⟨by rw [largeJumpCount, he, Set.ncard_empty], step_count zero_lt_one le_rfl,
    largeJumpPartition_zero _ _ _, step_interior zero_lt_one le_rfl,
    largeJumpPartition_last _ _ _ (largeJumpTimeSet_finite (by norm_num) _ _),
    step_terminal_block zero_lt_one le_rfl⟩

example :
    (1 / 8 : ℝ) ^ (1 / (3 / 2 : ℝ)) = 1 / 4 ∧
      (1 / 8 : ℝ) ^ (1 / (3 / 2 : ℝ) - 1 / 3) = 1 / 2 ∧
      largeJumpRawGood acceptanceTent (3 / 2 : ℝ) (1 / 8) (1 / 3) ∧
      largeJumpTime acceptanceTent ((1 / 8 : ℝ) ^ (1 / (3 / 2 : ℝ)))
          (largeJumpCount acceptanceTent ((1 / 8 : ℝ) ^ (1 / (3 / 2 : ℝ))) 1 + 1) = ⊤ ∧
      ¬ largeJumpPartitionGood acceptanceTent (3 / 2 : ℝ) (1 / 8) (1 / 3) := by
  have hthird : (1 / 8 : ℝ) ^ (1 / 3 : ℝ) = 1 / 2 := by
    rw [show (1 / 8 : ℝ) = (1 / 2) ^ (3 : ℕ) by norm_num]
    simpa only [show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num] using
      Real.pow_rpow_inv_natCast (x := (1 / 2 : ℝ)) (n := 3) (by norm_num) (by decide)
  have hscale : (1 / 8 : ℝ) ^ (1 / (3 / 2 : ℝ)) = 1 / 4 := by
    rw [show (1 / (3 / 2 : ℝ)) = (1 / 3) * 2 by norm_num, Real.rpow_mul (by norm_num),
      hthird, Real.rpow_two]
    norm_num
  have hb : (1 / 8 : ℝ) ^ (1 / (3 / 2 : ℝ) - 1 / 3) = 1 / 2 := by
    rw [show (1 / (3 / 2 : ℝ) - 1 / 3) = 1 / 3 by norm_num, hthird]
  have htime : largeJumpTime acceptanceTent (1 / 4) 1 = ⊤ := by
    rw [largeJumpTime_succ, nextLargeJumpTime_eq_top_iff]
    exact fun s _ => by rw [tent_jump]; norm_num
  refine ⟨hscale, hb, ?_, by rw [hscale, tent_count, htime], ?_⟩
  · unfold largeJumpRawGood
    rw [hscale, tent_count, hb]
    refine ⟨?_, fun n hn => ?_⟩
    · simp only [Nat.cast_zero]
      exact Real.rpow_nonneg (by norm_num) _
    · obtain rfl := Nat.eq_zero_of_le_zero hn
      unfold largeJumpAmplitude
      rw [htime, largeJumpTime_zero, ENNReal.toNNReal_top, ENNReal.toNNReal_zero,
        intervalAmplitude_of_le _ le_rfl]
      norm_num
  · unfold largeJumpPartitionGood
    rw [hscale, hb]
    intro h
    have h₀ := h.2 0
    rw [tent_block] at h₀
    norm_num at h₀

example (ε : ℝ) :
    largeJumpRate (3 / 2 : ℝ) ε = 1 / (2 * Real.sqrt Real.pi * ε) :=
  largeJumpRate_three_halves ε

example {ε : ℝ} (hε : 0 < ε) :
    (stableLocalLaw (3 / 2 : ℝ) : Measure DLoc).map
        (fun f => largeJumpCount f (ε ^ (1 / (3 / 2 : ℝ))) 1) =
      poissonMeasure (Real.toNNReal (1 / (2 * Real.sqrt Real.pi * ε))) := by
  simpa [largeJumpRate_three_halves] using
    (largeJumpCount_poisson (θ := 3 / 2) (by norm_num) hε 1)

example {θ u : ℝ} (hθ : 1 < θ ∧ θ < 2) (hu : 0 < u) :
    ∃ lam : ℝ, 0 < lam ∧
      Integrable (fun f => Real.exp (lam * largeJumpAmplitude f u 0))
        (stableLocalLaw θ : Measure DLoc) :=
  exists_largeJumpAmplitude_expMoment hθ hu

example {θ u : ℝ} (hθ : 1 < θ ∧ θ < 2) (hu : 0 < u) :
    iIndepFun (fun (n : ℕ) (f : DLoc) => largeJumpAmplitude f u n)
      (stableLocalLaw θ : Measure DLoc) :=
  (largeJumpAmplitude_iid hθ hu).1

example {θ u : ℝ} (hθ : 1 < θ ∧ θ < 2) (hu : 0 < u) (n : ℕ) :
    (stableLocalLaw θ : Measure DLoc).map (fun f => largeJumpAmplitude f u n) =
      (stableLocalLaw θ : Measure DLoc).map (fun f => largeJumpAmplitude f u 0) :=
  (largeJumpAmplitude_iid hθ hu).2 n

example {θ ε η : ℝ} (hθ : 1 < θ ∧ θ < 2) (hε : 0 < ε) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc),
      largeJumpRawGood f θ ε η → largeJumpPartitionGood f θ ε η :=
  ae_largeJumpPartitionGood_of_rawGood hθ hε

example {θ η : ℝ} (hθ : 1 < θ ∧ θ < 2) (hη : 0 < η ∧ η < 1 / θ) :
    Tendsto
      (fun ε : ℝ => (stableLocalLaw θ : Measure DLoc).real
        {f | largeJumpRawGood f θ ε η})
      (𝓝[>] 0) (𝓝 1) :=
  tendsto_largeJumpRawGood_stableLocalLaw hθ hη

example {θ η : ℝ} (hθ : 1 < θ ∧ θ < 2) (hη : 0 < η ∧ η < 1 / θ) :
    Tendsto
      (fun ε : ℝ => (stableLocalLaw θ : Measure DLoc).real
        {f | largeJumpPartitionGood f θ ε η})
      (𝓝[>] 0) (𝓝 1) :=
  tendsto_largeJumpPartition_good_stableLocalLaw hθ hη

example {θ η : ℝ} (hθ : 1 < θ ∧ θ < 2) (hη : 0 < η ∧ η < 1 / θ) :
    Summable (fun n : ℕ => (stableLocalLaw θ : Measure DLoc).real
      {f | ¬ largeJumpPartitionGood f θ ((2 : ℝ) ^ (-(n : ℝ))) η}) :=
  summable_largeJumpPartition_bad_stableLocalLaw hθ hη

example {p : ℝ} (hp : 0 < p) (hp1 : p < 1) : 0 < -(Real.log p) / 2 := by
  have := Real.log_neg hp hp1
  linarith

example :
    largeJumpTime acceptanceStep (1 / 4) 1 = 1 / 2 ∧
      largeJumpTime acceptanceStep (1 / 4) 2 = ⊤ := by
  have ha : (0 : ℝ≥0) < 1 / 2 := by norm_num
  have h₁ := step_first ha
  refine ⟨by simpa [acceptanceStep] using h₁, ?_⟩
  rw [largeJumpTime_succ, nextLargeJumpTime_eq_top_iff]
  intro s hs
  rw [acceptanceStep, h₁] at hs
  have hne := (ENNReal.coe_lt_coe.mp hs).ne'
  rw [acceptanceStep, step_jump ha, ite_eq_right hne]
  norm_num

example (f : ℝ≥0 → ℝ) (a b : ℝ≥0) (h : b ≤ a) : intervalAmplitude f a b = 0 :=
  intervalAmplitude_of_le f h
