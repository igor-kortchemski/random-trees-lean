/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Looptrees.ParameterTwoRecordPrefix
import BGW.Probability.IndependentPartialSums

/-!
# Narrow consumer for chronological record-prefix scores

These examples check deterministic score evaluations, moment interfaces, and the maximal-inequality
and limiting-theorem call shapes through the public API.
-/

namespace BGWTest.RecordPrefixScoresNarrow

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
open BGW.Skorokhod BGW.StableTrees BGW.Looptrees BGW.Looptrees.LooptreeBrownianLimit

/-- The split scores are genuinely positive and negative. -/
private theorem centeredRecordMark_two_fixtures :
    centeredRecordMark 2 (1 / 4) = 1 / 4 ∧
      centeredRecordMark 2 (3 / 4) = -1 / 4 := by
  constructor <;> norm_num [centeredRecordMark]

/-- One upward jump of size `1/8` at chronological time `1/4`, before `T = 1/2`. -/
private noncomputable def chronologicalJumpPath : D ((1 / 2 : ℝ≥0) : ℝ) ℝ :=
  ⟨fun t => if (1 / 4 : ℝ) ≤ (t : ℝ) then 1 / 8 else 0, by
    let a : Icc (0 : ℝ) ((1 / 2 : ℝ≥0) : ℝ) :=
      ⟨1 / 4, by norm_num, by norm_num⟩
    change IsCadlag (fun t => if a ≤ t then (1 / 8 : ℝ) else 0)
    constructor
    · intro t
      by_cases ht : a ≤ t
      · apply tendsto_const_nhds.congr'
        filter_upwards [self_mem_nhdsWithin] with v hv
        have htv : t < v := hv
        simp only [ite_eq_left ht, ite_eq_left (ht.trans htv.le)]
      · apply tendsto_const_nhds.congr'
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_of_not_ge ht))]
          with v hv
        have hv' : v < a := hv
        simp only [ite_eq_right ht, ite_eq_right hv'.not_ge]
    · intro t
      by_cases ht : t ≤ a
      · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [self_mem_nhdsWithin] with v hv
        have hvt : v < t := hv
        exact (ite_eq_right (hvt.trans_le ht).not_ge).symm
      · refine ⟨1 / 8, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (lt_of_not_ge ht))]
          with v hv
        have hav : a < v := hv
        exact (ite_eq_left hav.le).symm⟩

/-- A cutoff after the jump sees the full score `-1/16`. -/
private theorem chronologicalJumpPath_score :
    recordPrefixScore (1 / 2) chronologicalJumpPath (3 / 8) = -1 / 16 := by
  classical
  let F := horizonExtension (1 / 2) chronologicalJumpPath
  let a : ℝ≥0 := 1 / 4
  have ha : 0 < a := by norm_num [a]
  have hval (s : ℝ≥0) : F.1 s = if a ≤ s then (1 / 8 : ℝ) else 0 := by
    change (if (1 / 4 : ℝ) ≤ min (s : ℝ) (((1 / 2 : ℝ≥0) : ℝ)) then
      (1 / 8 : ℝ) else 0) = _
    have hcomp : ((1 / 4 : ℝ) ≤ (s : ℝ)) ↔ a ≤ s := by
      rw [← NNReal.coe_le_coe]
      norm_num [a]
    norm_num [le_min_iff, hcomp]
  have hmono : Monotone F.1 := by
    intro s t hst
    rw [hval, hval]
    by_cases hs : a ≤ s
    · rw [ite_eq_left hs, ite_eq_left (hs.trans hst)]
    · rw [ite_eq_right hs]
      split_ifs <;> norm_num
  have hsup : supRunning F = F.1 := by
    funext s
    exact le_antisymm (supRunning_le F s fun v => hmono v.2) (eval_le_supRunning F le_rfl)
  have hleft (s : ℝ≥0) :
      Function.leftLim F.1 s = if s ≤ a then 0 else (1 / 8 : ℝ) := by
    by_cases hs : s = 0
    · subst s
      rw [leftLim_eq_of_isBot isBot_zero, hval, ite_eq_right ha.not_ge,
        ite_eq_left (zero_le : 0 ≤ a)]
    have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.mpr hs⟩
    apply leftLim_eq_of_tendsto
    by_cases hsa : s ≤ a
    · rw [ite_eq_left hsa]
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with v hv
      have hvs : v < s := hv
      have hva : ¬a ≤ v := (hvs.trans_le hsa).not_ge
      rw [hval, ite_eq_right hva]
    · rw [ite_eq_right hsa]
      apply tendsto_const_nhds.congr'
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (lt_of_not_ge hsa))]
        with v hv
      have hav : a < v := hv
      have hav' : a ≤ v := hav.le
      rw [hval, ite_eq_left hav']
  have hd (s : ℝ≥0) : supremumRecordIncrement F s = supremumJumpSize F s := by
    simp only [supremumRecordIncrement, supremumJumpSize, hsup]
  have hj (s : ℝ≥0) :
      supremumJumpSize F s = if s = a then (1 / 8 : ℝ) else 0 := by
    rw [supremumJumpSize, hval, hleft]
    rcases lt_trichotomy s a with h | rfl | h
    · simp [h.not_ge, h.le, h.ne]
    · norm_num
    · simp [h.not_ge, h.le, h.ne.symm]
  have hrec (s : ℝ≥0) : s ∈ recordJumpSet F ↔ s = a := by
    change 0 < supremumRecordIncrement F s ↔ s = a
    rw [hd, hj]
    by_cases hsa : s = a
    · subst s
      norm_num
    · rw [ite_eq_right hsa]
      exact ⟨fun h => (lt_irrefl _ h).elim, fun h => (hsa h).elim⟩
  let r : {s : recordJumpSet F // (s : ℝ≥0) < 3 / 8} :=
    ⟨⟨a, (hrec a).2 rfl⟩, by norm_num [a]⟩
  unfold recordPrefixScore
  rw [tsum_eq_single r]
  · change centeredRecordMark (supremumJumpMark F a).1 (supremumJumpMark F a).2 = _
    rw [supremumJumpMark, ite_eq_left r.1.2, hd, hj, ite_eq_left rfl]
    norm_num [centeredRecordMark]
  · intro x hx
    exact (hx (Subtype.ext (Subtype.ext ((hrec x.1).1 x.1.2)))).elim

/-- The chronological witness defeats `ε = 1/32`. -/
example : chronologicalJumpPath ∈ recordPrefixErrorEvent (1 / 2) (1 / 32) := by
  refine ⟨3 / 8, by exact_mod_cast (by norm_num : (3 : ℝ) / 8 ≤ 1 / 2), ?_⟩
  rw [chronologicalJumpPath_score]
  norm_num

/-- A constant compact path, used to test the empty-record event. -/
private def chronologicalConstantPath : D ((1 / 2 : ℝ≥0) : ℝ) ℝ :=
  ⟨fun _ => 0, IsCadlag.const⟩

/-- Every chronological prefix of the constant path has zero score. -/
private theorem chronologicalConstantPath_score (u : ℝ≥0) :
    recordPrefixScore (1 / 2) chronologicalConstantPath u = 0 := by
  let F := horizonExtension (1 / 2) chronologicalConstantPath
  have hsup : supRunning F = fun _ => 0 := by
    funext s
    have : Nonempty (Iic s) := ⟨⟨s, le_rfl⟩⟩
    change (⨆ _v : Iic s, (0 : ℝ)) = 0
    exact ciSup_const
  let _ : IsEmpty {s : recordJumpSet F // (s : ℝ≥0) < u} := ⟨fun s => by
    have h : 0 < supRunning F s.1 - Function.leftLim (supRunning F) s.1 := s.1.2
    have hleft : Function.leftLim (supRunning F) s.1 = 0 := by
      rw [hsup]
      exact continuous_const.continuousAt.continuousWithinAt.leftLim_eq
    rw [hleft, hsup, sub_zero] at h
    exact (lt_irrefl _ h)⟩
  exact tsum_empty

/-- The constant path does not belong to the positive-threshold event. -/
example : chronologicalConstantPath ∉ recordPrefixErrorEvent (1 / 2) (1 / 32) := by
  rintro ⟨u, _huT, hu⟩
  rw [chronologicalConstantPath_score] at hu
  norm_num at hu

/-- Concrete process-limit application with no amplitude cutoff. -/
example :
    Tendsto (fun θ => (stableProcessLaw θ (1 / 2 : ℝ) : Measure (D (1 / 2 : ℝ) ℝ))
      (recordPrefixErrorEvent (1 / 2) (1 / 2))) (𝓝[<] 2) (𝓝 0) :=
  tendsto_recordPrefixErrorEvent_at_two (T := (1 / 2 : ℝ≥0)) (ε := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)

/-- The positive-cutoff moment statement instantiates on a nonzero unit window. -/
example {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    MemLp (recordWindowScore θ 0 1 (1 / 8) 1) 2 (stableLocalLaw θ : Measure DLoc) ∧
      (∫ f, recordWindowScore θ 0 1 (1 / 8) 1 f ∂(stableLocalLaw θ : Measure DLoc)) = 0 ∧
      Var[recordWindowScore θ 0 1 (1 / 8) 1; (stableLocalLaw θ : Measure DLoc)] ≤
        BGW.Probability.Stable.levyConst θ / (3 - θ) := by
  simpa only [zero_add, NNReal.coe_one, one_mul, Real.one_rpow, mul_one] using
    recordWindowScore_moments hθ 0 1 (δ := 1 / 8) (b := 1) (by norm_num) (by norm_num)

/-- The zero-cutoff moment statement instantiates on the same window. -/
example {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    MemLp (recordWindowScore θ 0 1 0 1) 2 (stableLocalLaw θ : Measure DLoc) ∧
      (∫ f, recordWindowScore θ 0 1 0 1 f ∂(stableLocalLaw θ : Measure DLoc)) = 0 ∧
      Var[recordWindowScore θ 0 1 0 1; (stableLocalLaw θ : Measure DLoc)] ≤
        BGW.Probability.Stable.levyConst θ / (3 - θ) := by
  simpa only [zero_add, NNReal.coe_one, one_mul, Real.one_rpow, mul_one] using
    recordWindowScore_moments_zero hθ 0 1 (b := 1) (by norm_num)

/-- Natural-number extension of consecutive unit-window score increments. -/
private noncomputable def unitGridIncrements (θ δ b : ℝ) (i : ℕ) (f : DLoc) : ℝ :=
  recordWindowScore θ i (i + 1) δ b f

private theorem iIndepFun_unitGridIncrements {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) (δ b : ℝ) :
    iIndepFun (unitGridIncrements θ δ b) (stableLocalLaw θ : Measure DLoc) := by
  rw [iIndepFun_iff_finset]
  intro s
  let N := s.sup id + 1
  let e : s → Fin N := fun i => ⟨i.1, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.2)⟩
  have he : Function.Injective e := by
    intro i j hij
    exact Subtype.ext (Fin.ext_iff.mp hij)
  have ht : Monotone (fun i : Fin (N + 1) => (i : ℝ≥0)) := by
    intro i j hij
    change ((i : ℕ) : ℝ≥0) ≤ ((j : ℕ) : ℝ≥0)
    exact_mod_cast (show (i : ℕ) ≤ (j : ℕ) from hij)
  have hi := iIndepFun_recordWindowScore hθ (fun i : Fin (N + 1) => (i : ℝ≥0)) ht δ b
  have hi' : iIndepFun (fun i : Fin N => unitGridIncrements θ δ b i)
      (stableLocalLaw θ : Measure DLoc) := by
    change iIndepFun (fun i : Fin N =>
      recordWindowScore θ (i : ℝ≥0) ((i : ℝ≥0) + 1) δ b)
      (stableLocalLaw θ : Measure DLoc)
    simpa only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] using hi
  change iIndepFun (fun i : s => unitGridIncrements θ δ b i.1)
    (stableLocalLaw θ : Measure DLoc)
  simpa [e] using hi'.precomp (g := e) he

/-- Actual maximal-inequality application to measurable, centered, square-integrable increments. -/
example {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    (stableLocalLaw θ : Measure DLoc)
        {f | ∃ N ∈ Finset.range 2, (1 : ℝ) / 2 <
          |∑ i ∈ Finset.range N, unitGridIncrements θ 0 1 i f|} ≤
      ENNReal.ofReal (4 * (∑ i ∈ Finset.range 2,
        ∫ f, (unitGridIncrements θ 0 1 i f) ^ 2 ∂(stableLocalLaw θ : Measure DLoc)) /
          ((1 : ℝ) / 2) ^ 2) := by
  apply BGW.Probability.measure_partialSum_maximal_le
  · intro i
    exact (measurable_recordWindowScore hθ i (i + 1) 0 1).stronglyMeasurable
  · exact iIndepFun_unitGridIncrements hθ 0 1
  · intro i
    change MemLp (recordWindowScore θ i (i + 1) 0 1) 2 (stableLocalLaw θ : Measure DLoc)
    simpa only [NNReal.coe_add, NNReal.coe_one] using
      (recordWindowScore_moments_zero hθ i 1 (b := 1) (by norm_num)).1
  · intro i
    change (∫ f, recordWindowScore θ i (i + 1) 0 1 f
      ∂(stableLocalLaw θ : Measure DLoc)) = 0
    simpa only [NNReal.coe_add, NNReal.coe_one] using
      (recordWindowScore_moments_zero hθ i 1 (b := 1) (by norm_num)).2.1
  · norm_num

/-- Concrete check of the explicit-threshold call shape. -/
example :
    Tendsto (fun θ => ((levyExcLaw θ : Measure (D 1 ℝ)).prod (volume : Measure unitInterval))
      (branchErrorEvent ((1 / 2) / 3))) (𝓝[<] 2) (𝓝 0) :=
  tendsto_ancestral_branch_error_at_two ((1 / 2) / 3) (by positivity)

end BGWTest.RecordPrefixScoresNarrow
