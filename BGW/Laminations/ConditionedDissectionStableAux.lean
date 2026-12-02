/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.Brownian
public import BGW.Laminations.StableExcursion
import BGW.Laminations.CadlagApproximationAux
import BGW.Laminations.CodedRangeMeasurable
import BGW.Laminations.ContinuousCodingMeasurable
import BGW.Skorokhod.JumpEnumeration

/-! # Measurable countable coding of the stable lamination -/

open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open BGW.Skorokhod BGW.StableTrees
open scoped BGW.Laminations

namespace BGW.Laminations.ConditionedDissection

noncomputable section

private def clamp (r : ℝ) : unitInterval :=
  ⟨max 0 (min 1 r), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem continuous_clamp : Continuous clamp :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

private theorem clamp_eq {r : ℝ} (h : r ∈ Icc (0 : ℝ) 1) : (clamp r : ℝ) = r := by
  simp [clamp, min_eq_right h.2, max_eq_right h.1]

private theorem rat_time_between {a b : unitInterval} (hab : a < b) :
    ∃ q : ℚ, clamp q ∈ Ioo a b := by
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (a : ℝ) < b from hab)
  have hc := clamp_eq ⟨a.2.1.trans hq1.le, hq2.le.trans b.2.2⟩
  exact ⟨q, show (a : ℝ) < (clamp q : ℝ) ∧ (clamp q : ℝ) < b by rw [hc]; exact ⟨hq1, hq2⟩⟩

private theorem rat_time_near (a : unitInterval) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℚ, dist a (clamp q) < ε := by
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (a : ℝ) - ε < a + ε by linarith)
  refine ⟨q, ?_⟩
  change |(a : ℝ) - max 0 (min 1 (q : ℝ))| < ε
  apply abs_lt.mpr
  constructor
  · have h : max 0 (min 1 (q : ℝ)) < (a : ℝ) + ε :=
      max_lt (by linarith [a.2.1]) ((min_le_right _ _).trans_lt hq2)
    linarith
  · have h : (a : ℝ) - ε < max 0 (min 1 (q : ℝ)) :=
      (lt_min (by linarith [a.2.2]) hq1).trans_le (le_max_right _ _)
    linarith

private theorem rightContinuousWithinAt_Ici (Z : D 1 ℝ) (t : unitInterval) :
    ContinuousWithinAt Z (Ici t) t := by
  rw [ContinuousWithinAt, ← nhdsGT_sup_nhdsWithin_singleton t, tendsto_sup]
  exact ⟨(isCadlag Z).isRightContinuous t,
    by simpa only [nhdsWithin_singleton] using tendsto_pure_nhds Z t⟩

private theorem exists_jump_firstReturn (Z : D 1 ℝ) {s : unitInterval}
    (hj : 0 < pathJump Z s) (h1 : Z 1 = 0) (h1' : Function.leftLim Z 1 = 0)
    (hpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hbefore : DropsBeforePositiveJump Z) : ∃ t, IsFirstReturn Z s t := by
  have hs0 := pos_of_pathJump_pos Z hj
  have hs1 : s < 1 := by
    apply lt_top_iff_ne_top.mpr
    intro h
    change s = (1 : unitInterval) at h
    rw [h, pathJump, h1, h1', sub_self] at hj
    exact (lt_irrefl _ hj)
  obtain ⟨u, hu, hult⟩ := exists_lt_leftLim_of_dropsBefore
    Z hbefore hs0 hs1 hj
  have hL : Z 1 ≤ Function.leftLim Z s := by
    rw [h1]
    exact (hpos u hu.1 (hu.2.trans hs1)).le.trans hult.le
  let A : Set ℝ := Subtype.val '' {t : unitInterval | s < t ∧ Z t ≤ Function.leftLim Z s}
  have hA : A.Nonempty := ⟨1, 1, ⟨hs1, hL⟩, rfl⟩
  have hlower : ∀ y ∈ A, 0 ≤ y := by rintro _ ⟨u, _, rfl⟩; exact u.2.1
  have hbdd : BddBelow A := ⟨0, hlower⟩
  let t : unitInterval := ⟨sInf A, le_csInf hA hlower,
    csInf_le hbdd (show (1 : ℝ) ∈ A from ⟨1, ⟨hs1, hL⟩, rfl⟩)⟩
  have hnhds : {u : unitInterval | Function.leftLim Z s < Z u} ∈ 𝓝[≥] s :=
    (rightContinuousWithinAt_Ici Z s).tendsto (Ioi_mem_nhds (sub_pos.mp hj))
  obtain ⟨b, hb, hbhigh⟩ := (mem_nhdsGE_iff_exists_Ico_subset' hs1).mp hnhds
  have hbt : (b : ℝ) ≤ t := by
    apply le_csInf hA
    rintro _ ⟨u, hu, rfl⟩
    exact le_of_not_gt fun h => (hbhigh ⟨hu.1.le, h⟩).not_ge hu.2
  exact ⟨t, hb.trans_le hbt, rfl⟩

private def returnCandidate (Z : D 1 ℝ) (s : unitInterval) (q : ℚ) : ℝ :=
  if s < clamp q ∧ Z (clamp q) < Function.leftLim Z s then (clamp q : ℝ) else 1

private def rationalReturn (Z : D 1 ℝ) (s : unitInterval) : unitInterval :=
  clamp (⨅ q : ℚ, returnCandidate Z s q)

private theorem measurable_rationalReturn {s : D 1 ℝ → unitInterval} (hs : Measurable s) :
    Measurable (fun Z => rationalReturn Z (s Z)) := by
  apply continuous_clamp.measurable.comp
  apply Measurable.iInf
  intro q
  have hL : Measurable (fun Z : D 1 ℝ => Function.leftLim Z (s Z)) :=
    measurable_unitLeftLim.comp (measurable_id.prodMk hs)
  unfold returnCandidate
  exact Measurable.ite ((measurableSet_lt hs measurable_const).inter
    (measurableSet_lt (measurable_eval _) hL)) measurable_const measurable_const

private theorem rationalReturn_eq (Z : D 1 ℝ) {s t : unitInterval}
    (hjump : ∀ u, Function.leftLim Z u ≤ Z u) (hbefore : DropsBeforePositiveJump Z)
    (hlocal : JumpsBeforeLocalMinimum Z) (hj : 0 < pathJump Z s)
    (hfr : IsFirstReturn Z s t) : rationalReturn Z s = t := by
  obtain ⟨hst, ht, hinterior⟩ := (isFirstReturn_iff Z hjump).mp hfr
  have hlow (q : ℚ) : (t : ℝ) ≤ returnCandidate Z s q := by
    unfold returnCandidate
    split
    · rename_i hq
      exact le_of_not_gt fun h => (hinterior _ ⟨hq.1, h⟩).not_gt hq.2
    · exact t.2.2
  have hInf : (⨅ q : ℚ, returnCandidate Z s q) = (t : ℝ) := by
    apply le_antisymm _ (le_ciInf hlow)
    by_contra! h
    let b : unitInterval := ⟨⨅ q : ℚ, returnCandidate Z s q,
      t.2.1.trans h.le, by
        apply (ciInf_le (f := returnCandidate Z s)
          ⟨t, by rintro _ ⟨q, rfl⟩; exact hlow q⟩ (0 : ℚ)).trans
        unfold returnCandidate
        split
        · exact (clamp _).2.2
        · exact le_rfl⟩
    obtain ⟨u, hu, huL⟩ := exists_lt_value_after_jump_return
      Z hbefore hlocal hst (show t < b from h) hj ht
      (fun v hv => ht ▸ (hinterior v hv).le)
    have hnhds : {v : unitInterval | Z v < Function.leftLim Z s} ∈ 𝓝[≥] u :=
      (rightContinuousWithinAt_Ici Z u).tendsto (Iio_mem_nhds (huL.trans_eq ht))
    obtain ⟨v, hv, hvL⟩ := (mem_nhdsGE_iff_exists_mem_Ioc_Ico_subset hu.2).mp hnhds
    obtain ⟨q, hq⟩ := rat_time_between hv.1
    have hqL := hvL ⟨hq.1.le, hq.2⟩
    have hq' : returnCandidate Z s q = (clamp q : ℝ) :=
      ite_eq_left ⟨hst.trans (hu.1.trans hq.1), hqL⟩
    have hqInf := ciInf_le (f := returnCandidate Z s)
      ⟨(t : ℝ), by rintro _ ⟨q, rfl⟩; exact hlow q⟩ q
    rw [hq'] at hqInf
    exact (hq.2.trans_le hv.2).not_ge hqInf
  exact Subtype.ext (by rw [rationalReturn, hInf, clamp_eq t.2])

private def codedPair (i : ℚ ⊕ (ℕ × Bool)) (Z : D 1 ℝ) : unitInterval × unitInterval :=
  match i with
  | .inl q => (clamp q, clamp q)
  | .inr (n, b) =>
    let s := unitJumpTimeCover n Z
    let t := rationalReturn Z s
    if 0 < pathJump Z s then if b then (s, t) else (t, s) else (0, 0)

private theorem measurable_codedPair (i : ℚ ⊕ (ℕ × Bool)) : Measurable (codedPair i) := by
  rcases i with q | ⟨n, b⟩
  · exact measurable_const
  let s := unitJumpTimeCover n
  have hs := unitJumpTimeCover_spec.1 n
  have ht := measurable_rationalReturn hs
  have hZ : Measurable (fun Z : D 1 ℝ => Z (s Z)) :=
    measurable_eval₂.comp (measurable_id.prodMk hs)
  have hL : Measurable (fun Z : D 1 ℝ => Function.leftLim Z (s Z)) :=
    measurable_unitLeftLim.comp (measurable_id.prodMk hs)
  have htest : MeasurableSet {Z : D 1 ℝ | 0 < pathJump Z (s Z)} :=
    measurableSet_lt measurable_const (hZ.sub hL)
  cases b
  · exact Measurable.ite htest (ht.prodMk hs) measurable_const
  · exact Measurable.ite htest (hs.prodMk ht) measurable_const

private theorem stable_coding_eq_codedRange (Z : D 1 ℝ)
    (h0 : Z 0 = 0) (h1 : Z 1 = 0) (h1' : Function.leftLim Z 1 = 0)
    (hpos : ∀ t, 0 < t → t < 1 → 0 < Z t) (hj : ∀ t, Function.leftLim Z t ≤ Z t)
    (hdense : DenseJumpTimes Z) (hmin : DistinctIntervalMinima Z)
    (hafter : DropsAfterPositiveJump Z) (hbefore : DropsBeforePositiveJump Z)
    (hlocal : JumpsBeforeLocalMinimum Z) :
    cadlagCompacts Z = codedCompactsOfRelation (range (fun i => codedPair i Z)) := by
  let E := range (fun i => codedPair i Z)
  have hsub : E ⊆ jumpCadlagChordRelation Z := by
    rintro _ ⟨q | ⟨n, b⟩, rfl⟩
    · exact Or.inl rfl
    · let s := unitJumpTimeCover n Z
      by_cases h : 0 < pathJump Z s
      · obtain ⟨t, ht⟩ := exists_jump_firstReturn Z h h1 h1' hpos hbefore
        have heq := rationalReturn_eq Z hj hbefore hlocal h ht
        cases b
        · change (if 0 < pathJump Z s then (rationalReturn Z s, s) else (0, 0)) ∈ _
          rw [ite_eq_left h, heq]
          exact Or.inr (Or.inr ⟨h, ht⟩)
        · change (if 0 < pathJump Z s then (s, rationalReturn Z s) else (0, 0)) ∈ _
          rw [ite_eq_left h, heq]
          exact Or.inr (Or.inl ⟨h, ht⟩)
      · simp only [codedPair, ← show s = unitJumpTimeCover n Z from rfl, ite_eq_right h]
        exact Or.inl rfl
  have hd : jumpCadlagChordRelation Z ⊆ closure E := by
    have hindex {s t : unitInterval} (hs : 0 < pathJump Z s) (ht : IsFirstReturn Z s t) :
        (s, t) ∈ E ∧ (t, s) ∈ E := by
      obtain ⟨n, hn⟩ := unitJumpTimeCover_spec.2 Z s (sub_pos.mp hs).ne'
      have heq := rationalReturn_eq Z hj hbefore hlocal hs ht
      exact ⟨⟨.inr (n, true), by simp [codedPair, hn, hs, heq]⟩,
        ⟨.inr (n, false), by simp [codedPair, hn, hs, heq]⟩⟩
    rintro ⟨s, t⟩ hmem
    change s = t ∨ (0 < pathJump Z s ∧ IsFirstReturn Z s t) ∨
      (0 < pathJump Z t ∧ IsFirstReturn Z t s) at hmem
    rcases hmem with rfl | ⟨hs, ht⟩ | ⟨ht, hs⟩
    · apply Metric.mem_closure_iff.mpr
      intro ε hε
      obtain ⟨q, hq⟩ := rat_time_near s hε
      exact ⟨(clamp q, clamp q), ⟨.inl q, rfl⟩, max_lt hq hq⟩
    · exact subset_closure (hindex hs ht).1
    · exact subset_closure (hindex ht hs).2
  have hclosure : closure E = cadlagChordRelation Z := by
    rw [← closure_jumpCadlagChordRelation Z h0 h1 hpos hj hdense hmin hafter hbefore hlocal]
    exact (closure_mono hsub).antisymm (closure_minimal hd isClosed_closure)
  have ht := tendsto_codedCompactsOfRelation (fun _ => E) (cadlagChordRelation Z)
    (fun p hp ε hε => Eventually.of_forall fun _ =>
      Metric.mem_closure_iff.mp (hclosure.symm ▸ hp) ε hε)
    (by
      rintro p ⟨φ, hφ, q, hq, hq_lim⟩
      rw [← hclosure]
      exact isClosed_closure.mem_of_tendsto hq_lim (Eventually.of_forall fun n =>
        subset_closure (hq n)))
  exact (tendsto_nhds_unique tendsto_const_nhds ht).symm

/-- The stable law almost surely agrees with the measurable coding from enumerated jumps. -/
public theorem stable_coding_aemeasurable {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    AEMeasurable cadlagCompacts (levyExcLaw θ : Measure (D 1 ℝ)) := by
  have hθ' : 1 < θ ∧ θ ≤ 2 := ⟨hθ.1, hθ.2.le⟩
  apply (BGW.Laminations.measurable_codedRange measurable_codedPair).aemeasurable.congr
  filter_upwards [levyExcLaw_endpoints_pos hθ', ae_leftLim_le_levyExcLaw hθ',
    ae_stableLaminationRegularity_levyExcLaw hθ] with Z hz hj hr
  exact (stable_coding_eq_codedRange Z hz.1 hz.2.2.1 hz.2.2.2 hz.2.1 hj
    hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2).symm

end

end BGW.Laminations.ConditionedDissection
