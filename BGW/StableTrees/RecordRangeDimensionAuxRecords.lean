/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.SupremumLocalTimePublic
public import BGW.StableTrees.StablePassageSubordinator
import BGW.StableTrees.StableExcursionSupport
import BGW.StableTrees.HeightProcessContact
import BGW.StableTrees.StableStrongMarkov
import BGW.Skorokhod.JumpStopping
import BGW.StableTrees.SupremumReflectedFamily

/-!
# Comparing record times with inverse clock ranges

Creeping places downward-passage times in the infimum record set, and its gaps are the passage
jump intervals. For supremum records, clock increase after the first contact following a rational
time supplies ladder-range points near each record.
-/

@[expose] public section

open Set Filter MeasureTheory Topology ProbabilityTheory BGW.Skorokhod
open scoped NNReal ENNReal

namespace BGW.StableTrees.RecordRangeDimensionAux

/-- A right-continuous clock starting at zero takes all sufficiently small positive levels
to times before any given positive horizon. -/
theorem exists_positive_clock_cut {g : ℝ≥0 → ℝ} (hcad : IsCadlag g) (h0 : g 0 = 0)
    {t : ℝ≥0} (ht : 0 < t) :
    ∃ x : ℝ≥0, 0 < x ∧ g x < (t : ℝ) := by
  have he : {u : ℝ≥0 | g u < (t : ℝ)} ∈ 𝓝[>] (0 : ℝ≥0) :=
    (hcad.isRightContinuous 0).eventually (gt_mem_nhds (by rwa [h0]))
  obtain ⟨b, hb, hsub⟩ := (nhdsGT_basis (0 : ℝ≥0)).mem_iff.mp he
  obtain ⟨x, hx, hxb⟩ := exists_between hb
  exact ⟨x, hx, hsub ⟨hx, hxb⟩⟩

private theorem passageMinus_mem_closure {f : DLoc}
    (hT : ∀ x, firstPassageBelow x f = (passageTime x f : WithTop ℝ≥0))
    (hm : Monotone (fun x => passageTime x f))
    {x q : ℝ≥0} (hx : 0 < x) (hxq : x ≤ q) :
    (passageTimeMinus x f : ℝ) ∈ closure ((fun y => (passageTime y f : ℝ)) '' Icc 0 q) := by
  let S := (fun y => passageTime y f) '' Iio x
  have hne : S.Nonempty := ⟨passageTime 0 f, 0, hx, rfl⟩
  have hb : BddAbove S := ⟨passageTime x f, by rintro _ ⟨y, hy, rfl⟩; exact hm hy.le⟩
  have hS : (⨆ y : Iio x, firstPassageBelow y f) = (sSup S : ℝ≥0) := by
    rw [WithTop.coe_sSup hb]
    apply le_antisymm
    · apply iSup_le
      intro y
      rw [hT]
      exact le_iSup_of_le (passageTime y f) (le_iSup_of_le ⟨y, y.2, rfl⟩ le_rfl)
    · apply iSup₂_le
      rintro _ ⟨y, hy, rfl⟩
      rw [← hT]
      exact le_iSup (fun y : Iio x => firstPassageBelow y f) ⟨y, hy⟩
  have he : passageTimeMinus x f = sSup S := by
    rw [passageTimeMinus, hS, WithTop.untopD_coe]
  rw [he]
  apply closure_mono _ (image_closure_subset_closure_image NNReal.continuous_coe
    (mem_image_of_mem NNReal.toReal (csSup_mem_closure hne hb)))
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  exact ⟨y, ⟨zero_le, hy.le.trans hxq⟩, rfl⟩

/-- The infimum records can be bounded above and below by closed finite passage ranges. -/
theorem ae_infRecord_bracket {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    ∀ᵐ f : DLoc ∂(stableLocalLaw θ : Measure DLoc), ∀ t : ℝ≥0, 0 < t →
      (∃ x : ℝ≥0, 0 < x ∧
        closure ((fun y => (passageTime y f : ℝ)) '' Icc 0 x) ⊆
          NNReal.toReal '' {u | u ≤ t ∧ runningInfLoc f u = f.1 u}) ∧
      (∃ x : ℝ≥0, 0 < x ∧
        NNReal.toReal '' {u | u ≤ t ∧ runningInfLoc f u = f.1 u} ⊆
          closure ((fun y => (passageTime y f : ℝ)) '' Icc 0 x)) := by
  filter_upwards [ae_creeping_passageTime hθ, ae_passageTime_eq_firstPassageBelow hθ,
    ae_isCadlag_monotone_passage hθ, ae_localTime_passageTime hθ,
    ae_eval_zero_stableLocalLaw hθ, ae_pos_set_eq_iUnion_jump_intervals hθ,
    ae_passageTimeMinus_le_le_firstPassageBelow hθ, ae_localTime_spec hθ]
    with f hc hT hcad hLT h0 hgap hstr hL t ht
  let R := {u : ℝ≥0 | u ≤ t ∧ runningInfLoc f u = f.1 u}
  have hR : IsClosed R := by
    have he : R = Iic t ∩ {s : ℝ≥0 | 0 < (reflectedFrom 0 f).1 s}ᶜ := by
      ext u
      rw [mem_inter_iff, mem_compl_iff]
      change (u ≤ t ∧ runningInfLoc f u = f.1 u) ↔
        (u ≤ t ∧ ¬ 0 < (reflectedFrom 0 f).1 u)
      rw [reflectedFrom_zero_apply h0]
      constructor
      · rintro ⟨hut, he⟩
        exact ⟨hut, by linarith only [he]⟩
      · rintro ⟨hut, h⟩
        exact ⟨hut, le_antisymm (runningInfLoc_le_eval f u ⟨u, le_rfl⟩)
          (sub_nonpos.mp (le_of_not_gt h))⟩
    rw [he, hgap]
    exact isClosed_Iic.inter (isOpen_iUnion fun _ =>
      isOpen_iUnion fun _ => isOpen_Ioo).isClosed_compl
  constructor
  · obtain ⟨x, hx, hxt⟩ := exists_positive_clock_cut hcad.1
      (by simp [hcad.2.2]) ht
    refine ⟨x, hx, closure_minimal ?_ (NNReal.isClosedEmbedding_coe.isClosedMap _ hR)⟩
    rintro _ ⟨y, hy, rfl⟩
    have hyT : passageTime y f ≤ t :=
      (hcad.2.1 hy.2).trans (show passageTime x f ≤ t from le_of_lt hxt)
    have hval := (hLT y).1
    change -runningInfLoc f (passageTime y f) = (y : ℝ) at hval
    exact ⟨passageTime y f, ⟨hyT, by linarith only [hval, hc y]⟩, rfl⟩
  · let q := localTimeNN f t + 1
    refine ⟨q, by positivity, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    let x := localTimeNN f u
    have hxq : x ≤ q :=
      (Real.toNNReal_mono (hL.2.1 hu.1)).trans (by dsimp [q]; exact le_self_add)
    have hstr' := hstr u
    change passageTimeMinus x f ≤ u ∧ (u : WithTop ℝ≥0) ≤ firstPassageBelow x f at hstr'
    have hRight : u ≤ passageTime x f := by
      simpa only [hT.1 x, WithTop.coe_le_coe] using hstr'.2
    by_cases huR : u = passageTime x f
    · exact subset_closure ⟨x, ⟨zero_le, hxq⟩, congrArg NNReal.toReal huR.symm⟩
    · have hus : u < passageTime x f := hRight.lt_of_ne huR
      have hx : 0 < x := by
        by_contra! hn
        have he : x = 0 := le_antisymm hn zero_le
        rw [he, hT.2] at hus
        exact (not_lt_of_ge zero_le) hus
      have huL : u = passageTimeMinus x f := by
        by_contra hne
        have hleft := hstr'.1.lt_of_ne (Ne.symm hne)
        have hs : u ∈ ⋃ y ∈ passageJumpSet f, Ioo (passageTimeMinus y f) (passageTime y f) :=
          mem_iUnion₂.mpr ⟨x, ⟨hx, hleft.trans hus⟩, hleft, hus⟩
        rw [← hgap] at hs
        change 0 < (reflectedFrom 0 f).1 u at hs
        rw [reflectedFrom_zero_apply h0, hu.2, sub_self] at hs
        exact (lt_irrefl _ hs)
      rw [huL]
      exact passageMinus_mem_closure hT.1 hcad.2.1 hx hxq

private noncomputable def nearContactTime (a : ℝ≥0) (n : ℕ) (f : DLoc) : ℝ≥0∞ :=
  ⨅ q : {q : ℚ // (a : ℝ) < (q : ℝ)},
    if supReflectedFrom 0 f (q.1 : ℝ).toNNReal < (2 : ℝ)⁻¹ ^ n then
      ((q.1 : ℝ).toNNReal : ℝ≥0∞) else ∞

private noncomputable def nextContactTime (a : ℝ≥0) (f : DLoc) : ℝ≥0∞ :=
  ⨆ n, nearContactTime a n f

private theorem nearContactTime_lt_iff (a : ℝ≥0) (n : ℕ) (f : DLoc) (s : ℝ≥0) :
    nearContactTime a n f < (s : ℝ≥0∞) ↔
      ∃ q : {q : ℚ // (a : ℝ) < (q : ℝ) ∧ (q : ℝ) < (s : ℝ)},
        supReflectedFrom 0 f (q.1 : ℝ).toNNReal < (2 : ℝ)⁻¹ ^ n := by
  rw [nearContactTime, iInf_lt_iff]
  constructor
  · rintro ⟨q, hq⟩
    split_ifs at hq with h
    · have hco : (q.1 : ℝ).toNNReal < s := ENNReal.coe_lt_coe.mp hq
      have hr : (q.1 : ℝ) < s := by
        simpa only [NNReal.coe_lt_coe, Real.coe_toNNReal _ (a.2.trans q.2.le)] using
          (show (((q.1 : ℝ).toNNReal : ℝ≥0) : ℝ) < (s : ℝ) from hco)
      exact ⟨⟨q.1, q.2, hr⟩, h⟩
    · exact (not_lt_of_ge le_top hq).elim
  · rintro ⟨q, hq⟩
    refine ⟨⟨q.1, q.2.1⟩, ?_⟩
    rw [ite_eq_left hq, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe,
      Real.coe_toNNReal _ (a.2.trans q.2.1.le)]
    exact q.2.2

private theorem isStoppingTime_nearContactTime (a : ℝ≥0) (n : ℕ) :
    IsStoppingTime DLoc.filtration (nearContactTime a n) := by
  apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
  intro s
  change MeasurableSet[DLoc.filtration s] {f : DLoc | nearContactTime a n f < (s : ℝ≥0∞)}
  have he : {f : DLoc | nearContactTime a n f < (s : ℝ≥0∞)} =
      ⋃ q : {q : ℚ // (a : ℝ) < (q : ℝ) ∧ (q : ℝ) < (s : ℝ)},
        {f : DLoc | supReflectedFrom 0 f (q.1 : ℝ).toNNReal < (2 : ℝ)⁻¹ ^ n} := by
    ext f
    simp only [mem_ofPred_eq, mem_iUnion, nearContactTime_lt_iff]
  rw [he]
  apply MeasurableSet.iUnion
  intro q
  have hq : (q.1 : ℝ).toNNReal ≤ s := (Real.toNNReal_le_iff_le_coe).mpr q.2.2.le
  exact ((DLoc.rawFiltration.mono hq).trans (DLoc.rawFiltration.le_rightCont s)) _
    (measurableSet_lt (measurable_rawFiltration_supReflectedFrom _ _) measurable_const)

private theorem isStoppingTime_nextContactTime (a : ℝ≥0) :
    IsStoppingTime DLoc.filtration (nextContactTime a) := by
  intro s
  change MeasurableSet[DLoc.filtration s] {f | nextContactTime a f ≤ (s : ℝ≥0∞)}
  have he : {f : DLoc | nextContactTime a f ≤ (s : ℝ≥0∞)} =
      ⋂ n, {f : DLoc | nearContactTime a n f ≤ (s : ℝ≥0∞)} := by
    ext f
    simp only [nextContactTime, mem_ofPred_eq, mem_iInter, iSup_le_iff]
  rw [he]
  exact MeasurableSet.iInter fun n => isStoppingTime_nearContactTime a n s

private theorem nearContactTime_mono (a : ℝ≥0) (f : DLoc) :
    Monotone (fun n => nearContactTime a n f) := by
  intro m n hmn
  unfold nearContactTime
  apply iInf_mono
  intro q
  split_ifs with hm hn hn
  · exact le_rfl
  · exact le_top
  · exact (hm (hn.trans_le (pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn))).elim
  · exact le_rfl

private theorem le_nextContactTime (a : ℝ≥0) (f : DLoc) :
    (a : ℝ≥0∞) ≤ nextContactTime a f := by
  apply le_trans _ (le_iSup (fun n => nearContactTime a n f) 0)
  unfold nearContactTime
  apply le_iInf
  intro q
  split_ifs
  · apply ENNReal.coe_le_coe.mpr
    apply NNReal.coe_le_coe.mp
    rw [Real.coe_toNNReal _ (a.2.trans q.2.le)]
    exact q.2.le
  · exact le_top

private theorem nextContactTime_le_of_contact {a u : ℝ≥0} (hau : a ≤ u) {f : DLoc}
    (h0 : f.1 0 = 0) (hu : supReflected f u = 0) :
    nextContactTime a f ≤ (u : ℝ≥0∞) := by
  apply iSup_le
  intro n
  apply le_of_not_gt
  intro hbad
  obtain ⟨s, hus, hsτ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hbad
  have hh := (isCadlag_supReflected f).isRightContinuous u
  have hmem : {v : ℝ≥0 | supReflected f v < (2 : ℝ)⁻¹ ^ n} ∈ 𝓝[>] u :=
    hh.eventually (gt_mem_nhds (by rw [hu]; positivity))
  obtain ⟨v, huv, hv⟩ := (nhdsGT_basis u).mem_iff.mp hmem
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn
    (show (u : ℝ) < min (s : ℝ) (v : ℝ) from lt_min (ENNReal.coe_lt_coe.mp hus) huv)
  have hq0 := u.2.trans hq₁.le
  have hqv : (q : ℝ).toNNReal < v :=
    NNReal.coe_lt_coe.mp (by rw [Real.coe_toNNReal _ hq0]; exact hq₂.trans_le (min_le_right _ _))
  have huq : u < (q : ℝ).toNNReal := NNReal.coe_lt_coe.mp (by rwa [Real.coe_toNNReal _ hq0])
  have hqhit := hv (show (q : ℝ).toNNReal ∈ Ioo u v from ⟨huq, hqv⟩)
  have hlt : nearContactTime a n f < (s : ℝ≥0∞) := (nearContactTime_lt_iff _ _ _ _).mpr
    ⟨⟨q, (show (a : ℝ) ≤ (u : ℝ) from hau).trans_lt hq₁,
      hq₂.trans_le (min_le_left _ _)⟩, by rwa [supReflectedFrom_zero_apply h0]⟩
  exact (not_lt_of_ge hsτ.le) hlt

private theorem lowerSemicontinuous_supReflected {f : DLoc}
    (hf : ∀ s, Function.leftLim f.1 s ≤ f.1 s) : LowerSemicontinuous (supReflected f) := by
  intro t b hb
  rw [← nhdsWithin_univ, ← Iio_union_Ici, nhdsWithin_union, eventually_sup]
  refine ⟨?_, ?_⟩
  · exact ((isCadlag_supReflected f).tendsto_nhdsLT_leftLim t).eventually
      (lt_mem_nhds (hb.trans_le (supReflected_le_leftLim hf t)))
  · have he : Ici t = Ioi t ∪ {t} := by
      ext u
      simp only [mem_Ici, mem_union, mem_Ioi, mem_singleton_iff]
      exact le_iff_lt_or_eq.trans (or_congr Iff.rfl eq_comm)
    rw [he, nhdsWithin_union, eventually_sup]
    exact ⟨((isCadlag_supReflected f).isRightContinuous t).eventually (lt_mem_nhds hb),
      by simpa only [nhdsWithin_singleton, eventually_pure] using hb⟩

private theorem supReflected_nextContactTime_eq_zero {a : ℝ≥0} {f : DLoc}
    (hf : ∀ s, Function.leftLim f.1 s ≤ f.1 s) (h0 : f.1 0 = 0)
    (hfin : nextContactTime a f < ∞) :
    supReflected f (nextContactTime a f).toNNReal = 0 := by
  let t := (nextContactTime a f).toNNReal
  have ht : (t : ℝ≥0∞) = nextContactTime a f := ENNReal.coe_toNNReal hfin.ne
  let δ (n : ℕ) : ℝ≥0 := (2 : ℝ≥0)⁻¹ ^ n
  have hδpos (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδ : Tendsto δ atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hex (n : ℕ) := nearContactTime_lt_iff a n f (t + δ n)
  have htime (n : ℕ) : nearContactTime a n f < ((t + δ n : ℝ≥0) : ℝ≥0∞) := by
    have hn : nearContactTime a n f ≤ nextContactTime a f :=
      le_iSup (fun n => nearContactTime a n f) n
    rw [← ht] at hn
    exact hn.trans_lt (ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right _ (hδpos n)))
  choose q hq using fun n => (hex n).mp (htime n)
  let u (n : ℕ) := (((q n).1 : ℚ) : ℝ).toNNReal
  have huUpper (n : ℕ) : u n ≤ t + δ n :=
    (Real.toNNReal_le_iff_le_coe).mpr (q n).2.2.le
  have huLower (n : ℕ) : nearContactTime a n f ≤ (u n : ℝ≥0∞) := by
    unfold nearContactTime
    exact iInf_le_of_le ⟨(q n).1, (q n).2.1⟩ (by rw [ite_eq_left (hq n)])
  have hlow : Tendsto (fun n => (nearContactTime a n f).toNNReal) atTop (𝓝 t) :=
    (ENNReal.tendsto_toNNReal hfin.ne).comp (tendsto_atTop_iSup (nearContactTime_mono a f))
  have hlim : Tendsto u atTop (𝓝 t) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlow (by simpa using tendsto_const_nhds.add hδ)
      (fun n => ENNReal.toNNReal_mono ENNReal.coe_ne_top (huLower n))
      huUpper
  apply le_antisymm _ (supReflected_nonneg f t)
  by_contra! hpos
  obtain ⟨b, hb, hbt⟩ := exists_between hpos
  have hev := hlim.eventually (lowerSemicontinuous_supReflected hf t b hbt)
  have hsmall : ∀ᶠ n in atTop, (2 : ℝ)⁻¹ ^ n < b :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually (gt_mem_nhds hb)
  obtain ⟨n, hn, hn'⟩ := (hev.and hsmall).exists
  have hq' := hq n
  rw [supReflectedFrom_zero_apply h0] at hq'
  exact (not_lt_of_ge hn.le) (hq'.trans hn')

private theorem ae_clock_increases_after_nextContact {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    (a : ℝ≥0) :
    ∀ᵐ f : DLoc ∂(stableLocalLaw θ : Measure DLoc), nextContactTime a f < ∞ →
      ∀ u : ℝ≥0, 0 < u → supLocalTime θ f (nextContactTime a f).toNNReal <
        supLocalTime θ f ((nextContactTime a f).toNNReal + u) := by
  filter_upwards [ae_supLocalTime_pos_shiftAt hθ (isStoppingTime_nextContactTime a),
    ae_tendsto_supOccupation hθ, ae_eval_zero_stableLocalLaw hθ,
    ae_leftLim_le_stableLocalLaw hθ] with f hp hc hf0 hf τfin u hu
  have hcontact := supReflected_nextContactTime_eq_zero hf hf0 τfin
  have hrestart := supLocalTime_restart_of_contact θ f hf0 hcontact hc u
  have hpos := hp τfin u hu
  change 0 < supLocalTime θ (DLoc.shift (nextContactTime a f).toNNReal f) u at hpos
  linarith only [hrestart, hpos]

private theorem ladder_between {θ : ℝ} {f : DLoc}
    (hA : ∀ x : ℝ≥0, supLocalTimeInverse θ f x = (supLadderTime θ x f : WithTop ℝ≥0))
    (hM : Monotone (supLocalTime θ f)) {l r x : ℝ≥0}
    (hl : supLocalTime θ f l < (x : ℝ)) (hr : (x : ℝ) < supLocalTime θ f r) :
    l ≤ supLadderTime θ x f ∧ supLadderTime θ x f ≤ r := by
  have hupper : supLocalTimeInverse θ f x ≤ (r : WithTop ℝ≥0) := sInf_le ⟨r, rfl, hr⟩
  have hlower : (l : WithTop ℝ≥0) ≤ supLocalTimeInverse θ f x := by
    apply le_sInf
    rintro _ ⟨u, rfl, hu⟩
    exact_mod_cast le_of_not_gt (fun h => (hu.trans_le (hM h.le)).not_ge hl.le)
  rw [hA] at hupper hlower
  exact ⟨WithTop.coe_le_coe.mp hlower, WithTop.coe_le_coe.mp hupper⟩

/-- Positive finite supremum record sets can be bounded by closed finite ladder ranges. -/
theorem ae_supRecord_bracket {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    ∀ᵐ f : DLoc ∂(stableLocalLaw θ : Measure DLoc), ∀ t : ℝ≥0, 0 < t →
      (∃ x : ℝ≥0, 0 < x ∧
        closure ((fun y => (supLadderTime θ y f : ℝ)) '' Icc 0 x) ⊆
          NNReal.toReal '' {u | u ≤ t ∧ supRunning f u = f.1 u}) ∧
      (∃ x : ℝ≥0, 0 < x ∧
        NNReal.toReal '' {u | u ≤ t ∧ supRunning f u = f.1 u} ⊆
          closure ((fun y => (supLadderTime θ y f : ℝ)) '' Icc 0 x)) := by
  have hrestart : ∀ᵐ f : DLoc ∂(stableLocalLaw θ : Measure DLoc), ∀ a : ℚ,
      nextContactTime ((a : ℝ).toNNReal) f < ∞ →
      ∀ u : ℝ≥0, 0 < u →
        supLocalTime θ f (nextContactTime ((a : ℝ).toNNReal) f).toNNReal <
          supLocalTime θ f ((nextContactTime ((a : ℝ).toNNReal) f).toNNReal + u) := by
    rw [ae_all_iff]
    intro a
    exact ae_clock_increases_after_nextContact hθ _
  filter_upwards [ae_supLadder_spec hθ, ae_supLadder_geometry hθ, ae_supLocalTime_spec hθ,
    ae_leftLim_le_stableLocalLaw hθ, ae_eval_zero_stableLocalLaw hθ, hrestart]
    with f hA hgeom hM hj h0 hinc t ht
  let R := {u : ℝ≥0 | u ≤ t ∧ supRunning f u = f.1 u}
  have hR : IsClosed R := by
    have hEq : R = Iic t ∩ supContact f := by
      ext u
      rw [mem_inter_iff, mem_supContact_iff]
      exact and_congr_right fun _ => eq_comm
    rw [hEq]
    exact isClosed_Iic.inter (isClosed_supContact hj)
  constructor
  · have hright : Tendsto (fun x => supLadderTime θ x f) (𝓝[>] (0 : ℝ≥0)) (𝓝 0) := by
      have hr := (hA.2.2.2.1 0).tendsto.mono_left
        (nhdsWithin_mono (0 : ℝ≥0) Ioi_subset_Ici_self)
      rwa [hA.2.1] at hr
    have hev := hright.eventually (gt_mem_nhds ht)
    obtain ⟨b, hb, hb'⟩ := (nhdsGT_basis (0 : ℝ≥0)).mem_iff.mp hev
    obtain ⟨x, hx, hxb⟩ := exists_between hb
    refine ⟨x, hx, closure_minimal ?_ (NNReal.isClosedEmbedding_coe.isClosedMap _ hR)⟩
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨supLadderTime θ y f, ⟨(hA.2.2.1 hy.2).trans (hb' ⟨hx, hxb⟩).le,
      (mem_supContact_iff.mp (hgeom.2.2.1 y)).symm⟩, rfl⟩
  · let q := (supLocalTime θ f (t + 1)).toNNReal + 1
    refine ⟨q, by positivity, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have hz : supReflected f u = 0 := mem_supContact_iff.mpr hu.2.symm
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    by_cases hu0 : u = 0
    · refine ⟨(supLadderTime θ 0 f : ℝ), ⟨0, ⟨zero_le, zero_le⟩, rfl⟩, ?_⟩
      simpa [hu0, hA.2.1] using hε
    have hup : 0 < (u : ℝ) := (pos_iff_ne_zero.mpr hu0 : 0 < u)
    obtain ⟨a, ha, hau⟩ := exists_rat_btwn
      (max_lt (sub_lt_self (u : ℝ) hε) hup)
    have ha0 : 0 < (a : ℝ) := (le_max_right _ _).trans_lt ha
    have hau' : (a : ℝ).toNNReal ≤ u := (Real.toNNReal_le_iff_le_coe).mpr hau.le
    have hτ := nextContactTime_le_of_contact hau' h0 hz
    have hfin := hτ.trans_lt ENNReal.coe_lt_top
    let l := (nextContactTime ((a : ℝ).toNNReal) f).toNNReal
    have hl : l ≤ u := ENNReal.toNNReal_mono ENNReal.coe_ne_top hτ
    have hla : (a : ℝ).toNNReal ≤ l := by
      change _ ≤ (nextContactTime ((a : ℝ).toNNReal) f).toNNReal
      rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hfin.ne]
      exact le_nextContactTime _ _
    let r := u + min ε.toNNReal 1 / 2
    have hmin : 0 < min ε.toNNReal 1 := lt_min (Real.toNNReal_pos.mpr hε) zero_lt_one
    have hur : u < r := lt_add_of_pos_right _ (div_pos hmin (by norm_num))
    have hlr := hl.trans_lt hur
    have hrT : r ≤ t + 1 := by
      apply add_le_add hu.1
      have hm := min_le_right ε.toNNReal 1
      exact (div_le_iff₀ (by norm_num : (0 : ℝ≥0) < 2)).mpr (hm.trans (by norm_num))
    have hrε : (r : ℝ) < (u : ℝ) + ε := by
      have hm : ((min ε.toNNReal 1 : ℝ≥0) : ℝ) ≤ ε := by
        exact (NNReal.coe_mono (min_le_left _ _)).trans_eq (Real.coe_toNNReal _ hε.le)
      change (↑(u + min ε.toNNReal 1 / 2) : ℝ) < (u : ℝ) + ε
      rw [NNReal.coe_add, NNReal.coe_div, NNReal.coe_ofNat]
      linarith
    have hlocal := hinc a hfin (r - l) (tsub_pos_of_lt hlr)
    change supLocalTime θ f l < supLocalTime θ f (l + (r - l)) at hlocal
    rw [add_tsub_cancel_of_le hlr.le] at hlocal
    obtain ⟨y, hyL, hyR⟩ := exists_between hlocal
    have hy0 : 0 ≤ y := by
      have hh := hM.2.1 (zero_le (a := l))
      rw [hM.1] at hh
      exact hh.trans hyL.le
    let x := y.toNNReal
    have hx : (x : ℝ) = y := Real.coe_toNNReal _ hy0
    have hxq : x ≤ q := by
      apply le_trans (Real.toNNReal_mono (hyR.le.trans (hM.2.1 hrT)))
      exact le_self_add
    obtain ⟨hlo, hhi⟩ := ladder_between hA.1 hM.2.1 (hx.symm ▸ hyL) (hx.symm ▸ hyR)
    refine ⟨(supLadderTime θ x f : ℝ), ⟨x, ⟨zero_le, hxq⟩, rfl⟩, ?_⟩
    rw [Real.dist_eq, abs_lt]
    have hlow : (u : ℝ) - ε < (supLadderTime θ x f : ℝ) := by
      apply ((le_max_left _ _).trans_lt ha).trans_le
      rw [← Real.coe_toNNReal _ ha0.le]
      exact NNReal.coe_mono (hla.trans hlo)
    have hhigh := (NNReal.coe_mono hhi).trans_lt hrε
    constructor <;> linarith

/-- Any path property of full stable Lévy law measure holds simultaneously after every
positive-time jump, by the countable stopping-time enumeration of jumps. -/
theorem ae_shift_of_ae_at_jumps {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) {Q : DLoc → Prop}
    (hQ : ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), Q f) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), ∀ t : ℝ≥0, 0 < t →
      f.1 t ≠ Function.leftLim f.1 t → Q (DLoc.shift t f) := by
  obtain ⟨J, hJstop, hJcover⟩ := exists_jumpStoppingTimes
  have hJ (n : ℕ) :
      ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), J n f < ⊤ → Q (DLoc.shiftAt (J n) f) := by
    let τ : DLoc → ℝ≥0∞ := J n
    have hstop : IsStoppingTime DLoc.filtration τ := hJstop n
    let A := {f | τ f < ∞}
    have hA : MeasurableSet A :=
      hstop.measurableSpace_le A (DLoc.measurableSet_lt_top_stopped hstop)
    let P : Measure DLoc := stableLocalLaw θ
    have hmap : (P.restrict A).map (DLoc.shiftAt τ) = P A • P :=
      map_shiftAt_restrict_stableLocalLaw hθ hstop
    have hq : ∀ᵐ g ∂(P.restrict A).map (DLoc.shiftAt τ), Q g :=
      hmap.symm ▸ Measure.ae_smul_measure hQ (P A)
    exact (ae_restrict_iff' hA).mp
      (ae_of_ae_map (DLoc.measurable_shiftAt hstop).aemeasurable hq)
  filter_upwards [ae_all_iff.mpr hJ] with f hf t ht hj
  obtain ⟨n, hn⟩ := hJcover f t ht hj
  have hfin : J n f < ⊤ := by rw [hn]; exact WithTop.coe_lt_top _
  have htime : ENNReal.toNNReal (J n f) = t := by simp [hn]
  simpa only [DLoc.shiftAt, htime] using hf n hfin

end BGW.StableTrees.RecordRangeDimensionAux
