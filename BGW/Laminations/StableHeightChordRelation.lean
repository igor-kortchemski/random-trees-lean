/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.Continuous
public import BGW.Laminations.StableExcursion
public import BGW.StableTrees.ExcursionHeightReversal
import BGW.StableTrees.ExcursionHeightJumpClasses
import BGW.Laminations.StableHeightChordRelationAux
import BGW.Laminations.ContinuousCodingClosed

/-!
# Stable height-coded chords

Height chords are consecutive members or the minimum--maximum pair of a continuous-height
minimality class. Reflection conjugates this deterministic relation with endpoint order exchanged.
For `1 < θ < 2`, the module identifies the extrema of the jump classes and proves almost-sure
equality of the height-coded chord relation with the càdlàg first-return relation under
`excLaw θ`.
-/

@[expose] public section

open Set MeasureTheory Filter Topology
open BGW.Skorokhod BGW.StableTrees BGW.ContinuumTrees

namespace BGW.Laminations

namespace StableHeightChordRelationAux

/-- H0--H4 càdlàg regularity pulls back to the first marginal of the joint excursion law. -/
theorem ae_stableLaminationRegularity_excLaw {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ p : D 1 ℝ × C(unitInterval, ℝ) ∂(BGW.StableTrees.excLaw θ).toMeasure,
      DenseJumpTimes p.1 ∧ DistinctIntervalMinima p.1 ∧ DropsAfterPositiveJump p.1 ∧
        DropsBeforePositiveJump p.1 ∧ JumpsBeforeLocalMinimum p.1 := by
  have hlaw : (BGW.StableTrees.excLaw θ).toMeasure.map Prod.fst =
      (BGW.StableTrees.levyExcLaw θ : Measure (D 1 ℝ)) :=
    congrArg ProbabilityMeasure.toMeasure (BGW.StableTrees.excLaw_map_fst θ)
  have hreg : ∀ᵐ Z : D 1 ℝ ∂(BGW.StableTrees.excLaw θ).toMeasure.map Prod.fst,
      DenseJumpTimes Z ∧ DistinctIntervalMinima Z ∧ DropsAfterPositiveJump Z ∧
        DropsBeforePositiveJump Z ∧ JumpsBeforeLocalMinimum Z := by
    rw [hlaw]
    exact ae_stableLaminationRegularity_levyExcLaw hθ
  exact ae_of_ae_map measurable_fst.aemeasurable hreg

/-- Zero endpoint values, zero terminal left limit, strict interior positivity and nonnegative
jumps pull back to the joint excursion first marginal. -/
theorem ae_stablePathRegularity_excLaw {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ p : D 1 ℝ × C(unitInterval, ℝ) ∂(BGW.StableTrees.excLaw θ).toMeasure,
      (p.1 0 = 0 ∧ (∀ t, 0 < t → t < 1 → 0 < p.1 t) ∧ p.1 1 = 0 ∧
        Function.leftLim p.1 ⟨1, zero_le_one, le_rfl⟩ = 0) ∧
        ∀ t, Function.leftLim p.1 t ≤ p.1 t := by
  have hlaw : (BGW.StableTrees.excLaw θ).toMeasure.map Prod.fst =
      (BGW.StableTrees.levyExcLaw θ : Measure (D 1 ℝ)) :=
    congrArg ProbabilityMeasure.toMeasure (BGW.StableTrees.excLaw_map_fst θ)
  have hfst {P : D 1 ℝ → Prop}
      (h : ∀ᵐ Z : D 1 ℝ ∂(BGW.StableTrees.levyExcLaw θ).toMeasure, P Z) :
      ∀ᵐ p : D 1 ℝ × C(unitInterval, ℝ) ∂(BGW.StableTrees.excLaw θ).toMeasure,
        P p.1 := by
    apply ae_of_ae_map measurable_fst.aemeasurable
    rw [hlaw]
    exact h
  filter_upwards [hfst (BGW.StableTrees.levyExcLaw_endpoints_pos ⟨hθ.1, hθ.2.le⟩),
    hfst (ae_leftLim_le_levyExcLaw ⟨hθ.1, hθ.2.le⟩)] with p hp hj
  exact ⟨hp, hj⟩

/-- Reflection conjugates unordered interval minima, exchanging endpoint order. -/
theorem intervalMin_reverseHeight (H : C(unitInterval, ℝ)) (s t : unitInterval) :
    BGW.ContinuumTrees.Coding.intervalMin (reverseHeight H)
        (unitInterval.symm t) (unitInterval.symm s) =
      BGW.ContinuumTrees.Coding.intervalMin H s t := by
  have hu (r : unitInterval) :
      unitInterval.symm r ∈ Set.uIcc (unitInterval.symm t) (unitInterval.symm s) ↔
        r ∈ Set.uIcc s t := by
    simp only [Set.mem_uIcc, unitInterval.symm_le_symm]
    tauto
  apply le_antisymm
  · obtain ⟨r, hr, heq⟩ := Coding.exists_intervalMin H s t
    rw [heq]
    have hle := Coding.intervalMin_le (reverseHeight H)
      (unitInterval.symm t) (unitInterval.symm s) ((hu r).mpr hr)
    simpa [reverseHeight] using hle
  · obtain ⟨q, hq, heq⟩ := Coding.exists_intervalMin (reverseHeight H)
      (unitInterval.symm t) (unitInterval.symm s)
    rw [heq]
    have hle := Coding.intervalMin_le H s t ((hu (unitInterval.symm q)).mp (by simpa using hq))
    simpa [reverseHeight] using hle

/-- Reflection conjugates the continuous minimality relation, exchanging endpoint order. -/
theorem mem_continuousChordRelation_reverseHeight (H : C(unitInterval, ℝ))
    (s t : unitInterval) :
    (unitInterval.symm t, unitInterval.symm s) ∈
        continuousChordRelation (reverseHeight H) ↔
      (s, t) ∈ continuousChordRelation H := by
  obtain ⟨hmin, hmax⟩ := symm_min_max s t
  change (reverseHeight H (min (unitInterval.symm t) (unitInterval.symm s)) =
      reverseHeight H (max (unitInterval.symm t) (unitInterval.symm s)) ∧
    reverseHeight H (min (unitInterval.symm t) (unitInterval.symm s)) =
      Coding.intervalMin (reverseHeight H) _ _) ↔ _
  rw [hmin, hmax, intervalMin_reverseHeight]
  simp only [reverseHeight, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    unitInterval.symm_symm]
  simp only [continuousChordRelation, Set.mem_ofPred_eq]
  change (H (max s t) = H (min s t) ∧ H (max s t) = Coding.intervalMin H s t) ↔
    (H (min s t) = H (max s t) ∧ H (min s t) = Coding.intervalMin H s t)
  constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨h₁.symm, h₁.symm.trans h₂⟩

/-- The normalized pathwise approximation in Remark 4.3(2). -/
def HeightStrictApproximation (H : C(unitInterval, ℝ)) : Prop :=
  ∀ s t : unitInterval, s < t → H s = H t → (∀ r ∈ Ioo s t, H s < H r) →
    ∀ ε > (0 : ℝ), ∃ a b : unitInterval,
      s < a ∧ b < t ∧ dist s a < ε ∧ dist t b < ε ∧
      (a, b) ∈ continuousChordRelation H ∧
      ¬ IsLocalMin H a ∧ ¬ IsLocalMin H b ∧
      ∃ r ∈ Ioo a b, (a, r) ∈ continuousChordRelation H

private theorem exists_left_height_boundary {H : C(unitInterval, ℝ)} {s q : unitInterval}
    (hsq : s < q) {h : ℝ} (hs : H s < h) (hq : h < H q) :
    ∃ a ∈ Ioo s q, H a = h ∧ ¬ IsLocalMin H a ∧ ∀ x ∈ Icc a q, h ≤ H x := by
  let U : Set unitInterval := {x | x < q ∧ H x < h}
  have hsU : s ∈ U := ⟨hsq, hs⟩
  obtain ⟨a, ha⟩ := (isClosed_closure (s := U)).isCompact.exists_isGreatest
    ⟨s, subset_closure hsU⟩
  have ha' : a ≤ q ∧ H a ≤ h := by
    refine closure_minimal ?_ (isClosed_Iic.inter (isClosed_le H.continuous continuous_const)) ha.1
    intro x hx
    exact ⟨hx.1.le, hx.2.le⟩
  have haq : a < q := ha'.1.lt_of_ne (fun hEq => hq.not_ge (hEq ▸ ha'.2))
  have sa : s < a := by
    let _ := nhdsGT_neBot_of_exists_gt ⟨q, hsq⟩
    have hnear : ∀ᶠ x in 𝓝[>] s, H x < h :=
      (H.continuous.continuousAt.eventually (gt_mem_nhds hs)).filter_mono nhdsWithin_le_nhds
    obtain ⟨x, hxh, hx⟩ := (hnear.and (Ioo_mem_nhdsGT hsq)).exists
    exact hx.1.trans_le (ha.2 (subset_closure (show x ∈ U from ⟨hx.2, hxh⟩)))
  have hav : H a = h := by
    refine ha'.2.eq_of_not_lt ?_
    intro hlt
    let _ := nhdsGT_neBot_of_exists_gt ⟨q, haq⟩
    have hnear : ∀ᶠ x in 𝓝[>] a, H x < h :=
      (H.continuous.continuousAt.eventually (gt_mem_nhds hlt)).filter_mono nhdsWithin_le_nhds
    obtain ⟨x, hxh, hx⟩ := (hnear.and (Ioo_mem_nhdsGT haq)).exists
    exact hx.1.not_ge (ha.2 (subset_closure (show x ∈ U from ⟨hx.2, hxh⟩)))
  refine ⟨a, ⟨sa, haq⟩, hav, ?_, ?_⟩
  · intro hlocal
    have hf := mem_closure_iff_frequently.mp ha.1
    exact hf (hlocal.mono fun x hx hxU => hxU.2.not_ge (hav ▸ hx))
  · intro x hx
    rcases hx.1.eq_or_lt with rfl | hax
    · exact hav.ge
    rcases hx.2.lt_or_eq with hxq | rfl
    · exact le_of_not_gt (fun hxh => hax.not_ge
        (ha.2 (subset_closure (show x ∈ U from ⟨hxq, hxh⟩))))
    · exact hq.le

private theorem exists_right_height_boundary {H : C(unitInterval, ℝ)} {q t : unitInterval}
    (hqt : q < t) {h : ℝ} (ht : H t < h) (hq : h < H q) :
    ∃ b ∈ Ioo q t, H b = h ∧ ¬ IsLocalMin H b ∧ ∀ x ∈ Icc q b, h ≤ H x := by
  have hts : reverseHeight H (unitInterval.symm t) < h := by
    simpa [reverseHeight] using ht
  have hqs : h < reverseHeight H (unitInterval.symm q) := by
    simpa [reverseHeight] using hq
  obtain ⟨a, ha, hav, hna, hbound⟩ := exists_left_height_boundary (H := reverseHeight H)
    (unitInterval.symm_lt_symm.mpr hqt) hts hqs
  refine ⟨unitInterval.symm a, ⟨?_, ?_⟩, hav, ?_, ?_⟩
  · exact unitInterval.lt_symm_comm.mp ha.2
  · exact unitInterval.symm_lt_comm.mp ha.1
  · intro hb
    exact hna (hb.comp_continuous unitInterval.continuous_symm.continuousAt)
  · intro x hx
    have hx' : unitInterval.symm x ∈ Icc a (unitInterval.symm q) :=
      ⟨unitInterval.le_symm_comm.mp hx.2, unitInterval.symm_le_symm.mpr hx.1⟩
    simpa only [reverseHeight, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      unitInterval.symm_symm] using hbound _ hx'

/-- Every open time window contains two interior times with a strict height drop. -/
def HeightDropsDensely (H : C(unitInterval, ℝ)) : Prop :=
  ∀ s t : unitInterval, s < t →
    ∃ q ∈ Ioo s t, ∃ v ∈ Ioo q t, H v < H q

/-- A dense set of strict drops gives the inward approximation of every consecutive chord. -/
theorem heightStrictApproximation_of_drops {H : C(unitInterval, ℝ)}
    (hdrop : HeightDropsDensely H) : HeightStrictApproximation H := by
  intro s t hst hend hstrict ε hε
  obtain ⟨z, hsz, hzt⟩ := exists_between hst
  obtain ⟨c, hc, hscd⟩ : ∃ c ∈ Ioo s z, dist c s < ε := by
    let _ := nhdsGT_neBot_of_exists_gt ⟨z, hsz⟩
    have hi : ∀ᶠ x in 𝓝[>] s, x ∈ Ioo s z := Ioo_mem_nhdsGT hsz
    exact (hi.and (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds s hε))).exists
  obtain ⟨d, hd, hdtd⟩ : ∃ d ∈ Ioo z t, dist d t < ε := by
    let _ := nhdsLT_neBot_of_exists_lt ⟨z, hzt⟩
    have hi : ∀ᶠ x in 𝓝[<] t, x ∈ Ioo z t := Ioo_mem_nhdsLT hzt
    exact (hi.and (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hε))).exists
  have hcd := hc.2.trans hd.1
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hcd.le) H.continuous.continuousOn
  have hsm := hstrict m ⟨hc.1.trans_le hm.1, hm.2.trans_lt hd.2⟩
  have hsm' : ∀ᶠ x in 𝓝 s, H x < H m :=
    H.continuous.continuousAt.eventually (gt_mem_nhds hsm)
  obtain ⟨e, hse, hnear⟩ := exists_Ico_subset_of_mem_nhds hsm' ⟨c, hc.1⟩
  obtain ⟨q, hq, w, hw, hwval⟩ := hdrop s (min e c) (lt_min hse hc.1)
  have hqc := hq.2.trans_le (min_le_right e c)
  have hqm : H q < H m := hnear ⟨hq.1.le, hq.2.trans_le (min_le_left e c)⟩
  obtain ⟨v, hv, hvmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hqc.le) H.continuous.continuousOn
  have hvq : H v < H q :=
    (hvmin (show w ∈ Icc q c from ⟨hw.1.le, hw.2.le.trans (min_le_right _ _)⟩)).trans_lt hwval
  have hvm := hvq.trans hqm
  have hsv := hstrict v ⟨hq.1.trans_le hv.1, hv.2.trans_lt (hcd.trans hd.2)⟩
  obtain ⟨a, ha, hav, hna, hleft⟩ := exists_left_height_boundary (H := H)
    hq.1 hsv hvq
  obtain ⟨b, hb, hbv, hnb, hright⟩ := exists_right_height_boundary (H := H)
    hd.2 (hend ▸ hsv) (hvm.trans_le (hmin (right_mem_Icc.mpr hcd.le)))
  have havb : v ∈ Ioo a b := ⟨ha.2.trans_le hv.1, hv.2.trans_lt (hcd.trans hb.1)⟩
  have hall (x : unitInterval) (hx : x ∈ Icc a b) : H v ≤ H x := by
    by_cases hxq : x ≤ q
    · exact hleft x ⟨hx.1, hxq⟩
    by_cases hxc : x ≤ c
    · exact hvmin ⟨le_of_not_ge hxq, hxc⟩
    by_cases hxd : x ≤ d
    · exact hvm.le.trans (hmin ⟨le_of_not_ge hxc, hxd⟩)
    · exact hright x ⟨le_of_not_ge hxd, hx.2⟩
  refine ⟨a, b, ha.1, hb.2, ?_, ?_, ?_, hna, hnb, v, havb, ?_⟩
  · have hsa : (s : ℝ) ≤ a := ha.1.le
    have hsc : (s : ℝ) ≤ c := hc.1.le
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hsa)]
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hsc)] at hscd
    have hle : (a : ℝ) ≤ c := (ha.2.trans hqc).le
    linarith
  · have hbt : (b : ℝ) ≤ t := hb.2.le
    have hdt : (d : ℝ) ≤ t := hd.2.le
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hbt)]
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hdt)] at hdtd
    have hle : (d : ℝ) ≤ b := hb.1.le
    linarith
  · exact mem_continuousChordRelation_of_le H (havb.1.trans havb.2).le
      (hav.trans hbv.symm) (fun x hx => hav.symm ▸ hall x hx)
  · exact mem_continuousChordRelation_of_le H havb.1.le hav
      (fun x hx => hav.symm ▸ hall x ⟨hx.1, hx.2.trans havb.2.le⟩)

end StableHeightChordRelationAux

/-- Consecutive members, together with the minimum--maximum pair, of each continuous-height
minimality class. The diagonal belongs through the vacuous strict-interior clause. For constant
`H`, the relation contains every diagonal and both orientations of the pair with endpoints `0`
and `1`. -/
def heightChordRelation (H : C(unitInterval, ℝ)) : Set (unitInterval × unitInterval) :=
  {p | p ∈ continuousChordRelation H ∧
    ((∀ r ∈ Ioo (min p.1 p.2) (max p.1 p.2), H p.1 < H r) ∨
      (∀ r : unitInterval, (p.1, r) ∈ continuousChordRelation H →
        min p.1 p.2 ≤ r ∧ r ≤ max p.1 p.2))}

/-- Unfold membership in the height-coded chord relation. -/
theorem mem_heightChordRelation_iff (H : C(unitInterval, ℝ)) (s t : unitInterval) :
    (s, t) ∈ heightChordRelation H ↔
      (s, t) ∈ continuousChordRelation H ∧
        ((∀ r ∈ Ioo (min s t) (max s t), H s < H r) ∨
          (∀ r : unitInterval, (s, r) ∈ continuousChordRelation H →
            min s t ≤ r ∧ r ≤ max s t)) := by
  rfl

/-- Every diagonal pair belongs to the height-coded chord relation. -/
@[simp] theorem heightChordRelation_refl (H : C(unitInterval, ℝ)) (s : unitInterval) :
    (s, s) ∈ heightChordRelation H := by
  refine ⟨continuousChordRelation_refl H s, Or.inl ?_⟩
  simp

/-- The height-coded chord relation is symmetric in its two endpoint times. -/
@[simp] theorem heightChordRelation_symm (H : C(unitInterval, ℝ)) {s t : unitInterval} :
    (s, t) ∈ heightChordRelation H ↔ (t, s) ∈ heightChordRelation H := by
  have hval {a b : unitInterval} (h : (a, b) ∈ continuousChordRelation H) : H a = H b := by
    rcases le_total a b with hab | hba
    · simpa [min_eq_left hab, max_eq_right hab] using h.1
    · simpa [min_eq_right hba, max_eq_left hba] using h.1.symm
  have forward {a b : unitInterval} (h : (a, b) ∈ heightChordRelation H) :
      (b, a) ∈ heightChordRelation H := by
    rcases h with ⟨hp, h | h⟩
    · refine ⟨(continuousChordRelation_symm H).mp hp, Or.inl ?_⟩
      simpa only [min_comm b a, max_comm b a, hval hp] using h
    · refine ⟨(continuousChordRelation_symm H).mp hp, Or.inr ?_⟩
      intro r hbr
      simpa only [min_comm b a, max_comm b a] using
        h r (StableHeightChordRelationAux.continuousChordRelation_trans H hp hbr)
  exact ⟨forward, forward⟩

/-- Height-coded chords are continuous minimality chords. -/
theorem heightChordRelation_subset (H : C(unitInterval, ℝ)) :
    heightChordRelation H ⊆ continuousChordRelation H := by
  intro p hp
  exact hp.1

private theorem mem_continuousChordRelation_iff_mem_excursionHeightClass
    (H : C(unitInterval, ℝ)) (u r : unitInterval) :
    (u, r) ∈ continuousChordRelation H ↔ r ∈ excursionHeightClass H u := by
  constructor
  · intro h
    have heq : H r = H u := by
      rcases le_total u r with hur | hru
      · simpa only [min_eq_left hur, max_eq_right hur] using h.1.symm
      · simpa only [min_eq_right hru, max_eq_left hru] using h.1
    refine ⟨heq, fun v hv => ?_⟩
    rcases le_total u r with hur | hru
    · exact StableHeightChordRelationAux.height_le_of_mem_continuousChordRelation H hur h
        (by simpa only [Set.uIcc_of_le hur] using hv)
    · have hle := StableHeightChordRelationAux.height_le_of_mem_continuousChordRelation H hru
        ((continuousChordRelation_symm H).mpr h) (by simpa only [Set.uIcc_of_ge hru] using hv)
      simpa only [heq] using hle
  · rintro ⟨heq, hmin⟩
    rcases le_total u r with hur | hru
    · apply StableHeightChordRelationAux.mem_continuousChordRelation_of_le H hur heq.symm
      intro v hv
      exact hmin v (by simpa only [Set.uIcc_of_le hur] using hv)
    · apply (continuousChordRelation_symm H).mpr
      apply StableHeightChordRelationAux.mem_continuousChordRelation_of_le H hru heq
      intro v hv
      simpa only [heq] using hmin v (by simpa only [Set.uIcc_of_ge hru] using hv)

/-- Failure of strict interior excess produces a third member of the same height class. -/
private theorem exists_third_mem_of_not_strict {H : C(unitInterval, ℝ)}
    {s t : unitInterval} (hst : s < t) (hp : (s, t) ∈ continuousChordRelation H)
    (hn : ¬ ∀ r ∈ Ioo s t, H s < H r) :
    ∃ r ∈ Ioo s t, (s, r) ∈ continuousChordRelation H := by
  push Not at hn
  obtain ⟨r, hr, hle⟩ := hn
  have hlow := StableHeightChordRelationAux.height_le_of_mem_continuousChordRelation H
    hst.le hp (Set.mem_Icc.mpr ⟨hr.1.le, hr.2.le⟩)
  have heq : H s = H r := le_antisymm hlow hle
  refine ⟨r, hr, StableHeightChordRelationAux.mem_continuousChordRelation_of_le H
    hr.1.le heq (fun q hq => ?_)⟩
  exact StableHeightChordRelationAux.height_le_of_mem_continuousChordRelation H hst.le hp
    (Set.mem_Icc.mpr ⟨hq.1, hq.2.trans hr.2.le⟩)

open StableHeightChordRelationAux in
/-- An interior class member and an exterior one would impose conflicting conditions on every
sufficiently close chord. -/
private theorem mem_heightChordRelation_of_tendsto_of_lt {H : C(unitInterval, ℝ)}
    {x : ℕ → unitInterval × unitInterval} {s t : unitInterval}
    (hx : ∀ n, x n ∈ heightChordRelation H) (hl : Tendsto x atTop (𝓝 (s, t)))
    (hst : s < t) : (s, t) ∈ heightChordRelation H := by
  have hp := (BrownianAux.isClosed_continuousChordRelation H).isSeqClosed
    (fun n => heightChordRelation_subset H (hx n)) hl
  have hs := hl.fst_nhds
  have ht := hl.snd_nhds
  refine (mem_heightChordRelation_iff H s t).2 ⟨hp, ?_⟩
  rw [min_eq_left hst.le, max_eq_right hst.le]
  by_cases hi : ∀ r ∈ Ioo s t, H s < H r
  · exact Or.inl hi
  right
  obtain ⟨r, hr, hsr⟩ := exists_third_mem_of_not_strict hst hp hi
  have hsrval : H s = H r := by
    simpa only [min_eq_left hr.1.le, max_eq_right hr.1.le] using hsr.1
  intro w hsw
  have hwindow : ∀ᶠ n in atTop, (x n).1 < r ∧ r < (x n).2 :=
    (hs.eventually (gt_mem_nhds hr.1)).and (ht.eventually (lt_mem_nhds hr.2))
  constructor
  · by_contra! hws
    have hwr := continuousChordRelation_trans H (continuousChordRelation_symm H |>.mp hsw) hsr
    have hws' := hs.eventually (lt_mem_nhds hws)
    obtain ⟨n, hn, hwx⟩ := (hwindow.and hws').exists
    have hxy := heightChordRelation_subset H (hx n)
    have hxy' := hn.1.le.trans hn.2.le
    have hval : H (x n).1 = H s := by
      have hu := height_le_of_mem_continuousChordRelation H hxy' hxy ⟨hn.1.le, hn.2.le⟩
      have hd := height_le_of_mem_continuousChordRelation H (hws.trans hr.1).le hwr
        ⟨hwx.le, hn.1.le⟩
      have hwval : H w = H s := by
        simpa only [min_eq_right hws.le, max_eq_left hws.le] using hsw.1
      linarith
    rcases ((mem_heightChordRelation_iff H _ _).mp (hx n)).2 with hstrict | hext
    · exact (not_lt_of_ge (hval.trans hsrval).ge)
        (hstrict r (by
          rw [min_eq_left hxy', max_eq_right hxy']
          exact Set.mem_Ioo.mpr hn))
    · have hwval : H w = H s := by
        simpa only [min_eq_right hws.le, max_eq_left hws.le] using hsw.1
      have hwx' := mem_continuousChordRelation_of_le H hwx.le (hwval.trans hval.symm)
        (fun q hq => height_le_of_mem_continuousChordRelation H (hws.trans hr.1).le hwr
          ⟨hq.1, hq.2.trans hn.1.le⟩)
      have h := (hext w ((continuousChordRelation_symm H).mp hwx')).1
      rw [min_eq_left hxy'] at h
      exact hwx.not_ge h
  · by_contra! htw
    have hrw := continuousChordRelation_trans H (continuousChordRelation_symm H |>.mp hsr) hsw
    have hxw' := ht.eventually (gt_mem_nhds htw)
    obtain ⟨n, hn, hxw⟩ := (hwindow.and hxw').exists
    have hxy' := hn.1.le.trans hn.2.le
    have hxy := heightChordRelation_subset H (hx n)
    have hxyval : H (x n).1 = H (x n).2 := by
      simpa only [min_eq_left hxy', max_eq_right hxy'] using hxy.1
    have hval : H (x n).1 = H s := by
      have hu := height_le_of_mem_continuousChordRelation H hxy' hxy ⟨hn.1.le, hn.2.le⟩
      have hd := height_le_of_mem_continuousChordRelation H (hr.2.trans htw).le hrw
        ⟨hn.2.le, hxw.le⟩
      linarith
    have hwval : H s = H w := by
      simpa only [min_eq_left (hst.trans htw).le, max_eq_right (hst.trans htw).le] using hsw.1
    rcases ((mem_heightChordRelation_iff H _ _).mp (hx n)).2 with hstrict | hext
    · exact (not_lt_of_ge (hval.trans hsrval).ge)
        (hstrict r (by
          rw [min_eq_left hxy', max_eq_right hxy']
          exact Set.mem_Ioo.mpr hn))
    · have hxw'' := mem_continuousChordRelation_of_le H hxw.le
        (hxyval.symm.trans (hval.trans hwval)) (fun q hq => by
          rw [← hxyval, hval, hsrval]
          exact height_le_of_mem_continuousChordRelation H (hr.2.trans htw).le hrw
            ⟨hn.2.le.trans hq.1, hq.2⟩)
      have h := (hext w (continuousChordRelation_trans H hxy hxw'')).2
      rw [max_eq_right hxy'] at h
      exact hxw.not_ge h

/-- The height-coded chord relation is closed in the product topology. -/
theorem isClosed_heightChordRelation (H : C(unitInterval, ℝ)) :
    IsClosed (heightChordRelation H) := by
  apply IsSeqClosed.isClosed
  rintro x ⟨s, t⟩ hx hl
  rcases lt_trichotomy s t with hst | rfl | hts
  · exact mem_heightChordRelation_of_tendsto_of_lt hx hl hst
  · exact heightChordRelation_refl H s
  · exact (heightChordRelation_symm H).mp
      (mem_heightChordRelation_of_tendsto_of_lt
        (x := fun n => ((x n).2, (x n).1))
        (fun n => (heightChordRelation_symm H).mp (hx n))
        (hl.snd_nhds.prodMk_nhds hl.fst_nhds) hts)

/-- Pointwise form of Proposition 4.4 used by the deterministic relation reductions. -/
private def HeightJumpExtrema (Z : D 1 ℝ) (H : C(unitInterval, ℝ)) : Prop :=
  (∀ u : unitInterval,
    (∃ s ∈ {r | (u, r) ∈ continuousChordRelation H},
      ∃ t ∈ {r | (u, r) ∈ continuousChordRelation H}, s ≠ t ∧ s ≠ u ∧ t ≠ u) →
      ∃ a ∈ {r | (u, r) ∈ continuousChordRelation H}, 0 < pathJump Z a) ∧
    ∀ a : unitInterval, 0 < pathJump Z a →
      ∃ b : unitInterval, IsFirstReturn Z a b ∧
        Set.Infinite {r | (a, r) ∈ continuousChordRelation H} ∧
        IsLeast {r | (a, r) ∈ continuousChordRelation H} a ∧
        IsGreatest {r | (a, r) ∈ continuousChordRelation H} b

/-- Proposition 4.4 sends every jump-generated càdlàg chord to a height chord. -/
private theorem jumpCadlagChordRelation_subset_heightChordRelation {Z : D 1 ℝ}
    {H : C(unitInterval, ℝ)} (hb : HeightJumpExtrema Z H) :
    jumpCadlagChordRelation Z ⊆ heightChordRelation H := by
  rintro ⟨a, b⟩ (h | ⟨hja, hfr⟩ | ⟨hjb, hfr⟩)
  · change a = b at h
    subst b
    exact heightChordRelation_refl H a
  · change 0 < pathJump Z a at hja
    change IsFirstReturn Z a b at hfr
    obtain ⟨c, hfrc, hinf, hleast, hgreatest⟩ := hb.2 a hja
    have hbc : b = c := Subtype.ext (hfr.2.trans hfrc.2.symm)
    subst c
    refine ⟨hgreatest.1, Or.inr ?_⟩
    intro r har
    change min a b ≤ r ∧ r ≤ max a b
    have ha := hleast.2 har
    have hab := hgreatest.2 har
    rw [min_eq_left hfr.1.le, max_eq_right hfr.1.le]
    exact ⟨ha, hab⟩
  · apply (heightChordRelation_symm H).mpr
    change 0 < pathJump Z b at hjb
    change IsFirstReturn Z b a at hfr
    obtain ⟨c, hfrc, hinf, hleast, hgreatest⟩ := hb.2 b hjb
    have hac : a = c := Subtype.ext (hfr.2.trans hfrc.2.symm)
    subst c
    refine ⟨hgreatest.1, Or.inr ?_⟩
    intro r hbr
    change min b a ≤ r ∧ r ≤ max b a
    have hb' := hleast.2 hbr
    have hba := hgreatest.2 hbr
    rw [min_eq_left hfr.1.le, max_eq_right hfr.1.le]
    exact ⟨hb', hba⟩

/-- An extrema chord whose class has three members is a first-return chord under the bridge. -/
private theorem mem_cadlagChordRelation_of_extrema {Z : D 1 ℝ}
    {H : C(unitInterval, ℝ)} {s t : unitInterval}
    (hp : (s, t) ∈ continuousChordRelation H)
    (hext : ∀ r : unitInterval, (s, r) ∈ continuousChordRelation H → s ≤ r ∧ r ≤ t)
    (hb : HeightJumpExtrema Z H)
    (hthree : ∃ a ∈ {r | (s, r) ∈ continuousChordRelation H},
      ∃ b ∈ {r | (s, r) ∈ continuousChordRelation H}, a ≠ b ∧ a ≠ s ∧ b ≠ s) :
    (s, t) ∈ cadlagChordRelation Z := by
  obtain ⟨a, ha, hja⟩ := hb.1 s hthree
  obtain ⟨c, hfr, hinf, hlea, hgta⟩ := hb.2 a hja
  have hsleast : IsLeast {r | (s, r) ∈ continuousChordRelation H} s := by
    refine ⟨continuousChordRelation_refl H s, ?_⟩
    intro r hr
    exact (hext r hr).1
  have htgreatest : IsGreatest {r | (s, r) ∈ continuousChordRelation H} t := by
    refine ⟨hp, ?_⟩
    intro r hr
    exact (hext r hr).2
  have hsa : s = a := le_antisymm (hsleast.2 ha)
    (hlea.2 ((continuousChordRelation_symm H).mpr ha))
  have hat : (a, t) ∈ continuousChordRelation H :=
    StableHeightChordRelationAux.continuousChordRelation_trans H
      ((continuousChordRelation_symm H).mpr ha) hp
  have hsc : (s, c) ∈ continuousChordRelation H :=
    StableHeightChordRelationAux.continuousChordRelation_trans H ha hgta.1
  have htc : t = c := le_antisymm (hgta.2 hat) (htgreatest.2 hsc)
  subst a
  subst c
  exact Or.inr (Or.inl hfr)

open StableHeightChordRelationAux in
private theorem mem_cadlagChordRelation_of_strict {Z : D 1 ℝ} {H : C(unitInterval, ℝ)}
    (hc : IsClosed (cadlagChordRelation Z)) (hb : HeightJumpExtrema Z H)
    (ha : HeightStrictApproximation H) {s t : unitInterval} (hst : s < t)
    (hp : (s, t) ∈ continuousChordRelation H)
    (hi : ∀ r ∈ Ioo s t, H s < H r) : (s, t) ∈ cadlagChordRelation Z := by
  have hend : H s = H t := by
    simpa only [min_eq_left hst.le, max_eq_right hst.le] using hp.1
  rw [← hc.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨a, b, _, _, hsa, htb, hab, hna, hnb, r, hr, har⟩ := ha s t hst hend hi ε hε
  refine ⟨(a, b), ?_, ?_⟩
  · exact mem_cadlagChordRelation_of_extrema hab
      (class_bounds_of_not_isLocalMin (hr.1.trans hr.2) hab hna hnb) hb
      ⟨b, hab, r, har, hr.2.ne', (hr.1.trans hr.2).ne', hr.1.ne'⟩
  · exact max_lt hsa htb

open StableHeightChordRelationAux in
private theorem heightChordRelation_subset_cadlagChordRelation {Z : D 1 ℝ}
    {H : C(unitInterval, ℝ)} (hc : IsClosed (cadlagChordRelation Z))
    (hb : HeightJumpExtrema Z H) (ha : HeightStrictApproximation H) :
    heightChordRelation H ⊆ cadlagChordRelation Z := by
  have ordered (s t : unitInterval) (hst : s < t) (h : (s, t) ∈ heightChordRelation H) :
      (s, t) ∈ cadlagChordRelation Z := by
    rcases (mem_heightChordRelation_iff H s t).mp h with ⟨hp, hi⟩
    rw [min_eq_left hst.le, max_eq_right hst.le] at hi
    by_cases hstrict : ∀ r ∈ Ioo s t, H s < H r
    · exact mem_cadlagChordRelation_of_strict hc hb ha hst hp hstrict
    · have hext := hi.resolve_left hstrict
      obtain ⟨r, hr, har⟩ := exists_third_mem_of_not_strict hst hp hstrict
      exact mem_cadlagChordRelation_of_extrema hp hext hb
        ⟨t, hp, r, har, hr.2.ne', hst.ne', hr.1.ne'⟩
  rintro ⟨s, t⟩ hp
  rcases lt_trichotomy s t with hst | rfl | hts
  · exact ordered s t hst hp
  · exact cadlagChordRelation_refl Z s
  · exact (cadlagChordRelation_symm Z).mp (ordered t s hts ((heightChordRelation_symm H).mp hp))

open StableHeightChordRelationAux in
/-- On a nondecreasing height window, the jump extrema force first returns to exit the window.
The walk's immediate drops after jumps rule this out. -/
private theorem heightDropsDensely_of_bridge {Z : D 1 ℝ} {H : C(unitInterval, ℝ)}
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t) (hdense : DenseJumpTimes Z)
    (hafter : DropsAfterPositiveJump Z) (hb : HeightJumpExtrema Z H) :
    HeightDropsDensely H := by
  have jump_in (u v : unitInterval) (huv : u < v) :
      ∃ a ∈ Ioo u v, 0 < pathJump Z a := by
    obtain ⟨w, hw⟩ := exists_between huv
    obtain ⟨a, ha, hne⟩ := dense_iff_inter_open.mp hdense (Ioo u v) isOpen_Ioo ⟨w, hw⟩
    exact ⟨a, ha, lt_of_le_of_ne (sub_nonneg.mpr (hjump a)) hne.symm⟩
  intro s t hst
  by_contra! hmono
  have returns_after {a : unitInterval} (ha : a ∈ Ioo s t) (hja : 0 < pathJump Z a) :
      ∃ b, t ≤ b ∧ IsFirstReturn Z a b := by
    obtain ⟨b, hfr, _, _, hgreatest⟩ := hb.2 a hja
    refine ⟨b, ?_, hfr⟩
    by_contra! hbt
    obtain ⟨c, hc, hjc⟩ := jump_in a b hfr.1
    have hab : (a, b) ∈ continuousChordRelation H := hgreatest.1
    have hval : H a = H b := by
      simpa only [min_eq_left hfr.1.le, max_eq_right hfr.1.le] using hab.1
    have hac : (a, c) ∈ continuousChordRelation H := by
      apply mem_continuousChordRelation_of_le H hc.1.le
      · have hcb := hmono c ⟨ha.1.trans hc.1, hc.2.trans hbt⟩ b ⟨hc.2, hbt⟩
        have hac := hmono a ha c ⟨hc.1, hc.2.trans hbt⟩
        exact le_antisymm hac (hcb.trans hval.ge)
      · intro r hr
        exact height_le_of_mem_continuousChordRelation H hfr.1.le hab
          ⟨hr.1, hr.2.trans hc.2.le⟩
    obtain ⟨_, _, _, hcleast, _⟩ := hb.2 c hjc
    exact hc.1.not_ge (hcleast.2 ((continuousChordRelation_symm H).mp hac))
  obtain ⟨a, ha, hja⟩ := jump_in s t hst
  obtain ⟨q, haq, hqt⟩ := exists_between ha.2
  have hε : 0 < (q : ℝ) - a := sub_pos.mpr haq
  have hε' : (q : ℝ) - a ≤ 1 - a := sub_le_sub_right q.2.2 _
  have hbelow := hafter a (bot_le.trans_lt ha.1) (ha.2.trans_le le_top) hja _ hε hε'
  rw [show (a : ℝ) + ((q : ℝ) - a) = q by ring] at hbelow
  have hne : {x : unitInterval | (x : ℝ) ∈ Icc (a : ℝ) q}.Nonempty :=
    ⟨a, ⟨le_rfl, haq.le⟩⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, hxa⟩ := exists_lt_of_csInf_lt (hne.image Z) hbelow
  have hax : a < x := hx.1.lt_of_ne (fun h => hxa.ne (congrArg Z (Subtype.ext h)).symm)
  have hxt : x < t := (show x ≤ q from hx.2).trans_lt hqt
  have hnear : ∀ᶠ r in 𝓝[>] a, Z x < Z r :=
    (isCadlag Z).isRightContinuous a |>.eventually (lt_mem_nhds hxa)
  obtain ⟨v, hav, hv⟩ := (nhdsGT_basis_of_exists_gt ⟨x, hax⟩).mem_iff.mp hnear
  obtain ⟨c, hc, hjc⟩ := jump_in a (min v x) (lt_min hav hax)
  have hcx := hc.2.trans_le (min_le_right v x)
  obtain ⟨b, htb, hfr⟩ := returns_after ⟨ha.1.trans hc.1, hcx.trans hxt⟩ hjc
  have hstrict := ((isFirstReturn_iff Z hjump).mp hfr).2.2 x ⟨hcx, hxt.trans_le htb⟩
  apply hstrict.not_ge
  let _ := nhdsLT_neBot_of_exists_lt ⟨a, hc.1⟩
  apply ge_of_tendsto ((isCadlag Z).tendsto_nhdsLT_leftLim c)
  filter_upwards [Ioo_mem_nhdsLT hc.1] with r hr
  exact (hv ⟨hr.1, hr.2.trans (hc.2.trans_le (min_le_left v x))⟩).le

open StableHeightChordRelationAux in
private theorem chordRelation_eq_of_bridge {Z : D 1 ℝ} {H : C(unitInterval, ℝ)}
    (hZ0 : Z 0 = 0) (hZ1 : Z 1 = 0) (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t)
    (hdense : DenseJumpTimes Z) (hmin : DistinctIntervalMinima Z)
    (hafter : DropsAfterPositiveJump Z) (hbefore : DropsBeforePositiveJump Z)
    (hlocal : JumpsBeforeLocalMinimum Z)
    (hb : HeightJumpExtrema Z H) :
    cadlagChordRelation Z = heightChordRelation H := by
  have hdrops := heightDropsDensely_of_bridge hjump hdense hafter hb
  have ha := heightStrictApproximation_of_drops hdrops
  refine Subset.antisymm ?_ (heightChordRelation_subset_cadlagChordRelation
    (isClosed_cadlagChordRelation Z hZ0 hZ1 hZpos hjump hmin hafter hbefore hlocal) hb ha)
  rw [← closure_jumpCadlagChordRelation Z hZ0 hZ1 hZpos hjump hdense hmin hafter hbefore hlocal]
  exact closure_minimal (jumpCadlagChordRelation_subset_heightChordRelation hb)
    (isClosed_heightChordRelation H)

/-- On one full-measure joint-law event, every height class with three distinct times contains a
positive jump, and every positive jump has a first return whose height class is infinite and has
the jump and return as least and greatest elements. -/
theorem ae_heightChordRelation_jump_extrema {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ p : D 1 ℝ × C(unitInterval, ℝ) ∂(excLaw θ).toMeasure,
      (∀ u : unitInterval,
        (∃ s ∈ {r | (u, r) ∈ continuousChordRelation p.2},
          ∃ t ∈ {r | (u, r) ∈ continuousChordRelation p.2},
            s ≠ t ∧ s ≠ u ∧ t ≠ u) →
          ∃ a ∈ {r | (u, r) ∈ continuousChordRelation p.2}, 0 < pathJump p.1 a) ∧
        ∀ a : unitInterval, 0 < pathJump p.1 a →
          ∃ b : unitInterval,
            IsFirstReturn p.1 a b ∧
              Set.Infinite {r | (a, r) ∈ continuousChordRelation p.2} ∧
              IsLeast {r | (a, r) ∈ continuousChordRelation p.2} a ∧
              IsGreatest {r | (a, r) ∈ continuousChordRelation p.2} b := by
  filter_upwards [ae_excursionHeight_jumpClasses hθ,
    StableHeightChordRelationAux.ae_stablePathRegularity_excLaw hθ] with p hclasses hpath
  obtain ⟨_, hjump⟩ := hpath
  have hclass (u : unitInterval) :
      {r | (u, r) ∈ continuousChordRelation p.2} = excursionHeightClass p.2 u := by
    ext r
    exact mem_continuousChordRelation_iff_mem_excursionHeightClass p.2 u r
  refine ⟨?_, ?_⟩
  · intro u hu
    have hu' : ∃ s ∈ excursionHeightClass p.2 u, ∃ t ∈ excursionHeightClass p.2 u,
        s ≠ t ∧ s ≠ u ∧ t ≠ u := by
      simpa only [mem_continuousChordRelation_iff_mem_excursionHeightClass] using hu
    obtain ⟨a, ha, hjump_a⟩ := hclasses.1 u hu'
    exact ⟨a, (mem_continuousChordRelation_iff_mem_excursionHeightClass p.2 u a).mpr ha,
      hjump_a⟩
  · intro a ha
    obtain ⟨b, hfr, hinf, hrecord, hleft, hright⟩ := hclasses.2 a ha
    have hfr' := (isFirstReturn_iff p.1 hjump).mp hfr
    have hlea : Function.leftLim p.1 a ≤ p.1 a := by
      change 0 < p.1 a - Function.leftLim p.1 a at ha
      linarith
    have hrecord_b : p.1 b = unitWindowInf p.1 a b := by
      change p.1 b = cadlagWindowInf p.1 a b
      apply le_antisymm
      · apply le_cadlagWindowInf p.1 ⟨b, hfr.1.le, le_rfl⟩
        intro x hx
        change x ∈ Icc a b at hx
        rcases hx.1.eq_or_lt with rfl | hax
        · exact hfr'.2.1.le.trans hlea
        rcases hx.2.eq_or_lt with rfl | hxb
        · exact le_rfl
        · exact hfr'.2.1.le.trans (hfr'.2.2 x ⟨hax, hxb⟩).le
      · exact cadlagWindowInf_le p.1 (t := b) ⟨hfr.1.le, le_rfl⟩
    have hbmem : b ∈ excursionHeightClass p.2 a := by
      refine ⟨(hrecord b ⟨hfr.1.le, le_rfl⟩).2.mpr hrecord_b, ?_⟩
      intro r hr
      rw [Set.uIcc_of_le hfr.1.le] at hr
      exact (hrecord r hr).1
    refine ⟨b, hfr, ?_, ?_, ?_⟩
    · rw [hclass a]
      exact hinf
    · refine ⟨continuousChordRelation_refl p.2 a, ?_⟩
      intro r hr
      by_contra! hra
      obtain ⟨v, hv, hvlt⟩ := hleft r hra
      have hr' := (mem_continuousChordRelation_iff_mem_excursionHeightClass p.2 a r).mp hr
      exact hvlt.not_ge (hr'.2 v (Set.mem_uIcc_of_ge hv.1 hv.2))
    · refine ⟨(mem_continuousChordRelation_iff_mem_excursionHeightClass p.2 a b).mpr hbmem,
        ?_⟩
      intro r hr
      by_contra! hbr
      obtain ⟨v, hv, hvlt⟩ := hright r hbr
      have hr' := (mem_continuousChordRelation_iff_mem_excursionHeightClass p.2 a r).mp hr
      exact hvlt.not_ge (hr'.2 v (Set.mem_uIcc_of_le (hfr.1.le.trans hv.1) hv.2))

/-- The càdlàg first-return relation and the height-coded chord relation coincide almost surely
under the normalized joint excursion law. -/
theorem ae_cadlagChordRelation_eq_heightChordRelation {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ p : D 1 ℝ × C(unitInterval, ℝ) ∂(excLaw θ).toMeasure,
      cadlagChordRelation p.1 = heightChordRelation p.2 := by
  filter_upwards [StableHeightChordRelationAux.ae_stableLaminationRegularity_excLaw hθ,
    StableHeightChordRelationAux.ae_stablePathRegularity_excLaw hθ,
    ae_heightChordRelation_jump_extrema hθ] with p hreg hpath hb
  obtain ⟨hdense, hmin, hafter, hbefore, hlocal⟩ := hreg
  obtain ⟨⟨h0, hpos, h1, _⟩, hjump⟩ := hpath
  exact chordRelation_eq_of_bridge h0 h1 hpos hjump hdense hmin hafter hbefore hlocal hb

/-- Time reversal conjugates the height-coded chord relation, with the endpoint order exchanged.
This is the deterministic symmetry needed to exchange the separated endpoint projections. -/
theorem mem_heightChordRelation_reverseHeight (H : C(unitInterval, ℝ))
    (s t : unitInterval) :
    (unitInterval.symm t, unitInterval.symm s) ∈
        heightChordRelation (reverseHeight H) ↔
      (s, t) ∈ heightChordRelation H := by
  let σ := unitInterval.symm
  obtain ⟨hmin, hmax⟩ := StableHeightChordRelationAux.symm_min_max s t
  have hC := StableHeightChordRelationAux.mem_continuousChordRelation_reverseHeight H s t
  have hval {a b : unitInterval} (h : (a, b) ∈ continuousChordRelation H) : H a = H b := by
    rcases le_total a b with hab | hba
    · simpa [min_eq_left hab, max_eq_right hab] using h.1
    · simpa [min_eq_right hba, max_eq_left hba] using h.1.symm
  have hI (r : unitInterval) :
      σ r ∈ Ioo (σ (max s t)) (σ (min s t)) ↔ r ∈ Ioo (min s t) (max s t) := by
    constructor
    · intro hr
      exact ⟨unitInterval.symm_lt_symm.mp hr.2, unitInterval.symm_lt_symm.mp hr.1⟩
    · intro hr
      exact ⟨unitInterval.symm_lt_symm.mpr hr.2, unitInterval.symm_lt_symm.mpr hr.1⟩
  constructor
  · rintro ⟨hp, h | h⟩
    · refine ⟨hC.mp hp, Or.inl ?_⟩
      rw [hmin, hmax] at h
      intro r hr
      have hq := h (σ r) ((hI r).mpr hr)
      have heq : H t = H s := (hval (hC.mp hp)).symm
      simpa only [reverseHeight, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
        unitInterval.symm_symm, σ, heq] using hq
    · refine ⟨hC.mp hp, Or.inr ?_⟩
      intro r hsr
      have hq : (σ t, σ r) ∈ continuousChordRelation (reverseHeight H) := by
        apply StableHeightChordRelationAux.mem_continuousChordRelation_reverseHeight H r t |>.mpr
        exact StableHeightChordRelationAux.continuousChordRelation_trans H
          ((continuousChordRelation_symm H).mpr hsr) (hC.mp hp)
      have hb := h (σ r) hq
      rw [hmin, hmax] at hb
      exact ⟨unitInterval.symm_le_symm.mp hb.2, unitInterval.symm_le_symm.mp hb.1⟩
  · rintro ⟨hp, h | h⟩
    · refine ⟨hC.mpr hp, Or.inl ?_⟩
      rw [hmin, hmax]
      intro q hq
      have hr := h (σ q) ((hI (σ q)).mp (by simpa only [σ,
        unitInterval.symm_symm] using hq))
      have heq : H s = H t := hval hp
      simpa only [reverseHeight, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
        unitInterval.symm_symm, σ, heq] using hr
    · refine ⟨hC.mpr hp, Or.inr ?_⟩
      intro q htq
      have hr : (s, σ q) ∈ continuousChordRelation H := by
        apply StableHeightChordRelationAux.continuousChordRelation_trans H hp
        apply StableHeightChordRelationAux.mem_continuousChordRelation_reverseHeight
          H t (σ q) |>.mp
        simpa only [σ, unitInterval.symm_symm] using
          (continuousChordRelation_symm (reverseHeight H)).mp htq
      have hb := h (σ q) hr
      rw [hmin, hmax]
      refine ⟨?_, ?_⟩
      · simpa only [σ, unitInterval.symm_symm] using
          unitInterval.strictAnti_symm.antitone hb.2
      · simpa only [σ, unitInterval.symm_symm] using
          unitInterval.strictAnti_symm.antitone hb.1

end BGW.Laminations
