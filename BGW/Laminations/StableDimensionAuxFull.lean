/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.ConditionedDissection
public import BGW.Laminations.StableHeightChordRelation
public import BGW.Laminations.StableDimensionAuxEndpoints
import all BGW.Laminations.StableDimensionAuxEndpoints
import BGW.Laminations.StableDimensionAuxFaces
import BGW.Laminations.ConditionedDissectionBrownianAux
import BGW.Laminations.ContinuousCodingClosed
import BGW.Laminations.CadlagApproximationAux
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Probability.Kernel.CondDistrib

/-!
# Full stable-lamination dimension route

Record estimates, height reflection and separated chord geometry give the full-range dimensions.
The excursion record estimates and the covering bound on Hausdorff dimension are hypotheses
(`PreRecordEstimates`, `PostRecordEstimatesTwo`, `CoveringDimensionBound`); the main module
`BGW.Laminations.StableDimension` supplies them from the record-range results.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
open BGW.Skorokhod
open BGW.StableTrees

namespace BGW.Laminations.StableLaminationDimension

/-- The reversed-record estimates before interior positive jumps and dense anchors of the
normalized excursion at index `θ`, as supplied by
`BGW.StableTrees.RecordRangeDimensionAux.ae_excursion_preRecord_dimH_coveringExponent`. -/
abbrev PreRecordEstimates (θ : ℝ) : Prop :=
  ∀ᵐ Z : D 1 ℝ ∂(levyExcLaw θ : Measure (D 1 ℝ)),
    let R (a : unitInterval) : Set ℝ := (fun u : unitInterval => (u : ℝ)) ''
      {u | 0 < u ∧ u < a ∧ ∀ r ∈ Icc u a, Function.leftLim Z u ≤ Z r}
    (∀ a : unitInterval, 0 < a → a < 1 → 0 < Z a - Function.leftLim Z a →
      dimH (R a) = ENNReal.ofReal (1 - 1 / θ) ∧
        ∀ d : ℝ, 1 - 1 / θ < d →
          ∃ c : ℝ≥0∞, c ≠ ∞ ∧ Metric.HasCoveringExponent (R a) c d) ∧
    Dense {a : unitInterval | 0 < a ∧ a < 1 ∧
      dimH (R a) = ENNReal.ofReal (1 - 1 / θ) ∧
        ∀ d : ℝ, 1 - 1 / θ < d →
          ∃ c : ℝ≥0∞, c ≠ ∞ ∧ Metric.HasCoveringExponent (R a) c d}

/-- The running-infimum record covering estimates after dense anchors of the normalized Brownian
excursion, as supplied by
`BGW.StableTrees.RecordRangeDimensionAux.ae_excursion_postRecord_coveringExponent_two`. -/
abbrev PostRecordEstimatesTwo : Prop :=
  ∀ᵐ Z : D 1 ℝ ∂(levyExcLaw 2 : Measure (D 1 ℝ)),
    Dense {a : unitInterval | 0 < a ∧ a < 1 ∧
      let R : Set ℝ := (fun t : unitInterval => (t : ℝ)) ''
        {t | a < t ∧ ∀ r ∈ Icc a t, Z t ≤ Z r}
      ∀ d : ℝ, 1 / 2 < d →
        ∃ c : ℝ≥0∞, c ≠ ∞ ∧ Metric.HasCoveringExponent R c d}

private theorem leftLim_nonneg' (Z : D 1 ℝ)
    (hpos : ∀ t, 0 < t → t < 1 → 0 < Z t) (t : unitInterval) :
    0 ≤ Function.leftLim Z t := by
  by_cases ht : t = 0
  · subst t
    rw [leftLim_eq_of_isBot (f := Z) (a := (0 : unitInterval)) isBot_bot]
    let _ := nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one (α := unitInterval)⟩
    apply ge_of_tendsto ((isCadlag Z).isRightContinuous 0).tendsto
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := unitInterval))] with r hr
    exact (hpos r hr.1 hr.2).le
  · let _ := nhdsLT_neBot_of_exists_lt ⟨0, bot_lt_iff_ne_bot.mpr ht⟩
    apply ge_of_tendsto ((isCadlag Z).tendsto_nhdsLT_leftLim t)
    filter_upwards [Ioo_mem_nhdsLT (bot_lt_iff_ne_bot.mpr ht)] with r hr
    exact (hpos r (bot_le.trans_lt hr.1) (hr.2.trans_le le_top)).le

private theorem interior_leftLim_pos' (Z : D 1 ℝ)
    (hpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hj : ∀ t, Function.leftLim Z t ≤ Z t) (hbefore : DropsBeforePositiveJump Z)
    {t : unitInterval} (ht0 : 0 < t) (ht1 : t < 1) : 0 < Function.leftLim Z t := by
  obtain he | hp := (leftLim_nonneg' Z hpos t).eq_or_lt
  · exfalso
    obtain ⟨c, htc, hct⟩ := exists_between ht0
    have hε : 0 < (t : ℝ) - c := sub_pos.mpr hct
    have hεt : (t : ℝ) - c ≤ t := sub_le_self _ c.2.1
    have hd := hbefore t ht0 ht1 (sub_pos.mpr (he ▸ hpos t ht0 ht1)) _ hε hεt
    rw [sub_sub_cancel] at hd
    obtain ⟨r, hr, hZr⟩ := exists_cadlagWindow_value_lt Z
      ⟨t, hct.le, le_rfl⟩ hd
    have hrt : r < t := lt_of_le_of_ne hr.2 (fun h =>
      (hj t).not_gt (by simpa only [h] using hZr))
    have hr : r ∈ Ioo 0 t := ⟨htc.trans_le hr.1, hrt⟩
    rw [← he] at hZr
    exact (hpos r hr.1 (hr.2.trans ht1)).not_gt hZr
  · exact hp

private theorem firstReturn_of_mem_cadlag_ordered (Z : D 1 ℝ) {u v : unitInterval}
    (huv : u < v) (hp : (u, v) ∈ cadlagChordRelation Z) : IsFirstReturn Z u v := by
  rcases hp with he | hp | hp
  · exact (huv.ne he).elim
  · exact hp
  · exact (huv.not_gt hp.1).elim

private theorem cadlag_chord_interior (Z : D 1 ℝ)
    (hZ0 : Z 0 = 0) (hZ1 : Z 1 = 0)
    (hpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hj : ∀ t, Function.leftLim Z t ≤ Z t) (hbefore : DropsBeforePositiveJump Z)
    {u v : unitInterval} (huv : u < v) (hne : boundaryPoint u ≠ boundaryPoint v)
    (hp : (u, v) ∈ cadlagChordRelation Z) : 0 < u ∧ v < 1 := by
  have hfr := firstReturn_of_mem_cadlag_ordered Z huv hp
  have heq := (isFirstReturn_iff Z hj).mp hfr |>.2.1
  have hu : 0 < u := by
    by_contra! h
    have hu0 := le_antisymm h bot_le
    have hv1 : v = 1 := le_antisymm le_top (le_of_not_gt fun h => by
      have hz : Z v = 0 := by
        rw [heq, hu0, leftLim_eq_of_isBot (f := Z) (a := (0 : unitInterval)) isBot_bot, hZ0]
      exact (hpos v (bot_le.trans_lt huv) h).ne' hz)
    exact hne (hu0 ▸ hv1 ▸ boundaryPoint_zero_eq_one)
  have hv : v < 1 := by
    by_contra! h
    have hv1 : v = (1 : unitInterval) := le_antisymm le_top h
    have hleft := interior_leftLim_pos' Z hpos hj hbefore hu (huv.trans_le le_top)
    rw [← heq, hv1, hZ1] at hleft
    exact (lt_irrefl _ hleft)
  exact ⟨hu, hv⟩

private theorem exists_firstReturn_of_preRecord (Z : D 1 ℝ)
    (hZ1 : Z 1 = 0) (hpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hmin : DistinctIntervalMinima Z)
    {u a : unitInterval} (hua : u < a)
    (hu : ∀ r ∈ Icc u a, Function.leftLim Z u ≤ Z r) :
    ∃ v : unitInterval, u < v ∧ IsFirstReturn Z u v := by
  let q := Function.leftLim Z u
  let S : Set ℝ := Subtype.val '' {r : unitInterval | u < r ∧ Z r ≤ q}
  have hq : 0 ≤ q := leftLim_nonneg' Z hpos u
  have hA : S.Nonempty := ⟨1, 1, by simpa [S] using ⟨hua.trans_le le_top, hZ1.symm ▸ hq⟩⟩
  have hB : BddBelow S := ⟨0, by rintro _ ⟨r, _, rfl⟩; exact r.2.1⟩
  have hone : (1 : ℝ) ∈ S := by
    simpa [S] using ⟨hua.trans_le le_top, hZ1.symm ▸ hq⟩
  have hlower : ∀ x ∈ S, (u : ℝ) ≤ x := by
    rintro _ ⟨r, hr, rfl⟩
    exact hr.1.le
  let v : unitInterval := ⟨sInf S, le_csInf hA (fun x hx => by
    obtain ⟨r, _, rfl⟩ := hx
    exact r.2.1), csInf_le hB hone⟩
  have hv_lower : u ≤ v := le_csInf hA hlower
  have huv : u < v := by
    apply lt_of_le_of_ne hv_lower
    intro huv
    have hvinf : (u : ℝ) = sInf S := congrArg Subtype.val huv
    have h_hit (b : unitInterval) (hub : u < b) (hba : b ≤ a) :
        ∃ r ∈ Ioo u b, Z r = q := by
      have hs : sInf S < (b : ℝ) := by rw [← hvinf]; exact_mod_cast hub
      obtain ⟨y, ⟨r, hr, rfl⟩, hy⟩ := exists_lt_of_csInf_lt hA hs
      have hr' : u < r ∧ Z r ≤ q := hr
      have hra : r ≤ a := hy.le.trans hba
      refine ⟨r, ⟨hr'.1, hy⟩, le_antisymm hr'.2 (hu r ⟨hr'.1.le, hra⟩)⟩
    obtain ⟨b, hub, hba⟩ := exists_between hua
    obtain ⟨x, hx, hxq⟩ := h_hit b hub hba.le
    obtain ⟨y, hy, hyq⟩ := h_hit x hx.1 (hx.2.le.trans hba.le)
    have hxa : x ∈ Ioo u a := ⟨hx.1, hx.2.trans hba⟩
    have hya : y ∈ Ioo u a := ⟨hy.1, hy.2.trans hxa.2⟩
    have hwin : cadlagWindowInf Z (u : ℝ) (a : ℝ) = q := by
      apply le_antisymm
      · calc
          cadlagWindowInf Z (u : ℝ) (a : ℝ) ≤ Z y :=
            cadlagWindowInf_le Z ⟨hya.1.le, hya.2.le⟩
          _ = q := hyq
      · exact le_cadlagWindowInf Z ⟨u, le_rfl, hua.le⟩ hu
    exact hy.2.ne (hmin u a hua hya (hyq.trans hwin.symm) hxa (hxq.trans hwin.symm))
  refine ⟨v, huv, huv, ?_⟩
  change v.1 = sInf (Subtype.val '' {r : unitInterval | u < r ∧ Z r ≤ q})
  rfl

private theorem arcPair_sep (i : ArcPair) : ratTime i.1.2.1 < ratTime i.1.2.2.1 := by
  change (i.1.2.1.1 : ℝ) < i.1.2.2.1.1
  exact_mod_cast i.2

private theorem arcPair_left (i : ArcPair) : 0 < ratTime i.1.1 := by
  change (0 : ℝ) < i.1.1.1
  exact_mod_cast i.1.1.2.1

private theorem arcPair_right (i : ArcPair) : ratTime i.1.2.2.2 < 1 := by
  change (i.1.2.2.2.1 : ℝ) < 1
  exact_mod_cast i.1.2.2.2.2.2

private theorem cadlag_leftCover {α : ℝ} (hα : 0 < α) (Z : D 1 ℝ)
    (hZ0 : Z 0 = 0) (hZ1 : Z 1 = 0) (hpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hj : ∀ t, Function.leftLim Z t ≤ Z t) (hdense : DenseJumpTimes Z)
    (hbefore : DropsBeforePositiveJump Z)
    (hrecords : ∀ a : unitInterval, 0 < a → a < 1 →
      0 < Z a - Function.leftLim Z a → ∀ d : ℝ, α < d →
        ∃ c : ℝ≥0∞, c ≠ ∞ ∧ Metric.HasCoveringExponent
          ((fun u : unitInterval => (u : ℝ)) ''
            {u | 0 < u ∧ u < a ∧ ∀ r ∈ Icc u a, Function.leftLim Z u ≤ Z r}) c d) :
    ∀ i, CoverAbove α ((fun p : unitInterval × unitInterval => (p.1 : ℝ)) ''
      arcPairChords (cadlagChordRelation Z) i) := by
  intro i d hd
  obtain ⟨a, hja, ha⟩ := hdense.exists_mem_open isOpen_Ioo
    (nonempty_Ioo.mpr (arcPair_sep i))
  change Z a - Function.leftLim Z a ≠ 0 at hja
  have hja' : 0 < Z a - Function.leftLim Z a := sub_pos.mpr
    ((hj a).lt_of_ne (sub_ne_zero.mp hja).symm)
  have hb0 : 0 < ratTime i.1.2.1 := by
    change (0 : ℝ) < i.1.2.1.1
    exact_mod_cast i.1.2.1.2.1
  have hc1 : ratTime i.1.2.2.1 < 1 := by
    change (i.1.2.2.1.1 : ℝ) < 1
    exact_mod_cast i.1.2.2.1.2.2
  have ha0 : 0 < a := hb0.trans ha.1
  have ha1 : a < 1 := ha.2.trans hc1
  obtain ⟨C, hC, hcover⟩ := hrecords a ha0 ha1 hja' d hd
  refine ⟨2 ^ d * C, by finiteness, ?_⟩
  apply hcover.subset _ (by linarith)
  rintro _ ⟨p, hp, rfl⟩
  have hp' := hp.2
  have huv : p.1 < p.2 := hp'.1.2.trans_lt (arcPair_sep i |>.trans_le hp'.2.1)
  have hne : boundaryPoint p.1 ≠ boundaryPoint p.2 := by
    intro he
    apply huv.ne
    exact boundaryPoint_interior_inj
      ⟨(arcPair_left i).trans_le hp'.1.1, huv.trans_le le_top⟩ he
  have hu := (cadlag_chord_interior Z hZ0 hZ1 hpos hj hbefore huv hne hp.1).1
  have hfr := firstReturn_of_mem_cadlag_ordered Z huv hp.1
  have hopen := (isFirstReturn_iff Z hj).mp hfr |>.2.2
  refine ⟨p.1, ⟨hu, hp'.1.2.trans_lt ha.1, fun r hr => ?_⟩, rfl⟩
  rcases hr.1.eq_or_lt with he | hlt
  · rw [← he]
    exact hj p.1
  · exact (hopen r ⟨hlt, hr.2.trans_lt (ha.2.trans_le hp'.2.1)⟩).le

private def reverseRat (q : InteriorRat) : InteriorRat :=
  ⟨1 - q.1, sub_pos.mpr q.2.2, sub_lt_self _ q.2.1⟩

private theorem ratTime_reverseRat (q : InteriorRat) :
    ratTime (reverseRat q) = unitInterval.symm (ratTime q) := by
  apply Subtype.ext
  simp [reverseRat, ratTime, unitInterval.coe_symm_eq]

private def reverseArcPair (i : ArcPair) : ArcPair :=
  ⟨⟨reverseRat i.1.2.2.2, reverseRat i.1.2.2.1,
    reverseRat i.1.2.1, reverseRat i.1.1⟩, by
      change (1 - i.1.2.2.1.1 : ℚ) < 1 - i.1.2.1.1
      linarith [i.2]⟩

private theorem right_projection_subset_reverse (H : C(unitInterval, ℝ)) (i : ArcPair) :
    ((fun p : unitInterval × unitInterval => (p.2 : ℝ)) ''
      arcPairChords (heightChordRelation H) i) ⊆
    (fun x : ℝ => 1 - x) '' ((fun p : unitInterval × unitInterval => (p.1 : ℝ)) ''
      arcPairChords (heightChordRelation (reverseHeight H)) (reverseArcPair i)) := by
  rintro _ ⟨p, hp, rfl⟩
  let p' : unitInterval × unitInterval := (unitInterval.symm p.2, unitInterval.symm p.1)
  have hpK : p' ∈ heightChordRelation (reverseHeight H) := by
    exact (mem_heightChordRelation_reverseHeight H p.1 p.2).mpr hp.1
  have hp' : p' ∈ arcPairChords (heightChordRelation (reverseHeight H))
      (reverseArcPair i) := by
    refine ⟨hpK, ?_, ?_⟩
    · rw [show ratTime (reverseArcPair i).1.1 = unitInterval.symm (ratTime i.1.2.2.2)
        from ratTime_reverseRat _, show ratTime (reverseArcPair i).1.2.1 =
          unitInterval.symm (ratTime i.1.2.2.1) from ratTime_reverseRat _]
      exact ⟨unitInterval.symm_le_symm.mpr hp.2.2.2,
        unitInterval.symm_le_symm.mpr hp.2.2.1⟩
    · rw [show ratTime (reverseArcPair i).1.2.2.1 = unitInterval.symm (ratTime i.1.2.1)
        from ratTime_reverseRat _, show ratTime (reverseArcPair i).1.2.2.2 =
          unitInterval.symm (ratTime i.1.1) from ratTime_reverseRat _]
      exact ⟨unitInterval.symm_le_symm.mpr hp.2.1.2,
        unitInterval.symm_le_symm.mpr hp.2.1.1⟩
  refine ⟨((p'.1 : unitInterval) : ℝ), ⟨p', hp', rfl⟩, ?_⟩
  simp [p', unitInterval.coe_symm_eq]

private theorem isometry_one_sub : Isometry (fun x : ℝ => 1 - x) := by
  intro x y
  simp

private theorem coverAbove_reverse_image {α : ℝ} (hα : 0 ≤ α) {A B : Set ℝ}
    (hBA : B ⊆ (fun x : ℝ => 1 - x) '' A) (hA : CoverAbove α A) : CoverAbove α B := by
  refine coverAbove_subset hα ?_ hBA
  intro d hd
  obtain ⟨C, hC, h⟩ := hA d hd
  refine ⟨C, hC, {
    ediam_lt_top := by rw [isometry_one_sub.ediam_image]; exact h.ediam_lt_top
    coveringNumber_le := fun ε hε => by
      rw [isometry_one_sub.coveringNumber_image]
      exact h.coveringNumber_le ε (by rwa [isometry_one_sub.ediam_image] at hε) }⟩

private theorem ae_map_of_ae_preimage {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableEq β] [Nonempty α] [StandardBorelSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {g : α → β} (hg : AEMeasurable g μ)
    {P : β → Prop} (h : ∀ᵐ x ∂μ, P (g x)) : ∀ᵐ y ∂μ.map g, P y := by
  let k := hg.mk g
  have hk : Measurable k := hg.measurable_mk
  have he := hg.ae_eq_mk
  have h' : ∀ᵐ x ∂μ, P (k x) := by
    filter_upwards [h, he] with x hx hex
    change g x = k x at hex
    rwa [← hex]
  rw [Measure.map_congr he]
  let K := condDistrib id k μ
  have hj : (μ.map k) ⊗ₘ K = μ.map (fun x => (k x, x)) :=
    compProd_map_condDistrib hk.aemeasurable measurable_id.aemeasurable
  have hgraph : ∀ᵐ z : β × α ∂((μ.map k) ⊗ₘ K), z.1 = k z.2 := by
    rw [hj]
    exact (ae_map_iff (hk.prodMk measurable_id).aemeasurable
      (measurableSet_eq_fun measurable_fst (hk.comp measurable_snd))).mpr
      (Eventually.of_forall fun _ => rfl)
  have hgood : ∀ᵐ z : β × α ∂((μ.map k) ⊗ₘ K), P (k z.2) := by
    apply ae_of_ae_map measurable_snd.aemeasurable (p := fun x => P (k x))
    change ∀ᵐ x ∂((μ.map k) ⊗ₘ K).snd, P (k x)
    rw [hj]
    change ∀ᵐ x ∂(μ.map (fun x => (k x, id x))).snd, P (k x)
    rwa [Measure.snd_map_prodMk hk measurable_id, Measure.map_id]
  filter_upwards [Measure.ae_ae_of_ae_compProd (hgraph.and hgood)] with z hz
  obtain ⟨x, hzx, hx⟩ := hz.exists
  exact hzx.symm ▸ hx

private theorem positive_record_exponent {θ : ℝ} (hθ : 1 < θ) : 0 < 1 - 1 / θ := by
  have hfrac : 1 / θ < 1 := (div_lt_one (by linarith)).mpr hθ
  linarith

private theorem record_exponent_lt_one {θ : ℝ} (hθ : 1 < θ) : 1 - 1 / θ < 1 := by
  have : 0 < 1 / θ := div_pos zero_lt_one (by linarith)
  linarith

private theorem ae_leftCover_joint {θ : ℝ} (hθ : 1 < θ ∧ θ < 2)
    (hpre : PreRecordEstimates θ) :
    ∀ᵐ p : D 1 ℝ × C(unitInterval, ℝ) ∂(excLaw θ).toMeasure,
      ∀ i, CoverAbove (1 - 1 / θ) ((fun q : unitInterval × unitInterval => (q.1 : ℝ)) ''
        arcPairChords (heightChordRelation p.2) i) := by
  let ν := (excLaw θ).toMeasure
  have hfst {P : D 1 ℝ → Prop}
      (h : ∀ᵐ Z : D 1 ℝ ∂(levyExcLaw θ : Measure (D 1 ℝ)), P Z) :
      ∀ᵐ p ∂ν, P p.1 := by
    apply ae_of_ae_map measurable_fst.aemeasurable
    change ∀ᵐ p ∂ν.map Prod.fst, P p
    rw [show ν.map Prod.fst = (levyExcLaw θ : Measure (D 1 ℝ)) from
      congrArg ProbabilityMeasure.toMeasure (excLaw_map_fst θ)]
    exact h
  filter_upwards [hfst hpre, StableHeightChordRelationAux.ae_stablePathRegularity_excLaw hθ,
    StableHeightChordRelationAux.ae_stableLaminationRegularity_excLaw hθ,
    ae_cadlagChordRelation_eq_heightChordRelation hθ] with p hpre hpath hreg hEq i
  obtain ⟨⟨h0, hpos, h1, _⟩, hj⟩ := hpath
  obtain ⟨hdense, _, _, hbefore, _⟩ := hreg
  rw [← hEq]
  exact cadlag_leftCover (positive_record_exponent hθ.1) p.1 h0 h1 hpos hj hdense hbefore
    (fun a ha0 ha1 hja d hd => (hpre.1 a ha0 ha1 hja).2 d hd) i

private theorem ae_rightCover_joint {θ : ℝ} (hθ : 1 < θ ∧ θ < 2)
    (hpre : PreRecordEstimates θ) :
    ∀ᵐ p : D 1 ℝ × C(unitInterval, ℝ) ∂(excLaw θ).toMeasure,
      ∀ i, CoverAbove (1 - 1 / θ) ((fun q : unitInterval × unitInterval => (q.2 : ℝ)) ''
        arcPairChords (heightChordRelation p.2) i) := by
  let : Nonempty (D 1 ℝ) := ⟨ofContinuous (T := 1) (ContinuousMap.const _ 0)⟩
  let : Nonempty C(unitInterval, ℝ) := ⟨ContinuousMap.const _ 0⟩
  let ν := (excLaw θ).toMeasure
  let μ : Measure C(unitInterval, ℝ) := ν.map Prod.snd
  let Left (H : C(unitInterval, ℝ)) : Prop := ∀ i,
    CoverAbove (1 - 1 / θ) ((fun q : unitInterval × unitInterval => (q.1 : ℝ)) ''
      arcPairChords (heightChordRelation H) i)
  have hLeft : ∀ᵐ H ∂μ, Left H := ae_map_of_ae_preimage measurable_snd.aemeasurable
    (ae_leftCover_joint hθ hpre)
  have hinvol (H : C(unitInterval, ℝ)) : reverseHeight (reverseHeight H) = H := by
    ext t
    simp [reverseHeight]
  have hLeft' : ∀ᵐ H ∂μ, Left (reverseHeight (reverseHeight H)) := by
    filter_upwards [hLeft] with H hH
    rwa [hinvol H]
  have hRev : ∀ᵐ H ∂μ.map reverseHeight, Left (reverseHeight H) :=
    ae_map_of_ae_preimage (P := fun H => Left (reverseHeight H))
      measurable_reverseHeight.aemeasurable hLeft'
  rw [show μ.map reverseHeight = μ from map_reverseHeight_excLaw_snd hθ] at hRev
  have hJoint : ∀ᵐ p ∂ν, Left (reverseHeight p.2) :=
    ae_of_ae_map measurable_snd.aemeasurable hRev
  filter_upwards [hJoint] with p hp i
  exact coverAbove_reverse_image (positive_record_exponent hθ.1).le
    (right_projection_subset_reverse p.2 i) (hp (reverseArcPair i))

private theorem ae_lamination_dimensions_joint_lt {θ : ℝ} (hθ : 1 < θ ∧ θ < 2)
    (hbound : CoveringDimensionBound) (hpre : PreRecordEstimates θ) :
    ∀ᵐ p : D 1 ℝ × C(unitInterval, ℝ) ∂(excLaw θ).toMeasure,
      dimH (boundaryPoint '' endpointTimesOn (cadlagCompacts p.1 : Set ClosedDisk)) =
        ENNReal.ofReal (1 - 1 / θ) ∧
      dimH (cadlagCompacts p.1 : Set ClosedDisk) = ENNReal.ofReal ((1 - 1 / θ) + 1) := by
  let ν := (excLaw θ).toMeasure
  have hfst {P : D 1 ℝ → Prop}
      (h : ∀ᵐ Z : D 1 ℝ ∂(levyExcLaw θ : Measure (D 1 ℝ)), P Z) :
      ∀ᵐ p ∂ν, P p.1 := by
    apply ae_of_ae_map measurable_fst.aemeasurable
    change ∀ᵐ p ∂ν.map Prod.fst, P p
    rw [show ν.map Prod.fst = (levyExcLaw θ : Measure (D 1 ℝ)) from
      congrArg ProbabilityMeasure.toMeasure (excLaw_map_fst θ)]
    exact h
  filter_upwards [hfst hpre, ae_leftCover_joint hθ hpre, ae_rightCover_joint hθ hpre,
    StableHeightChordRelationAux.ae_stablePathRegularity_excLaw hθ,
    StableHeightChordRelationAux.ae_stableLaminationRegularity_excLaw hθ,
    ae_cadlagChordRelation_eq_heightChordRelation hθ] with p hpre hP hQ hpath hreg hEq
  obtain ⟨⟨h0, hpos, h1, _⟩, hj⟩ := hpath
  obtain ⟨hdense, hmin, hafter, hbefore, hlocal⟩ := hreg
  have hmid : (Ioo (0 : unitInterval) 1).Nonempty := by
    refine ⟨⟨1 / 2, by constructor <;> norm_num⟩, ⟨?_, ?_⟩⟩
    · change (0 : ℝ) < 1 / 2
      norm_num
    · change (1 / 2 : ℝ) < 1
      norm_num
  obtain ⟨a, hja, ha⟩ := hdense.exists_mem_open isOpen_Ioo hmid
  have ha0 : 0 < a := ha.1
  have ha1 : a < 1 := ha.2
  change p.1 a - Function.leftLim p.1 a ≠ 0 at hja
  have hja' : 0 < p.1 a - Function.leftLim p.1 a := sub_pos.mpr
    ((hj a).lt_of_ne (sub_ne_zero.mp hja).symm)
  let R₀ : Set unitInterval := {u | 0 < u ∧ u < a ∧
    ∀ r ∈ Icc u a, Function.leftLim p.1 u ≤ p.1 r}
  have hR₀ : dimH R₀ = ENNReal.ofReal (1 - 1 / θ) := by
    have h := (hpre.1 a ha0 ha1 hja').1
    rw [isometry_subtype_coe.dimH_image] at h
    exact h
  have hchords : ∀ u ∈ R₀, ∃ v, u < v ∧ boundaryPoint u ≠ boundaryPoint v ∧
      (u, v) ∈ cadlagChordRelation p.1 := by
    intro u hu
    obtain ⟨v, huv, hfr⟩ := exists_firstReturn_of_preRecord p.1 h1 hpos hmin hu.2.1 hu.2.2
    refine ⟨v, huv, ?_, Or.inr (Or.inl hfr)⟩
    intro he
    exact huv.ne (boundaryPoint_interior_inj ⟨hu.1, hu.2.1.trans ha1⟩ he)
  have hmemArc : ∀ q ∈ cadlagChordRelation p.1, q.1 < q.2 →
      boundaryPoint q.1 ≠ boundaryPoint q.2 →
        ∃ i, q ∈ arcPairChords (cadlagChordRelation p.1) i := by
    intro q hq hlt hne
    obtain ⟨hq0, hq1⟩ := cadlag_chord_interior p.1 h0 h1 hpos hj hbefore hlt hne hq
    exact exists_arcPairChords hq0 hq1 hlt hq
  have hcover : ∀ q ∈ cadlagChordRelation p.1, boundaryPoint q.1 ≠ boundaryPoint q.2 →
      ∃ i, ∃ r ∈ arcPairChords (cadlagChordRelation p.1) i,
        chord q.1 q.2 = chord r.1 r.2 := by
    intro q hq hne
    rcases lt_or_gt_of_ne (fun he => hne (congrArg boundaryPoint he)) with h | h
    · obtain ⟨i, hi⟩ := hmemArc q hq h hne
      exact ⟨i, q, hi, rfl⟩
    · obtain ⟨i, hi⟩ := hmemArc (q.2, q.1) ((cadlagChordRelation_symm p.1).mp hq) h hne.symm
      exact ⟨i, (q.2, q.1), hi, BrownianAux.chord_comm _ _⟩
  have hP' : ∀ i, CoverAbove (1 - 1 / θ)
      ((fun q : unitInterval × unitInterval => (q.1 : ℝ)) ''
        arcPairChords (cadlagChordRelation p.1) i) := by
    intro i
    rw [hEq]
    exact hP i
  have hQ' : ∀ i, CoverAbove (1 - 1 / θ)
      ((fun q : unitInterval × unitInterval => (q.2 : ℝ)) ''
        arcPairChords (cadlagChordRelation p.1) i) := by
    intro i
    rw [hEq]
    exact hQ i
  have h := dimensions_of_countable_chords hbound (positive_record_exponent hθ.1)
    (record_exponent_lt_one hθ.1) (cadlagChordRelation_refl p.1)
    (isClosed_cadlagChordRelation p.1 h0 h1 hpos hj hmin hafter hbefore hlocal)
    (nonCrossingFamily_cadlagChordRelation p.1 hj) hmemArc hcover hP' hQ' hR₀ hchords
  rw [coe_cadlagCompacts p.1 h0 h1 hpos hj hmin hafter hbefore hlocal]
  exact h

private theorem ae_lamination_dimensions_of_excursion_lt {θ : ℝ} (hθ : 1 < θ ∧ θ < 2)
    (hbound : CoveringDimensionBound) (hpre : PreRecordEstimates θ) :
    ∀ᵐ Z : D 1 ℝ ∂(levyExcLaw θ : Measure (D 1 ℝ)),
      dimH (boundaryPoint '' endpointTimesOn (cadlagCompacts Z : Set ClosedDisk)) =
        ENNReal.ofReal (1 - 1 / θ) ∧
      dimH (cadlagCompacts Z : Set ClosedDisk) = ENNReal.ofReal ((1 - 1 / θ) + 1) := by
  let : Nonempty (D 1 ℝ × C(unitInterval, ℝ)) :=
    ⟨⟨ofContinuous (T := 1) (ContinuousMap.const _ 0), ContinuousMap.const _ 0⟩⟩
  let ν := (excLaw θ).toMeasure
  have h : ∀ᵐ Z : D 1 ℝ ∂ν.map Prod.fst,
      dimH (boundaryPoint '' endpointTimesOn (cadlagCompacts Z : Set ClosedDisk)) =
        ENNReal.ofReal (1 - 1 / θ) ∧
      dimH (cadlagCompacts Z : Set ClosedDisk) = ENNReal.ofReal ((1 - 1 / θ) + 1) :=
    ae_map_of_ae_preimage (μ := ν) measurable_fst.aemeasurable
      (ae_lamination_dimensions_joint_lt hθ hbound hpre)
  rw [show ν.map Prod.fst = (levyExcLaw θ : Measure (D 1 ℝ)) from
    congrArg ProbabilityMeasure.toMeasure (excLaw_map_fst θ)] at h
  exact h

/-- For `1 < θ < 2`, given the covering bound on Hausdorff dimension and the reversed-record
estimates, the stable lamination almost surely has chord-endpoint dimension `1 - 1/θ` and total
dimension `(1 - 1/θ) + 1`. -/
theorem ae_stable_dimensions_lt {θ : ℝ} (hθ : 1 < θ ∧ θ < 2)
    (hbound : CoveringDimensionBound) (hpre : PreRecordEstimates θ) :
    ∀ᵐ L : NonemptyCompacts ClosedDisk ∂(stableLaminationLaw θ :
      Measure (NonemptyCompacts ClosedDisk)),
      dimH (boundaryPoint '' endpointTimesOn (L : Set ClosedDisk)) =
        ENNReal.ofReal (1 - 1 / θ) ∧
      dimH (L : Set ClosedDisk) = ENNReal.ofReal ((1 - 1 / θ) + 1) := by
  rw [stableLaminationLaw, ProbabilityMeasure.toMeasure_map]
  let : Nonempty (D 1 ℝ) := ⟨ofContinuous (T := 1) (ContinuousMap.const _ 0)⟩
  exact ae_map_of_ae_preimage (aemeasurable_cadlagCompacts_levyExcLaw hθ)
    (ae_lamination_dimensions_of_excursion_lt hθ hbound hpre)

private theorem mem_continuousChordRelation_iff {f : C(unitInterval, ℝ)}
    {u v : unitInterval} (huv : u ≤ v) :
    (u, v) ∈ continuousChordRelation f ↔ f u = f v ∧ ∀ r ∈ Icc u v, f u ≤ f r := by
  change (f (min u v) = f (max u v) ∧
    f (min u v) = BGW.ContinuumTrees.Coding.intervalMin f u v) ↔ _
  rw [min_eq_left huv, max_eq_right huv]
  refine and_congr_right fun _ => ⟨fun he r hr => ?_, fun h => ?_⟩
  · rw [he]
    exact BGW.ContinuumTrees.Coding.intervalMin_le f u v (by rwa [uIcc_of_le huv])
  · apply le_antisymm _ (BGW.ContinuumTrees.Coding.intervalMin_le_left f u v)
    apply BGW.ContinuumTrees.Coding.le_intervalMin
    rwa [uIcc_of_le huv]

private theorem exists_continuousChord_of_preRecord {f : C(unitInterval, ℝ)}
    {u a : unitInterval} (hua : u < a) (h₁ : f 1 < f u)
    (hu : ∀ r ∈ Icc u a, f u ≤ f r) :
    ∃ v ∈ Ico a 1, (u, v) ∈ continuousChordRelation f := by
  let T := Ici a ∩ f ⁻¹' {f u}
  have hT : IsClosed T :=
    isClosed_Ici.inter (isClosed_singleton.preimage f.continuous)
  have ha : f u ≤ f a := hu a ⟨hua.le, le_rfl⟩
  obtain ⟨b, hb, hfb⟩ := intermediate_value_Icc' (show a ≤ 1 from le_top)
    f.continuous.continuousOn ⟨h₁.le, ha⟩
  obtain ⟨v, hv, hmin⟩ := hT.isCompact.exists_isLeast ⟨b, hb.1, hfb⟩
  have hfv : f v = f u := hv.2
  have hv₁ : v < 1 := lt_of_le_of_ne le_top fun he => h₁.ne (he ▸ hfv)
  have huv : u ≤ v := hua.le.trans hv.1
  refine ⟨v, ⟨hv.1, hv₁⟩, (mem_continuousChordRelation_iff huv).2 ⟨hfv.symm, ?_⟩⟩
  intro r hr
  by_cases hra : r ≤ a
  · exact hu r ⟨hr.1, hra⟩
  · by_contra! h
    obtain ⟨w, hw, hfw⟩ := intermediate_value_Icc' (le_of_not_ge hra)
      f.continuous.continuousOn ⟨h.le, ha⟩
    have he : v = r := le_antisymm ((hmin ⟨hw.1, hfw⟩).trans hw.2) hr.2
    exact h.ne (he ▸ hfv)

private theorem continuousChord_preRecord {f : C(unitInterval, ℝ)} {u a v : unitInterval}
    (hp : (u, v) ∈ continuousChordRelation f) (hua : u ≤ a) (hav : a ≤ v) :
    ∀ r ∈ Icc u a, f u ≤ f r :=
  fun r hr => ((mem_continuousChordRelation_iff (hua.trans hav)).1 hp).2
    r ⟨hr.1, hr.2.trans hav⟩

private theorem continuousChord_postRecord {f : C(unitInterval, ℝ)} {u a v : unitInterval}
    (hp : (u, v) ∈ continuousChordRelation f) (hua : u ≤ a) (hav : a ≤ v) :
    ∀ r ∈ Icc a v, f v ≤ f r := by
  obtain ⟨he, hl⟩ := (mem_continuousChordRelation_iff (hua.trans hav)).1 hp
  intro r hr
  rw [← he]
  exact hl r ⟨hua.trans hr.1, hr.2⟩

private def backwardRecords' (f : C(unitInterval, ℝ)) (a : unitInterval) : Set unitInterval :=
  {u | 0 < u ∧ u < a ∧ ∀ r ∈ Icc u a, f u ≤ f r}

private def forwardRecords' (f : C(unitInterval, ℝ)) (a : unitInterval) : Set unitInterval :=
  {u | a < u ∧ ∀ r ∈ Icc a u, f u ≤ f r}

private theorem continuous_chord_interior (f : C(unitInterval, ℝ))
    (h0 : f 0 = 0) (h1 : f 1 = 0) (hpos : ∀ t, 0 < t → t < 1 → 0 < f t)
    {u v : unitInterval} (huv : u < v) (hne : boundaryPoint u ≠ boundaryPoint v)
    (hp : (u, v) ∈ continuousChordRelation f) : 0 < u ∧ v < 1 := by
  have he := (mem_continuousChordRelation_iff huv.le).mp hp |>.1
  have hu : 0 < u := by
    by_contra! h
    have hu0 := le_antisymm h bot_le
    have hv1 : v = 1 := le_antisymm le_top (le_of_not_gt fun h => by
      rw [hu0, h0] at he
      exact (hpos v (bot_le.trans_lt huv) h).ne' he.symm)
    exact hne (hu0 ▸ hv1 ▸ boundaryPoint_zero_eq_one)
  have hv : v < 1 := by
    by_contra! h
    have hv1 : v = (1 : unitInterval) := le_antisymm le_top h
    rw [hv1, h1] at he
    exact (hpos u hu (huv.trans_le le_top)).ne' he
  exact ⟨hu, hv⟩

private theorem ae_lamination_dimensions_of_excursion_two (hbound : CoveringDimensionBound)
    (hpre : PreRecordEstimates 2) (hpost : PostRecordEstimatesTwo) :
    ∀ᵐ Z : D 1 ℝ ∂(levyExcLaw 2 : Measure (D 1 ℝ)),
      dimH (boundaryPoint '' endpointTimesOn (cadlagCompacts Z : Set ClosedDisk)) =
        ENNReal.ofReal (1 / 2) ∧
      dimH (cadlagCompacts Z : Set ClosedDisk) = ENNReal.ofReal (3 / 2) := by
  have hθ : (1 : ℝ) < 2 ∧ (2 : ℝ) ≤ 2 := by norm_num
  obtain ⟨g, _, _, hg⟩ := ConditionedDissection.exists_brownian_path_section
  filter_upwards [hpre, hpost,
    hg, levyExcLaw_endpoints_pos hθ] with Z hpre hpost hgZ hEnd
  let f : C(unitInterval, ℝ) := Real.sqrt 2 • g Z
  have hf (t : unitInterval) : Z t = f t :=
    congrArg (fun X : D 1 ℝ => X t) hgZ.1
  have hl (t : unitInterval) : Function.leftLim Z t = f t := by
    rw [show (Z : unitInterval → ℝ) = f from funext hf]
    exact f.continuous.continuousAt.continuousWithinAt.leftLim_eq
  have hcomp : cadlagCompacts Z = continuousCompacts f := by
    rw [hgZ.1]
    exact cadlagCompacts_ofContinuous_of_regular f hgZ.2.1.1 hgZ.2.2.1 hgZ.2.2.2
  have hidx : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  have hf0 : f 0 = 0 := (hf 0).symm.trans hEnd.1
  have hf1 : f 1 = 0 := (hf 1).symm.trans hEnd.2.2.1
  have hpos (t : unitInterval) (ht : 0 < t) (ht1 : t < 1) : 0 < f t := by
    rw [← hf]
    exact hEnd.2.1 t ht ht1
  have hmemArc : ∀ q ∈ continuousChordRelation f, q.1 < q.2 →
      boundaryPoint q.1 ≠ boundaryPoint q.2 →
        ∃ i, q ∈ arcPairChords (continuousChordRelation f) i := by
    intro q hq hlt hne
    obtain ⟨hq0, hq1⟩ := continuous_chord_interior f hf0 hf1 hpos hlt hne hq
    exact exists_arcPairChords hq0 hq1 hlt hq
  have hcover : ∀ q ∈ continuousChordRelation f, boundaryPoint q.1 ≠ boundaryPoint q.2 →
      ∃ i, ∃ r ∈ arcPairChords (continuousChordRelation f) i,
        chord q.1 q.2 = chord r.1 r.2 := by
    intro q hq hne
    rcases lt_or_gt_of_ne (fun he => hne (congrArg boundaryPoint he)) with h | h
    · obtain ⟨i, hi⟩ := hmemArc q hq h hne
      exact ⟨i, q, hi, rfl⟩
    · obtain ⟨i, hi⟩ := hmemArc (q.2, q.1) ((continuousChordRelation_symm f).mp hq) h hne.symm
      exact ⟨i, (q.2, q.1), hi, BrownianAux.chord_comm _ _⟩
  have hP : ∀ i, CoverAbove (1 / 2) ((fun q : unitInterval × unitInterval => (q.1 : ℝ)) ''
      arcPairChords (continuousChordRelation f) i) := by
    intro i
    obtain ⟨a, ha, hb⟩ := hpre.2.exists_mem_open isOpen_Ioo
      (nonempty_Ioo.mpr (arcPair_sep i))
    apply coverAbove_subset (by norm_num : (0 : ℝ) ≤ 1 / 2)
    · simpa only [CoverAbove, backwardRecords', hl, hf, hidx] using ha.2.2.2
    · rintro _ ⟨p, hp, rfl⟩
      have hp' := hp.2
      exact ⟨p.1, ⟨(arcPair_left i).trans_le hp'.1.1, hp'.1.2.trans_lt hb.1,
        continuousChord_preRecord hp.1 (hp'.1.2.trans hb.1.le) (hb.2.le.trans hp'.2.1)⟩, rfl⟩
  have hQ : ∀ i, CoverAbove (1 / 2) ((fun q : unitInterval × unitInterval => (q.2 : ℝ)) ''
      arcPairChords (continuousChordRelation f) i) := by
    intro i
    obtain ⟨a, ha, hb⟩ := hpost.exists_mem_open isOpen_Ioo
      (nonempty_Ioo.mpr (arcPair_sep i))
    apply coverAbove_subset (by norm_num : (0 : ℝ) ≤ 1 / 2)
    · simpa only [CoverAbove, forwardRecords', hf] using ha.2.2
    · rintro _ ⟨p, hp, rfl⟩
      have hp' := hp.2
      exact ⟨p.2, ⟨hb.2.trans_le hp'.2.1,
        continuousChord_postRecord hp.1 (hp'.1.2.trans hb.1.le) (hb.2.le.trans hp'.2.1)⟩, rfl⟩
  obtain ⟨a, ha, _⟩ := hpre.2.exists_mem_open isOpen_univ
    (univ_nonempty (α := unitInterval))
  have hR₀ : dimH (backwardRecords' f a) = ENNReal.ofReal (1 / 2) := by
    have h := ha.2.2.1
    rw [isometry_subtype_coe.dimH_image] at h
    simpa only [backwardRecords', hl, hf, hidx] using h
  have hchords : ∀ u ∈ backwardRecords' f a, ∃ v,
      u < v ∧ boundaryPoint u ≠ boundaryPoint v ∧ (u, v) ∈ continuousChordRelation f := by
    intro u hu
    have hu1 : u < 1 := hu.2.1.trans ha.2.1
    obtain ⟨v, hv, huv⟩ := exists_continuousChord_of_preRecord hu.2.1
      (hf1 ▸ hpos u hu.1 hu1) hu.2.2
    refine ⟨v, hu.2.1.trans_le hv.1, ?_, huv⟩
    intro he
    exact (hu.2.1.trans_le hv.1).ne (boundaryPoint_interior_inj ⟨hu.1, hu1⟩ he)
  have h := dimensions_of_countable_chords hbound (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) (continuousChordRelation_refl f)
    (BrownianAux.isClosed_continuousChordRelation f)
    (nonCrossingFamily_continuousChordRelation f hgZ.2.1.1) hmemArc hcover hP hQ hR₀ hchords
  rw [hcomp, coe_continuousCompacts]
  simpa only [show (1 / 2 + 1 : ℝ) = 3 / 2 by norm_num] using h

/-- At `θ = 2`, given the covering bound on Hausdorff dimension and the reversed and forward
record estimates, the Brownian lamination almost surely has chord-endpoint dimension `1/2` and
total dimension `3/2`. -/
theorem ae_stable_dimensions_two (hbound : CoveringDimensionBound)
    (hpre : PreRecordEstimates 2) (hpost : PostRecordEstimatesTwo) :
    ∀ᵐ L : NonemptyCompacts ClosedDisk ∂(stableLaminationLaw 2 :
      Measure (NonemptyCompacts ClosedDisk)),
      dimH (boundaryPoint '' endpointTimesOn (L : Set ClosedDisk)) = ENNReal.ofReal (1 / 2) ∧
      dimH (L : Set ClosedDisk) = ENNReal.ofReal (3 / 2) := by
  rw [stableLaminationLaw, ProbabilityMeasure.toMeasure_map]
  let : Nonempty (D 1 ℝ) := ⟨ofContinuous (T := 1) (ContinuousMap.const _ 0)⟩
  exact ae_map_of_ae_preimage aemeasurable_cadlagCompacts_levyExcLaw_two
    (ae_lamination_dimensions_of_excursion_two hbound hpre hpost)

end BGW.Laminations.StableLaminationDimension
