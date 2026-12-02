/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module
public import BGW.Looptrees.ExcursionCoding
public import BGW.Looptrees.ExcursionGH
public import BGW.StableTrees.ExhaustionFinal
import Mathlib.Data.NNRat.Encodable
import BGW.StableTrees.StableProcessJumps

/-!
# Stable excursion coding and exhaustion

The bridge from local stable paths to the deterministic loop-excursion interface.
-/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical
open BGW.Skorokhod BGW.StableTrees BGW.StableTrees.Exhaustion

namespace BGW.Looptrees

/-- Restriction identifies the compact interval infimum with the DLoc
future infimum on nonempty intervals, without an excursion premise
([CurienKortchemski2014] l. 339,557–576). -/
theorem excursionInf_restrict (f : DLoc) (r t : unitInterval) (hrt : r ≤ t) :
    excursionInf (DLoc.restrict 1 f) r t = futureInf f (unitTime t) (unitTime r) := by
  have he : (DLoc.restrict 1 f) '' Icc r t =
      Set.range (fun u : Icc (min (unitTime r) (unitTime t)) (unitTime t) => f.1 u) := by
    rw [min_eq_left (show unitTime r ≤ unitTime t from hrt)]
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨unitTime u, hu⟩, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨⟨(u.1 : ℝ), u.1.2, by exact_mod_cast u.2.2.trans t.2.2⟩,
        u.2, rfl⟩
  exact congrArg sInf he

/-- The blueprint's raw-coordinate identity is valid at positive ancestors;
off ancestry the total coordinate is required ([CurienKortchemski2014] l. 347,360,576). -/
theorem excursionAncestorCoord_restrict_of_ancestral (f : DLoc) (r t : unitInterval)
    (hr : 0 < (r : ℝ)) (ha : Ancestral f (unitTime r) (unitTime t)) :
    excursionAncestorCoord (DLoc.restrict 1 f) r t =
      ancestralResidual f (unitTime t) (r : ℝ) := by
  have hrt : r ≤ t := ha.1
  have hrn : (r : ℝ).toNNReal = unitTime r := by
    apply Subtype.ext
    exact Real.coe_toNNReal _ r.2.1
  change excursionInf (DLoc.restrict 1 f) r t -
    Function.leftLim (DLoc.restrict 1 f) r = _
  rw [excursionInf_restrict f r t hrt, leftLim_restrict_unit]
  simp only [ancestralResidual, hr, hrn,
    show (r : ℝ) ≤ (unitTime t : ℝ) from hrt, and_self, ha, ite_true]

/-- Residuals in `DLoc` equal total coordinates, including zero and one.
The raw-coordinate equality alone would be false off ancestry ([CurienKortchemski2014] l.
360,576). -/
theorem excursionTotalCoord_restrict (f : DLoc)
    (hf : IsLoopExcursion (DLoc.restrict 1 f)) (r t : unitInterval) :
    excursionTotalCoord (DLoc.restrict 1 f) r t =
      ancestralResidual f (unitTime t) (r : ℝ) := by
  let g : D 1 ℝ := DLoc.restrict 1 f
  change excursionTotalCoord g r t = _
  change IsLoopExcursion g at hf
  have hrn : (r : ℝ).toNNReal = unitTime r := by
    apply Subtype.ext
    exact Real.coe_toNNReal _ r.2.1
  by_cases hr : 0 < (r : ℝ)
  · by_cases hrt : r ≤ t
    · have hrtN : unitTime r ≤ unitTime t := hrt
      have hrtR : (r : ℝ) ≤ (unitTime t : ℝ) := hrt
      rw [excursionTotalCoord, ite_eq_left hrt, excursionAncestorCoord,
        excursionInf_restrict f r t hrt,
        show Function.leftLim g r = _ from leftLim_restrict_unit f r]
      unfold ancestralResidual
      rw [hrn]
      by_cases ha : Function.leftLim f.1 (unitTime r) ≤
          futureInf f (unitTime t) (unitTime r)
      · rw [ite_eq_left ⟨hr, hrtR, hrtN, ha⟩, max_eq_left (sub_nonneg.mpr ha)]
      · rw [ite_eq_right (by exact fun h => ha h.2.2.2),
          max_eq_right (sub_nonpos.mpr (le_of_not_ge ha))]
    · rw [excursionTotalCoord, ite_eq_right hrt]
      exact (ancestralResidual_off_window f _ _ (by
        intro h
        exact hrt h.2)).symm
  · have hr0 : r = 0 := Subtype.ext (le_antisymm (le_of_not_gt hr) r.2.1)
    subst r
    rw [ancestralResidual_off_window f _ _ (by simp)]
    rw [excursionTotalCoord, ite_eq_left (show (0 : unitInterval) ≤ t from t.2.1),
      excursionAncestorCoord, excursionInf_restrict f 0 t (by exact t.2.1),
      show Function.leftLim g 0 = _ from leftLim_restrict_unit f 0]
    have hz : futureInf f (unitTime t) 0 = 0 :=
      futureInf_zero_of_nonneg f _ hf.1 (fun u hu =>
        hf.2.2.1 ⟨u, u.2, by exact_mod_cast hu.trans t.2.2⟩)
    change max (futureInf f (unitTime t) 0 - Function.leftLim f.1 0) 0 = 0
    rw [hz, leftLim_eq_of_isBot isBot_zero]
    change max (0 - g 0) 0 = 0
    rw [hf.1]
    norm_num

/-- Removing the self atom gives the left-limit sum; terminal jumps at
positive t are retained before removal ([CurienKortchemski2014], left-limit formulation, l. 582). -/
theorem hasSum_residual_iff_left (f : DLoc)
    (hf : IsLoopExcursion (DLoc.restrict 1 f)) (t : unitInterval) :
    ExhaustsAt f (unitTime t) ↔
      HasSum (fun r : unitInterval => if r < t then
        excursionTotalCoord (DLoc.restrict 1 f) r t else 0)
        (Function.leftLim (DLoc.restrict 1 f) t) := by
  have hz : futureInf f (unitTime t) 0 = 0 := by
    apply futureInf_zero_of_nonneg f _ hf.1
    intro u hu
    exact hf.2.2.1 ⟨u, u.2, by exact_mod_cast hu.trans t.2.2⟩
  unfold ExhaustsAt
  rw [hz, sub_zero, hasSum_residual_reindex_unit]
  simp_rw [← excursionTotalCoord_restrict f hf]
  exact hasSum_excursionTotalCoord_iff_left _ hf t

/-- Exact simultaneous bridge from `DLoc` to the `D 1` real path, with no
change of exhaustion definition ([CurienKortchemski2014] l. 576–582). -/
theorem excursionExhaustion_restrict_iff (f : DLoc)
    (hf : IsLoopExcursion (DLoc.restrict 1 f)) :
    ExcursionExhaustion (DLoc.restrict 1 f) ↔
      ∀ t : ℝ≥0, t ≤ 1 → ExhaustsAt f t := by
  have he := excursionExhaustion_iff_left (show D 1 ℝ from DLoc.restrict 1 f) hf
  rw [he]
  change (∀ t : unitInterval, HasSum (fun r : unitInterval => if r < t then
    excursionTotalCoord (DLoc.restrict 1 f) r t else 0)
    (Function.leftLim (DLoc.restrict 1 f) t)) ↔ _
  simp_rw [← hasSum_residual_iff_left f hf]
  constructor
  · intro h t ht
    exact h ⟨t, t.2, by exact_mod_cast ht⟩
  · intro h t
    exact h (unitTime t) t.2.2

/-- Explicit bundled LoopExcursion bridge, at the existing excursionRestrict;
the bundle carries no exhaustion assumption ([CurienKortchemski2014] l. 576–582). -/
theorem loopExcursion_exhaustion_iff (e : Excursion)
    (he : IsLoopExcursion (excursionRestrict 1 e)) :
    let l : LoopExcursion := ⟨excursionRestrict 1 e, he⟩
    ExcursionExhaustion l.1 ↔ ∀ t : ℝ≥0, t ≤ 1 → ExhaustsAt e.path t := by
  exact excursionExhaustion_restrict_iff e.path he

private theorem totalCoord_zero (g : D 1 ℝ) (t : unitInterval) :
    excursionTotalCoord g 0 t = 0 := by
  rw [excursionTotalCoord, ite_eq_left (show (0 : unitInterval) ≤ t from t.2.1),
    excursionAncestorCoord,
    leftLim_eq_of_isBot (fun b => b.2.1)]
  apply max_eq_right
  apply sub_nonpos.mpr
  exact csInf_le ((isBounded_range g).bddBelow.mono (image_subset_range _ _))
    ⟨0, ⟨le_rfl, t.2.1⟩, rfl⟩

private theorem totalCoord_residual (f : DLoc) (r t : unitInterval) :
    excursionTotalCoord (DLoc.restrict 1 f) r t =
      ancestralResidual f (unitTime t) (r : ℝ) := by
  let g : D 1 ℝ := DLoc.restrict 1 f
  change excursionTotalCoord g r t = _
  have hrn : (r : ℝ).toNNReal = unitTime r := by
    apply Subtype.ext
    exact Real.coe_toNNReal _ r.2.1
  by_cases hr : 0 < (r : ℝ)
  · by_cases hrt : r ≤ t
    · have hrtN : unitTime r ≤ unitTime t := hrt
      have hrtR : (r : ℝ) ≤ (unitTime t : ℝ) := hrt
      rw [excursionTotalCoord, ite_eq_left hrt, excursionAncestorCoord,
        excursionInf_restrict f r t hrt,
        show Function.leftLim g r = _ from leftLim_restrict_unit f r]
      unfold ancestralResidual
      rw [hrn]
      by_cases ha : Function.leftLim f.1 (unitTime r) ≤
          futureInf f (unitTime t) (unitTime r)
      · rw [ite_eq_left ⟨hr, hrtR, hrtN, ha⟩, max_eq_left (sub_nonneg.mpr ha)]
      · rw [ite_eq_right (by exact fun h => ha h.2.2.2),
          max_eq_right (sub_nonpos.mpr (le_of_not_ge ha))]
    · rw [excursionTotalCoord, ite_eq_right hrt]
      exact (ancestralResidual_off_window f _ _ (by
        intro h
        exact hrt h.2)).symm
  · have hr0 : r = 0 := Subtype.ext (le_antisymm (le_of_not_gt hr) r.2.1)
    subst r
    rw [totalCoord_zero, ancestralResidual_off_window f _ _ (by simp)]

private theorem exhaustion_normalized (f : DLoc) :
    ExcursionExhaustion (DLoc.restrict 1 f) ↔
      f.1 0 = 0 ∧ futureInf f 1 0 = 0 ∧
        ∀ t : ℝ≥0, t ≤ 1 → exhaustionDefect f t = 0 := by
  let g : D 1 ℝ := DLoc.restrict 1 f
  constructor
  · intro h
    have h0 : f.1 0 = 0 := by
      have he : (fun r : unitInterval => excursionTotalCoord g r 0) = fun _ => 0 := by
        funext r
        by_cases hr : r ≤ 0
        · have hr0 : r = 0 := le_antisymm hr r.2.1
          subst r
          exact totalCoord_zero g 0
        · simp only [excursionTotalCoord, ite_eq_right hr]
      have hh : HasSum (fun r : unitInterval => excursionTotalCoord g r 0) (g 0) := h 0
      rw [he] at hh
      exact hh.unique hasSum_zero
    have hn : ∀ u : ℝ≥0, u ≤ 1 → 0 ≤ f.1 u := by
      intro u hu
      have hh := h ⟨u, u.2, by exact_mod_cast hu⟩
      exact hh.nonneg (fun r => by
        change 0 ≤ excursionTotalCoord g r ⟨u, u.2, by exact_mod_cast hu⟩
        unfold excursionTotalCoord
        split_ifs
        · exact le_max_right _ _
        · exact le_rfl)
    refine ⟨h0, futureInf_zero_of_nonneg f 1 h0 hn, ?_⟩
    intro t ht
    apply (exhaustsAt_iff_defect_eq_zero f t).mp
    have hz := futureInf_zero_of_nonneg f t h0 (fun u hu => hn u (hu.trans ht))
    unfold ExhaustsAt
    rw [hz, sub_zero]
    apply (hasSum_residual_reindex_unit f ⟨t, t.2, by exact_mod_cast ht⟩ (f.1 t)).mpr
    have hh := h ⟨t, t.2, by exact_mod_cast ht⟩
    change HasSum (fun r : unitInterval =>
      excursionTotalCoord (DLoc.restrict 1 f) r ⟨t, t.2, by exact_mod_cast ht⟩)
      (f.1 t) at hh
    simpa only [totalCoord_residual] using hh
  · rintro ⟨h0, hI, hE⟩ t
    have hn : ∀ u : ℝ≥0, u ≤ unitTime t → 0 ≤ f.1 u := by
      intro u hu
      rw [← hI]
      exact futureInf_le_eval f 1 0 u ⟨by simp, hu.trans t.2.2⟩
    have hz := futureInf_zero_of_nonneg f (unitTime t) h0 hn
    have hh := (exhaustsAt_iff_defect_eq_zero f (unitTime t)).mpr (hE _ t.2.2)
    unfold ExhaustsAt at hh
    rw [hz, sub_zero, hasSum_residual_reindex_unit] at hh
    change HasSum (fun r : unitInterval =>
      excursionTotalCoord (DLoc.restrict 1 f) r t) (f.1 (unitTime t))
    simpa only [← totalCoord_residual] using hh

private theorem supported_unit_of_rat (f : DLoc)
    (hq : ∀ q : ℚ≥0, (q : ℝ≥0) < 1 →
      IsCountablySupported (futureInfSource f (q : ℝ≥0)))
    (t : ℝ≥0) (ht : t ≤ 1) : IsCountablySupported (futureInfSource f t) := by
  classical
  let Q := {q : ℚ≥0 // (q : ℝ≥0) < 1}
  choose A hAcount hAnull using (fun q : Q => hq q.1 q.2)
  let B : Set ℝ := insert (t : ℝ) (⋃ q : Q, A q)
  have hBcount : B.Countable := by
    apply Set.Countable.insert
    exact countable_iUnion hAcount
  refine ⟨B, hBcount, ?_⟩
  have hnull (q : {q : Q // (q.1 : ℝ≥0) < t}) :
      (explorationStieltjes f t).measure
        ((A q.1)ᶜ ∩ Ioc 0 ((q.1.1 : ℝ≥0) : ℝ)) = 0 := by
    have hz : futureInfSource f t ((A q.1)ᶜ ∩ Ioc 0 ((q.1.1 : ℝ≥0) : ℝ)) = 0 := by
      rw [← Measure.restrict_apply (hAcount q.1).measurableSet.compl]
      exact nonpos_iff_eq_zero.mp
        ((Measure.le_iff'.mp (futureInfSource_restrict_le f q.2.le) _).trans
          (le_of_eq (hAnull q.1)))
    have hsub : (A q.1)ᶜ ∩ Ioc 0 ((q.1.1 : ℝ≥0) : ℝ) ⊆ Ioc 0 (t : ℝ) := by
      apply inter_subset_right.trans
      exact Ioc_subset_Ioc_right (by exact_mod_cast q.2.le)
    rw [futureInfSource, Measure.restrict_apply
      ((hAcount q.1).measurableSet.compl.inter measurableSet_Ioc), inter_eq_left.mpr hsub] at hz
    exact hz
  rw [futureInfSource, Measure.restrict_apply hBcount.measurableSet.compl]
  apply measure_mono_null ?_ (measure_iUnion_null hnull)
  intro s hs
  have hs0 : 0 < s := hs.2.1
  have hst : s < (t : ℝ) := by
    apply lt_of_le_of_ne hs.2.2
    intro heq
    exact hs.1 (mem_insert_iff.mpr (Or.inl heq))
  have hcoe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal _ hs0.le
  have hstNN : s.toNNReal < t := by
    exact_mod_cast (show (s.toNNReal : ℝ) < (t : ℝ) by rw [hcoe]; exact hst)
  obtain ⟨q, hsq, hqt⟩ := BGW.Probability.exists_nnrat_btwn hstNN
  refine mem_iUnion.mpr ⟨⟨⟨q, hqt.trans_le ht⟩, hqt⟩, ?_, ⟨hs0, ?_⟩⟩
  · intro hsA
    exact hs.1 (mem_insert_of_mem _ (mem_iUnion.mpr ⟨⟨q, hqt.trans_le ht⟩, hsA⟩))
  · rw [← hcoe]
    exact_mod_cast hsq.le

private def extendForRestriction (T : ℝ≥0) (f : D (T : ℝ) ℝ) : DLoc := by
  let κ : ℝ≥0 → Set.Icc (0 : ℝ) (T : ℝ) := fun u =>
    ⟨min (u : ℝ) T, le_min u.2 T.2, min_le_right _ _⟩
  have hκ : Continuous κ := Continuous.subtype_mk
    (continuous_subtype_val.min continuous_const) fun u => ⟨le_min u.2 T.2, min_le_right _ _⟩
  refine ⟨fun u => f (κ u), ?_⟩
  constructor
  · intro t
    by_cases ht : (t : ℝ) < T
    · have hmap : MapsTo κ (Set.Ioi t) (Set.Ioi (κ t)) := by
        intro u hu
        change (t : ℝ) < (u : ℝ) at hu
        change (κ t : ℝ) < (κ u : ℝ)
        simp only [κ, min_eq_left ht.le]
        exact (lt_min_iff.mpr ⟨hu, ht⟩)
      exact f.2.isRightContinuous (κ t) |>.comp
        hκ.continuousAt.continuousWithinAt hmap
    · have htT : T ≤ (t : ℝ) := le_of_not_gt ht
      have hconst : ∀ u ∈ Set.Ioi t, κ u = κ t := by
        intro u hu
        change (t : ℝ) < (u : ℝ) at hu
        apply Subtype.ext
        simp [κ, min_eq_right htT, min_eq_right (htT.trans hu.le)]
      exact tendsto_nhdsWithin_congr (fun u hu => congrArg f (hconst u hu).symm)
        tendsto_const_nhds
  · intro t
    by_cases ht : (t : ℝ) ≤ T
    · have hmap : MapsTo κ (Set.Iio t) (Set.Iio (κ t)) := by
        intro u hu
        change (u : ℝ) < (t : ℝ) at hu
        have huT : (u : ℝ) ≤ T := hu.le.trans ht
        change (κ u : ℝ) < (κ t : ℝ)
        simp only [κ, min_eq_left huT, min_eq_left ht]
        exact hu
      obtain ⟨l, hl⟩ := f.2.tendsto_nhdsLT (κ t)
      have hκleft : Tendsto κ (𝓝[Set.Iio t] t) (𝓝[Set.Iio (κ t)] (κ t)) := by
        apply tendsto_nhdsWithin_iff.mpr
        refine ⟨tendsto_nhdsWithin_of_tendsto_nhds hκ.continuousAt, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with u hu
        exact hmap hu
      exact ⟨l, hl.comp hκleft⟩
    · have htT : T < t := by exact_mod_cast (lt_of_not_ge ht)
      have hev : ∀ᶠ u in 𝓝[Set.Iio t] t, T < u :=
        (eventually_gt_nhds htT).filter_mono nhdsWithin_le_nhds
      have hconst : ∀ u : ℝ≥0, T < u → κ u = κ t := by
        intro u hu
        apply Subtype.ext
        have hu' : (T : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu.le
        simp [κ, min_eq_right hu', min_eq_right (show (T : ℝ) ≤ (t : ℝ) from htT.le)]
      have hfg : (fun u : ℝ≥0 => f (κ u)) =ᶠ[𝓝[Set.Iio t] t]
          fun _ => f (κ t) := by
        filter_upwards [hev] with u hu
        exact congrArg f (hconst u hu)
      exact ⟨f (κ t), (tendsto_congr' hfg).2 tendsto_const_nhds⟩

private theorem restrict_one_surjective : Function.Surjective (DLoc.restrict 1) := by
  intro g
  refine ⟨extendForRestriction 1 g, ?_⟩
  apply BGW.Skorokhod.ext
  intro t
  change g ⟨min (t : ℝ) (1 : ℝ≥0),
    le_min t.2.1 zero_le_one, min_le_right _ _⟩ = g t
  congr 1
  apply Subtype.ext
  exact min_eq_left t.2.2

private theorem bounded_defect_iff_rat (f : DLoc) :
    (∀ t : ℝ≥0, t ≤ 1 → exhaustionDefect f t = 0) ↔
      ∀ q : ℚ≥0, (q : ℝ≥0) < 1 → exhaustionDefect f q = 0 := by
  constructor
  · intro h q hq
    exact h q hq.le
  · intro h t ht
    apply (exhaustionDefect_eq_zero_iff f t).mpr
    apply supported_unit_of_rat f _ t ht
    intro q hq
    exact (exhaustionDefect_eq_zero_iff f q).mp (h q hq)

private theorem measurable_futureInf_fixed (t u : ℝ≥0) :
    Measurable (fun f : DLoc => futureInf f t u) := by
  exact Measurable.comp (g := fun p : (ℝ≥0 × ℝ≥0) × DLoc => futureInf p.2 p.1.1 p.1.2)
    (f := fun f : DLoc => ((t, u), f)) measurable_futureInf_uncurry
    ((measurable_const.prodMk measurable_const).prodMk measurable_id)

private theorem measurableSet_bounded_defect :
    MeasurableSet {f : DLoc | ∀ t : ℝ≥0, t ≤ 1 → exhaustionDefect f t = 0} := by
  have he : {f : DLoc | ∀ t : ℝ≥0, t ≤ 1 → exhaustionDefect f t = 0} =
      ⋂ q : {q : ℚ≥0 // (q : ℝ≥0) < 1},
        {f : DLoc | exhaustionDefect f q.1 = 0} := by
    ext f
    simp only [mem_ofPred_eq, mem_iInter]
    exact (bounded_defect_iff_rat f).trans
      ⟨fun h q => h q.1 q.2, fun h q hq => h ⟨q, hq⟩⟩
  rw [he]
  exact MeasurableSet.iInter fun q =>
    measurableSet_eq_fun (measurable_exhaustionDefect q.1) measurable_const

/-- Routine. Exhaustion is a measurable property of paths in `D 1 ℝ` (same purpose). -/
theorem measurableSet_excursionExhaustion :
    MeasurableSet {f : BGW.Skorokhod.D 1 ℝ | ExcursionExhaustion f} := by
  apply ((DLoc.measurable_restrict 1).measurableSet_preimage_iff_of_surjective
    restrict_one_surjective).mp
  have he : (DLoc.restrict 1) ⁻¹' {g : D 1 ℝ | ExcursionExhaustion g} =
      {f : DLoc | f.1 0 = 0} ∩ {f : DLoc | futureInf f 1 0 = 0} ∩
        {f : DLoc | ∀ t : ℝ≥0, t ≤ 1 → exhaustionDefect f t = 0} := by
    ext f
    simp only [mem_preimage, mem_ofPred_eq, mem_inter_iff]
    exact (exhaustion_normalized f).trans and_assoc.symm
  refine he.symm ▸ ?_
  exact ((measurableSet_eq_fun (DLoc.measurable_eval 0) measurable_const).inter
    (measurableSet_eq_fun (measurable_futureInf_uncurry.comp
      ((measurable_const.prodMk measurable_const).prodMk measurable_id))
        measurable_const)).inter measurableSet_bounded_defect

-- `measurableSet_isLoopExcursion` (the excursion predicate is measurable) is proved without the stable
-- layer in `BGW.Looptrees.ExcursionGH`, imported above.

private theorem upperSemicontinuous_of_no_negative_jumps (f : DLoc)
    (hf : ∀ u, Function.leftLim f.1 u ≤ f.1 u) : UpperSemicontinuous f.1 := by
  intro u a ha
  rw [← nhdsLT_sup_nhdsGE u, eventually_sup]
  constructor
  · exact (f.2.tendsto_nhdsLT_leftLim u).eventually
      (eventually_lt_nhds ((hf u).trans_lt ha))
  · have hc : ContinuousWithinAt f.1 (Ici u) u := by
      rw [ContinuousWithinAt, ← nhdsGT_sup_nhdsWithin_singleton u, tendsto_sup]
      exact ⟨f.2.isRightContinuous u,
        by simpa only [nhdsWithin_singleton] using tendsto_pure_nhds f.1 u⟩
    exact hc.eventually (eventually_lt_nhds ha)

private theorem no_negative_jumps_of_upperSemicontinuous (f : DLoc)
    (hf : UpperSemicontinuous f.1) : ∀ u, Function.leftLim f.1 u ≤ f.1 u := by
  intro u
  by_cases hu : u = 0
  · subst u
    rw [leftLim_eq_of_isBot isBot_zero]
  · let : NeBot (𝓝[<] u) := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.mpr hu⟩
    apply le_of_forall_gt_imp_ge_of_dense
    intro a ha
    exact le_of_tendsto (f.2.tendsto_nhdsLT_leftLim u)
      (((hf u a ha).filter_mono nhdsWithin_le_nhds).mono fun _ hx => hx.le)

/-- Support required to form the LoopExcursion bundle; independent of
exhaustion ([CurienKortchemski2014] l. 326–332,576; existing BGW excursion laws). -/
theorem ae_unit_isLoopExcursion {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ e ∂(unitExcursionLaw θ : Measure Excursion),
      IsLoopExcursion (excursionRestrict 1 e) := by
  let N : DLoc → Excursion := fun f => normalizeExc θ (straddlingExcursion 1 f)
  have hN : AEMeasurable N (stableLocalLaw θ) :=
    (aemeasurable_straddleData ⟨hθ.1, hθ.2.le⟩ 1).snd
  have hp : ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc),
      IsLoopExcursion (excursionRestrict 1 (N f)) := by
    filter_upwards [ae_leftLim_le_stableLocalLaw ⟨hθ.1, hθ.2.le⟩,
      ae_normalize_straddling_path ⟨hθ.1, hθ.2.le⟩ zero_lt_one,
      ae_straddle_spec ⟨hθ.1, hθ.2.le⟩ zero_lt_one] with f hn he hs
    let c : ℝ := (straddleLife 1 f) ^ (-(1 / θ))
    let φ : ℝ≥0 → ℝ≥0 := fun s =>
      min (straddleStart 1 f + (straddleEnd 1 f - straddleStart 1 f) * s)
        (straddleEnd 1 f)
    let ψ : ℝ → ℝ := fun x => c * (x - f.1 (straddleStart 1 f))
    have hφ : Continuous φ := by fun_prop
    have hψ : Continuous ψ := by fun_prop
    have hψmono : Monotone ψ := fun x y hxy =>
      mul_le_mul_of_nonneg_left (sub_le_sub_right hxy _) (Real.rpow_nonneg (by
        exact sub_nonneg.mpr
          (NNReal.coe_le_coe.mpr (hs.2.1.le.trans hs.2.2.1.le))) _)
    have hupper : UpperSemicontinuous (N f).path.1 := by
      have hh := hψ.comp_upperSemicontinuous
        ((upperSemicontinuous_of_no_negative_jumps f hn).comp hφ) hψmono
      have heq : (N f).path.1 = ψ ∘ f.1 ∘ φ := funext he
      rw [heq]
      exact hh
    have hj := no_negative_jumps_of_upperSemicontinuous (N f).path hupper
    refine ⟨(N f).2.1, ?_, fun t => (N f).2.2.1 _, ?_⟩
    · exact (N f).2.2.2 1 (by
        change (normalizeExc θ (straddlingExcursion 1 f)).lifetime ≤ 1
        rw [normalizeExc_lifetime])
    · intro t
      change Function.leftLim (DLoc.restrict 1 (N f).path) t ≤ _
      rw [leftLim_restrict_unit]
      exact hj (unitTime t)
  have hm : (stableLocalLaw θ : Measure DLoc).map N =
      (unitExcursionLaw θ : Measure Excursion) :=
    map_normalize_straddling_eq_unitExcursionLaw ⟨hθ.1, hθ.2.le⟩ zero_lt_one
  rw [← hm]
  exact (ae_map_iff hN
    ((measurable_excursionRestrict 1) measurableSet_isLoopExcursion)).mpr hp

/-- [CurienKortchemski2014] coro:exc on the existing normalized excursion carrier, explicitly
restricted to D 1 real ([CurienKortchemski2014] l. 576–582). -/
theorem ae_unit_excursionExhaustion {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ e ∂(unitExcursionLaw θ : Measure Excursion),
      ExcursionExhaustion (excursionRestrict 1 e) := by
  filter_upwards [ae_unit_isLoopExcursion hθ,
    ae_unit_futureInfSource_countablySupported hθ] with e he ha
  exact (excursionExhaustion_restrict_iff e.path he).mpr
    (fun t _ => exhaustsAt_of_countablySupported e.path t (ha t))

/-- Under BGW's existing normalized path law, one exceptional set works for all `t ∈ [0,1]`,
with no additional premise ([CurienKortchemski2014] l. 576–582). -/
theorem ae_levyExcLaw_excursionExhaustion {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ f ∂(levyExcLaw θ : Measure (D 1 ℝ)), ExcursionExhaustion f := by
  change ∀ᵐ f ∂((unitExcursionLaw θ : Measure Excursion).map (excursionRestrict 1)),
    ExcursionExhaustion f
  exact (ae_map_iff (measurable_excursionRestrict 1).aemeasurable
    measurableSet_excursionExhaustion).mpr (ae_unit_excursionExhaustion hθ)

end BGW.Looptrees

namespace BGW.Looptrees

/-- The event called G_θ: the same set for every θ; only the law varies.
[CurienKortchemski2014] thm:continuity l. 993–1000, proof l. 1106–1119, using coro:exc l.
576–582. -/
def goodLoopExcursions : Set (D 1 ℝ) :=
  {f | IsLoopExcursion f ∧ ExcursionExhaustion f}

/-- Measurability from the two proved event-measurability suppliers;
[CurienKortchemski2014] thm:continuity l. 1033–1044,1106–1119. -/
theorem measurableSet_goodLoopExcursions : MeasurableSet goodLoopExcursions := by
  exact measurableSet_isLoopExcursion.inter measurableSet_excursionExhaustion

/-- Stable excursion law is supported on G_θ, including simultaneous exhaustion;
[CurienKortchemski2014] thm:continuity l. 1033–1044,1106–1119 and coro:exc l. 576–582.
Uses proved ae_unit_isLoopExcursion and ae_levyExcLaw_excursionExhaustion. -/
theorem levyExcLaw_goodLoopExcursions {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    (levyExcLaw θ : Measure (D 1 ℝ)) goodLoopExcursions = 1 := by
  apply (mem_ae_iff_prob_eq_one measurableSet_goodLoopExcursions).mp
  have hloop : ∀ᵐ f ∂(levyExcLaw θ : Measure (D 1 ℝ)), IsLoopExcursion f := by
    change ∀ᵐ f ∂((unitExcursionLaw θ : Measure Excursion).map (excursionRestrict 1)),
      IsLoopExcursion f
    exact (ae_map_iff (measurable_excursionRestrict 1).aemeasurable
      measurableSet_isLoopExcursion).mpr (ae_unit_isLoopExcursion hθ)
  filter_upwards [hloop, ae_levyExcLaw_excursionExhaustion hθ] with f hf hfx
  exact ⟨hf, hfx⟩

end BGW.Looptrees
