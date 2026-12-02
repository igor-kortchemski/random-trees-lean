/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LadderJumpEstimateAux
public import BGW.StableTrees.StableJumpCompensation
import BGW.StableTrees.SupremumDrawdownClock
import BGW.StableTrees.SupremumLadderTransformExact
import BGW.StableTrees.HeightProcessTwo
import BGW.Probability.PoissonCharacterizationWindow

/-!
# Compensation for marked supremum jumps

Predictable compensation computes the discounted record count on the whole path. The
exponential-time drawdown law and restart at the inverse local time of level one give the
discounted mean on the unit label window. In the zero-discount limit, the change of variables
from drawdown `d` to ratio `1 - d / x` on `0 < d < x` gives the factor `x` in the mark measure.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open BGW.Skorokhod

namespace BGW.StableTrees

private noncomputable def leftIndex (n : ℕ) (s : ℝ≥0) : ℕ := ⌈s * (n + 1 : ℝ≥0)⌉₊ - 1

private noncomputable def gridTime (n k : ℕ) : ℝ≥0 := (k : ℝ≥0) / (n + 1 : ℝ≥0)

private theorem mem_gridWindow (n : ℕ) {s : ℝ≥0} (hs : 0 < s) :
    s ∈ Ioc (gridTime n (leftIndex n s)) (gridTime n (leftIndex n s + 1)) := by
  have hpos : 0 < ⌈s * (n + 1 : ℝ≥0)⌉₊ := by
    apply Nat.lt_ceil.mpr
    simpa only [Nat.cast_zero] using mul_pos hs (show 0 < (n + 1 : ℝ≥0) by positivity)
  have he : ((leftIndex n s + 1 : ℕ) : ℝ≥0) = ⌈s * (n + 1 : ℝ≥0)⌉₊ := by
    have he' : leftIndex n s + 1 = ⌈s * (n + 1 : ℝ≥0)⌉₊ :=
      Nat.sub_add_cancel hpos
    exact_mod_cast he'
  have hh := Nat.ceil_lt_add_one (show 0 ≤ s * (n + 1 : ℝ≥0) from bot_le)
  rw [← he, Nat.cast_add, Nat.cast_one, add_lt_add_iff_right] at hh
  exact ⟨(div_lt_iff₀ (by positivity)).mpr hh,
    (le_div_iff₀ (by positivity)).mpr (he ▸ Nat.le_ceil _)⟩

private theorem gridWindow_unique {n j k : ℕ} {s : ℝ≥0}
    (hj : s ∈ Ioc (gridTime n j) (gridTime n (j + 1)))
    (hk : s ∈ Ioc (gridTime n k) (gridTime n (k + 1))) : j = k := by
  have hjk : (j : ℝ≥0) < ((k + 1 : ℕ) : ℝ≥0) :=
    (div_lt_div_iff_of_pos_right (by positivity)).mp (hj.1.trans_le hk.2)
  have hkj : (k : ℝ≥0) < ((j + 1 : ℕ) : ℝ≥0) :=
    (div_lt_div_iff_of_pos_right (by positivity)).mp (hk.1.trans_le hj.2)
  have hjk' : j < k + 1 := by exact_mod_cast hjk
  have hkj' : k < j + 1 := by exact_mod_cast hkj
  omega

private theorem tendsto_gridTime_left {s : ℝ≥0} (hs : 0 < s) :
    Tendsto (fun n => gridTime n (leftIndex n s)) atTop (𝓝[<] s) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨NNReal.tendsto_coe.mp ?_,
    Eventually.of_forall fun n => (mem_gridWindow n hs).1⟩
  have hlow : Tendsto (fun n : ℕ => (s : ℝ) - 1 / (n + 1 : ℝ)) atTop (𝓝 (s : ℝ)) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (s : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
  · intro n
    have hn : (s : ℝ) ≤ ((leftIndex n s : ℝ) + 1) / (n + 1 : ℝ) := by
      have hn := (mem_gridWindow n hs).2
      dsimp only [gridTime] at hn
      exact_mod_cast hn
    rw [add_div] at hn
    change (s : ℝ) - 1 / (n + 1 : ℝ) ≤ (leftIndex n s : ℝ) / (n + 1 : ℝ)
    linarith
  · intro n
    exact_mod_cast (mem_gridWindow n hs).1.le

private theorem measurable_grid_process {H : ℝ≥0 → DLoc → ℝ}
    (hH : ∀ s, Measurable[DLoc.filtration s] (H s)) (n : ℕ) :
    Measurable[DLoc.filtration.predictable]
      (fun p : ℝ≥0 × DLoc => H (gridTime n (leftIndex n p.1)) p.2) := by
  apply measurable_of_Ioi
  intro c
  have he : (fun p : ℝ≥0 × DLoc => H (gridTime n (leftIndex n p.1)) p.2) ⁻¹' Ioi c =
      ({0} ×ˢ (H 0 ⁻¹' Ioi c)) ∪ ⋃ k : ℕ,
        Ioc (gridTime n k) (gridTime n (k + 1)) ×ˢ (H (gridTime n k) ⁻¹' Ioi c) := by
    ext p
    by_cases hp : p.1 = 0
    · have hzero : gridTime n (leftIndex n 0) = 0 := by simp [leftIndex, gridTime]
      simp only [mem_preimage, mem_union, mem_prod, hp, hzero, mem_singleton_iff,
        true_and, mem_iUnion, mem_Ioc]
      exact ⟨Or.inl, fun h => h.elim id (fun ⟨k, hk⟩ => (not_lt_of_ge bot_le hk.1.1).elim)⟩
    · have hs : 0 < p.1 := pos_iff_ne_zero.mpr hp
      simp only [mem_preimage, mem_union, mem_prod, mem_singleton_iff, hp,
        false_and, false_or, mem_iUnion]
      refine ⟨fun h => ⟨leftIndex n p.1, mem_gridWindow n hs, h⟩, ?_⟩
      rintro ⟨k, hk, hc⟩
      rwa [gridWindow_unique (mem_gridWindow n hs) hk]
  rw [he]
  exact (measurableSet_predictable_singleton_bot_prod (hH 0 measurableSet_Ioi)).union
    (MeasurableSet.iUnion fun k => measurableSet_predictable_Ioc_prod _ _
      (hH (gridTime n k) measurableSet_Ioi))

private theorem measurable_drawdown_adapted (s : ℝ≥0) :
    Measurable[DLoc.filtration s] (fun f => supReflected f s) := by
  have hraw : MeasurableSpace.comap (DLoc.restrict s) inferInstance ≤ DLoc.rawFiltration s := by
    change _ ≤ ⨆ t ≤ s, MeasurableSpace.comap (DLoc.eval t) inferInstance
    rw [BGW.Skorokhod.measurableSpace_eq_iSup_comap_eval
      (T := (s : ℝ)) (E := ℝ) (S := univ) dense_univ s.2 (by simp)]
    simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp,
      Function.comp_def, mem_univ, iSup_true, iSup_le_iff]
    intro t
    let u : ℝ≥0 := ⟨t, t.2.1⟩
    have hu : u ≤ s := t.2.2
    exact le_iSup_of_le u (le_iSup_of_le hu le_rfl)
  exact ((measurable_supRunning_prefix s).mono
    (hraw.trans (DLoc.rawFiltration.le_rightCont s)) le_rfl).sub (DLoc.adapted_eval s)

private theorem measurable_drawdownLeft_predictable :
    Measurable[DLoc.filtration.predictable]
      (fun p : ℝ≥0 × DLoc => Function.leftLim (supReflected p.2) p.1) := by
  let : MeasurableSpace (ℝ≥0 × DLoc) := DLoc.filtration.predictable
  apply measurable_of_tendsto_metrizable (measurable_grid_process measurable_drawdown_adapted)
  apply tendsto_pi_nhds.mpr
  rintro ⟨s, f⟩
  by_cases hs : s = 0
  · subst s
    simpa only [leftIndex, gridTime, zero_mul, Nat.ceil_zero, Nat.zero_sub, Nat.cast_zero,
      zero_div, leftLim_eq_of_isBot isBot_zero] using
      (tendsto_const_nhds (x := supReflected f 0) (f := (atTop : Filter ℕ)))
  · exact ((isCadlag_supReflected f).tendsto_nhdsLT_leftLim s).comp
      (tendsto_gridTime_left (pos_iff_ne_zero.mpr hs))

private theorem measurable_time_predictable :
    Measurable[DLoc.filtration.predictable] (Prod.fst : ℝ≥0 × DLoc → ℝ≥0) := by
  apply measurable_of_Ioi
  intro s
  have he : (Prod.fst : ℝ≥0 × DLoc → ℝ≥0) ⁻¹' Ioi s = Ioi s ×ˢ univ := by
    ext p
    exact ⟨fun h => ⟨h, mem_univ _⟩, fun h => h.1⟩
  rw [he]
  exact measurableSet_predictable_Ioi_prod MeasurableSet.univ

private theorem measurable_drawdownLeft :
    Measurable (fun p : ℝ≥0 × DLoc => Function.leftLim (supReflected p.2) p.1) :=
  (measurable_leftLim_of_cadlag
    (measurable_supReflected_uncurry.comp measurable_swap) isCadlag_supReflected).comp
      measurable_swap

open scoped Classical in
private noncomputable def recordTest (B : Set (ℝ × ℝ)) (d x : ℝ) : ℝ≥0∞ :=
  if d < x ∧ (x, 1 - d / x) ∈ B then 1 else 0

private theorem measurable_recordTest {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) :
    Measurable (fun p : ℝ × ℝ => recordTest B p.1 p.2) := by
  unfold recordTest
  exact Measurable.ite ((measurableSet_lt measurable_fst measurable_snd).inter
    ((measurable_snd.prodMk (measurable_const.sub (measurable_fst.div measurable_snd))) hB))
      measurable_const measurable_const

private noncomputable def discount (q s : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-q * s))

private theorem measurable_discount (q : ℝ) : Measurable (discount q) :=
  (measurable_id.const_mul (-q)).exp.ennreal_ofReal

private noncomputable def jumpTest (q : ℝ) (B : Set (ℝ × ℝ)) (p : (ℝ≥0 × DLoc) × ℝ) : ℝ≥0∞ :=
  discount q p.1.1 * recordTest B (Function.leftLim (supReflected p.1.2) p.1.1) p.2

private theorem measurable_jumpTest_predictable (q : ℝ) {B : Set (ℝ × ℝ)}
    (hB : MeasurableSet B) :
    @Measurable _ _ (DLoc.filtration.predictable.prod inferInstance) _ (jumpTest q B) :=
  (((measurable_discount q).comp
    (measurable_time_predictable.comp measurable_fst).coe_nnreal_real)).mul
    ((measurable_recordTest hB).comp
      ((measurable_drawdownLeft_predictable.comp measurable_fst).prodMk measurable_snd))

private theorem measurable_jumpTest (q : ℝ) {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) :
    Measurable (jumpTest q B) :=
  ((measurable_discount q).comp measurable_fst.fst.coe_nnreal_real).mul
    ((measurable_recordTest hB).comp
      ((measurable_drawdownLeft.comp measurable_fst).prodMk measurable_snd))

private noncomputable def markIntegral (θ : ℝ) (B : Set (ℝ × ℝ)) (d : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, recordTest B d x ∂stableLevyMeasure θ

private theorem measurable_markIntegral (θ : ℝ) {B : Set (ℝ × ℝ)}
    (hB : MeasurableSet B) : Measurable (markIntegral θ B) := by
  let := sigmaFinite_stableLevyMeasure θ
  exact (measurable_recordTest hB).lintegral_prod_right'

private theorem ae_leftLim_eq_at_lebNN (g : DLoc) :
    Function.leftLim g.1 =ᵐ[lebNN] g.1 := by
  have hsub : {s | Function.leftLim g.1 s ≠ g.1 s} ⊆
      range (fun n => (localJumpTimeCover n g).untopD 0) := by
    intro s hs
    have hne : s ≠ 0 := by
      rintro rfl
      exact hs (leftLim_eq_of_isBot isBot_zero)
    obtain ⟨n, hn⟩ := localJumpTimeCover_spec.2 g s (pos_iff_ne_zero.mpr hne)
      (Ne.symm hs)
    exact ⟨n, by simp only [hn, WithTop.untopD_coe]⟩
  let : NullSingletonClass lebNN := ⟨fun x => by
    unfold lebNN
    change Measure.comap (Subtype.val : Ici (0 : ℝ) → ℝ) volume {x} = 0
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Ici).comap_apply]
    have he : (Subtype.val : Ici (0 : ℝ) → ℝ) '' ({x} : Set (Ici (0 : ℝ))) =
        {(x : ℝ)} := image_singleton
    rw [he, measure_singleton]⟩
  exact ae_iff.mpr (((countable_range _).mono hsub).measure_zero lebNN)

private noncomputable def discountedJumpCount (q : ℝ) (B : Set (ℝ × ℝ)) (f : DLoc) : ℝ≥0∞ :=
  ∫⁻ p, jumpTest q B ((p.1, f), p.2) ∂physicalJumpMeasure f

private theorem discounted_count_resolvent {θ q : ℝ} (hθ : 1 < θ ∧ θ < 2) (hq : 0 < q)
    {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) :
    (∫⁻ f, discountedJumpCount q B f ∂(stableLocalLaw θ : Measure DLoc)) =
      (ENNReal.ofReal q)⁻¹ *
        (∫⁻ d, markIntegral θ B d ∂expMeasure (q ^ (1 / θ))) := by
  let := sigmaFinite_lebNN
  let P : Measure DLoc := stableLocalLaw θ
  let K := markIntegral θ B
  have hK := measurable_markIntegral θ hB
  unfold discountedJumpCount
  rw [physicalJump_compensation_predictable hθ (measurable_jumpTest_predictable q hB)]
  have hinner (f : DLoc) (s : ℝ≥0) :
      (∫⁻ x, jumpTest q B ((s, f), x) ∂stableLevyMeasure θ) =
        discount q s * K (Function.leftLim (supReflected f) s) := by
    let d := Function.leftLim (supReflected f) s
    change (∫⁻ x, discount q s * recordTest B d x ∂stableLevyMeasure θ) =
      discount q s * (∫⁻ x, recordTest B d x ∂stableLevyMeasure θ)
    exact lintegral_const_mul _ ((measurable_recordTest hB).comp (measurable_const.prodMk
      measurable_id) : Measurable (fun x => recordTest B d x))
  simp_rw [hinner]
  have he : (∫⁻ f, ∫⁻ s, discount q s * K (Function.leftLim (supReflected f) s) ∂lebNN ∂P) =
      ∫⁻ f, ∫⁻ s, discount q s * K (supReflected f s) ∂lebNN ∂P := by
    apply lintegral_congr
    intro f
    apply lintegral_congr_ae
    filter_upwards [ae_leftLim_eq_at_lebNN ⟨supReflected f, isCadlag_supReflected f⟩] with s hs
    rw [show Function.leftLim (supReflected f) s = supReflected f s from hs]
  change (∫⁻ f, ∫⁻ s, discount q s * K (Function.leftLim (supReflected f) s) ∂lebNN ∂P) = _
  rw [he]
  let H (p : DLoc × ℝ≥0) := discount q p.2 * K (supReflected p.1 p.2)
  have hH : Measurable H := ((measurable_discount q).comp measurable_snd.coe_nnreal_real).mul
    (hK.comp (measurable_supReflected_uncurry.comp measurable_swap))
  change (∫⁻ f, ∫⁻ s, H (f, s) ∂lebNN ∂P) = _
  rw [lintegral_lintegral_swap hH.aemeasurable]
  have hvol : (∫⁻ s, ∫⁻ f, H (f, s) ∂P ∂lebNN) =
      ∫⁻ t in Ici (0 : ℝ), ∫⁻ f, H (f, t.toNNReal) ∂P := by
    unfold lebNN
    rw [← lintegral_subtype_comap measurableSet_Ici]
    change (∫⁻ s : Ici (0 : ℝ), ∫⁻ f, H (f, s) ∂P ∂Measure.comap Subtype.val volume) = _
    apply lintegral_congr
    intro s
    have hs : (s.1.toNNReal : ℝ≥0) = (s : ℝ≥0) :=
      Subtype.ext (Real.coe_toNNReal _ s.2)
    rw [hs]
  rw [hvol]
  have hc : (∫⁻ d, K d ∂expMeasure (q ^ (1 / θ))) =
      ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal q *
        (∫⁻ f, H (f, t.toNNReal) ∂P) := by
    let G (p : DLoc × ℝ) := K (supReflected p.1 p.2.toNNReal)
    have hG : Measurable G := hK.comp measurable_supReflected_expTime
    rw [← law_supReflected_expTime ⟨hθ.1, hθ.2.le⟩ hq,
      lintegral_map hK measurable_supReflected_expTime]
    change (∫⁻ p, G p ∂expClockLaw θ q) = _
    rw [lintegral_expClockLaw θ hq hG]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    have hm : Measurable fun f => K (supReflected f t.toNNReal) :=
      hK.comp (measurable_supReflected _)
    change ENNReal.ofReal (q * Real.exp (-q * t)) *
      (∫⁻ f, K (supReflected f t.toNNReal) ∂P) =
      ENNReal.ofReal q * (∫⁻ f, discount q t.toNNReal * K (supReflected f t.toNNReal) ∂P)
    rw [lintegral_const_mul _ hm, discount, Real.coe_toNNReal _ ht, ENNReal.ofReal_mul hq.le,
      mul_assoc]
  rw [hc, lintegral_const_mul]
  · rw [← mul_assoc, ENNReal.inv_mul_cancel (by simp [hq]) ENNReal.ofReal_ne_top, one_mul]
  · exact hH.lintegral_prod_left'.comp measurable_real_toNNReal

private def attachJump (f : DLoc) (p : ℝ≥0 × ℝ) : (ℝ≥0 × DLoc) × ℝ :=
  ((p.1, f), p.2)

private theorem measurable_attachJump (f : DLoc) : Measurable (attachJump f) :=
  (measurable_fst.prodMk measurable_const).prodMk measurable_snd

private noncomputable def jumpData (f : DLoc) : Measure ((ℝ≥0 × DLoc) × ℝ) :=
  (physicalJumpMeasure f).map (attachJump f)

private theorem measurable_jumpData : Measurable jumpData := by
  have he (f : DLoc) : jumpData f = Measure.sum (fun s : physicalJumpSet f =>
      Measure.dirac (attachJump f (s, physicalJumpSize f s))) := by
    rw [jumpData, physicalJumpMeasure, Measure.map_sum (measurable_attachJump f).aemeasurable]
    simp_rw [Measure.map_dirac' (measurable_attachJump f)]
  rw [show jumpData = _ from funext he]
  have hj : Measurable (fun p : DLoc × ℝ≥0 => physicalJumpSize p.1 p.2) :=
    measurable_ladder_increments.1
  have hm : Measurable (fun p : DLoc × ℝ≥0 =>
      attachJump p.1 (p.2, physicalJumpSize p.1 p.2)) :=
    (measurable_snd.prodMk measurable_fst).prodMk hj
  apply measurable_sum_dirac_at_jumps (measurableSet_lt measurable_const hj) hm
  intro f s hs
  exact ⟨pos_iff_ne_zero.mpr fun h => zero_notMem_physicalJumpSet f (h ▸ hs),
    (sub_pos.mp ((mem_physicalJumpSet f s).mp hs)).ne'⟩

private theorem measurable_discountedJumpCount (q : ℝ) {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) :
    Measurable (discountedJumpCount q B) := by
  have he (f : DLoc) : discountedJumpCount q B f = ∫⁻ p, jumpTest q B p ∂jumpData f := by
    rw [jumpData, lintegral_map (measurable_jumpTest q hB) (measurable_attachJump f)]
    rfl
  rw [show discountedJumpCount q B = _ from funext he]
  exact (Measure.measurable_lintegral (measurable_jumpTest q hB)).comp measurable_jumpData

private def unitCut (θ : ℝ) : Set ((ℝ≥0 × DLoc) × ℝ) :=
  {p | p.1.1 ≤ supLadderTime θ 1 p.1.2}

private theorem measurableSet_unitCut (θ : ℝ) : MeasurableSet (unitCut θ) :=
  measurableSet_le measurable_fst.fst
    ((Measurable.of_uncurry_left (f := supLadderTime θ)
      (measurable_supLadder_uncurry θ).1 (x := 1)).comp measurable_fst.snd)

private noncomputable def unitJumpData (θ : ℝ) (f : DLoc) : Measure ((ℝ≥0 × DLoc) × ℝ) :=
  (jumpData f).restrict (unitCut θ)

private theorem measurable_unitJumpData (θ : ℝ) : Measurable (unitJumpData θ) := by
  apply Measure.measurable_of_measurable_coe
  intro C hC
  simp only [unitJumpData, Measure.restrict_apply' (measurableSet_unitCut θ)]
  exact (Measure.measurable_coe (hC.inter (measurableSet_unitCut θ))).comp measurable_jumpData

private noncomputable def unitDiscountedCount (θ q : ℝ) (B : Set (ℝ × ℝ)) (f : DLoc) : ℝ≥0∞ :=
  ∫⁻ p, jumpTest q B p ∂unitJumpData θ f

private theorem unitDiscountedCount_eq {θ q : ℝ} {B : Set (ℝ × ℝ)} (hB : MeasurableSet B)
    (f : DLoc) :
    unitDiscountedCount θ q B f =
      ∫⁻ p in Iic (supLadderTime θ 1 f) ×ˢ univ, jumpTest q B (attachJump f p)
        ∂physicalJumpMeasure f := by
  unfold unitDiscountedCount unitJumpData jumpData
  rw [Measure.restrict_map (measurable_attachJump f) (measurableSet_unitCut θ),
    lintegral_map (measurable_jumpTest q hB) (measurable_attachJump f)]
  congr 2
  ext p
  exact ⟨fun h => ⟨h, mem_univ _⟩, fun h => h.1⟩

private theorem physicalJumpMeasure_tail (f : DLoc) (a : ℝ≥0) :
    (physicalJumpMeasure f).restrict (Ioi a ×ˢ univ) =
      (physicalJumpMeasure (DLoc.shift a f)).map (fun p => (a + p.1, p.2)) := by
  let g := DLoc.shift a f
  let atom (s : physicalJumpSet f) : ℝ≥0 × ℝ := (s, physicalJumpSize f s)
  let C : Set (ℝ≥0 × ℝ) := Ioi a ×ˢ univ
  let e : physicalJumpSet g ≃ {s : physicalJumpSet f // atom s ∈ C} :=
    { toFun := fun s => by
        have hs : 0 < (s : ℝ≥0) :=
          pos_iff_ne_zero.mpr fun h => zero_notMem_physicalJumpSet g (h ▸ s.2)
        have hj := (physicalJumpSize_shift f a hs)
        refine ⟨⟨a + s, ?_⟩, lt_add_of_pos_right _ hs, mem_univ _⟩
        rw [mem_physicalJumpSet, ← hj]
        exact s.2
      invFun := fun s => by
        have hs : a < (s.1 : ℝ≥0) := s.2.1
        refine ⟨(s.1 : ℝ≥0) - a, ?_⟩
        rw [mem_physicalJumpSet, show g = DLoc.shift a f from rfl,
          physicalJumpSize_shift f a (tsub_pos_of_lt hs), add_tsub_cancel_of_le hs.le]
        exact s.1.2
      left_inv := fun s => Subtype.ext (add_tsub_cancel_left a (s : ℝ≥0))
      right_inv := fun s => by
        apply Subtype.ext
        apply Subtype.ext
        change a + ((s.1 : ℝ≥0) - a) = (s.1 : ℝ≥0)
        exact add_tsub_cancel_of_le (show a < (s.1 : ℝ≥0) from s.2.1).le }
  have hm : Measurable (fun p : ℝ≥0 × ℝ => (a + p.1, p.2)) := by fun_prop
  change (Measure.sum fun i => Measure.dirac (atom i)).restrict C =
    (physicalJumpMeasure g).map _
  rw [restrict_sum_dirac_subtype _ (measurableSet_Ioi.prod MeasurableSet.univ),
    physicalJumpMeasure, Measure.map_sum hm.aemeasurable]
  simp_rw [Measure.map_dirac' hm]
  apply (sum_dirac_equiv e _).symm
  intro s
  have hs : 0 < (s : ℝ≥0) :=
    pos_iff_ne_zero.mpr fun h => zero_notMem_physicalJumpSet g (h ▸ s.2)
  exact Prod.ext rfl (physicalJumpSize_shift f a hs)

private theorem ae_time_pos_physicalJumpMeasure (f : DLoc) :
    ∀ᵐ p ∂physicalJumpMeasure f, 0 < p.1 := by
  rw [ae_iff]
  have he : {p : ℝ≥0 × ℝ | ¬0 < p.1} = {0} ×ˢ univ := by
    ext p
    simp only [mem_ofPred_eq, mem_prod, mem_singleton_iff, mem_univ, and_true, not_lt]
    exact nonpos_iff_eq_zero
  rw [he, physicalJumpMeasure_zero_prod]

private theorem discount_add (q s t : ℝ) :
    discount q (s + t) = discount q s * discount q t := by
  unfold discount
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  ring

private theorem discounted_tail {q : ℝ} {B : Set (ℝ × ℝ)} (hB : MeasurableSet B)
    (f : DLoc) (T : ℝ≥0)
    (hr : ∀ u, supReflected f (T + u) = supReflected (DLoc.shift T f) u) :
    (∫⁻ p in Ioi T ×ˢ univ, jumpTest q B (attachJump f p) ∂physicalJumpMeasure f) =
      discount q T * discountedJumpCount q B (DLoc.shift T f) := by
  let F (g : DLoc) := jumpTest q B ∘ attachJump g
  have hF (g : DLoc) : Measurable (F g) :=
    (measurable_jumpTest q hB).comp (measurable_attachJump g)
  change (∫⁻ p in Ioi T ×ˢ univ, F f p ∂physicalJumpMeasure f) =
    discount q T * (∫⁻ p, F (DLoc.shift T f) p ∂physicalJumpMeasure (DLoc.shift T f))
  rw [physicalJumpMeasure_tail, lintegral_map (hF f) (by fun_prop),
    ← lintegral_const_mul _ (hF (DLoc.shift T f))]
  apply lintegral_congr_ae
  filter_upwards [ae_time_pos_physicalJumpMeasure (DLoc.shift T f)] with p hp
  have hleft : Function.leftLim (supReflected f) (T + p.1) =
      Function.leftLim (supReflected (DLoc.shift T f)) p.1 := by
    have he := leftLim_add_time_of_eq (isCadlag_supReflected f)
      (isCadlag_supReflected (DLoc.shift T f)) (c := 0) hp (fun u => by rw [hr, zero_add])
    simpa only [zero_add] using he
  change jumpTest q B ((T + p.1, f), p.2) =
    discount q T * jumpTest q B ((p.1, DLoc.shift T f), p.2)
  simp only [jumpTest, NNReal.coe_add, discount_add, hleft, mul_assoc]

private theorem ae_discounted_restart {θ q : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc),
      unitDiscountedCount θ q B f + discount q (supLadderTime θ 1 f) *
        discountedJumpCount q B (DLoc.shiftAt (supHitting θ 1) f) =
          discountedJumpCount q B f := by
  filter_upwards [ae_supRestart_at_ladderTime hθ 1, ae_supLadder_geometry hθ] with f hr hg
  let T := supLadderTime θ 1 f
  have he : DLoc.shiftAt (supHitting θ 1) f = DLoc.shift T f := by
    rw [DLoc.shiftAt, hg.2.1 1, ENNReal.toNNReal_coe]
  have hC : (Iic T ×ˢ (univ : Set ℝ))ᶜ = Ioi T ×ˢ univ := by
    ext p
    simp only [mem_compl_iff, mem_prod, mem_Iic, mem_Ioi, mem_univ, and_true, not_le]
  rw [he, unitDiscountedCount_eq hB, ← discounted_tail hB f T (fun u => by
    simpa only [DLoc.shiftAt, ENNReal.toNNReal_coe, T] using (hr.2 u).1)]
  unfold discountedJumpCount
  rw [← hC]
  exact lintegral_add_compl _ (measurableSet_Iic.prod MeasurableSet.univ)

private theorem lintegral_discount_ladderTime {θ q : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) (hq : 0 ≤ q) :
    (∫⁻ f, discount q (supLadderTime θ 1 f) ∂(stableLocalLaw θ : Measure DLoc)) =
      discount (q ^ (1 - 1 / θ)) 1 := by
  have hA := Measurable.of_uncurry_left (f := supLadderTime θ)
    (measurable_supLadder_uncurry θ).1 (x := 1)
  have hmeas : Measurable (fun f => Real.exp (-q * (supLadderTime θ 1 f : ℝ))) :=
    (hA.coe_nnreal_real.const_mul (-q)).exp
  have hint : Integrable (fun f => Real.exp (-q * (supLadderTime θ 1 f : ℝ)))
      (stableLocalLaw θ : Measure DLoc) := by
    apply (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable
    exact ae_of_all _ fun f => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hq) (supLadderTime θ 1 f).2)
  unfold discount
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => (Real.exp_pos _).le),
    (integral_exp_neg_supLadder hθ 1 hq (lam := 0) le_rfl).2.1]
  simp

private theorem lintegral_unitDiscounted_add {θ q : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) (hq : 0 ≤ q)
    {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) :
    (∫⁻ f, unitDiscountedCount θ q B f ∂(stableLocalLaw θ : Measure DLoc)) +
      discount (q ^ (1 - 1 / θ)) 1 *
        (∫⁻ f, discountedJumpCount q B f ∂(stableLocalLaw θ : Measure DLoc)) =
          ∫⁻ f, discountedJumpCount q B f ∂(stableLocalLaw θ : Measure DLoc) := by
  let P : Measure DLoc := stableLocalLaw θ
  let τ := supHitting θ 1
  let Y (f : DLoc) := discount q (supLadderTime θ 1 f)
  let Y' (f : DLoc) := discount q (τ f).toNNReal
  let Z := discountedJumpCount q B ∘ DLoc.shiftAt τ
  have hτ := isStoppingTime_supHitting θ 1
  have hY : Measurable Y := (measurable_discount q).comp
    (Measurable.of_uncurry_left (f := supLadderTime θ) (measurable_supLadder_uncurry θ).1 (x := 1)
      ).coe_nnreal_real
  have hY' : Measurable[hτ.measurableSpace] Y' :=
    (measurable_discount q).comp hτ.measurable.ennreal_toNNReal.coe_nnreal_real
  have heY : Y' =ᵐ[P] Y := by
    filter_upwards [ae_supLadder_geometry hθ] with f hf
    simp only [Y', Y, τ, hf.2.1 1, ENNReal.toNNReal_coe]
  have hD := measurable_discountedJumpCount q hB
  have hZ : Measurable Z := hD.comp (DLoc.measurable_shiftAt hτ)
  have hind : IndepFun Y' Z P := by
    apply indep_of_indep_of_le_left _ hY'.comap_le
    apply indep_of_indep_of_le_right (indep_shiftAt_supHitting hθ 1)
    unfold Z
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hD.comap_le
  have hmul : (∫⁻ f, Y f * Z f ∂P) =
      discount (q ^ (1 - 1 / θ)) 1 * (∫⁻ f, discountedJumpCount q B f ∂P) := by
    rw [lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' hY.aemeasurable hZ.aemeasurable
      (hind.congr heY (EventuallyEq.rfl)), lintegral_discount_ladderTime hθ hq]
    rw [show (∫⁻ f, Z f ∂P) = ∫⁻ f, discountedJumpCount q B f ∂P from by
      change (∫⁻ f, discountedJumpCount q B (DLoc.shiftAt τ f) ∂P) = _
      rw [← lintegral_map hD (DLoc.measurable_shiftAt hτ)]
      exact congrArg (fun μ => ∫⁻ f, discountedJumpCount q B f ∂μ)
        (map_shiftAt_supHitting hθ 1)]
  change (∫⁻ f, unitDiscountedCount θ q B f ∂P) + _ = _
  have hG : Measurable (fun f => Y f * Z f) := hY.mul hZ
  rw [← hmul, ← lintegral_add_right _ hG]
  exact lintegral_congr_ae (ae_discounted_restart hθ hB)

private noncomputable def gapMeasure (θ : ℝ) : Measure (ℝ × ℝ) :=
  (stableLevyMeasure θ).prod (volume.restrict (Ici 0))

private noncomputable def gapIntegral (θ r : ℝ) (B : Set (ℝ × ℝ)) : ℝ≥0∞ :=
  ∫⁻ p, discount r (p.2.toNNReal : ℝ) * recordTest B p.2 p.1 ∂gapMeasure θ

private theorem measurable_gapTest (r : ℝ) {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) :
    Measurable (fun p : ℝ × ℝ => discount r (p.2.toNNReal : ℝ) * recordTest B p.2 p.1) :=
  ((measurable_discount r).comp measurable_snd.real_toNNReal.coe_nnreal_real).mul
    ((measurable_recordTest hB).comp measurable_swap)

private theorem lintegral_markIntegral_expMeasure (θ : ℝ) {r : ℝ} (hr : 0 < r)
    {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) :
    (∫⁻ d, markIntegral θ B d ∂expMeasure r) = ENNReal.ofReal r * gapIntegral θ r B := by
  let := sigmaFinite_stableLevyMeasure θ
  let K := markIntegral θ B
  have hK := measurable_markIntegral θ hB
  have hm : Measurable (fun d : ℝ => discount r (d.toNNReal : ℝ) * K d) :=
    ((measurable_discount r).comp measurable_real_toNNReal.coe_nnreal_real).mul hK
  change (∫⁻ d, K d ∂volume.withDensity (exponentialPDF r)) = _
  have hpdf : Measurable (exponentialPDF r) := (measurable_exponentialPDFReal r).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul volume hpdf (show Measurable K from hK)]
  have he : exponentialPDF r * K = (Ici (0 : ℝ)).indicator
      (fun d => ENNReal.ofReal r * (discount r (d.toNNReal : ℝ) * K d)) := by
    funext d
    by_cases hd : 0 ≤ d
    · rw [Pi.mul_apply, exponentialPDF_of_nonneg hd,
        indicator_of_mem (show d ∈ Ici 0 from hd), Real.coe_toNNReal _ hd, discount,
        ENNReal.ofReal_mul hr.le, mul_assoc, neg_mul]
    · rw [Pi.mul_apply, exponentialPDF_of_neg (lt_of_not_ge hd), zero_mul,
        indicator_of_notMem (show d ∉ Ici 0 from hd)]
  rw [he, lintegral_indicator measurableSet_Ici, lintegral_const_mul _ hm,
    gapIntegral, gapMeasure, lintegral_prod_symm _ (measurable_gapTest r hB).aemeasurable]
  congr 1
  apply lintegral_congr
  intro d
  have hMd : Measurable (fun x : ℝ => recordTest B d x) :=
    (measurable_recordTest hB).comp (measurable_const.prodMk measurable_id)
  exact (lintegral_const_mul _ hMd).symm

private noncomputable def markMass (θ : ℝ) (B : Set (ℝ × ℝ)) : ℝ≥0∞ :=
  (((stableLevyMeasure θ).prod (volume.restrict (Icc 0 1))).withDensity
    (fun p => ENNReal.ofReal p.1)) B

private theorem lintegral_recordTest_zero_discount {x : ℝ} (hx : 0 < x)
    {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) :
    (∫⁻ d in Ici (0 : ℝ), recordTest B d x) =
      ENNReal.ofReal x * (∫⁻ r in Icc (0 : ℝ) 1, B.indicator 1 (x, r)) := by
  classical
  let F (r : ℝ) : ℝ≥0∞ := B.indicator 1 (x, r)
  have hF : Measurable F := (measurable_const.indicator hB).comp
    (measurable_const.prodMk measurable_id)
  have he : (fun d => recordTest B d x) = (Iio x).indicator (fun d => F (1 - d / x)) := by
    funext d
    by_cases hd : d < x <;> by_cases hM : (x, 1 - d / x) ∈ B <;>
      simp [recordTest, F, hd, hM]
  rw [he, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  have hcut : Iio x ∩ Ici 0 = Ico 0 x := by ext d; exact and_comm
  rw [hcut, Measure.restrict_congr_set Ioo_ae_eq_Ico.symm,
    ← lintegral_map hF (by fun_prop : Measurable fun d : ℝ => 1 - d / x),
    map_ladder_gap_ratio hx, lintegral_smul_measure]
  rfl

private theorem gapIntegral_zero (θ : ℝ) {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) :
    gapIntegral θ 0 B = markMass θ B := by
  rw [gapIntegral, gapMeasure, lintegral_prod _ (measurable_gapTest 0 hB).aemeasurable]
  unfold markMass
  rw [withDensity_apply _ hB, ← lintegral_indicator hB, lintegral_prod _
    (((measurable_fst.ennreal_ofReal).indicator hB).aemeasurable)]
  apply lintegral_congr_ae
  have hpos : ∀ᵐ x ∂stableLevyMeasure θ, 0 < x := by
    rw [ae_iff]
    change stableLevyMeasure θ {x | ¬0 < x} = 0
    simpa only [not_lt, Ici, Iic] using stableLevyMeasure_Iic_zero θ
  filter_upwards [hpos] with x hx
  simp only [discount, neg_zero, zero_mul, Real.exp_zero, ENNReal.ofReal_one, one_mul]
  rw [lintegral_recordTest_zero_discount hx hB]
  let F (r : ℝ) : ℝ≥0∞ := B.indicator 1 (x, r)
  have hF : Measurable F := (measurable_const.indicator hB).comp
    (measurable_const.prodMk measurable_id)
  rw [← lintegral_const_mul _ hF]
  apply lintegral_congr
  intro r
  by_cases h : (x, r) ∈ B <;> simp [F, h]

private theorem discount_le_discount {q r s : ℝ} (hqr : r ≤ q) (hs : 0 ≤ s) :
    discount q s ≤ discount r s :=
  ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hqr) hs))

private theorem mean_discountedJumpCount_eq {θ q : ℝ} (hθ : 1 < θ ∧ θ < 2) (hq : 0 < q)
    {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) :
    (∫⁻ f, discountedJumpCount q B f ∂(stableLocalLaw θ : Measure DLoc)) =
      (ENNReal.ofReal (q ^ (1 - 1 / θ)))⁻¹ * gapIntegral θ (q ^ (1 / θ)) B := by
  have hr := Real.rpow_pos_of_pos hq (1 / θ)
  have hβ := Real.rpow_pos_of_pos hq (1 - 1 / θ)
  rw [discounted_count_resolvent hθ hq hB, lintegral_markIntegral_expMeasure θ hr hB, ← mul_assoc]
  congr 1
  rw [← ENNReal.ofReal_inv_of_pos hq, ← ENNReal.ofReal_inv_of_pos hβ,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hq.le)]
  congr 1
  calc
    q⁻¹ * q ^ (1 / θ) = q ^ (-1 : ℝ) * q ^ (1 / θ) := by rw [Real.rpow_neg_one]
    _ = q ^ (-(1 - 1 / θ)) := by rw [← Real.rpow_add hq]; congr 1; ring
    _ = (q ^ (1 - 1 / θ))⁻¹ := Real.rpow_neg hq.le _

private theorem mean_unitDiscountedCount_eq {θ q : ℝ} (hθ : 1 < θ ∧ θ < 2) (hq : 0 < q)
    {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) (hf : markMass θ B < ⊤) :
    (∫⁻ f, unitDiscountedCount θ q B f ∂(stableLocalLaw θ : Measure DLoc)) =
      ENNReal.ofReal ((1 - Real.exp (-(q ^ (1 - 1 / θ)))) / q ^ (1 - 1 / θ)) *
        gapIntegral θ (q ^ (1 / θ)) B := by
  let β := q ^ (1 - 1 / θ)
  let g := gapIntegral θ (q ^ (1 / θ)) B
  let a := (ENNReal.ofReal β)⁻¹ * g
  have hβ : 0 < β := Real.rpow_pos_of_pos hq _
  have hg : g ≤ markMass θ B := by
    rw [← gapIntegral_zero θ hB]
    apply lintegral_mono
    intro p
    exact mul_le_mul_of_nonneg_right
      (discount_le_discount (Real.rpow_nonneg (y := 1 / θ) hq.le) p.2.toNNReal.2) bot_le
  have hfin : a ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.inv_ne_top.mpr (by simp [hβ])) (ne_top_of_le_ne_top hf.ne hg)
  have h := lintegral_unitDiscounted_add ⟨hθ.1, hθ.2.le⟩ hq.le hB
  rw [mean_discountedJumpCount_eq hθ hq hB] at h
  have ha := ENNReal.eq_sub_of_add_eq' hfin h
  change _ = a - discount β 1 * a at ha
  have he : (1 - discount β 1) * a = a - discount β 1 * a := by
    rw [mul_comm, ENNReal.mul_sub (fun _ _ => hfin), mul_one, mul_comm a]
  rw [← he] at ha
  have hc : (1 - discount β 1) * (ENNReal.ofReal β)⁻¹ =
      ENNReal.ofReal ((1 - Real.exp (-β)) / β) := by
    unfold discount
    rw [mul_one, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (Real.exp_pos _).le,
      ← ENNReal.ofReal_inv_of_pos hβ,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hβ.le))),
      div_eq_mul_inv]
  simpa only [a, ← mul_assoc, hc, β, g] using ha

private theorem tendsto_discount_integral {E : Type*} [MeasurableSpace E] (μ : Measure E)
    {F : E → ℝ≥0∞} (hF : Measurable F) {t : E → ℝ≥0} (ht : Measurable t)
    {q : ℕ → ℝ} (hmono : Antitone q) (hq : Tendsto q atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ p, discount (q n) (t p : ℝ) * F p ∂μ) atTop (𝓝 (∫⁻ p, F p ∂μ)) := by
  apply lintegral_tendsto_of_tendsto_of_monotone
  · exact fun n => (((measurable_discount (q n)).comp ht.coe_nnreal_real).mul hF).aemeasurable
  · exact ae_of_all _ fun p i j hij =>
      mul_le_mul_of_nonneg_right (discount_le_discount (hmono hij) (t p).2) bot_le
  · refine ae_of_all _ fun p => ?_
    have he : Tendsto (fun n => discount (q n) (t p : ℝ)) atTop (𝓝 1) := by
      simpa only [discount, neg_zero, zero_mul, Real.exp_zero, ENNReal.ofReal_one,
        Function.comp_def] using
        ENNReal.tendsto_ofReal
          (Real.continuous_exp.continuousAt.tendsto.comp (hq.neg.mul_const (t p : ℝ)))
    simpa only [one_mul] using ENNReal.Tendsto.mul_const (b := F p) he (Or.inl one_ne_zero)

private theorem tendsto_unitDiscountedCount {θ : ℝ} {B : Set (ℝ × ℝ)} (hB : MeasurableSet B)
    {q : ℕ → ℝ} (hmono : Antitone q) (hq : Tendsto q atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ f, unitDiscountedCount θ (q n) B f ∂(stableLocalLaw θ : Measure DLoc))
      atTop (𝓝 (∫⁻ f, unitDiscountedCount θ 0 B f ∂(stableLocalLaw θ : Measure DLoc))) := by
  let μ := (stableLocalLaw θ : Measure DLoc).bind (unitJumpData θ)
  have he (r : ℝ) :
      (∫⁻ f, unitDiscountedCount θ r B f ∂(stableLocalLaw θ : Measure DLoc)) =
        ∫⁻ p, jumpTest r B p ∂μ :=
    (Measure.lintegral_bind (measurable_unitJumpData θ).aemeasurable
      (measurable_jumpTest r hB).aemeasurable).symm
  simp_rw [he]
  have hF : Measurable (fun p : (ℝ≥0 × DLoc) × ℝ =>
      recordTest B (Function.leftLim (supReflected p.1.2) p.1.1) p.2) :=
    (measurable_recordTest hB).comp
      ((measurable_drawdownLeft.comp measurable_fst).prodMk measurable_snd)
  simpa only [jumpTest, discount, neg_zero, zero_mul, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    using tendsto_discount_integral μ hF measurable_fst.fst hmono hq

private theorem tendsto_exp_ratio {a : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (ht : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => ENNReal.ofReal ((1 - Real.exp (-a n)) / a n)) atTop (𝓝 1) := by
  have hL : Tendsto (fun n => Real.exp (-(a n))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, neg_zero, Real.exp_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp ht.neg
  have h : Tendsto (fun n => (1 - Real.exp (-a n)) / a n) atTop (𝓝 (1 : ℝ)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hL tendsto_const_nhds
    · intro n
      change Real.exp (-a n) ≤ (1 - Real.exp (-a n)) / a n
      apply (le_div_iff₀ (ha n)).mpr
      have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (a n))
        (Real.exp_pos (-a n)).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, add_mul, one_mul] at he
      linarith only [he]
    · intro n
      change (1 - Real.exp (-a n)) / a n ≤ 1
      exact (div_le_one (ha n)).mpr (by linarith [Real.add_one_le_exp (-a n)])
  simpa only [ENNReal.ofReal_one] using ENNReal.tendsto_ofReal h

private theorem mean_unitDiscountedCount_zero {θ : ℝ} (hθ : 1 < θ ∧ θ < 2)
    {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) (hf : markMass θ B < ⊤) :
    (∫⁻ f, unitDiscountedCount θ 0 B f ∂(stableLocalLaw θ : Measure DLoc)) = markMass θ B := by
  let q (n : ℕ) : ℝ := 1 / (n + 1)
  have hq (n : ℕ) : 0 < q n := by dsimp [q]; positivity
  have hqmono : Antitone q := by
    intro i j hij
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
  have hq0 : Tendsto q atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hθ0 : 0 < θ := zero_lt_one.trans hθ.1
  have hα : 0 < 1 / θ := one_div_pos.mpr hθ0
  have hβ : 0 < 1 - 1 / θ := sub_pos.mpr ((div_lt_one hθ0).mpr hθ.1)
  have hpow {p : ℝ} (hp : 0 < p) : Tendsto (fun n => q n ^ p) atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto.comp hq0
    simpa only [Function.comp_def, Real.zero_rpow hp.ne'] using h
  have hρ := tendsto_exp_ratio (fun n => Real.rpow_pos_of_pos (hq n) _) (hpow hβ)
  have ht : Tendsto (fun n => gapIntegral θ (q n ^ (1 / θ)) B) atTop (𝓝 (markMass θ B)) := by
    rw [← gapIntegral_zero θ hB]
    have hF : Measurable (fun p : ℝ × ℝ => recordTest B p.2 p.1) :=
      (measurable_recordTest hB).comp measurable_swap
    have hA : Antitone (fun n => q n ^ (1 / θ)) := fun i j hij =>
      Real.rpow_le_rpow (hq j).le (hqmono hij) hα.le
    simpa only [gapIntegral, discount, neg_zero, zero_mul, Real.exp_zero,
      ENNReal.ofReal_one, one_mul] using
        tendsto_discount_integral (gapMeasure θ) hF measurable_snd.real_toNNReal hA (hpow hα)
  have hp := ENNReal.Tendsto.mul hρ (Or.inl one_ne_zero) ht (Or.inr ENNReal.one_ne_top)
  have hu := tendsto_unitDiscountedCount (θ := θ) hB hqmono hq0
  have he (n : ℕ) := mean_unitDiscountedCount_eq hθ (hq n) hB hf
  simp_rw [he] at hu
  exact tendsto_nhds_unique hu (by simpa only [one_mul] using hp)

private theorem leftLim_drawdown_eq (f : DLoc) (s : ℝ≥0) :
    Function.leftLim (supReflected f) s =
      Function.leftLim (supRunning f) s - Function.leftLim f.1 s := by
  by_cases hs : s = 0
  · subst s
    simp only [leftLim_eq_of_isBot isBot_zero, supReflected]
  · let _ : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.mpr hs⟩
    exact leftLim_eq_of_tendsto
      (((isCadlag_supRunning f).tendsto_nhdsLT_leftLim s).sub (f.2.tendsto_nhdsLT_leftLim s))

private theorem leftLim_drawdown_nonneg (f : DLoc) (s : ℝ≥0) :
    0 ≤ Function.leftLim (supReflected f) s := by
  rw [leftLim_drawdown_eq, sub_nonneg]
  by_cases hs : s = 0
  · subst s
    simpa only [leftLim_eq_of_isBot isBot_zero] using eval_le_supRunning f (le_refl (0 : ℝ≥0))
  · exact leftLim_eval_le_leftLim_supRunning f s (pos_iff_ne_zero.mpr hs)

private theorem recordIncrement_eq (f : DLoc) (s : ℝ≥0) :
    supRunning f s - Function.leftLim (supRunning f) s =
      max 0 (physicalJumpSize f s - Function.leftLim (supReflected f) s) := by
  rw [supRunning_eq_max_leftLim, ← max_sub_sub_right, sub_self, physicalJumpSize,
    leftLim_drawdown_eq]
  congr 1
  ring

private theorem recordIncrement_pos_iff (f : DLoc) (s : ℝ≥0) :
    0 < supRunning f s - Function.leftLim (supRunning f) s ↔
      Function.leftLim (supReflected f) s < physicalJumpSize f s := by
  rw [recordIncrement_eq, lt_max_iff, lt_self_iff_false, false_or, sub_pos]

private theorem unitDiscountedCount_zero_eq {θ : ℝ} {B : Set (ℝ × ℝ)} (hB : MeasurableSet B)
    (f : DLoc) (hpos : ∀ s : ℝ≥0, 0 < s → 0 < supLocalTime θ f s)
    (hlabel : ∀ s, (supLocalTime θ f s).toNNReal ≤ 1 ↔ s ≤ supLadderTime θ 1 f) :
    (Measure.sum fun s : {s : ℝ≥0 |
      0 < supRunning f s - Function.leftLim (supRunning f) s} =>
        Measure.dirac ((supLocalTime θ f s).toNNReal, (physicalJumpSize f s,
          (supRunning f s - Function.leftLim (supRunning f) s) / physicalJumpSize f s)))
      (Ioc 0 1 ×ˢ B) = unitDiscountedCount θ 0 B f := by
  classical
  let R : Set ℝ≥0 := {s | 0 < supRunning f s - Function.leftLim (supRunning f) s}
  let T := supLadderTime θ 1 f
  let H (s : ℝ≥0) :=
    if s ≤ T then recordTest B (Function.leftLim (supReflected f) s) (physicalJumpSize f s) else 0
  have hlt {s : ℝ≥0} (hs : s ∈ R) :=
    (recordIncrement_pos_iff f s).mp hs
  have hsub : R ⊆ physicalJumpSet f := fun s hs =>
    (mem_physicalJumpSet f s).mpr ((leftLim_drawdown_nonneg f s).trans_lt (hlt hs))
  calc
    _ = ∑' s : R, H s := by
      rw [Measure.sum_apply _ (measurableSet_Ioc.prod hB)]
      apply tsum_congr
      intro s
      have hj := (mem_physicalJumpSet f s).mp (hsub s.2)
      have hs : 0 < (s : ℝ≥0) := pos_iff_ne_zero.mpr fun he =>
        zero_notMem_physicalJumpSet f (he ▸ (hsub s.2))
      have hr : (supRunning f s - Function.leftLim (supRunning f) s) / physicalJumpSize f s =
          1 - Function.leftLim (supReflected f) s / physicalJumpSize f s := by
        rw [recordIncrement_eq, max_eq_right (sub_nonneg.mpr (hlt s.2).le), sub_div,
          div_self hj.ne']
      have hL : 0 < (supLocalTime θ f s).toNNReal := Real.toNNReal_pos.mpr (hpos s hs)
      rw [Measure.dirac_apply' _ (measurableSet_Ioc.prod hB), hr]
      by_cases hT : (s : ℝ≥0) ≤ supLadderTime θ 1 f <;>
        by_cases hM : (physicalJumpSize f s,
          1 - Function.leftLim (supReflected f) s / physicalJumpSize f s) ∈ B <;>
        simp [H, T, recordTest, hlt s.2, indicator, hL, hlabel s, hT, hM]
    _ = ∑' s : physicalJumpSet f, H s := by
      rw [tsum_subtype R H, tsum_subtype (physicalJumpSet f) H]
      apply tsum_congr
      intro s
      by_cases hs : s ∈ R
      · rw [indicator_of_mem hs, indicator_of_mem (hsub hs)]
      · have hfalse : ¬Function.leftLim (supReflected f) s < physicalJumpSize f s :=
          fun h => hs ((recordIncrement_pos_iff f s).mpr h)
        have hzero : H s = 0 := by simp [H, recordTest, hfalse]
        simp [hs, hzero, indicator]
    _ = _ := by
      rw [unitDiscountedCount_eq hB, ← lintegral_indicator
        (measurableSet_Iic.prod MeasurableSet.univ), physicalJumpMeasure, lintegral_sum_measure]
      apply tsum_congr
      intro s
      rw [lintegral_dirac]
      by_cases hT : (s : ℝ≥0) ≤ supLadderTime θ 1 f <;>
        simp [H, T, indicator, hT, jumpTest, attachJump, discount]

/-- The total jump of a local path at `s`, with no truncation at zero. -/
noncomputable def supremumJumpSize (f : DLoc) (s : ℝ≥0) : ℝ :=
  f.1 s - Function.leftLim f.1 s

/-- The increment of the running supremum at `s`, nonnegative at a genuine record. -/
noncomputable def supremumRecordIncrement (f : DLoc) (s : ℝ≥0) : ℝ :=
  supRunning f s - Function.leftLim (supRunning f) s

/-- The set of strict record times of a local path. -/
def recordJumpSet (f : DLoc) : Set ℝ≥0 :=
  {s | 0 < supremumRecordIncrement f s}

/-- Strict records form a countable set for every local càdlàg path. -/
theorem countable_recordJumpSet (f : DLoc) : (recordJumpSet f).Countable := by
  refine (monotone_supRunning f).countable_not_continuousAt.mono ?_
  intro s hs hc
  exact (ne_of_gt (sub_pos.mp hs)) hc.continuousWithinAt.leftLim_eq.symm

/-- At a strict record, the record increment is positive and at most the total signed jump. -/
theorem supremumRecordIncrement_pos_le_jump {f : DLoc} {s : ℝ≥0}
    (hs : s ∈ recordJumpSet f) :
    0 < supremumRecordIncrement f s ∧
      supremumRecordIncrement f s ≤ supremumJumpSize f s := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    change 0 < supRunning f 0 - Function.leftLim (supRunning f) 0 at hs
    rw [leftLim_eq_of_isBot isBot_zero, sub_self] at hs
    exact (lt_irrefl _ hs)
  have hpos : 0 < supremumRecordIncrement f s := hs
  refine ⟨hpos, ?_⟩
  unfold supremumRecordIncrement at hpos ⊢
  unfold supremumJumpSize
  have hmax := supRunning_eq_max_leftLim f s
  have hleft := leftLim_eval_le_leftLim_supRunning f s (pos_iff_ne_zero.mpr hs0)
  rw [hmax] at hpos ⊢
  rcases max_cases (Function.leftLim (supRunning f) s) (f.1 s) with h | h
  · rw [h.1, sub_self] at hpos
    exact (lt_irrefl _ hpos).elim
  · rw [h.1]
    exact sub_le_sub_left hleft _

open scoped Classical in
/-- The total jump and record-to-jump ratio at a record. Outside `recordJumpSet`, the mark is
`(0,0)`; this junk value is not charged by `supremumJumpPointMeasure`. -/
noncomputable def supremumJumpMark (f : DLoc) (s : ℝ≥0) : ℝ × ℝ :=
  if s ∈ recordJumpSet f then
    (supremumJumpSize f s, supremumRecordIncrement f s / supremumJumpSize f s)
  else (0, 0)

open scoped Classical in
/-- The local-time-labelled random record measure. It is a sum of unit point masses when the
record set is countable and zero otherwise. Countability of `recordJumpSet` makes the latter
branch unreachable. A totalized clock can give an arbitrary path a label-zero atom; the stable
point-process theorem excludes it almost surely. -/
noncomputable def supremumJumpPointMeasure (θ : ℝ) (f : DLoc) :
    Measure (ℝ≥0 × (ℝ × ℝ)) :=
  if (recordJumpSet f).Countable then
    Measure.sum (fun s : recordJumpSet f =>
      Measure.dirac ((supLocalTime θ f s).toNNReal, supremumJumpMark f s))
  else 0

/-- Evaluation at a measurable set is the sum of the record-atom indicators. -/
theorem supremumJumpPointMeasure_apply (θ : ℝ) (f : DLoc)
    {A : Set (ℝ≥0 × (ℝ × ℝ))} (hA : MeasurableSet A) :
    supremumJumpPointMeasure θ f A =
      ∑' s : recordJumpSet f,
        A.indicator 1 ((supLocalTime θ f s).toNNReal, supremumJumpMark f s) := by
  classical
  rw [supremumJumpPointMeasure, ite_eq_left (countable_recordJumpSet f), Measure.sum_apply _ hA]
  exact tsum_congr fun r => Measure.dirac_apply' _ hA

/-- The mark intensity `x Π(dx) dr` for the stable-index domain `1 < θ < 2`, with the ratio
coordinate restricted to `[0,1]`. -/
noncomputable def ladderMarkMeasure (θ : ℝ) : Measure (ℝ × ℝ) :=
  ((stableLevyMeasure θ).prod (volume.restrict (Icc 0 1))).withDensity
    (fun p => ENNReal.ofReal p.1)

/-- Predictable physical-jump compensation and restart identify the mean count of a
finite-intensity record mark set in the unit interval of inverse-clock labels. -/
theorem lintegral_ladder_record_count_one {θ : ℝ} (hθ : 1 < θ ∧ θ < 2)
    {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) (hfin : ladderMarkMeasure θ B < ⊤) :
    (∫⁻ f, supremumJumpPointMeasure θ f (Ioc 0 1 ×ˢ B)
      ∂(stableLocalLaw θ : Measure DLoc)) = ladderMarkMeasure θ B := by
  change _ = markMass θ B
  rw [← mean_unitDiscountedCount_zero hθ hB hfin]
  apply lintegral_congr_ae
  have hθ' : 1 < θ ∧ θ ≤ 2 := ⟨hθ.1, hθ.2.le⟩
  filter_upwards [ae_supLadder_spec hθ', ae_supLocalTime_spec hθ', ae_supLocalTime_pos hθ']
    with f hA hL hpos
  have hξ : supremumJumpPointMeasure θ f = Measure.sum fun s : recordJumpSet f =>
      Measure.dirac ((supLocalTime θ f s).toNNReal, (physicalJumpSize f s,
        (supRunning f s - Function.leftLim (supRunning f) s) / physicalJumpSize f s)) := by
    classical
    rw [supremumJumpPointMeasure, ite_eq_left (countable_recordJumpSet f)]
    apply congrArg Measure.sum
    funext s
    unfold supremumJumpMark
    rw [ite_eq_left s.2]
    rfl
  rw [hξ]
  exact unitDiscountedCount_zero_eq hB f hpos
    (ladder_label_le_iff hL.2.1 (hA.2.2.2.2.2 1) (hA.1 1))

open BGW.Probability in
/-- A stationary time-simple point measure with a finite mean count on a unit window has
almost surely finite counts on all bounded windows of the same marks. -/
theorem isFiniteRate_of_unit_lintegral_lt_top {Ω M : Type*}
    [MeasurableSpace Ω] [MeasurableSpace M] {P : Measure Ω}
    {ξ : Ω → Measure (ℝ≥0 × M)} (hξ : IsTimeSimpleLevy P ξ)
    {B : Set M} (hB : MeasurableSet B) (hfin : markRate P ξ B < ⊤) :
    IsFiniteRate P ξ B := by
  have hunit (a : ℝ≥0) :
      ∀ᵐ ω ∂P, ξ ω (Ioc a (a + 1) ×ˢ B) < ⊤ := by
    let C : Set (ℝ≥0 × M) := Ioc 0 1 ×ˢ B
    have hC : MeasurableSet C := measurableSet_Ioc.prod hB
    have he (a : ℝ≥0) : (∫⁻ ω, ξ ω (Ioc a (a + 1) ×ˢ B) ∂P) =
        ∫⁻ μ, μ C ∂P.map (fun ω => windowShift a (a + 1) (ξ ω)) := by
      rw [lintegral_map (Measure.measurable_coe hC)
        (measurable_windowShift hξ.measurable a (a + 1))]
      exact lintegral_congr fun ω => (windowShift_box (ξ ω) a 1 hB).symm
    apply ae_lt_top ((Measure.measurable_coe (measurableSet_Ioc.prod hB)).comp hξ.measurable)
    change (∫⁻ ω, ξ ω (Ioc a (a + 1) ×ˢ B) ∂P) ≠ ⊤
    have hzero : (∫⁻ μ, μ C ∂P.map (fun ω => windowShift 0 1 (ξ ω))) = markRate P ξ B := by
      simpa only [zero_add, markRate] using (he 0).symm
    rw [he, hξ.stationary, hzero]
    exact hfin.ne
  have hnat (n : ℕ) : ∀ᵐ ω ∂P, ξ ω (Ioc 0 (n : ℝ≥0) ×ˢ B) < ⊤ := by
    induction n with
    | zero => exact ae_of_all _ (fun ω => by simp)
    | succ n ih =>
      filter_upwards [ih, hunit n] with ω hω hright
      rw [Nat.cast_succ, count_split _ hB (zero_le : 0 ≤ (n : ℝ≥0))
        (le_add_of_nonneg_right zero_le)]
      exact ENNReal.add_lt_top.mpr ⟨hω, hright⟩
  refine ⟨hB, fun t => ?_⟩
  filter_upwards [hnat ⌈t⌉₊] with ω hω
  exact (measure_mono (Set.prod_mono (Ioc_subset_Ioc_right (Nat.le_ceil t)) Subset.rfl)).trans_lt hω

end BGW.StableTrees
