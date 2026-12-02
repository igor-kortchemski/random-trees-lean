/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LargeJumpAmplitude
import BGW.StableTrees.StableStrongMarkov
import BGW.StableTrees.ExcursionHeightJumpClassesAuxHeight
import BGW.StableTrees.StraddlingExcursionPredictable

/-!
# First return at the stopped jump size

The jump size is measurable in the stopped sigma algebra. Independence of
the future therefore transports the absence of a fixed-level passage plateau
to the random jump size.
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal
open BGW.Skorokhod

namespace BGW.StableTrees.ExcursionHeightJumpClasses

private theorem progressive_leftLim :
    IsStronglyProgressive DLoc.filtration (fun t (f : DLoc) => Function.leftLim f.1 t) := by
  let delay := fun (n : ℕ) (t : ℝ≥0) => t - 1 / (n + 1 : ℝ≥0)
  have hdelay (n : ℕ) : IsStronglyProgressive DLoc.filtration
      (fun t (_ : DLoc) => delay n t) := by
    apply IsProgressive.isStronglyProgressive
    intro T
    exact measurable_subtype_coe.comp measurable_fst |>.sub_const (1 / (n + 1 : ℝ≥0))
  apply isStronglyProgressive_of_tendsto
    (U := fun n t f => f.1 (delay n t))
    (fun n => DLoc.isStronglyProgressive_eval.comp (hdelay n) (fun _ _ => tsub_le_self))
  refine tendsto_pi_nhds.mpr fun t => tendsto_pi_nhds.mpr fun f => ?_
  by_cases ht : t = 0
  · subst t
    simp only [delay, zero_tsub,
      leftLim_eq_of_isBot (show IsBot (0 : ℝ≥0) from fun _ => zero_le)]
    exact tendsto_const_nhds
  · have ht0 : 0 < t := pos_iff_ne_zero.mpr ht
    apply (f.2.tendsto_nhdsLT_leftLim t).comp
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall fun n => tsub_lt_self ht0 (by positivity)⟩
    simpa only [tsub_zero, delay] using (tendsto_const_nhds (x := t)).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))

private theorem ae_stopped_coordinate_shift {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    {S : DLoc → ℝ≥0∞} (hS : IsStoppingTime DLoc.filtration S)
    {J : DLoc → ℝ≥0} (hJ : Measurable[hS.measurableSpace] J)
    {B : Set (ℝ≥0 × DLoc)} (hB : MeasurableSet B)
    (hP : ∀ j : ℝ≥0, ∀ᵐ g ∂(stableLocalLaw θ : Measure DLoc), (j, g) ∈ B) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc),
      S f < ⊤ → (J f, DLoc.shiftAt S f) ∈ B := by
  let P : Measure DLoc := stableLocalLaw θ
  let A : Set DLoc := {f | S f < ⊤}
  have hA : MeasurableSet[hS.measurableSpace] A := DLoc.measurableSet_lt_top_stopped hS
  have hA' : MeasurableSet A := hS.measurableSpace_le _ hA
  have hJ' : Measurable J := hJ.mono hS.measurableSpace_le le_rfl
  have hZ := DLoc.measurable_shiftAt hS
  have hjoint : (P.restrict A).map (fun f => (J f, DLoc.shiftAt S f)) =
      ((P.restrict A).map J).prod P := by
    apply Measure.ext_prod
    intro C D hC hD
    rw [Measure.map_apply (hJ'.prodMk hZ) (hC.prod hD), Measure.prod_prod,
      Measure.map_apply hJ' hC, Measure.restrict_apply ((hJ'.prodMk hZ) (hC.prod hD)),
      Measure.restrict_apply (hJ' hC)]
    have he : (fun f => (J f, DLoc.shiftAt S f)) ⁻¹' (C ×ˢ D) ∩ A =
        (J ⁻¹' C ∩ A) ∩ DLoc.shiftAt S ⁻¹' D := by
      ext f
      simp only [mem_inter_iff, mem_preimage, mem_prod]
      tauto
    rw [he]
    exact measure_inter_preimage_shiftAt hθ hS ((hJ hC).inter hA) inter_subset_right hD
  apply (ae_restrict_iff' hA').mp
  apply ae_of_ae_map (hJ'.prodMk hZ).aemeasurable
  rw [hjoint]
  exact (Measure.ae_prod_iff_ae_ae hB).mpr (Eventually.of_forall hP)

/-- The first weak return at a finite stopped jump also equals strict passage. -/
theorem ae_largeJumpTime_firstHit_eq_passage {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    {u : ℝ} (hu : 0 < u) (n : ℕ) :
    let S : DLoc → ℝ≥0∞ := fun f => largeJumpTime f u (n + 1)
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), S f < ⊤ →
      let J := (physicalJumpSize f (S f).toNNReal).toNNReal
      let g := DLoc.shiftAt S f
      firstHitBelow J g = (passageTime J g : WithTop ℝ≥0) := by
  let S : DLoc → ℝ≥0∞ := fun f => largeJumpTime f u (n + 1)
  let X := fun t f => physicalJumpSize f t
  let J := fun f => (stoppedValue X S f).toNNReal
  have hS := isStoppingTime_largeJumpTime hu (n + 1)
  have hX : IsStronglyProgressive DLoc.filtration X :=
    DLoc.isStronglyProgressive_eval.sub progressive_leftLim
  have hJ : Measurable[hS.measurableSpace] J :=
    measurable_real_toNNReal.comp (measurable_stoppedValue hX hS)
  let B : Set (ℝ≥0 × DLoc) := {p | passageTimeMinus p.1 p.2 = passageTime p.1 p.2}
  have hB : MeasurableSet B :=
    measurableSet_eq_fun measurable_passageTimeMinus_uncurry measurable_passageTime_uncurry
  have h := ae_stopped_coordinate_shift hθ hS hJ hB (ae_passageTimeMinus_eq_passageTime hθ)
  have hT := ae_shiftAt_of_ae hθ hS (ae_passageTime_eq_firstPassageBelow hθ)
  filter_upwards [h, hT] with f hf hTf
  intro hfin
  let t := (S f).toNNReal
  let g := DLoc.shiftAt S f
  have hSfin : S f = (t : ℝ≥0∞) := (ENNReal.coe_toNNReal (ne_of_lt hfin)).symm
  have hJval : J f = (physicalJumpSize f t).toNNReal := by
    dsimp only [J, stoppedValue]
    rw [hSfin]
    rfl
  have hpos : 0 < J f := hJval ▸ Real.toNNReal_pos.mpr
    (hu.trans (physicalJumpSize_largeJumpTime_succ hu f n (ne_of_lt hfin)))
  have hEq : passageTimeMinus (J f) g = passageTime (J f) g := hf hfin
  have hT' : firstPassageBelow (J f) g = (passageTime (J f) g : WithTop ℝ≥0) :=
    (hTf hfin).1 (J f)
  have hbounds := iSup_firstPassageBelow_le_firstHitBelow_le g hpos
  have hfin' : (⨆ y : Iio (J f), firstPassageBelow y g) < ⊤ :=
    hbounds.1.trans_lt (hbounds.2.trans_lt (hT' ▸ WithTop.coe_lt_top _))
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hfin'.ne
  have hleft : passageTimeMinus (J f) g = s := by
    simp only [passageTimeMinus, ← hs, WithTop.untopD_coe]
  have he : (⨆ y : Iio (J f), firstPassageBelow y g) =
      (passageTime (J f) g : WithTop ℝ≥0) := by
    rw [← hs, ← hEq, hleft]
  rw [hJval] at hbounds he hT'
  rw [he, hT'] at hbounds
  exact le_antisymm hbounds.2 hbounds.1

end BGW.StableTrees.ExcursionHeightJumpClasses
