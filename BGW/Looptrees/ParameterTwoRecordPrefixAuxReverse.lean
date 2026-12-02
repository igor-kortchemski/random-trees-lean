/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Looptrees.ParameterTwoAuxBranches
import BGW.Looptrees.ParameterTwoAuxBridge
import BGW.Looptrees.StableCoding
import BGW.StableTrees.ExcursionLocalTransfer
import BGW.StableTrees.HeightBridgesCompact
import BGW.StableTrees.LadderJumpEstimate

/-!
# Reversing a strict line of excursion ancestors

This module identifies reversed excursion branch errors with chronological record-prefix scores and
transfers their limiting estimate.
-/

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Topology
open BGW.Skorokhod BGW.StableTrees

namespace BGW.Looptrees.LooptreeBrownianLimit.RecordPrefixAux

private def localTimeOf (u : unitInterval) : ℝ≥0 := ⟨u, u.2.1⟩

private theorem extension_eval {T : ℝ≥0} (f : D (T : ℝ) ℝ) {s : ℝ≥0} (hs : s ≤ T) :
    (horizonExtension T f).1 s = f ⟨s, s.2, hs⟩ :=
  congrArg (fun p : D (T : ℝ) ℝ => p ⟨s, s.2, hs⟩) (restrict_horizonExtension T f)

private theorem extension_left {T : ℝ≥0} (f : D (T : ℝ) ℝ) {s : ℝ≥0} (hs : s ≤ T) :
    Function.leftLim (horizonExtension T f).1 s = Function.leftLim f ⟨s, s.2, hs⟩ := by
  have h := leftLim_restrict_ladder T (horizonExtension T f) ⟨s, s.2, hs⟩
  rw [restrict_horizonExtension] at h
  exact h.symm

private theorem unitExtension_eval (f : D 1 ℝ) (u : unitInterval) :
    (horizonExtension 1 f).1 (localTimeOf u) = f u := by
  have hu : localTimeOf u ≤ 1 := u.2.2
  exact (extension_eval (T := 1) f hu).trans (congrArg f (Subtype.ext rfl))

private theorem unitExtension_left (f : D 1 ℝ) (u : unitInterval) :
    Function.leftLim (horizonExtension 1 f).1 (localTimeOf u) = Function.leftLim f u := by
  have hu : localTimeOf u ≤ 1 := u.2.2
  exact (extension_left (T := 1) f hu).trans (congrArg (Function.leftLim f) (Subtype.ext rfl))

private theorem extension_unit_nonneg_jumps (f : D 1 ℝ) (hf : IsLoopExcursion f) :
    ∀ s, Function.leftLim (horizonExtension 1 f).1 s ≤ (horizonExtension 1 f).1 s := by
  intro s
  by_cases hs : s ≤ 1
  · rw [extension_left (T := 1) f hs, extension_eval (T := 1) f hs]
    exact hf.2.2.2 _
  · have hval {v : ℝ≥0} (hv : 1 ≤ v) : (horizonExtension 1 f).1 v = f 1 := by
      change f ⟨min (v : ℝ) 1, le_min v.2 zero_le_one, min_le_right _ _⟩ = f 1
      congr 1
      exact Subtype.ext (min_eq_right (NNReal.coe_le_coe.2 hv))
    have h : 1 < s := lt_of_not_ge hs
    rw [hval h.le]
    have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨1, h⟩
    apply le_of_eq
    apply leftLim_eq_of_tendsto
    apply tendsto_const_nhds.congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with v hv
    exact (hval (show 1 < v from hv).le).symm

private theorem futureInf_extension_eq (f : D 1 ℝ) {r u : unitInterval} (hru : r ≤ u) :
    futureInf (horizonExtension 1 f) (localTimeOf u) (localTimeOf r) = excursionInf f r u := by
  have hle : localTimeOf r ≤ localTimeOf u := hru
  unfold futureInf excursionInf
  rw [min_eq_left hle]
  change sInf (range (fun v : Icc (localTimeOf r) (localTimeOf u) =>
    (horizonExtension 1 f).1 v)) = sInf (f '' Icc r u)
  congr 1
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    have hv : (v : ℝ≥0) ≤ 1 := v.2.2.trans u.2.2
    exact ⟨⟨v.1, v.1.2, hv⟩, ⟨v.2.1, v.2.2⟩, (extension_eval (T := 1) f hv).symm⟩
  · rintro ⟨v, hv, rfl⟩
    refine ⟨⟨localTimeOf v, hv.1, hv.2⟩, ?_⟩
    exact extension_eval (T := 1) f v.2.2

private theorem reverseShift_local_eq (f : D 1 ℝ) (hf : IsLoopExcursion f)
    (u : unitInterval) {T : ℝ≥0} (hT : (T : ℝ) ≤ 1) {v : ℝ≥0}
    (hvT : v ≤ T) (hvu : v < localTimeOf u) :
    (horizonExtension T (restrict (E := ℝ) hT (reverseBridge (excursionCyclicShift u f)))).1 v =
      (reversedAt (localTimeOf u) (horizonExtension 1 f)).1 v := by
  let F := horizonExtension 1 f
  let w : unitInterval := ⟨v, v.2, (NNReal.coe_le_coe.2 hvT).trans hT⟩
  have hwu : (w : ℝ) < u := hvu
  rw [extension_eval _ hvT]
  change reverseBridge (excursionCyclicShift u f) w = _
  rw [reverseBridge_excursionCyclicShift_apply_of_lt f hwu, hf.2.1, hf.1]
  rw [reversedAt_apply, reversedPath, min_eq_left hvu.le]
  have hs : localTimeOf u - v ≤ (1 : ℝ≥0) := tsub_le_self.trans u.2.2
  rw [unitExtension_eval f u, extension_left (T := 1) f hs]
  have he : (⟨(u : ℝ) - w, by linarith, by linarith [u.2.2, w.2.1]⟩ : unitInterval) =
      ⟨(localTimeOf u - v : ℝ≥0), (localTimeOf u - v : ℝ≥0).2, hs⟩ :=
    Subtype.ext (NNReal.coe_sub hvu.le).symm
  rw [sub_zero, add_zero]
  exact congrArg (fun r : unitInterval => f u - Function.leftLim f r) he

private theorem reverseShift_records (f : D 1 ℝ) (hf : IsLoopExcursion f)
    {r u : unitInterval} (hru : r < u) {T : ℝ≥0} (hT : (T : ℝ) ≤ 1)
    (hr : 0 < (r : ℝ)) (hvT : localTimeOf u - localTimeOf r ≤ T) :
    let v := localTimeOf u - localTimeOf r
    let R := horizonExtension T (restrict (E := ℝ) hT
      (reverseBridge (excursionCyclicShift u f)))
    supremumJumpSize R v = excursionJump f r ∧
      supremumRecordIncrement R v = excursionTotalCoord f r u := by
  dsimp only
  let U := localTimeOf u
  let S := localTimeOf r
  let v := U - S
  let F := horizonExtension 1 f
  let R := horizonExtension T (restrict (E := ℝ) hT
    (reverseBridge (excursionCyclicShift u f)))
  let G := reversedAt U F
  have hSU : S < U := hru
  have hvU : v < U := tsub_lt_self (lt_of_le_of_lt zero_le hSU) hr
  have hval (w : ℝ≥0) (hw : w ≤ v) : R.1 w = G.1 w :=
    reverseShift_local_eq f hf u hT (hw.trans hvT) (hw.trans_lt hvU)
  have hsup (w : ℝ≥0) (hw : w ≤ v) : supRunning R w = supRunning G w :=
    iSup_congr fun z : Iic w => hval z (z.2.trans hw)
  have hJ : supremumJumpSize R v = supremumJumpSize G v := by
    rw [supremumJumpSize, supremumJumpSize, hval v le_rfl,
      leftLim_eq_of_prefix R.2 G.2 le_rfl hval]
  have hD : supremumRecordIncrement R v = supremumRecordIncrement G v := by
    rw [supremumRecordIncrement, supremumRecordIncrement, hsup v le_rfl,
      leftLim_eq_of_prefix (isCadlag_supRunning R) (isCadlag_supRunning G) le_rfl hsup]
  constructor
  · change supremumJumpSize R v = _
    rw [hJ, supremumJumpSize]
    change (reversedAt U F).1 (U - S) - Function.leftLim (reversedAt U F).1 (U - S) = _
    rw [leftLim_reversedAt_sub F hSU, reversedAt_apply, reversedPath, min_eq_left tsub_le_self,
      tsub_tsub_cancel_of_le hSU.le]
    change (horizonExtension 1 f).1 (localTimeOf u) -
      Function.leftLim (horizonExtension 1 f).1 (localTimeOf r) -
      ((horizonExtension 1 f).1 (localTimeOf u) -
        (horizonExtension 1 f).1 (localTimeOf r)) = _
    rw [unitExtension_eval f u, unitExtension_eval f r, unitExtension_left f r]
    unfold excursionJump
    ring
  · change supremumRecordIncrement R v = _
    rw [hD, supremumRecordIncrement]
    change supRunning (reversedAt U F) (U - S) -
      Function.leftLim (supRunning (reversedAt U F)) (U - S) = _
    rw [supRunning_reversedAt_window_left F hSU.le (extension_unit_nonneg_jumps f hf),
      leftLim_supRunning_reversedAt F hSU (extension_unit_nonneg_jumps f hf)]
    rw [futureInf_extension_eq f hru.le, unitExtension_left f r, excursionTotalCoord,
      ite_eq_left hru.le, excursionAncestorCoord]
    rcases le_total (Function.leftLim f r) (excursionInf f r u) with hh | hh
    · rw [min_eq_left hh, max_eq_left (sub_nonneg.mpr hh)]
      ring
    · rw [min_eq_right hh, max_eq_right (sub_nonpos.mpr hh), sub_self]

private noncomputable def reverseRecordTerm (v : ℝ≥0) (R : DLoc) (s : ℝ≥0) : ℝ := by
  classical
  exact if s ∈ recordJumpSet R ∧ s < v then
    let x := (supremumJumpMark R s).1
    let r := (supremumJumpMark R s).2
    x * (min r (1 - r) - r / 2)
    else 0

private theorem loopBranchError_eq_reverseSum (f : D 1 ℝ) (hf : IsLoopExcursion f)
    (hE : ExcursionExhaustion f) {a u : unitInterval} (ha : excursionAncestor f a u)
    (hu : Function.leftLim f u = f u) {T : ℝ≥0} (hT : (T : ℝ) ≤ 1)
    (huT : localTimeOf u ≤ T) :
    loopBranchError f a u =
      ∑' s, reverseRecordTerm (localTimeOf u - localTimeOf a)
        (horizonExtension T (restrict (E := ℝ) hT
          (reverseBridge (excursionCyclicShift u f)))) s := by
  classical
  let U := localTimeOf u
  let A := localTimeOf a
  let v := U - A
  let R := horizonExtension T (restrict (E := ℝ) hT
    (reverseBridge (excursionCyclicShift u f)))
  let F := reverseRecordTerm v R
  let J := fun r => excursionJump f r
  let d := fun r => excursionTotalCoord f r u
  let B (r : unitInterval) := if a < r then loopCircleDist (J r) 0 (d r) - d r / 2 else 0
  have hJ (r : unitInterval) : 0 ≤ J r := sub_nonneg.mpr (hf.2.2.2 r)
  have hd (r : unitInterval) : 0 ≤ d r ∧ d r ≤ J r :=
    (excursionTotalCoord_spec f hf r u).1
  have hsum : HasSum B (loopBranchError f a u) := by
    have hcoord := (hasSum_strict_descendant_coord f hf hE ha).div_const (2 : ℝ)
    have hsum := (summable_excursionLoopDist0 f hf a u ha).hasSum.sub hcoord
    convert hsum using 1
    · funext r
      by_cases har : a < r
      · by_cases hru : excursionAncestor f r u
        · have har' := excursionAncestor_chain f hf a r u ha hru har.le
          have he := (excursionTotalCoord_spec f hf r u).2.1 hru
          simp [B, J, d, har, har.ne, hru, har', he]
        · have he := (excursionTotalCoord_spec f hf r u).2.2.1 hru
          simp [B, J, d, har, hru, he, loopCircleDist, min_eq_left (hJ r)]
      · have hh : ¬(excursionAncestor f a r ∧ a ≠ r ∧ excursionAncestor f r u) :=
          fun h => har (lt_of_le_of_ne h.1.1 h.2.1)
        simp [B, har, hh]
    · rfl
  let ψ (s : ℝ≥0) : unitInterval :=
    ⟨((U - s : ℝ≥0) : ℝ), (U - s).2,
      NNReal.coe_le_coe.2 (tsub_le_self.trans (show U ≤ 1 from u.2.2))⟩
  have hψ (s : ℝ≥0) (hs0 : 0 < s) (hs : s < v) :
      a < ψ s ∧ ψ s < u ∧ (U - localTimeOf (ψ s)) = s := by
    have hsU : s < U := hs.trans_le tsub_le_self
    have hAU : A ≤ U := ha.1
    have h₁ : A < U - s := by
      rw [← NNReal.coe_lt_coe, NNReal.coe_sub hsU.le]
      have hh : (s : ℝ) < (U : ℝ) - A := by
        have := NNReal.coe_lt_coe.2 hs
        simpa only [v, NNReal.coe_sub hAU] using this
      linarith
    exact ⟨h₁, tsub_lt_self ((zero_le : 0 ≤ s).trans_lt hsU) hs0, tsub_tsub_cancel_of_le hsU.le⟩
  have hmatch (s : ℝ≥0) (hs0 : 0 < s) (hs : s < v) : F s = B (ψ s) := by
    obtain ⟨har, hru, he⟩ := hψ s hs0 hs
    have hr0 : 0 < ((ψ s : unitInterval) : ℝ) := lt_of_le_of_lt a.2.1 har
    have hsT : s ≤ T := hs.le.trans (tsub_le_self.trans huT)
    have hrev := reverseShift_records f hf hru hT hr0 (he.symm ▸ hsT)
    dsimp only at hrev
    rw [he] at hrev
    obtain ⟨hsize, hincr⟩ := hrev
    have hrec : s ∈ recordJumpSet R ↔ 0 < d (ψ s) := by
      change 0 < supremumRecordIncrement R s ↔ _
      rw [hincr]
    by_cases hd0 : 0 < d (ψ s)
    · have hJ0 := hd0.trans_le (hd (ψ s)).2
      have hr := hrec.2 hd0
      have hm : supremumJumpMark R s = (J (ψ s), d (ψ s) / J (ψ s)) := by
        rw [supremumJumpMark, ite_eq_left hr, hsize, hincr]
      dsimp only [F, reverseRecordTerm, B]
      have hmark : s ∈ recordJumpSet R ∧ s < v := ⟨hr, hs⟩
      rw [ite_eq_left hmark, hm, ite_eq_left har]
      simp only [loopCircleDist, zero_sub, abs_neg,
        abs_of_pos hd0]
      rw [mul_sub, mul_min_of_nonneg _ _ hJ0.le, mul_sub, mul_one, mul_div_cancel₀ _ hJ0.ne',
        ← mul_div_assoc, mul_div_cancel₀ _ hJ0.ne']
    · have hz : d (ψ s) = 0 := (le_of_not_gt hd0).antisymm (hd _).1
      dsimp only [F, reverseRecordTerm, B]
      rw [ite_eq_right (fun h => hd0 (hrec.1 h.1)), ite_eq_left har, hz]
      simp [loopCircleDist, min_eq_left (hJ (ψ s))]
  have hactive (s : Function.support F) : 0 < (s : ℝ≥0) ∧ (s : ℝ≥0) < v := by
    have hh : (s : ℝ≥0) ∈ recordJumpSet R ∧ (s : ℝ≥0) < v := by
      by_contra h
      exact s.2 (ite_eq_right h)
    refine ⟨?_, hh.2⟩
    by_contra! h
    have hzero : (s : ℝ≥0) = 0 := h.antisymm zero_le
    have hr := hh.1
    rw [hzero] at hr
    simp [recordJumpSet, supremumRecordIncrement, leftLim_eq_of_isBot isBot_zero] at hr
  let φ : Function.support F → unitInterval := fun s => ψ s
  have hinj : Function.Injective φ := by
    intro s t hst
    apply Subtype.ext
    have h₁ := (hψ s (hactive s).1 (hactive s).2).2.2
    have h₂ := (hψ t (hactive t).1 (hactive t).2).2.2
    exact h₁.symm.trans ((congrArg (fun w => U - localTimeOf w) hst).trans h₂)
  have hcover : Function.support B ⊆ range φ := by
    intro r hr
    have har : a < r := by
      by_contra h
      exact hr (ite_eq_right h)
    have hru : r < u := by
      by_contra! h
      have hz : d r = 0 := by
        rcases h.eq_or_lt with he | hlt
        · subst r
          dsimp only [d]
          rw [(excursionTotalCoord_spec f hf u u).2.2.2, excursionJump, hu, sub_self]
        · exact (excursionTotalCoord_spec f hf r u).2.2.1 (fun hanc => hlt.not_ge hanc.1)
      apply hr
      dsimp only [B]
      rw [ite_eq_left har, hz]
      simp [loopCircleDist, min_eq_left (hJ r)]
    let s := U - localTimeOf r
    have hs0 : 0 < s := tsub_pos_of_lt hru
    have hs : s < v := by
      rw [← NNReal.coe_lt_coe, NNReal.coe_sub hru.le, NNReal.coe_sub ha.1]
      exact sub_lt_sub_left (show (a : ℝ) < (r : ℝ) from har) (U : ℝ)
    have he : ψ s = r := by
      have hh : localTimeOf r ≤ U := hru.le
      exact Subtype.ext (congrArg ((↑) : ℝ≥0 → ℝ) (tsub_tsub_cancel_of_le hh))
    have hn : F s ≠ 0 := by rw [hmatch s hs0 hs, he]; exact hr
    exact ⟨⟨s, hn⟩, he⟩
  rw [← hsum.tsum_eq]
  exact tsum_eq_tsum_of_ne_zero_bij φ hinj hcover
    (fun s => (hmatch s (hactive s).1 (hactive s).2).symm)

private theorem ae_uniform_anchor_left_eq (θ : ℝ) :
    ∀ᵐ z ∂((levyExcLaw θ : Measure (D 1 ℝ)).prod (volume : Measure unitInterval)),
      Function.leftLim z.1 z.2 = z.1 z.2 := by
  let F (z : D 1 ℝ × unitInterval) := (horizonExtension 1 z.1, localTimeOf z.2)
  have htime : Measurable localTimeOf :=
    (continuous_subtype_val.subtype_mk fun u : unitInterval => u.2.1).measurable
  have hm : Measurable F :=
    ((measurable_horizonExtension 1).comp measurable_fst).prodMk
      (htime.comp measurable_snd)
  have hleft := (measurable_leftLim_of_cadlag DLoc.measurable_eval₂ fun f => f.2).comp hm
  have heval := DLoc.measurable_eval₂.comp hm
  have hmeas : MeasurableSet {z : D 1 ℝ × unitInterval |
      Function.leftLim z.1 z.2 = z.1 z.2} := by
    convert measurableSet_eq_fun hleft heval using 1
    ext z
    change Function.leftLim z.1 z.2 = z.1 z.2 ↔
      Function.leftLim (horizonExtension 1 z.1).1 (localTimeOf z.2) =
        (horizonExtension 1 z.1).1 (localTimeOf z.2)
    rw [unitExtension_left z.1 z.2, unitExtension_eval z.1 z.2]
  apply (Measure.ae_prod_iff_ae_ae hmeas).2
  filter_upwards [] with f
  rw [ae_iff]
  exact (countable_setOf_jump_ne f).measure_zero _

private theorem measure_branch_le_reverse {θ : ℝ} (hθ : 1 < θ ∧ θ < 2)
    {T : ℝ≥0} (hT : (T : ℝ) < 1) (ε : ℝ)
    (S : D (T : ℝ) ℝ → ℝ≥0 → ℝ)
    (hS : ∀ f v, S f v = ∑' s, reverseRecordTerm v (horizonExtension T f) s) :
    ((levyExcLaw θ : Measure (D 1 ℝ)).prod (volume : Measure unitInterval))
      (branchErrorEvent ε) ≤
      ((levyExcLaw θ : Measure (D 1 ℝ)).prod (volume : Measure unitInterval)) {z |
        ∃ v : ℝ≥0, v ≤ T ∧ ε ≤ |S (restrict (E := ℝ) hT.le
          (reverseBridge (excursionCyclicShift z.2 z.1))) v|} +
        ENNReal.ofReal (1 - (T : ℝ)) := by
  let μ := (levyExcLaw θ : Measure (D 1 ℝ))
  let ν := (volume : Measure unitInterval)
  let P := μ.prod ν
  let t : unitInterval := ⟨T, T.2, hT.le⟩
  let E := {z : D 1 ℝ × unitInterval |
    ∃ v : ℝ≥0, v ≤ T ∧ ε ≤ |S (restrict (E := ℝ) hT.le
      (reverseBridge (excursionCyclicShift z.2 z.1))) v|}
  have hgood : ∀ᵐ f ∂μ, f ∈ goodLoopExcursions :=
    (mem_ae_iff_prob_eq_one measurableSet_goodLoopExcursions).2
      (levyExcLaw_goodLoopExcursions hθ)
  have hgood' : ∀ᵐ z ∂P, z.1 ∈ goodLoopExcursions :=
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae hgood
  calc
    _ ≤ P (E ∪ univ ×ˢ Ioi t) := by
      apply measure_mono_ae
      filter_upwards [hgood', ae_uniform_anchor_left_eq θ] with z hg hleft hz
      by_cases hzt : t < z.2
      · exact Or.inr ⟨trivial, hzt⟩
      · left
        obtain ⟨a, ha, herr⟩ := hz
        have huT : localTimeOf z.2 ≤ T := le_of_not_gt hzt
        let v := localTimeOf z.2 - localTimeOf a
        refine ⟨v, tsub_le_self.trans huT, ?_⟩
        rw [hS, ← loopBranchError_eq_reverseSum z.1 hg.1 hg.2 ha hleft hT.le huT]
        exact herr
    _ ≤ _ := (measure_union_le _ _).trans_eq (by
      rw [Measure.prod_prod, measure_univ, one_mul, unitInterval.volume_Ioi])

private theorem tendsto_branch_of_prefix (ε : ℝ)
    (S : (T : ℝ≥0) → D (T : ℝ) ℝ → ℝ≥0 → ℝ)
    (hS : ∀ T f v, S T f v = ∑' s, reverseRecordTerm v (horizonExtension T f) s)
    (hlim : ∀ {T : ℝ≥0}, 0 < T → (T : ℝ) < 1 →
      Tendsto (fun θ => (stableProcessLaw θ (T : ℝ) : Measure (D (T : ℝ) ℝ))
        {f | ∃ v : ℝ≥0, v ≤ T ∧ ε ≤ |S T f v|}) (𝓝[<] 2) (𝓝 0)) :
    Tendsto (fun θ => ((levyExcLaw θ : Measure (D 1 ℝ)).prod (volume : Measure unitInterval))
      (branchErrorEvent ε)) (𝓝[<] 2) (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  have hη2 : 0 < η / 2 := ENNReal.div_pos hη.ne' (by norm_num)
  obtain ⟨d, hd, hd'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (lt_min hη2 zero_lt_one)
  have hdpos : 0 < d := ENNReal.coe_pos.1 hd
  have hd1 : d < 1 := ENNReal.coe_lt_coe.1 (hd'.trans_le (min_le_right _ _))
  let T : ℝ≥0 := 1 - d
  have hTc : (T : ℝ) = 1 - d := NNReal.coe_sub hd1.le
  have hT : 0 < T := tsub_pos_of_lt hd1
  have hT1 : (T : ℝ) < 1 := by
    rw [hTc]
    exact sub_lt_self _ (NNReal.coe_pos.2 hdpos)
  have htail : ENNReal.ofReal (1 - (T : ℝ)) ≤ η / 2 := by
    rw [hTc, sub_sub_cancel, ENNReal.ofReal_coe_nnreal]
    exact hd'.le.trans (min_le_left _ _)
  have ht := tendsto_measure_reverse_excursion_prefix_at_two (NNReal.coe_pos.2 hT) hT1
    (fun _ => {f | ∃ v : ℝ≥0, v ≤ T ∧ ε ≤ |S T f v|}) (hlim hT hT1)
  have hgt : ∀ᶠ θ : ℝ in 𝓝[<] 2, 1 < θ :=
    (eventually_gt_nhds one_lt_two).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hgt, ENNReal.tendsto_nhds_zero.1 ht _ hη2]
    with θ h₂ h₁ htθ
  calc
    _ ≤ η / 2 + η / 2 :=
      (measure_branch_le_reverse ⟨h₁, h₂⟩ hT1 ε (S T) (hS T)).trans (add_le_add htθ htail)
    _ = η := by
      rw [← two_mul, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]

end BGW.Looptrees.LooptreeBrownianLimit.RecordPrefixAux
