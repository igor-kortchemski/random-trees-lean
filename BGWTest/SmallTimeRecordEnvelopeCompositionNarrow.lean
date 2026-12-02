/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.StableTrees.SmallTimeRecordEnvelope
import BGW.Looptrees.MassBounds

/-! Deterministic asymmetric-ramp composition checks for the reversed record envelope. -/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical
open BGW.Skorokhod BGW.StableTrees

noncomputable section

namespace BGW.Looptrees.MassBoundsExamples

private def rampT : unitInterval := ⟨1 / 4, by norm_num⟩

private def rampU : unitInterval := ⟨3 / 8, by norm_num⟩

private def rampV : unitInterval := ⟨5 / 8, by norm_num⟩

private def rampFun (t : unitInterval) : ℝ :=
  if rampT ≤ t then max (3 / 4 - (t : ℝ)) 0 else 3 * (t : ℝ) / 4

private theorem rampFun_continuousAt_after {x : unitInterval} (hx : rampT < x) :
    ContinuousAt rampFun x := by
  apply ContinuousAt.congr_of_eventuallyEq (by fun_prop : ContinuousAt
    (fun t : unitInterval => max (3 / 4 - (t : ℝ)) 0) x)
  filter_upwards [Ioi_mem_nhds hx] with t ht
  exact ite_eq_left ht.le

private theorem rampFun_continuousAt_before {x : unitInterval} (hx : x < rampT) :
    ContinuousAt rampFun x := by
  apply ContinuousAt.congr_of_eventuallyEq (by fun_prop : ContinuousAt
    (fun t : unitInterval => 3 * (t : ℝ) / 4) x)
  filter_upwards [Iio_mem_nhds hx] with t ht
  exact ite_eq_right (not_le_of_gt ht)

private theorem rampFun_tendsto_left_jump :
    Tendsto rampFun (𝓝[<] rampT) (𝓝 (3 / 16 : ℝ)) := by
  have hlim : Tendsto (fun t : unitInterval => 3 * (t : ℝ) / 4) (𝓝[<] rampT)
      (𝓝 (3 / 16 : ℝ)) := by
    have hlim := (by fun_prop : ContinuousAt
      (fun t : unitInterval => 3 * (t : ℝ) / 4) rampT).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Iio rampT))
    norm_num [rampT] at hlim ⊢
    exact hlim
  apply (tendsto_congr' ?_).2 hlim
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact ite_eq_right (not_le_of_gt ht)

private def rampPath : D 1 ℝ := ⟨rampFun, by
  constructor
  · intro x
    by_cases hx : x < rampT
    · exact (rampFun_continuousAt_before hx).continuousWithinAt
    · by_cases hx' : rampT < x
      · exact (rampFun_continuousAt_after hx').continuousWithinAt
      · have hxT : x = rampT := le_antisymm (le_of_not_gt hx') (le_of_not_gt hx)
        rw [hxT]
        apply ContinuousWithinAt.congr_of_eventuallyEq (by fun_prop : ContinuousWithinAt
          (fun t : unitInterval => max (3 / 4 - (t : ℝ)) 0) (Ioi _) _) _
          (by simp [rampFun])
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact ite_eq_left ht.le
  · intro x
    rcases lt_trichotomy x rampT with hx | rfl | hx
    · exact ⟨_, (rampFun_continuousAt_before hx).continuousWithinAt⟩
    · exact ⟨_, rampFun_tendsto_left_jump⟩
    · exact ⟨_, (rampFun_continuousAt_after hx).continuousWithinAt⟩⟩

private theorem rampPath_leftLim_jump : Function.leftLim rampPath rampT = 3 / 16 := by
  let _ : NeBot (𝓝[Iio rampT] rampT) := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Iio'
      (Iio_nonempty.mpr (not_isMin_iff.mpr ⟨0, by change (0 : ℝ) < 1 / 4; norm_num⟩))]
    exact mem_Iic.mpr le_rfl
  exact leftLim_eq_of_tendsto rampFun_tendsto_left_jump

private theorem rampPath_valid : IsLoopExcursion rampPath := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change rampFun 0 = 0
    simp [rampFun, show ¬ rampT ≤ 0 by change ¬ (1 / 4 : ℝ) ≤ 0; norm_num]
  · change rampFun 1 = 0
    rw [show rampFun 1 = max (3 / 4 - (1 : ℝ)) 0 from ite_eq_left rampT.2.2]
    norm_num
  · intro t
    change 0 ≤ rampFun t
    by_cases ht : rampT ≤ t
    · simp [rampFun, ht]
    · simp only [rampFun, ht, ↓reduceIte]
      exact div_nonneg (mul_nonneg (by norm_num) t.2.1) (by norm_num)
  · intro t
    rcases lt_trichotomy t rampT with ht | rfl | ht
    · change Function.leftLim rampFun t ≤ rampFun t
      rw [(rampFun_continuousAt_before ht).continuousWithinAt.leftLim_eq]
    · rw [rampPath_leftLim_jump]
      norm_num [rampPath, rampFun, rampT]
    · change Function.leftLim rampFun t ≤ rampFun t
      rw [(rampFun_continuousAt_after ht).continuousWithinAt.leftLim_eq]

private theorem rampPath_coord : excursionAncestorCoord rampPath rampT rampU = 3 / 16 := by
  have hinf : excursionInf rampPath rampT rampU = rampPath rampU := by
    apply le_antisymm
    · exact excursionInf_le_aux _ rampPath_valid ⟨by norm_num [rampT, rampU], le_rfl⟩
    · apply le_excursionInf_aux _ (by norm_num [rampT, rampU])
      intro u hu
      change rampFun rampU ≤ rampFun u
      have hTu : rampT ≤ u := hu.1
      have hu' : (u : ℝ) ≤ 3 / 8 := hu.2
      rw [show rampFun rampU = max (3 / 4 - (rampU : ℝ)) 0 from
        ite_eq_left (by norm_num [rampT, rampU]), show rampFun u = max (3 / 4 - (u : ℝ)) 0 from
        ite_eq_left hTu]
      exact max_le_max (by dsimp [rampU]; linarith) le_rfl
  rw [excursionAncestorCoord, hinf, rampPath_leftLim_jump]
  norm_num [rampPath, rampFun, rampT, rampU]

private theorem rampPath_jump : excursionJump rampPath rampT = 5 / 16 := by
  rw [excursionJump, rampPath_leftLim_jump]
  norm_num [rampPath, rampFun, rampT]

private def rampTNN : ℝ≥0 := 1 / 4

private def rampUNN : ℝ≥0 := 3 / 8

private def rampS : ℝ≥0 := rampUNN - rampTNN

private def rampLocal : DLoc := extendToDLoc 1 rampPath

private def rampG : DLoc := reversedAt rampUNN rampLocal

private theorem rampLocal_apply (t : unitInterval) :
    rampLocal.1 ⟨t, t.2.1⟩ = rampPath t := by
  simp [rampLocal, extendToDLoc]
  congr 1
  apply Subtype.ext
  exact min_eq_left t.2.2

private theorem rampUNN_le_one : rampUNN ≤ 1 := by
  exact_mod_cast (by norm_num : (3 / 8 : ℝ) ≤ 1)

private theorem rampTU : rampTNN ≤ rampUNN := by
  change (1 / 4 : ℝ≥0) ≤ 3 / 8
  exact_mod_cast (by norm_num : (1 / 4 : ℝ) ≤ 3 / 8)

private theorem rampTU_lt : rampTNN < rampUNN := by
  change (1 / 4 : ℝ≥0) < 3 / 8
  exact_mod_cast (by norm_num : (1 / 4 : ℝ) < 3 / 8)

private theorem rampLocal_zero : rampLocal.1 0 = 0 := by
  have h := rampLocal_apply 0
  exact h.trans rampPath_valid.1

private theorem rampLocal_U : rampLocal.1 rampUNN = 3 / 8 := by
  change rampLocal.1 ⟨rampU, rampU.2.1⟩ = 3 / 8
  rw [rampLocal_apply]
  norm_num [rampPath, rampFun, rampT, rampU]

private theorem rampLocal_T : rampLocal.1 rampTNN = 1 / 2 := by
  change rampLocal.1 ⟨rampT, rampT.2.1⟩ = 1 / 2
  rw [rampLocal_apply]
  norm_num [rampPath, rampFun, rampT]

private theorem leftLim_extendToDLoc_aux (f : D 1 ℝ) (t : unitInterval) (ht : 0 < t) :
    Function.leftLim (extendToDLoc 1 f).1 ⟨t, t.2.1⟩ = Function.leftLim f t := by
  let κ : ℝ≥0 → unitInterval := clampUnitTime
  have hc : Continuous κ := (continuous_subtype_val.min continuous_const).subtype_mk _
  have he : κ ⟨t, t.2.1⟩ = t := by
    apply Subtype.ext
    exact min_eq_left t.2.2
  have hmap : MapsTo κ (Iio (⟨t, t.2.1⟩ : ℝ≥0)) (Iio t) := by
    intro u hu
    change min (u : ℝ) 1 < (t : ℝ)
    exact (min_le_left _ _).trans_lt hu
  have hlim : Tendsto κ (𝓝[Iio (⟨t, t.2.1⟩ : ℝ≥0)] ⟨t, t.2.1⟩) (𝓝[Iio t] t) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have h := hc.tendsto (⟨t, t.2.1⟩ : ℝ≥0)
      rw [he] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact hmap hu
  have ht' : (0 : ℝ≥0) < ⟨t, t.2.1⟩ := ht
  have hne : NeBot (𝓝[Iio (⟨t, t.2.1⟩ : ℝ≥0)] (⟨t, t.2.1⟩ : ℝ≥0)) :=
    nhdsLT_neBot_of_exists_lt (α := ℝ≥0) ⟨0, ht'⟩
  exact tendsto_nhds_unique' hne
    ((extendToDLoc 1 f).2.tendsto_nhdsLT_leftLim (⟨t, t.2.1⟩ : ℝ≥0))
    (((isCadlag f).tendsto_nhdsLT_leftLim t).comp hlim)

private theorem rampLocal_leftLim (t : unitInterval) (ht : 0 < t) :
    Function.leftLim rampLocal.1 ⟨t, t.2.1⟩ = Function.leftLim rampPath t :=
  leftLim_extendToDLoc_aux rampPath t ht

private theorem rampLocal_leftLim_T : Function.leftLim rampLocal.1 rampTNN = 3 / 16 := by
  change Function.leftLim rampLocal.1 ⟨rampT, rampT.2.1⟩ = 3 / 16
  rw [rampLocal_leftLim rampT (by change (0 : ℝ) < 1 / 4; norm_num), rampPath_leftLim_jump]

private theorem rampLocal_leftLim_U : Function.leftLim rampLocal.1 rampUNN = 3 / 8 := by
  change Function.leftLim rampLocal.1 ⟨rampU, rampU.2.1⟩ = 3 / 8
  rw [rampLocal_leftLim rampU (by change (0 : ℝ) < 3 / 8; norm_num)]
  have hc : ContinuousAt rampPath rampU :=
    rampFun_continuousAt_after (by norm_num [rampT, rampU])
  rw [hc.continuousWithinAt.leftLim_eq]
  norm_num [rampPath, rampFun, rampT, rampU]

private theorem rampLocal_up (r : ℝ≥0) : Function.leftLim rampLocal.1 r ≤ rampLocal.1 r := by
  by_cases hr0 : r = 0
  · subst r
    rw [leftLim_eq_of_isBot isBot_zero]
  by_cases hr1 : (r : ℝ) ≤ 1
  · let t : unitInterval := ⟨r, r.2, hr1⟩
    have ht : 0 < t := by exact_mod_cast (pos_iff_ne_zero.mpr hr0 : 0 < r)
    change Function.leftLim rampLocal.1 ⟨t, t.2.1⟩ ≤ rampLocal.1 ⟨t, t.2.1⟩
    rw [rampLocal_leftLim t ht, rampLocal_apply]
    exact rampPath_valid.2.2.2 t
  · have hr : (1 : ℝ) < r := lt_of_not_ge hr1
    have hc : ContinuousAt rampLocal.1 r := by
      apply ContinuousAt.congr_of_eventuallyEq
        (by fun_prop : ContinuousAt (fun _ : ℝ≥0 => rampFun 1) r)
      filter_upwards [eventually_gt_nhds (show (1 : ℝ≥0) < r by exact_mod_cast hr)] with s hs
      simp [rampLocal, extendToDLoc, min_eq_right (show (1 : ℝ) ≤ s by exact_mod_cast hs.le)]
      rfl
    rw [hc.continuousWithinAt.leftLim_eq]

private theorem rampFun_le_half (t : unitInterval) : rampFun t ≤ 1 / 2 := by
  by_cases hT : rampT ≤ t
  · rw [show rampFun t = max (3 / 4 - (t : ℝ)) 0 from ite_eq_left hT]
    apply max_le
    · have hT' : (1 / 4 : ℝ) ≤ t := by exact_mod_cast hT
      linarith
    · norm_num
  · have htT : t < rampT := lt_of_not_ge hT
    rw [show rampFun t = 3 * (t : ℝ) / 4 from ite_eq_right (not_le_of_gt htT)]
    have htT' : (t : ℝ) < 1 / 4 := by exact_mod_cast htT
    linarith

private theorem rampLocal_leftLim_le_half (r : ℝ≥0) (hr : r ≤ rampUNN) :
    Function.leftLim rampLocal.1 r ≤ 1 / 2 := by
  by_cases hr0 : r = 0
  · subst r
    rw [leftLim_eq_of_isBot isBot_zero, rampLocal_zero]
    norm_num
  · have hr' : (r : ℝ) ≤ 3 / 8 := by exact_mod_cast hr
    have hr1 : (r : ℝ) ≤ 1 := by linarith
    let t : unitInterval := ⟨r, r.2, hr1⟩
    have ht : 0 < t := by exact_mod_cast (pos_iff_ne_zero.mpr hr0 : 0 < r)
    change Function.leftLim rampLocal.1 ⟨t, t.2.1⟩ ≤ 1 / 2
    rw [rampLocal_leftLim t ht]
    exact (rampPath_valid.2.2.2 t).trans (rampFun_le_half t)

private theorem rampFun_U_le {t : unitInterval} (hT : rampT ≤ t) (ht : t ≤ rampU) :
    rampFun rampU ≤ rampFun t := by
  rw [show rampFun rampU = max (3 / 4 - (rampU : ℝ)) 0 from
      ite_eq_left (by norm_num [rampT, rampU]),
    show rampFun t = max (3 / 4 - (t : ℝ)) 0 from ite_eq_left hT]
  apply max_le_max _ le_rfl
  have ht' : (t : ℝ) ≤ 3 / 8 := by exact_mod_cast ht
  norm_num [rampU]
  linarith

private theorem rampLocal_futureInf :
    futureInf rampLocal rampUNN rampTNN = rampLocal.1 rampUNN := by
  let _ : Nonempty (Icc (min rampTNN rampUNN) rampUNN) :=
    ⟨⟨rampUNN, min_le_right _ _, le_rfl⟩⟩
  apply le_antisymm
  · exact futureInf_le_eval rampLocal rampUNN rampTNN rampUNN
      ⟨by simp [rampTNN, rampUNN], le_rfl⟩
  · apply le_ciInf
    intro v
    have hvT : rampTNN ≤ (v : ℝ≥0) := by
      simpa only [min_eq_left rampTU] using v.2.1
    have hvU : (v : ℝ≥0) ≤ rampUNN := v.2.2
    let t : unitInterval := ⟨(v : ℝ≥0), (v : ℝ≥0).2,
      by exact_mod_cast hvU.trans rampUNN_le_one⟩
    have htT : rampT ≤ t := by exact_mod_cast hvT
    have htU : t ≤ rampU := by exact_mod_cast hvU
    change rampLocal.1 rampUNN ≤ rampLocal.1 ⟨t, t.2.1⟩
    rw [rampLocal_apply]
    change rampLocal.1 ⟨rampU, rampU.2.1⟩ ≤ rampPath t
    rw [rampLocal_apply]
    exact rampFun_U_le htT htU

private theorem rampG_sup : supRunning rampG rampS = 3 / 16 := by
  have h := supRunning_reversedAt_window_left rampLocal (t := rampUNN) (s := rampTNN)
    rampTU rampLocal_up
  change supRunning rampG rampS = _ at h
  rw [h, rampLocal_leftLim_T, rampLocal_futureInf, rampLocal_U,
    min_eq_left (by norm_num)]
  norm_num

private theorem rampG_leftLim_sup : Function.leftLim (supRunning rampG) rampS = 0 := by
  have h := leftLim_supRunning_reversedAt rampLocal (t := rampUNN) (s := rampTNN)
    rampTU_lt rampLocal_up
  change Function.leftLim (supRunning rampG) rampS = _ at h
  rw [h, rampLocal_futureInf, rampLocal_U, sub_self]

private theorem rampG_increment : supremumRecordIncrement rampG rampS = 3 / 16 := by
  rw [supremumRecordIncrement, rampG_sup, rampG_leftLim_sup, sub_zero]

private theorem rampG_apply : rampG.1 rampS = 3 / 16 := by
  rw [rampG, reversedAt_apply, reversedPath, rampS,
    min_eq_left tsub_le_self,
    show rampUNN - (rampUNN - rampTNN) = rampTNN by
      rw [tsub_tsub_cancel_of_le rampTU],
    rampLocal_leftLim_T, rampLocal_U]
  norm_num

private theorem rampG_leftLim : Function.leftLim rampG.1 rampS = -1 / 8 := by
  have h := leftLim_reversedAt_sub rampLocal (T := rampUNN) (s := rampTNN)
    rampTU_lt
  change Function.leftLim rampG.1 rampS = _ at h
  rw [h, rampLocal_U, rampLocal_T]
  norm_num

private theorem rampG_jump : supremumJumpSize rampG rampS = 5 / 16 := by
  rw [supremumJumpSize, rampG_apply, rampG_leftLim]
  norm_num

private theorem rampPath_coord_eq_record :
    excursionAncestorCoord rampPath rampT rampU = supremumRecordIncrement rampG rampS := by
  rw [rampPath_coord, rampG_increment]

private theorem rampPath_jump_eq_jump :
    excursionJump rampPath rampT = supremumJumpSize rampG rampS := by
  rw [rampPath_jump, rampG_jump]

private theorem rampG_strictRecordSplit :
    strictRecordSplitAt (1 / 16) rampG rampS := by
  rw [strictRecordSplitAt, rampG_increment, rampG_jump]
  norm_num

private theorem rampPath_barrier :
    IsLooptreeJumpBarrier rampPath rampU rampT (1 / 4) (1 / 4) (1 / 16) := by
  have hrecord := rampG_strictRecordSplit
  refine ⟨by norm_num [rampT, rampU], by norm_num [rampT, rampU], ?_, ?_, ?_⟩
  · rw [rampPath_coord_eq_record]
    exact hrecord.2.1
  · rw [rampPath_jump_eq_jump, rampPath_coord_eq_record]
    exact hrecord.2.2
  · refine ⟨rampV, by norm_num [rampU, rampV], by norm_num [rampU, rampV], ?_⟩
    rw [rampPath_leftLim_jump]
    norm_num [rampPath, rampFun, rampT, rampV]

private theorem rampG_zero : rampG.1 0 = 0 := by
  rw [rampG, reversedAt_apply, reversedPath, zero_min, tsub_zero,
    rampLocal_leftLim_U, rampLocal_U, sub_self]

private theorem rampG_lower (s : ℝ≥0) : -1 / 8 ≤ rampG.1 s := by
  rw [rampG, reversedAt_apply, reversedPath]
  have h := rampLocal_leftLim_le_half (rampUNN - min s rampUNN) tsub_le_self
  rw [rampLocal_U]
  linarith

private theorem rampG_inf : runningInfLoc rampG (1 / 4) = -1 / 8 := by
  let _ : (𝓝[<] rampS).NeBot :=
    nhdsLT_neBot_of_exists_lt ⟨0, tsub_pos_of_lt rampTU_lt⟩
  have hS : rampS ≤ 1 / 4 := by
    apply (NNReal.coe_le_coe).mp
    change ((rampUNN - rampTNN : ℝ≥0) : ℝ) ≤ 1 / 4
    rw [NNReal.coe_sub rampTU]
    norm_num [rampTNN, rampUNN]
  have hev : ∀ᶠ u : ℝ≥0 in 𝓝[<] rampS, runningInfLoc rampG (1 / 4) ≤ rampG.1 u := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact runningInfLoc_le_eval rampG (1 / 4) ⟨u, hu.le.trans hS⟩
  have hupper : runningInfLoc rampG (1 / 4) ≤ Function.leftLim rampG.1 rampS := by
    exact le_of_tendsto_of_tendsto tendsto_const_nhds
      (rampG.2.tendsto_nhdsLT_leftLim rampS) hev
  apply le_antisymm
  · rw [← rampG_leftLim]
    exact hupper
  · exact le_runningInfLoc rampG (1 / 4) fun v => rampG_lower v

example : rampS = 1 / 8 := by
  apply NNReal.eq
  change ((rampUNN - rampTNN : ℝ≥0) : ℝ) = 1 / 8
  rw [NNReal.coe_sub rampTU]
  norm_num [rampTNN, rampUNN]

example : rampG.1 0 = 0 := rampG_zero

example : supRunning rampG rampS - Function.leftLim (supRunning rampG) rampS = 3 / 16 := by
  rw [rampG_sup, rampG_leftLim_sup, sub_zero]

example : supremumJumpSize rampG rampS = 5 / 16 := rampG_jump

example : supremumJumpSize rampG rampS - supremumRecordIncrement rampG rampS = 1 / 8 := by
  rw [rampG_jump, rampG_increment]
  norm_num

example : 1 / 16 < supremumRecordIncrement rampG rampS := by
  rw [rampG_increment]
  norm_num

example : 1 / 16 < supremumJumpSize rampG rampS - supremumRecordIncrement rampG rampS := by
  rw [rampG_jump, rampG_increment]
  norm_num

example : rampG ∈ ladderStrictTimeSplitEvent (1 / 4) (1 / 16) := by
  have hS : (rampS : ℝ) ≤ 1 / 4 := by
    change ((rampUNN - rampTNN : ℝ≥0) : ℝ) ≤ 1 / 4
    rw [NNReal.coe_sub rampTU]
    norm_num [rampTNN, rampUNN]
  refine ⟨rampS, by exact_mod_cast hS, ?_, ?_, ?_⟩
  · rw [rampG_increment]
    norm_num
  · rw [rampG_increment]
    norm_num
  · rw [rampG_jump, rampG_increment]
    norm_num

example : -runningInfLoc rampG (1 / 4) = 1 / 8 ∧ (1 / 8 : ℝ) < 3 / 16 := by
  rw [rampG_inf]
  norm_num


example : IsLooptreeJumpBarrier rampPath rampU rampT (1 / 4) (1 / 4) (1 / 16) :=
  rampPath_barrier

end BGW.Looptrees.MassBoundsExamples
