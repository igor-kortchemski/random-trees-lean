/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Looptrees.MassBounds

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Executable checks for deterministic looptree mass bounds. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
open BGW.Skorokhod

namespace BGW.Looptrees.MassBoundsExamples

/-- The zero càdlàg path. -/
private def zeroPath : D 1 ℝ := ⟨fun _ => 0, by exact IsCadlag.const⟩

/-- The zero path is a loop excursion. -/
private theorem zeroPath_valid : IsLoopExcursion zeroPath := by
  refine ⟨rfl, rfl, fun _ => le_rfl, fun t => ?_⟩
  have hleft : Function.leftLim zeroPath t = zeroPath t :=
    continuous_const.continuousAt.continuousWithinAt.leftLim_eq
  rw [hleft]

/-- The bundled zero excursion. -/
private def zeroExcursion : LoopExcursion := ⟨zeroPath, zeroPath_valid⟩

/-- The coding distance of the zero path vanishes. -/
private theorem zeroPath_dist (s t : unitInterval) : excursionLoopDist zeroPath s t = 0 := by
  have hcoord : ∀ r t, excursionTotalCoord zeroPath r t = 0 := by
    intro r t
    have hleft : Function.leftLim zeroPath r = 0 :=
      continuous_const.continuousAt.continuousWithinAt.leftLim_eq
    by_cases hrt : r ≤ t
    · have hinf : excursionInf zeroPath r t = 0 := by
        apply le_antisymm
        · rw [← show zeroPath r = 0 from rfl]
          exact excursionInf_le_aux zeroPath zeroPath_valid (u := r) ⟨le_rfl, hrt⟩
        · apply le_excursionInf_aux zeroPath hrt
          intro u hu
          rfl
      rw [excursionTotalCoord, ite_eq_left hrt, excursionAncestorCoord, hinf, hleft]
      simp
    · rw [excursionTotalCoord, ite_eq_right hrt]
  simp [excursionLoopDist, excursionLoopTerm, hcoord, loopCircleDist,
    (excursionJump_nonneg zeroPath zeroPath_valid).1]

/-- Continuity of the one-jump function strictly after the jump time. -/
private theorem singleJumpFun_continuousAt (a : unitInterval) (h : ℝ) {x : unitInterval}
    (hx : a < x) : ContinuousAt
      (fun t : unitInterval => if a ≤ t then max (h - ((t : ℝ) - (a : ℝ))) 0 else 0) x := by
  apply ContinuousAt.congr_of_eventuallyEq (by fun_prop : ContinuousAt
    (fun t : unitInterval => max (h - ((t : ℝ) - (a : ℝ))) 0) x)
  filter_upwards [Ioi_mem_nhds hx] with t ht
  exact ite_eq_left ht.le

/-- One jump of height `h` at `a`, followed by slope minus one and then zero. -/
private def singleJumpPath (a : unitInterval) (h : ℝ) : D 1 ℝ :=
  ⟨fun t => if a ≤ t then max (h - ((t : ℝ) - (a : ℝ))) 0 else 0, by
    have hcont {x : unitInterval} (hx : a < x) := singleJumpFun_continuousAt a h hx
    constructor
    · intro x
      by_cases hx : a ≤ x
      · apply ContinuousWithinAt.congr_of_eventuallyEq
          (by fun_prop : ContinuousWithinAt
            (fun t : unitInterval => max (h - ((t : ℝ) - (a : ℝ))) 0) (Ioi x) x)
          _ (by simp [hx])
        filter_upwards [self_mem_nhdsWithin] with t ht
        simp [hx.trans ht.le]
      · apply ContinuousWithinAt.congr_of_eventuallyEq
          (f := fun _ : unitInterval => (0 : ℝ)) continuousWithinAt_const _ (by simp [hx])
        filter_upwards [mem_nhdsWithin_of_mem_nhds
          (Iio_mem_nhds (lt_of_not_ge hx))] with t ht
        exact ite_eq_right (not_le_of_gt ht)
    · intro x
      by_cases hx : a < x
      · exact ⟨_, (hcont hx).continuousWithinAt⟩
      · by_cases hx0 : x = 0
        · subst x
          refine ⟨if a ≤ (0 : unitInterval) then
            max (h - ((0 : ℝ) - (a : ℝ))) 0 else 0, ?_⟩
          have hempty : Iio (0 : unitInterval) = ∅ := by
            ext t
            simp only [mem_Iio, mem_empty_iff_false, iff_false]
            exact not_lt_of_ge t.2.1
          rw [hempty, nhdsWithin_empty]
          exact tendsto_bot
        · have hxpos : 0 < x := lt_of_le_of_ne x.2.1 (Ne.symm hx0)
          let _ : NeBot (𝓝[Iio x] x) := by
            rw [← mem_closure_iff_nhdsWithin_neBot, closure_Iio'
              (Iio_nonempty.mpr (not_isMin_iff.mpr ⟨0, hxpos⟩))]
            exact mem_Iic.mpr le_rfl
          refine ⟨0, ?_⟩
          apply (tendsto_congr' ?_).2 (tendsto_const_nhds :
            Tendsto (fun _ : unitInterval => (0 : ℝ)) (𝓝[<] x) (𝓝 0))
          filter_upwards [self_mem_nhdsWithin] with t ht
          exact ite_eq_right (not_le_of_gt (ht.trans_le (le_of_not_gt hx)))⟩

/-- The one-jump path has left limit zero at every time up to the jump time. -/
private theorem singleJumpPath_leftLim_zero (a : unitInterval) (h : ℝ) (ha : 0 < (a : ℝ))
    {x : unitInterval} (hx : x ≤ a) : Function.leftLim (singleJumpPath a h) x = 0 := by
  by_cases hx0 : x = 0
  · subst x
    rw [leftLim_zero_aux, show singleJumpPath a h 0 = 0 from ite_eq_right
      (fun ha0 => (not_le_of_gt ha) ha0)]
  have hxpos : 0 < x := lt_of_le_of_ne x.2.1 (Ne.symm hx0)
  let _ : NeBot (𝓝[Iio x] x) := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Iio'
      (Iio_nonempty.mpr (not_isMin_iff.mpr ⟨0, hxpos⟩))]
    exact mem_Iic.mpr le_rfl
  apply leftLim_eq_of_tendsto
  apply (tendsto_congr' ?_).2 (tendsto_const_nhds :
    Tendsto (fun _ : unitInterval => (0 : ℝ)) (𝓝[<] x) (𝓝 0))
  filter_upwards [self_mem_nhdsWithin] with t ht
  change (if a ≤ t then max (h - ((t : ℝ) - (a : ℝ))) 0 else 0) = 0
  exact ite_eq_right (not_le_of_gt (ht.trans_le hx))

/-- Explicit admissibility assumptions for the single-jump test path
([CurienKortchemski2014], l. 332). -/
private theorem singleJumpPath_valid (a : unitInterval) (h : ℝ) (ha : 0 < (a : ℝ))
    (_hh : 0 < h) (hend : (a : ℝ) + h ≤ 1) : IsLoopExcursion (singleJumpPath a h) := by
  have hcont {x : unitInterval} (hx : a < x) : ContinuousAt (singleJumpPath a h) x :=
    singleJumpFun_continuousAt a h hx
  have hleft_zero {x : unitInterval} (hx : x ≤ a) :
      Function.leftLim (singleJumpPath a h) x = 0 := singleJumpPath_leftLim_zero a h ha hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ite_eq_right (fun ha0 => (not_le_of_gt ha) ha0)
  · calc
      singleJumpPath a h 1 = max (h - (1 - (a : ℝ))) 0 := ite_eq_left a.2.2
      _ = 0 := max_eq_right (by linarith [hend])
  · intro t
    by_cases ht : a ≤ t
    · calc
        0 ≤ max (h - ((t : ℝ) - (a : ℝ))) 0 := le_max_right _ _
        _ = singleJumpPath a h t := (ite_eq_left ht).symm
    · rw [show singleJumpPath a h t = 0 from ite_eq_right ht]
  · intro t
    by_cases ht : a < t
    · rw [(hcont ht).continuousWithinAt.leftLim_eq]
    · rw [hleft_zero (le_of_not_gt ht)]
      exact (show 0 ≤ singleJumpPath a h t from by
        by_cases hat : a ≤ t
        · calc
            0 ≤ max (h - ((t : ℝ) - (a : ℝ))) 0 := le_max_right _ _
            _ = singleJumpPath a h t := (ite_eq_left hat).symm
        · rw [show singleJumpPath a h t = 0 from ite_eq_right hat])

/-- The bundled one-jump excursion. -/
private def singleJumpExcursion (a : unitInterval) (h : ℝ) (ha : 0 < (a : ℝ))
    (hh : 0 < h) (hend : (a : ℝ) + h ≤ 1) : LoopExcursion :=
  ⟨singleJumpPath a h, singleJumpPath_valid a h ha hh hend⟩

/-- The coding distance of the one-jump path is circle distance. -/
private theorem singleJumpPath_dist (a : unitInterval) (h : ℝ) (ha : 0 < (a : ℝ))
    (hh : 0 < h) (hend : (a : ℝ) + h ≤ 1) (s t : unitInterval) :
    excursionLoopDist (singleJumpPath a h) s t =
      loopCircleDist h (singleJumpPath a h s) (singleJumpPath a h t) := by
  let f := singleJumpPath a h
  have hf : IsLoopExcursion f := singleJumpPath_valid a h ha hh hend
  have hfa : f a = h := by
    rw [show f a = max (h - ((a : ℝ) - (a : ℝ))) 0 from ite_eq_left le_rfl]
    simpa using (max_eq_left hh.le : max h 0 = h)
  have hcont {x : unitInterval} (hx : a < x) : ContinuousAt (fun t => f t) x :=
    singleJumpFun_continuousAt a h hx
  have hleft_zero {x : unitInterval} (hx : x ≤ a) : Function.leftLim f x = 0 :=
    singleJumpPath_leftLim_zero a h ha hx
  have hjump (r : unitInterval) : excursionJump f r = if r = a then h else 0 := by
    rcases lt_trichotomy r a with hra | rfl | har
    · have hleft := hleft_zero hra.le
      have hr : f r = 0 := by simp [f, singleJumpPath, not_le_of_gt hra]
      simp [excursionJump, hleft, hr, hra.ne]
    · have hleft := hleft_zero le_rfl
      rw [excursionJump, hleft, hfa]
      simp
    · have hleft := (hcont har).continuousWithinAt.leftLim_eq
      simp [excursionJump, hleft, har.ne']
  have hcoord (t : unitInterval) : excursionTotalCoord f a t = f t := by
    by_cases hat : a ≤ t
    · have hinf : excursionInf f a t = f t := by
        apply le_antisymm
        · exact excursionInf_le_aux f hf ⟨hat, le_rfl⟩
        · apply le_excursionInf_aux f hat
          intro u hu
          have hau : a ≤ u := hu.1
          have hut : u ≤ t := hu.2
          change f t ≤ f u
          simp only [f, singleJumpPath, DFunLike.coe, ite_eq_left hat, ite_eq_left hau]
          exact max_le_max (by linarith [show (u : ℝ) ≤ (t : ℝ) from hut]) le_rfl
      rw [excursionTotalCoord, ite_eq_left hat, excursionAncestorCoord, hinf, hleft_zero le_rfl,
        sub_zero, max_eq_left (hf.2.2.1 t)]
    · rw [excursionTotalCoord, ite_eq_right hat]
      simp [f, singleJumpPath, not_le_of_gt (lt_of_not_ge hat)]
  have hother (r t : unitInterval) (hra : r ≠ a) : excursionTotalCoord f r t = 0 := by
    rcases lt_or_gt_of_ne hra with hra | har
    · by_cases hrt : r ≤ t
      · have hinf : excursionInf f r t = 0 := by
          apply le_antisymm
          · rw [← show f r = 0 by simp [f, singleJumpPath, not_le_of_gt hra]]
            exact excursionInf_le_aux f hf ⟨le_rfl, hrt⟩
          · apply le_excursionInf_aux f hrt
            intro u hu
            exact hf.2.2.1 u
        rw [excursionTotalCoord, ite_eq_left hrt, excursionAncestorCoord, hinf,
          hleft_zero hra.le, sub_zero, max_self]
      · rw [excursionTotalCoord, ite_eq_right hrt]
    · have hleft : Function.leftLim f r = f r := (hcont har).continuousWithinAt.leftLim_eq
      have hle : excursionInf f r t ≤ Function.leftLim f r := by
        by_cases hrt : r ≤ t
        · rw [hleft]
          exact excursionInf_le_aux f hf ⟨le_rfl, hrt⟩
        · simp [excursionInf, Set.Icc_eq_empty hrt, hleft, hf.2.2.1 r]
      have hraw : excursionAncestorCoord f r t ≤ 0 := sub_nonpos.mpr hle
      by_cases hrt : r ≤ t
      · rw [excursionTotalCoord, ite_eq_left hrt, max_eq_right hraw]
      · rw [excursionTotalCoord, ite_eq_right hrt]
  rw [excursionLoopDist]
  calc
    (∑' r, excursionLoopTerm f s t r) = excursionLoopTerm f s t a := by
      apply tsum_eq_single a
      intro r hra
      simp [excursionLoopTerm, hother r s hra, hother r t hra, loopCircleDist,
        (excursionJump_nonneg f hf).1]
    _ = loopCircleDist h (f s) (f t) := by simp [excursionLoopTerm, hjump, hcoord]

/-- The time at which the one-jump path reaches zero again. -/
private def jumpEnd (a : unitInterval) (h : ℝ) (_ha : 0 < (a : ℝ))
    (hh : 0 < h) (hend : (a : ℝ) + h ≤ 1) : unitInterval :=
  ⟨(a : ℝ) + h, ⟨by linarith [a.2.1], hend⟩⟩

/-- The midpoint of the nonzero arc of the one-jump path. -/
private def jumpMid (a : unitInterval) (h : ℝ) (_ha : 0 < (a : ℝ))
    (hh : 0 < h) (hend : (a : ℝ) + h ≤ 1) : unitInterval :=
  ⟨(a : ℝ) + h / 2, ⟨by linarith [a.2.1], by linarith⟩⟩

private theorem singleJumpPath_at_zero (a : unitInterval) (h : ℝ) (ha : 0 < (a : ℝ)) :
    singleJumpPath a h 0 = 0 := by
  exact ite_eq_right (fun ha0 => (not_le_of_gt ha) ha0)

private theorem singleJumpPath_at_end (a : unitInterval) (h : ℝ) (ha : 0 < (a : ℝ))
    (hh : 0 < h) (hend : (a : ℝ) + h ≤ 1) :
    singleJumpPath a h (jumpEnd a h ha hh hend) = 0 := by
  rw [show singleJumpPath a h (jumpEnd a h ha hh hend) =
    max (h - (((jumpEnd a h ha hh hend : unitInterval) : ℝ) - (a : ℝ))) 0 from
      ite_eq_left (by change (a : ℝ) ≤ (a : ℝ) + h; linarith)]
  simp [jumpEnd]

private theorem singleJumpPath_at_mid (a : unitInterval) (h : ℝ) (ha : 0 < (a : ℝ))
    (hh : 0 < h) (hend : (a : ℝ) + h ≤ 1) :
    singleJumpPath a h (jumpMid a h ha hh hend) = h / 2 := by
  rw [show singleJumpPath a h (jumpMid a h ha hh hend) =
    max (h - (((jumpMid a h ha hh hend : unitInterval) : ℝ) - (a : ℝ))) 0 from
      ite_eq_left (by change (a : ℝ) ≤ (a : ℝ) + h / 2; linarith)]
  change max (h - (((a : ℝ) + h / 2) - (a : ℝ))) 0 = h / 2
  rw [show h - (((a : ℝ) + h / 2) - (a : ℝ)) = h / 2 by ring,
    max_eq_left (by linarith : 0 ≤ h / 2)]

private theorem circleDist_zero_zero (h : ℝ) (hh : 0 < h) :
    loopCircleDist h 0 0 = 0 := by simp [loopCircleDist, hh.le]

private theorem circleDist_jump_zero (h : ℝ) (hh : 0 < h) :
    loopCircleDist h h 0 = 0 := by
  rw [loopCircleDist, sub_zero, abs_of_pos hh]
  simp [hh.le]

private theorem circleDist_zero_mid (h : ℝ) (hh : 0 < h) :
    loopCircleDist h 0 (h / 2) = h / 2 := by
  rw [loopCircleDist]
  have habs : |0 - h / 2| = h / 2 := by
    rw [abs_of_nonpos (by linarith : 0 - h / 2 ≤ 0)]
    ring
  rw [habs, min_eq_left (by linarith)]

private theorem circleDist_jump_mid (h : ℝ) (hh : 0 < h) :
    loopCircleDist h h (h / 2) = h / 2 := by
  rw [loopCircleDist]
  have habs : |h - h / 2| = h / 2 := by
    rw [abs_of_nonneg (by linarith : 0 ≤ h - h / 2)]
    ring
  rw [habs, min_eq_left (by linarith)]

/-- Times identified with time zero in the one-jump looptree. -/
private theorem singleJump_zeroDist_iff (a : unitInterval) (h : ℝ) (ha : 0 < (a : ℝ))
    (hh : 0 < h) (hend : (a : ℝ) + h ≤ 1) (s : unitInterval) :
    excursionLoopDist (singleJumpPath a h) s 0 = 0 ↔
      s ≤ a ∨ jumpEnd a h ha hh hend ≤ s := by
  rw [singleJumpPath_dist a h ha hh hend, singleJumpPath_at_zero a h ha]
  rcases lt_trichotomy s a with hsa | hsa | has
  · have hfs : singleJumpPath a h s = 0 := by
      simp [singleJumpPath, not_le_of_gt hsa]
    simp [hfs, circleDist_zero_zero h hh, hsa.le]
  · subst s
    have hfa : singleJumpPath a h a = h := by simp [singleJumpPath, hh.le]
    rw [hfa, circleDist_jump_zero h hh]
    simp
  · by_cases hse : jumpEnd a h ha hh hend ≤ s
    · have hse' : (a : ℝ) + h ≤ (s : ℝ) := hse
      have hfs : singleJumpPath a h s = 0 := by
        simp [singleJumpPath, has.le, max_eq_right (by linarith :
          h - ((s : ℝ) - (a : ℝ)) ≤ 0)]
      simp [hfs, circleDist_zero_zero h hh, hse]
    · have hse' : (s : ℝ) < (a : ℝ) + h := lt_of_not_ge hse
      have hfs : singleJumpPath a h s = h - ((s : ℝ) - (a : ℝ)) := by
        simp [singleJumpPath, has.le, max_eq_left (by linarith :
          0 ≤ h - ((s : ℝ) - (a : ℝ)))]
      change (a : ℝ) < (s : ℝ) at has
      rw [hfs, loopCircleDist, sub_zero, abs_of_pos (by linarith :
        0 < h - ((s : ℝ) - (a : ℝ)))]
      have hmin : 0 < min (h - ((s : ℝ) - (a : ℝ)))
          (h - (h - ((s : ℝ) - (a : ℝ)))) :=
        lt_min (by linarith) (by linarith)
      constructor
      · intro hzero
        linarith
      · intro hor
        rcases hor with hsa' | hse''
        · exact ((not_le_of_gt has) hsa').elim
        · exact (hse hse'').elim

/-- The time preimage of a small open ball centred at time zero. -/
private theorem singleJump_zeroBall_time_set (a : unitInterval) (h : ℝ) (ha : 0 < (a : ℝ))
    (hh : 0 < h) (hend : (a : ℝ) + h ≤ 1) (r : ℝ) (hr : 0 < r) (hrh : r ≤ h / 2) :
    {s | excursionLoopDist (singleJumpPath a h) s 0 < r} =
      Iio (⟨(a : ℝ) + r, by constructor <;> linarith [a.2.1]⟩ : unitInterval) ∪
      Ioi (⟨(a : ℝ) + h - r, by constructor <;> linarith [a.2.1]⟩ : unitInterval) := by
  ext s
  change excursionLoopDist (singleJumpPath a h) s 0 < r ↔
    (s : ℝ) < (a : ℝ) + r ∨ (a : ℝ) + h - r < (s : ℝ)
  rw [singleJumpPath_dist a h ha hh hend, singleJumpPath_at_zero a h ha]
  rcases lt_trichotomy s a with hsa | hsa | has
  · have hfs : singleJumpPath a h s = 0 := by
      simp [singleJumpPath, not_le_of_gt hsa]
    rw [hfs, circleDist_zero_zero h hh]
    constructor <;> intro hs
    · exact Or.inl (by change (s : ℝ) < (a : ℝ) at hsa; linarith)
    · exact hr
  · subst s
    have hfa : singleJumpPath a h a = h := by simp [singleJumpPath, hh.le]
    rw [hfa, circleDist_jump_zero h hh]
    constructor <;> intro hs
    · exact Or.inl (by linarith)
    · exact hr
  · by_cases hse : jumpEnd a h ha hh hend ≤ s
    · have hse' : (a : ℝ) + h ≤ (s : ℝ) := hse
      have hfs : singleJumpPath a h s = 0 := by
        simp [singleJumpPath, has.le, max_eq_right (by linarith :
          h - ((s : ℝ) - (a : ℝ)) ≤ 0)]
      rw [hfs, circleDist_zero_zero h hh]
      constructor <;> intro hs
      · exact Or.inr (by linarith)
      · exact hr
    · have hse' : (s : ℝ) < (a : ℝ) + h := lt_of_not_ge hse
      have hfs : singleJumpPath a h s = h - ((s : ℝ) - (a : ℝ)) := by
        simp [singleJumpPath, has.le, max_eq_left (by linarith :
          0 ≤ h - ((s : ℝ) - (a : ℝ)))]
      change (a : ℝ) < (s : ℝ) at has
      rw [hfs, loopCircleDist, sub_zero, abs_of_nonneg (by linarith :
        0 ≤ h - ((s : ℝ) - (a : ℝ))), min_lt_iff]
      constructor
      · intro hs
        rcases hs with hs | hs
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
      · intro hs
        rcases hs with hs | hs
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)

/-- Small open balls at the antipode are genuine time intervals. -/
private theorem singleJump_midBall_time_set (a : unitInterval) (h : ℝ) (ha : 0 < (a : ℝ))
    (hh : 0 < h) (hend : (a : ℝ) + h ≤ 1) (r : ℝ) (hr : 0 < r) (hrh : r ≤ h / 2) :
    {s | excursionLoopDist (singleJumpPath a h) s (jumpMid a h ha hh hend) < r} =
      Ioo (⟨(a : ℝ) + h / 2 - r, by constructor <;> linarith [a.2.1]⟩ : unitInterval)
        (⟨(a : ℝ) + h / 2 + r, by constructor <;> linarith [a.2.1]⟩ : unitInterval) := by
  ext s
  change excursionLoopDist (singleJumpPath a h) s (jumpMid a h ha hh hend) < r ↔
    (a : ℝ) + h / 2 - r < (s : ℝ) ∧ (s : ℝ) < (a : ℝ) + h / 2 + r
  rw [singleJumpPath_dist a h ha hh hend, singleJumpPath_at_mid a h ha hh hend]
  rcases lt_trichotomy s a with hsa | hsa | has
  · have hfs : singleJumpPath a h s = 0 := by
      simp [singleJumpPath, not_le_of_gt hsa]
    rw [hfs, circleDist_zero_mid h hh]
    change (s : ℝ) < (a : ℝ) at hsa
    constructor <;> intro hs
    · linarith
    · rcases hs with ⟨hs, -⟩
      linarith
  · subst s
    have hfa : singleJumpPath a h a = h := by simp [singleJumpPath, hh.le]
    rw [hfa, circleDist_jump_mid h hh]
    constructor <;> intro hs
    · linarith
    · rcases hs with ⟨hs, -⟩
      linarith
  · by_cases hse : jumpEnd a h ha hh hend ≤ s
    · have hse' : (a : ℝ) + h ≤ (s : ℝ) := hse
      have hfs : singleJumpPath a h s = 0 := by
        simp [singleJumpPath, has.le, max_eq_right (by linarith :
          h - ((s : ℝ) - (a : ℝ)) ≤ 0)]
      rw [hfs, circleDist_zero_mid h hh]
      constructor <;> intro hs
      · linarith
      · rcases hs with ⟨-, hs⟩
        linarith
    · have hse' : (s : ℝ) < (a : ℝ) + h := lt_of_not_ge hse
      have hfs : singleJumpPath a h s = h - ((s : ℝ) - (a : ℝ)) := by
        simp [singleJumpPath, has.le, max_eq_left (by linarith :
          0 ≤ h - ((s : ℝ) - (a : ℝ)))]
      rw [hfs, loopCircleDist]
      have hval : h - ((s : ℝ) - (a : ℝ)) - h / 2 =
          (a : ℝ) + h / 2 - (s : ℝ) := by ring
      rw [hval]
      have habs : |(a : ℝ) + h / 2 - (s : ℝ)| ≤ h / 2 := by
        rw [abs_le]
        constructor <;> change (s : ℝ) > (a : ℝ) at has <;> linarith
      rw [min_eq_left (by linarith : |(a : ℝ) + h / 2 - (s : ℝ)| ≤
        h - |(a : ℝ) + h / 2 - (s : ℝ)|), abs_lt]
      constructor <;> intro hs
      · exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      · exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

private theorem singleJumpPath_ancestorCoord (a : unitInterval) (h : ℝ) (ha : 0 < (a : ℝ))
    (hh : 0 < h) (hend : (a : ℝ) + h ≤ 1) (t : unitInterval) (hat : a ≤ t) :
    excursionAncestorCoord (singleJumpPath a h) a t = singleJumpPath a h t := by
  have hf := singleJumpPath_valid a h ha hh hend
  have hinf : excursionInf (singleJumpPath a h) a t = singleJumpPath a h t := by
    apply le_antisymm
    · exact excursionInf_le_aux _ hf ⟨hat, le_rfl⟩
    · apply le_excursionInf_aux _ hat
      intro u hu
      simp only [singleJumpPath, DFunLike.coe, ite_eq_left hat, ite_eq_left hu.1]
      exact max_le_max (by linarith [show (u : ℝ) ≤ (t : ℝ) from hu.2]) le_rfl
  rw [excursionAncestorCoord, hinf, singleJumpPath_leftLim_zero a h ha le_rfl, sub_zero]

private theorem singleJumpPath_jump (a : unitInterval) (h : ℝ) (ha : 0 < (a : ℝ))
    (hh : 0 < h) : excursionJump (singleJumpPath a h) a = h := by
  rw [excursionJump, singleJumpPath_leftLim_zero a h ha le_rfl]
  simp [singleJumpPath, hh.le]

private theorem singleJump_mid_openBall_mass (a : unitInterval) (h : ℝ) (ha : 0 < (a : ℝ))
    (hh : 0 < h) (hend : (a : ℝ) + h ≤ 1) (r : ℝ) (hr : 0 < r) (hrh : r ≤ h / 2) :
    let e := singleJumpExcursion a h ha hh hend
    let tm := jumpMid a h ha hh hend
    (looptreeMass e : Measure (CodedLooptree e))
      (Metric.ball (looptreeProjection e tm) r) = ENNReal.ofReal (2 * r) := by
  dsimp only
  let e := singleJumpExcursion a h ha hh hend
  let tm := jumpMid a h ha hh hend
  rw [show (looptreeMass e : Measure (CodedLooptree e))
      (Metric.ball (looptreeProjection e tm) r) =
      volume {s | excursionLoopDist (singleJumpPath a h) s tm < r} from
        looptreeMass_ball e tm r]
  rw [singleJump_midBall_time_set a h ha hh hend r hr hrh, unitInterval.volume_Ioo]
  congr 1
  ring

private theorem singleJump_zero_openBall_mass (a : unitInterval) (h : ℝ) (ha : 0 < (a : ℝ))
    (hh : 0 < h) (hend : (a : ℝ) + h ≤ 1) (r : ℝ) (hr : 0 < r) (hrh : r ≤ h / 2) :
    let e := singleJumpExcursion a h ha hh hend
    (looptreeMass e : Measure (CodedLooptree e))
      (Metric.ball (looptreeProjection e 0) r) = ENNReal.ofReal (1 - h + 2 * r) := by
  dsimp only
  let e := singleJumpExcursion a h ha hh hend
  let u : unitInterval := ⟨(a : ℝ) + r, by constructor <;> linarith [a.2.1]⟩
  let v : unitInterval := ⟨(a : ℝ) + h - r, by constructor <;> linarith [a.2.1]⟩
  rw [show (looptreeMass e : Measure (CodedLooptree e))
      (Metric.ball (looptreeProjection e 0) r) =
      volume {s | excursionLoopDist (singleJumpPath a h) s 0 < r} from
        looptreeMass_ball e 0 r]
  rw [singleJump_zeroBall_time_set a h ha hh hend r hr hrh]
  have huv : u ≤ v := by
    change (a : ℝ) + r ≤ (a : ℝ) + h - r
    linarith
  have hd : Disjoint (Iio u) (Ioi v) := by
    rw [Set.disjoint_left]
    intro s hsu hsv
    exact (not_lt_of_ge huv) (hsv.trans hsu)
  rw [measure_union hd measurableSet_Ioi, unitInterval.volume_Iio,
    unitInterval.volume_Ioi, ← ENNReal.ofReal_add (by dsimp [u]; positivity) (by
      dsimp [v]
      linarith)]
  congr 1
  dsimp [u, v]
  ring

private theorem singleJump_mid_dyadic (a : unitInterval) (h : ℝ) (ha : 0 < (a : ℝ))
    (hh : 0 < h) (hend : (a : ℝ) + h ≤ 1) :
    let e := singleJumpExcursion a h ha hh hend
    let tm := jumpMid a h ha hh hend
    ∀ᶠ k : ℕ in atTop,
      (looptreeMass e : Measure (CodedLooptree e))
        (Metric.ball (looptreeProjection e tm) (((2 : ℝ)⁻¹ ^ k) ^ (1 : ℝ))) ≤
          ENNReal.ofReal (2 * ((2 : ℝ)⁻¹ ^ k) ^ (1 : ℝ)) := by
  dsimp only
  have hlim : Tendsto (fun k : ℕ => (2 : ℝ)⁻¹ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  filter_upwards [hlim.eventually (gt_mem_nhds (half_pos hh))] with k hk
  have hk0 : 0 < (2 : ℝ)⁻¹ ^ k := by positivity
  simpa only [Real.rpow_one] using
    (singleJump_mid_openBall_mass a h ha hh hend _ hk0 hk.le).le

example (a : unitInterval) (h : ℝ) (ha : 0 < (a : ℝ))
    (hh : 0 < h) (hend : (a : ℝ) + h ≤ 1) :
    min (excursionAncestorCoord (singleJumpPath a h) a (jumpMid a h ha hh hend))
      (excursionJump (singleJumpPath a h) a -
        excursionAncestorCoord (singleJumpPath a h) a (jumpMid a h ha hh hend)) =
      excursionLoopDist (singleJumpPath a h) 0 (jumpMid a h ha hh hend) := by
  let tm := jumpMid a h ha hh hend
  have hat : a ≤ tm := by
    change (a : ℝ) ≤ (a : ℝ) + h / 2
    linarith
  have hanc : excursionAncestor (singleJumpPath a h) a tm := by
    refine ⟨hat, ?_⟩
    rw [singleJumpPath_leftLim_zero a h ha le_rfl]
    have hcoord := singleJumpPath_ancestorCoord a h ha hh hend tm hat
    dsimp only [excursionAncestorCoord] at hcoord
    rw [singleJumpPath_leftLim_zero a h ha le_rfl] at hcoord
    linarith [singleJumpPath_valid a h ha hh hend |>.2.2.1 tm]
  have hbound := min_le_excursionLoopDist_of_strictAncestor (singleJumpPath a h)
    (singleJumpPath_valid a h ha hh hend)
    (excursionAncestor_zero _ (singleJumpPath_valid a h ha hh hend) a)
    (by intro heq; have hv := congrArg Subtype.val heq; change (0 : ℝ) = a at hv; linarith) hanc
  have hcoord := singleJumpPath_ancestorCoord a h ha hh hend tm hat
  have hjump := singleJumpPath_jump a h ha hh
  have hmid := singleJumpPath_at_mid a h ha hh hend
  have hmin : min (excursionAncestorCoord (singleJumpPath a h) a tm)
      (excursionJump (singleJumpPath a h) a -
        excursionAncestorCoord (singleJumpPath a h) a tm) = h / 2 := by
    rw [hcoord, hjump, hmid]
    exact min_eq_left (by linarith)
  have hdist : excursionLoopDist (singleJumpPath a h) 0 tm = h / 2 := by
    rw [singleJumpPath_dist a h ha hh hend, singleJumpPath_at_zero a h ha, hmid,
      circleDist_zero_mid h hh]
  change min (excursionAncestorCoord (singleJumpPath a h) a tm)
    (excursionJump (singleJumpPath a h) a - excursionAncestorCoord (singleJumpPath a h) a tm) =
      excursionLoopDist (singleJumpPath a h) 0 tm
  apply le_antisymm
  · simpa only [hmin, hdist] using hbound
  · simp only [hmin, hdist]
    exact le_rfl

example :
    volume {s : unitInterval | (s : ℝ) ∈
      Icc (((1 : unitInterval) : ℝ) - 1 / 2) (((1 : unitInterval) : ℝ) + 1)} ≤
        ENNReal.ofReal (1 / 2 + 1) := volume_timeWindow_le 1 (1 / 2) 1

example :
    volume {s : unitInterval | (s : ℝ) ∈
      Icc (((1 : unitInterval) : ℝ) - (-1 / 4)) (((1 : unitInterval) : ℝ) + (-1 / 4))} ≤
        ENNReal.ofReal (-1 / 4 + -1 / 4) := volume_timeWindow_le 1 (-1 / 4) (-1 / 4)

example (f : D 1 ℝ) (hf : IsLoopExcursion f) (u : unitInterval) {right c : ℝ}
    (hright : 0 ≤ right) (t : unitInterval) (ht : (t : ℝ) = min 1 ((u : ℝ) + right)) :
    (∃ v : unitInterval, u ≤ v ∧ (v : ℝ) ≤ (u : ℝ) + right ∧ f v < c) ↔
      excursionInf f u t < c := by
  have hut : u ≤ t := by
    change (u : ℝ) ≤ (t : ℝ)
    rw [ht]
    exact le_min u.2.2 (by linarith)
  rw [excursionInf_lt_iff f hf hut]
  constructor
  · rintro ⟨v, huv, hv, hfv⟩
    refine ⟨v, huv, ?_, hfv⟩
    change (v : ℝ) ≤ (t : ℝ)
    rw [ht]
    exact le_min v.2.2 hv
  · rintro ⟨v, huv, hvt, hfv⟩
    refine ⟨v, huv, ?_, hfv⟩
    have hle : (v : ℝ) ≤ (t : ℝ) := hvt
    rw [ht] at hle
    exact hle.trans (min_le_right _ _)

example (a : unitInterval) (h : ℝ) (ha : 0 < (a : ℝ))
    (hh : 0 < h) (hend : (a : ℝ) + h ≤ 1) :
    let e := singleJumpExcursion a h ha hh hend
    let tm := jumpMid a h ha hh hend
    (∀ᶠ k : ℕ in atTop,
      (looptreeMass e : Measure (CodedLooptree e))
        (Metric.ball (looptreeProjection e tm) (((2 : ℝ)⁻¹ ^ k) ^ (1 : ℝ))) ≤
          ENNReal.ofReal (2 * ((2 : ℝ)⁻¹ ^ k) ^ (1 : ℝ))) ∧
    ¬ ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r → r ≤ ε →
      (looptreeMass e : Measure (CodedLooptree e))
        (Metric.closedBall (looptreeProjection e tm) r) ≤ ENNReal.ofReal r ^ (1 : ℝ) := by
  dsimp only
  refine ⟨singleJump_mid_dyadic a h ha hh hend, ?_⟩
  rintro ⟨ε, hε, hbound⟩
  let r := min ε (h / 2) / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hrε : r ≤ ε := by dsimp [r]; linarith [min_le_left ε (h / 2)]
  have hrh : r ≤ h / 2 := by dsimp [r]; linarith [min_le_right ε (h / 2)]
  have hmass := singleJump_mid_openBall_mass a h ha hh hend r hr hrh
  have hle := (measure_mono Metric.ball_subset_closedBall).trans
    (hbound r hr hrε)
  rw [hmass] at hle
  have hlt : ENNReal.ofReal r ^ (1 : ℝ) < ENNReal.ofReal (2 * r) := by
    rw [ENNReal.ofReal_rpow_of_pos hr, ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 2 * r),
      Real.rpow_one]
    linarith
  exact (not_le_of_gt hlt) hle

example (a : unitInterval) (h : ℝ) (ha : 0 < (a : ℝ))
    (hh : 0 < h) (hend : (a : ℝ) + h ≤ 1) :
    let e := singleJumpExcursion a h ha hh hend
    let tm := jumpMid a h ha hh hend
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r → r ≤ ε →
      (looptreeMass e : Measure (CodedLooptree e))
        (Metric.closedBall (looptreeProjection e tm) r) ≤ ENNReal.ofReal r ^ (1 / 2 : ℝ) := by
  dsimp only
  exact exists_closedBall_le_of_eventually_dyadic_ball_le _ _ (a := 1) (b := 1) (C := 2)
    (d := 1 / 2) zero_lt_one (by norm_num) (singleJump_mid_dyadic a h ha hh hend)

example : looptreeMassGoodSet zeroExcursion 0 = Set.univ := by
  ext x
  simp only [looptreeMassGoodSet, mem_ofPred_eq, mem_univ, iff_true]
  refine ⟨1, zero_lt_one, fun r _hr _hr1 => ?_⟩
  calc
    (looptreeMass zeroExcursion : Measure (CodedLooptree zeroExcursion))
        (Metric.closedBall x r) ≤
        (looptreeMass zeroExcursion : Measure (CodedLooptree zeroExcursion)) Set.univ :=
      measure_mono (subset_univ _)
    _ = 1 := measure_univ
    _ = ENNReal.ofReal r ^ ((0 : ℝ≥0) : ℝ) := by simp

example {d : ℝ≥0} (hd : 0 < d) : looptreeMassGoodSet zeroExcursion d = ∅ := by
  ext x
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨ε, hε, hbound⟩
  obtain ⟨u, rfl⟩ := looptreeProjection_surjective zeroExcursion x
  let r := min ε 1 / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hrε : r ≤ ε := by dsimp [r]; linarith [min_le_left ε 1]
  have hr1 : r < 1 := by dsimp [r]; linarith [min_le_right ε 1]
  have hset : {s | excursionLoopDist zeroExcursion.1 s u ≤ r} = Set.univ := by
    ext s
    change excursionLoopDist zeroPath s u ≤ r ↔ s ∈ Set.univ
    simp [zeroPath_dist, hr.le]
  have hmass : (looptreeMass zeroExcursion : Measure (CodedLooptree zeroExcursion))
      (Metric.closedBall (looptreeProjection zeroExcursion u) r) = 1 := by
    rw [looptreeMass_closedBall, hset, measure_univ]
  have hlt : ENNReal.ofReal r ^ (d : ℝ) < 1 := by
    rw [ENNReal.ofReal_rpow_of_pos hr]
    exact ENNReal.ofReal_lt_one.mpr (Real.rpow_lt_one hr.le hr1 hd)
  have hb := hbound r hr hrε
  rw [hmass] at hb
  exact (not_le_of_gt hlt) hb

example (a : unitInterval) (h : ℝ) (ha : 0 < (a : ℝ))
    (hh : 0 < h) (hend : (a : ℝ) + h ≤ 1) {d : ℝ≥0} (hd : 0 < d) :
    looptreeProjection (singleJumpExcursion a h ha hh hend) 0 ∉
      looptreeMassGoodSet (singleJumpExcursion a h ha hh hend) d := by
  rintro ⟨ε, hε, hbound⟩
  have h1h : 0 < 1 - h := by linarith
  have hc : ContinuousAt (fun r : ℝ => r ^ (d : ℝ)) 0 :=
    Real.continuousAt_rpow_const 0 _ (Or.inr hd.le)
  have hmem : (fun r : ℝ => r ^ (d : ℝ)) ⁻¹' Iio (1 - h) ∈ 𝓝 0 :=
    hc (Iio_mem_nhds (by simpa [Real.zero_rpow (show (d : ℝ) ≠ 0 by positivity)] using h1h))
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 hmem
  let R := min (min ε (h / 2)) δ
  let r := R / 2
  have hR : 0 < R := by dsimp [R]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hrε : r ≤ ε := by
    dsimp [r, R]
    linarith [min_le_left (min ε (h / 2)) δ, min_le_left ε (h / 2)]
  have hrh : r ≤ h / 2 := by
    dsimp [r, R]
    linarith [min_le_left (min ε (h / 2)) δ, min_le_right ε (h / 2)]
  have hrδ : dist r 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr]
    dsimp [r]
    exact (half_lt_self hR).trans_le (min_le_right _ _)
  have hrs : r ^ (d : ℝ) < 1 - h := hsub hrδ
  have hmass := singleJump_zero_openBall_mass a h ha hh hend r hr hrh
  have hle := (measure_mono Metric.ball_subset_closedBall).trans (hbound r hr hrε)
  rw [hmass] at hle
  have hlt : ENNReal.ofReal r ^ (d : ℝ) < ENNReal.ofReal (1 - h + 2 * r) := by
    rw [ENNReal.ofReal_rpow_of_pos hr,
      ENNReal.ofReal_lt_ofReal_iff (show 0 < 1 - h + 2 * r by positivity)]
    linarith
  exact (not_le_of_gt hlt) hle

example (a : unitInterval) (h : ℝ) (ha : 0 < (a : ℝ))
    (hh : 0 < h) (hend : (a : ℝ) + h ≤ 1) :
    looptreeProjection (singleJumpExcursion a h ha hh hend) (jumpMid a h ha hh hend) ∈
      looptreeMassGoodSet (singleJumpExcursion a h ha hh hend) (1 / 2) := by
  exact exists_closedBall_le_of_eventually_dyadic_ball_le _ _ (a := 1) (b := 1) (C := 2)
    (d := 1 / 2) zero_lt_one (by norm_num) (singleJump_mid_dyadic a h ha hh hend)

example (e : LoopExcursion) {a b C : ℝ} {d : ℝ≥0}
    (ha : 0 < a) (hslack : (d : ℝ) * a < b)
    (h : ∀ᵐ u : unitInterval, ∀ᶠ k : ℕ in atTop,
      looptreeBallMass e.1 u (((2 : ℝ)⁻¹ ^ k) ^ a) ≤
        ENNReal.ofReal (C * ((2 : ℝ)⁻¹ ^ k) ^ b)) :
    ∀ᵐ x ∂(looptreeMass e : Measure (CodedLooptree e)), x ∈ looptreeMassGoodSet e d := by
  apply ae_looptreeMass_of_ae_volume e _ (measurableSet_looptreeMassGoodSet e d)
  filter_upwards [h] with u hu
  exact exists_closedBall_le_of_eventually_dyadic_ball_le e (looptreeProjection e u) ha hslack
    (hu.mono fun _ hk => by simpa only [← looptreeMass_ball_eq_looptreeBallMass] using hk)

private def rampT : unitInterval := ⟨1 / 4, by norm_num⟩

private def rampU : unitInterval := ⟨3 / 8, by norm_num⟩

private def rampV : unitInterval := ⟨5 / 8, by norm_num⟩

private def rampFun (t : unitInterval) : ℝ :=
  if rampT ≤ t then max (3 / 4 - (t : ℝ)) 0 else (t : ℝ)

private theorem rampFun_continuousAt_after {x : unitInterval} (hx : rampT < x) :
    ContinuousAt rampFun x := by
  apply ContinuousAt.congr_of_eventuallyEq (by fun_prop : ContinuousAt
    (fun t : unitInterval => max (3 / 4 - (t : ℝ)) 0) x)
  filter_upwards [Ioi_mem_nhds hx] with t ht
  exact ite_eq_left ht.le

private theorem rampFun_continuousAt_before {x : unitInterval} (hx : x < rampT) :
    ContinuousAt rampFun x := by
  apply ContinuousAt.congr_of_eventuallyEq (by fun_prop : ContinuousAt
    (fun t : unitInterval => (t : ℝ)) x)
  filter_upwards [Iio_mem_nhds hx] with t ht
  exact ite_eq_right (not_le_of_gt ht)

private theorem rampFun_tendsto_left_jump : Tendsto rampFun (𝓝[<] rampT) (𝓝 (1 / 4 : ℝ)) := by
  have hlim : Tendsto (fun t : unitInterval => (t : ℝ)) (𝓝[<] rampT) (𝓝 (1 / 4 : ℝ)) := by
    simpa [rampT] using continuous_subtype_val.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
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

private theorem rampPath_leftLim_jump : Function.leftLim rampPath rampT = 1 / 4 := by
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
    · simp [rampFun, ht, t.2.1]
  · intro t
    rcases lt_trichotomy t rampT with ht | rfl | ht
    · change Function.leftLim rampFun t ≤ rampFun t
      rw [(rampFun_continuousAt_before ht).continuousWithinAt.leftLim_eq]
    · rw [rampPath_leftLim_jump]
      norm_num [rampPath, rampFun, rampT]
    · change Function.leftLim rampFun t ≤ rampFun t
      rw [(rampFun_continuousAt_after ht).continuousWithinAt.leftLim_eq]

private def rampExcursion : LoopExcursion := ⟨rampPath, rampPath_valid⟩

private theorem rampPath_coord : excursionAncestorCoord rampPath rampT rampU = 1 / 8 := by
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

private theorem rampPath_jump : excursionJump rampPath rampT = 1 / 4 := by
  rw [excursionJump, rampPath_leftLim_jump]
  norm_num [rampPath, rampFun, rampT]

private theorem rampPath_barrier :
    IsLooptreeJumpBarrier rampPath rampU rampT (1 / 4) (1 / 4) (1 / 16) := by
  refine ⟨by norm_num [rampT, rampU], by norm_num [rampT, rampU], ?_, ?_, ?_⟩
  · rw [rampPath_coord]
    norm_num
  · rw [rampPath_jump, rampPath_coord]
    norm_num
  · refine ⟨rampV, by norm_num [rampU, rampV], by norm_num [rampU, rampV], ?_⟩
    rw [rampPath_leftLim_jump]
    norm_num [rampPath, rampFun, rampT, rampV]

example : IsLooptreeJumpBarrier rampPath rampU rampT (1 / 4) (1 / 4) (1 / 16) :=
  rampPath_barrier

example :
    (looptreeMass rampExcursion : Measure (CodedLooptree rampExcursion))
      (Metric.closedBall (looptreeProjection rampExcursion rampU) (1 / 16)) ≤
        ENNReal.ofReal (1 / 2) := by
  have hB : IsLooptreeJumpBarrier rampExcursion.1 rampU rampT (1 / 4) (1 / 4) (1 / 16) :=
    rampPath_barrier
  convert hB.looptreeMass_closedBall_le using 1; norm_num

private def jumpShift (a : unitInterval) (h : ℝ) (_ha : 0 < (a : ℝ))
    (hh : 0 < h) (hend : (a : ℝ) + h ≤ 1) (ρ : ℝ) (hρ : 0 ≤ ρ) (hρh : ρ ≤ h / 2) :
    unitInterval :=
  ⟨(a : ℝ) + h / 2 + ρ, ⟨by linarith [a.2.1], by linarith⟩⟩

private theorem singleJumpPath_at_shift (a : unitInterval) (h : ℝ) (ha : 0 < (a : ℝ))
    (hh : 0 < h) (hend : (a : ℝ) + h ≤ 1) (ρ : ℝ) (hρ : 0 ≤ ρ) (hρh : ρ ≤ h / 2) :
    singleJumpPath a h (jumpShift a h ha hh hend ρ hρ hρh) = h / 2 - ρ := by
  rw [show singleJumpPath a h (jumpShift a h ha hh hend ρ hρ hρh) =
    max (h - (((jumpShift a h ha hh hend ρ hρ hρh : unitInterval) : ℝ) - (a : ℝ))) 0 from
      ite_eq_left (by change (a : ℝ) ≤ (a : ℝ) + h / 2 + ρ; linarith)]
  change max (h - (((a : ℝ) + h / 2 + ρ) - (a : ℝ))) 0 = h / 2 - ρ
  rw [show h - (((a : ℝ) + h / 2 + ρ) - (a : ℝ)) = h / 2 - ρ by ring,
    max_eq_left (by linarith)]

example (a : unitInterval) (h : ℝ) (ha : 0 < (a : ℝ))
    (hh : 0 < h) (hend : (a : ℝ) + h ≤ 1) (ρ : ℝ) (hρ : 0 < ρ) (hρh : ρ < h / 2) :
    let u := jumpMid a h ha hh hend
    ∃ s : unitInterval,
      (u : ℝ) - h < a ∧ a < u ∧
      ρ < excursionAncestorCoord (singleJumpPath a h) a u ∧
      ρ < excursionJump (singleJumpPath a h) a - excursionAncestorCoord (singleJumpPath a h) a u ∧
      ¬ (∃ v : unitInterval, u ≤ v ∧ (v : ℝ) ≤ (u : ℝ) + 0 ∧
        singleJumpPath a h v < Function.leftLim (singleJumpPath a h) a) ∧
      excursionLoopDist (singleJumpPath a h) s u ≤ ρ ∧
      (s : ℝ) ∉ Icc ((u : ℝ) - h) ((u : ℝ) + 0) := by
  dsimp only
  let u := jumpMid a h ha hh hend
  let s := jumpShift a h ha hh hend ρ hρ.le hρh.le
  have hau : a ≤ u := by change (a : ℝ) ≤ (a : ℝ) + h / 2; linarith
  have hcoord := singleJumpPath_ancestorCoord a h ha hh hend u hau
  have hmid := singleJumpPath_at_mid a h ha hh hend
  have hshift := singleJumpPath_at_shift a h ha hh hend ρ hρ.le hρh.le
  refine ⟨s, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (a : ℝ) + h / 2 - h < a
    linarith
  · change (a : ℝ) < (a : ℝ) + h / 2
    linarith
  · rw [hcoord, hmid]
    exact hρh
  · rw [hcoord, singleJumpPath_jump a h ha hh, hmid]
    linarith
  · rintro ⟨v, huv, hv, hlt⟩
    rw [singleJumpPath_leftLim_zero a h ha le_rfl] at hlt
    exact (not_lt_of_ge (singleJumpPath_valid a h ha hh hend |>.2.2.1 v)) hlt
  · change excursionLoopDist (singleJumpPath a h) s u ≤ ρ
    have hdist : excursionLoopDist (singleJumpPath a h) s u = ρ := by
      rw [singleJumpPath_dist a h ha hh hend, hshift, hmid, loopCircleDist]
      have habs : |(h / 2 - ρ) - h / 2| = ρ := by
        rw [show (h / 2 - ρ) - h / 2 = -ρ by ring, abs_neg, abs_of_pos hρ]
      rw [habs, min_eq_left (by linarith)]
    exact hdist.le
  · change (s : ℝ) ∉ Icc ((u : ℝ) - h) ((u : ℝ) + 0)
    simp only [mem_Icc, not_and_or, not_le]
    exact Or.inr (by dsimp [s, u, jumpShift, jumpMid]; linarith)

end BGW.Looptrees.MassBoundsExamples

namespace BGW.Looptrees

#check excursionLoopTerm_le_excursionLoopDist
#check min_le_excursionLoopDist_of_not_ancestor
#check min_le_excursionLoopDist_of_strictAncestor
#check excursionInf_lt_iff
#check IsLooptreeJumpBarrier
#check IsLooptreeJumpBarrier.ancestor_center
#check IsLooptreeJumpBarrier.not_excursionAncestor
#check IsLooptreeJumpBarrier.lt_excursionLoopDist
#check IsLooptreeJumpBarrier.closedBall_time_subset
#check IsLooptreeJumpBarrier.preimage_closedBall_subset
#check volume_timeWindow_le
#check IsLooptreeJumpBarrier.looptreeClosedBallMass_le
#check IsLooptreeJumpBarrier.looptreeMass_closedBall_le
#check IsLooptreeJumpBarrier.looptreeMass_closedBall_le_rpow
#check exists_massBound_slack
#check exists_closedBall_le_of_eventually_dyadic_ball_le
#check looptreeMassGoodSet
#check measurableSet_looptreeMassGoodSet
#check ae_mem_looptreeMassGoodSet_of_ae_dyadic
#check ae_mem_looptreeMassGoodSet_of_ae_jumpBarrier

end BGW.Looptrees
