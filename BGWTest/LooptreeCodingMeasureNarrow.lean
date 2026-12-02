/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Looptrees.CodingMeasure

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! Narrow executable checks for the looptree coding-measure interface. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Classical
open BGW.Skorokhod

namespace BGW.Looptrees.CodingMeasureExamples

/-- The zero càdlàg path. -/
def zeroPath : D 1 ℝ := ⟨fun _ => 0, by exact IsCadlag.const⟩

/-- The zero path is a loop excursion. -/
theorem zeroPath_valid : IsLoopExcursion zeroPath := by
  refine ⟨rfl, rfl, fun _ => le_rfl, fun t => ?_⟩
  have hleft : Function.leftLim zeroPath t = zeroPath t :=
    continuous_const.continuousAt.continuousWithinAt.leftLim_eq
  rw [hleft]

/-- The bundled zero excursion. -/
def zeroExcursion : LoopExcursion := ⟨zeroPath, zeroPath_valid⟩

/-- The coding distance of the zero path vanishes. -/
theorem zeroPath_dist (s t : unitInterval) : excursionLoopDist zeroPath s t = 0 := by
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

/-- One jump of height `h` at `a`, followed by slope minus one and then zero. -/
def singleJumpPath (a : unitInterval) (h : ℝ) : D 1 ℝ :=
  ⟨fun t => if a ≤ t then max (h - ((t : ℝ) - (a : ℝ))) 0 else 0, by
    have hcont {x : unitInterval} (hx : a < x) : ContinuousAt
        (fun t : unitInterval => if a ≤ t then max (h - ((t : ℝ) - (a : ℝ))) 0 else 0) x := by
      apply ContinuousAt.congr_of_eventuallyEq (by fun_prop : ContinuousAt
        (fun t : unitInterval => max (h - ((t : ℝ) - (a : ℝ))) 0) x)
      filter_upwards [Ioi_mem_nhds hx] with t ht
      exact ite_eq_left ht.le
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

/-- Explicit admissibility assumptions for the single-jump test path
([CurienKortchemski2014], l. 332). -/
theorem singleJumpPath_valid (a : unitInterval) (h : ℝ) (ha : 0 < (a : ℝ))
    (hh : 0 < h) (hend : (a : ℝ) + h ≤ 1) : IsLoopExcursion (singleJumpPath a h) := by
  by_cases hh0 : h = 0
  · exact (hh.ne' hh0).elim
  have hcont {x : unitInterval} (hx : a < x) : ContinuousAt
      (fun t : unitInterval => singleJumpPath a h t) x := by
    apply ContinuousAt.congr_of_eventuallyEq (by fun_prop : ContinuousAt
      (fun t : unitInterval => max (h - ((t : ℝ) - (a : ℝ))) 0) x)
    filter_upwards [Ioi_mem_nhds hx] with t ht
    change (if a ≤ t then max (h - ((t : ℝ) - (a : ℝ))) 0 else 0) =
      max (h - ((t : ℝ) - (a : ℝ))) 0
    exact ite_eq_left ht.le
  have hleft_zero {x : unitInterval} (hx : x ≤ a) :
      Function.leftLim (singleJumpPath a h) x = 0 := by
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
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ite_eq_right (fun ha0 => (not_le_of_gt ha) ha0)
  · calc
      singleJumpPath a h 1 = max (h - (1 - (a : ℝ))) 0 := ite_eq_left a.2.2
      _ = 0 := max_eq_right (by linarith [hh, hend])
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
def singleJumpExcursion (a : unitInterval) (h : ℝ) (ha : 0 < (a : ℝ))
    (hh : 0 < h) (hend : (a : ℝ) + h ≤ 1) : LoopExcursion :=
  ⟨singleJumpPath a h, singleJumpPath_valid a h ha hh hend⟩

/-- The coding distance of the one-jump path is circle distance. -/
theorem singleJumpPath_dist (a : unitInterval) (h : ℝ) (ha : 0 < (a : ℝ))
    (hh : 0 < h) (hend : (a : ℝ) + h ≤ 1) (s t : unitInterval) :
    excursionLoopDist (singleJumpPath a h) s t =
      loopCircleDist h (singleJumpPath a h s) (singleJumpPath a h t) := by
  let f := singleJumpPath a h
  have hf : IsLoopExcursion f := singleJumpPath_valid a h ha hh hend
  have hfa : f a = h := by
    rw [show f a = max (h - ((a : ℝ) - (a : ℝ))) 0 from ite_eq_left le_rfl]
    simpa using (max_eq_left hh.le : max h 0 = h)
  have hcont {x : unitInterval} (hx : a < x) : ContinuousAt (fun t => f t) x := by
    apply ContinuousAt.congr_of_eventuallyEq (by fun_prop : ContinuousAt
      (fun t : unitInterval => max (h - ((t : ℝ) - (a : ℝ))) 0) x)
    filter_upwards [Ioi_mem_nhds hx] with t ht
    change (if a ≤ t then max (h - ((t : ℝ) - (a : ℝ))) 0 else 0) =
      max (h - ((t : ℝ) - (a : ℝ))) 0
    exact ite_eq_left ht.le
  have hleft_zero {x : unitInterval} (hx : x ≤ a) : Function.leftLim f x = 0 := by
    by_cases hx0 : x = 0
    · subst x
      rw [leftLim_zero_aux, show f 0 = 0 from ite_eq_right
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
def jumpEnd (a : unitInterval) (h : ℝ) (ha : 0 < (a : ℝ))
    (hh : 0 < h) (hend : (a : ℝ) + h ≤ 1) : unitInterval :=
  ⟨(a : ℝ) + h, ⟨by linarith [a.2.1], hend⟩⟩

/-- The midpoint of the nonzero arc of the one-jump path. -/
def jumpMid (a : unitInterval) (h : ℝ) (ha : 0 < (a : ℝ))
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
theorem singleJump_zeroDist_iff (a : unitInterval) (h : ℝ) (ha : 0 < (a : ℝ))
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
theorem singleJump_zeroBall_time_set (a : unitInterval) (h : ℝ) (ha : 0 < (a : ℝ))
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
theorem singleJump_midBall_time_set (a : unitInterval) (h : ℝ) (ha : 0 < (a : ℝ))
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

/-- Only the midpoint has zero coding distance to the antipode. -/
theorem singleJump_midDist_eq_zero_iff (a : unitInterval) (h : ℝ) (ha : 0 < (a : ℝ))
    (hh : 0 < h) (hend : (a : ℝ) + h ≤ 1) (s : unitInterval) :
    excursionLoopDist (singleJumpPath a h) s (jumpMid a h ha hh hend) = 0 ↔
      s = jumpMid a h ha hh hend := by
  rw [singleJumpPath_dist a h ha hh hend, singleJumpPath_at_mid a h ha hh hend]
  rcases lt_trichotomy s a with hsa | hsa | has
  · have hfs : singleJumpPath a h s = 0 := by
      simp [singleJumpPath, not_le_of_gt hsa]
    rw [hfs, circleDist_zero_mid h hh]
    constructor
    · intro hs
      linarith
    · intro hs
      have hsval := congrArg Subtype.val hs
      change (s : ℝ) = (a : ℝ) + h / 2 at hsval
      change (s : ℝ) < (a : ℝ) at hsa
      linarith
  · subst s
    have hfa : singleJumpPath a h a = h := by simp [singleJumpPath, hh.le]
    rw [hfa, circleDist_jump_mid h hh]
    constructor
    · intro hs
      linarith
    · intro hs
      have hmid : (jumpMid a h ha hh hend : ℝ) ≠ (a : ℝ) := by
        change (a : ℝ) + h / 2 ≠ (a : ℝ)
        linarith
      exact False.elim (hmid (congrArg Subtype.val hs).symm)
  · by_cases hse : jumpEnd a h ha hh hend ≤ s
    · have hse' : (a : ℝ) + h ≤ (s : ℝ) := hse
      have hfs : singleJumpPath a h s = 0 := by
        simp [singleJumpPath, has.le, max_eq_right (by linarith :
          h - ((s : ℝ) - (a : ℝ)) ≤ 0)]
      rw [hfs, circleDist_zero_mid h hh]
      constructor
      · intro hs
        linarith
      · intro hs
        have hval := congrArg Subtype.val hs
        change (s : ℝ) = (a : ℝ) + h / 2 at hval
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
        h - |(a : ℝ) + h / 2 - (s : ℝ)|), abs_eq_zero]
      constructor <;> intro hs
      · apply Subtype.ext
        change (s : ℝ) = (a : ℝ) + h / 2
        linarith
      · have hval := congrArg Subtype.val hs
        change (s : ℝ) = (a : ℝ) + h / 2 at hval
        linarith

/-- The zero-excursion coding measure is a Dirac mass. -/
example :
    (looptreeMass zeroExcursion : Measure (CodedLooptree zeroExcursion)) =
      Measure.dirac (looptreeProjection zeroExcursion 0) := by
  rw [coe_looptreeMass]
  have hp : looptreeProjection zeroExcursion =
      fun _ => looptreeProjection zeroExcursion 0 := by
    funext t
    apply eq_of_dist_eq_zero
    rw [dist_looptreeProjection]
    exact zeroPath_dist t 0
  rw [hp, Measure.map_const, measure_univ, one_smul]

/-- The zero excursion checks all positive, zero, and negative radius conventions. -/
example : (∀ r : ℝ, 0 < r →
      (looptreeMass zeroExcursion : Measure (CodedLooptree zeroExcursion))
        (Metric.ball (looptreeProjection zeroExcursion 0) r) = 1 ∧
      (looptreeMass zeroExcursion : Measure (CodedLooptree zeroExcursion))
        (Metric.closedBall (looptreeProjection zeroExcursion 0) r) = 1) ∧
    (looptreeMass zeroExcursion : Measure (CodedLooptree zeroExcursion))
      (Metric.ball (looptreeProjection zeroExcursion 0) 0) = 0 ∧
    (looptreeMass zeroExcursion : Measure (CodedLooptree zeroExcursion))
      (Metric.closedBall (looptreeProjection zeroExcursion 0) 0) = 1 ∧
    ∀ r : ℝ, r < 0 →
      (looptreeMass zeroExcursion : Measure (CodedLooptree zeroExcursion))
        (Metric.ball (looptreeProjection zeroExcursion 0) r) = 0 ∧
      (looptreeMass zeroExcursion : Measure (CodedLooptree zeroExcursion))
        (Metric.closedBall (looptreeProjection zeroExcursion 0) r) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    have hopen : {s | excursionLoopDist zeroExcursion.1 s 0 < r} = Set.univ := by
      ext s
      change excursionLoopDist zeroPath s 0 < r ↔ s ∈ Set.univ
      simp [zeroPath_dist, hr]
    have hclosed : {s | excursionLoopDist zeroExcursion.1 s 0 ≤ r} = Set.univ := by
      ext s
      change excursionLoopDist zeroPath s 0 ≤ r ↔ s ∈ Set.univ
      simp [zeroPath_dist, hr.le]
    rw [looptreeMass_ball, looptreeMass_closedBall, hopen, hclosed, measure_univ]
    exact ⟨rfl, rfl⟩
  · rw [looptreeMass_ball]
    have hempty : {s | excursionLoopDist zeroExcursion.1 s 0 < (0 : ℝ)} = ∅ := by
      ext s
      change excursionLoopDist zeroPath s 0 < (0 : ℝ) ↔ s ∈ ∅
      simp [zeroPath_dist]
    rw [hempty, measure_empty]
  · rw [looptreeMass_closedBall]
    have huniv : {s | excursionLoopDist zeroExcursion.1 s 0 ≤ (0 : ℝ)} = Set.univ := by
      ext s
      change excursionLoopDist zeroPath s 0 ≤ (0 : ℝ) ↔ s ∈ Set.univ
      simp [zeroPath_dist]
    rw [huniv, measure_univ]
  · intro r hr
    have hopen : {s | excursionLoopDist zeroExcursion.1 s 0 < r} = ∅ := by
      ext s
      change excursionLoopDist zeroPath s 0 < r ↔ s ∈ ∅
      simp [zeroPath_dist, not_lt_of_ge hr.le]
    have hclosed : {s | excursionLoopDist zeroExcursion.1 s 0 ≤ r} = ∅ := by
      ext s
      change excursionLoopDist zeroPath s 0 ≤ r ↔ s ∈ ∅
      simp [zeroPath_dist, not_le_of_gt hr]
    rw [looptreeMass_ball, looptreeMass_closedBall, hopen, hclosed, measure_empty]
    exact ⟨rfl, rfl⟩

/-- The time-zero atom of the one-jump coding measure has mass `1 - h`. -/
example (a : unitInterval) (h : ℝ) (ha : 0 < (a : ℝ)) (hh : 0 < h)
    (hend : (a : ℝ) + h ≤ 1) :
    let e := singleJumpExcursion a h ha hh hend
    (looptreeMass e : Measure (CodedLooptree e)) {looptreeProjection e 0} =
      ENNReal.ofReal (1 - h) := by
  dsimp only
  let e := singleJumpExcursion a h ha hh hend
  have hset : looptreeProjection e ⁻¹' {looptreeProjection e 0} =
      Iic a ∪ Ici (jumpEnd a h ha hh hend) := by
    ext s
    change looptreeProjection e s = looptreeProjection e 0 ↔ _
    rw [← dist_eq_zero, dist_looptreeProjection]
    exact singleJump_zeroDist_iff a h ha hh hend s
  rw [looptreeMass_apply e (measurableSet_singleton _), hset]
  have hd : Disjoint (Iic a) (Ici (jumpEnd a h ha hh hend)) := by
    rw [Set.disjoint_left]
    intro s hsa hse
    have hsa' : (s : ℝ) ≤ (a : ℝ) := hsa
    have hse' : (a : ℝ) + h ≤ (s : ℝ) := hse
    linarith
  rw [measure_union hd measurableSet_Ici, unitInterval.volume_Iic,
    unitInterval.volume_Ici, ← ENNReal.ofReal_add a.2.1 (by
      change 0 ≤ 1 - ((a : ℝ) + h)
      linarith)]
  congr 1
  change (a : ℝ) + (1 - ((a : ℝ) + h)) = 1 - h
  ring

/-- The atom is at least `ofReal a`, and is therefore positive. -/
example (a : unitInterval) (h : ℝ) (ha : 0 < (a : ℝ)) (hh : 0 < h)
    (hend : (a : ℝ) + h ≤ 1) :
    let e := singleJumpExcursion a h ha hh hend
    ENNReal.ofReal a ≤ (looptreeMass e : Measure (CodedLooptree e))
      {looptreeProjection e 0} ∧
      0 < (looptreeMass e : Measure (CodedLooptree e)) {looptreeProjection e 0} := by
  dsimp only
  let e := singleJumpExcursion a h ha hh hend
  have hset : looptreeProjection e ⁻¹' {looptreeProjection e 0} =
      Iic a ∪ Ici (jumpEnd a h ha hh hend) := by
    ext s
    change looptreeProjection e s = looptreeProjection e 0 ↔ _
    rw [← dist_eq_zero, dist_looptreeProjection]
    exact singleJump_zeroDist_iff a h ha hh hend s
  have hatom : (looptreeMass e : Measure (CodedLooptree e))
      {looptreeProjection e 0} = ENNReal.ofReal (1 - h) := by
    rw [looptreeMass_apply e (measurableSet_singleton _), hset]
    have hd : Disjoint (Iic a) (Ici (jumpEnd a h ha hh hend)) := by
      rw [Set.disjoint_left]
      intro s hsa hse
      have hsa' : (s : ℝ) ≤ (a : ℝ) := hsa
      have hse' : (a : ℝ) + h ≤ (s : ℝ) := hse
      linarith
    rw [measure_union hd measurableSet_Ici, unitInterval.volume_Iic,
      unitInterval.volume_Ici, ← ENNReal.ofReal_add a.2.1 (by
        change 0 ≤ 1 - ((a : ℝ) + h)
        linarith)]
    congr 1
    change (a : ℝ) + (1 - ((a : ℝ) + h)) = 1 - h
    ring
  rw [hatom]
  have hle : ENNReal.ofReal a ≤ ENNReal.ofReal (1 - h) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  exact ⟨hle, (ENNReal.ofReal_pos.mpr ha).trans_le hle⟩

/-- Small open balls at time zero include both copies of the atom's endpoint. -/
example (a : unitInterval) (h : ℝ) (ha : 0 < (a : ℝ)) (hh : 0 < h)
    (hend : (a : ℝ) + h ≤ 1) (r : ℝ) (hr : 0 < r) (hrh : r ≤ h / 2) :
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

/-- Open and closed zero-radius balls at time zero are distinct. -/
example (a : unitInterval) (h : ℝ) (ha : 0 < (a : ℝ)) (hh : 0 < h)
    (hend : (a : ℝ) + h ≤ 1) :
    let e := singleJumpExcursion a h ha hh hend
    (looptreeMass e : Measure (CodedLooptree e))
      (Metric.ball (looptreeProjection e 0) 0) = 0 ∧
    (looptreeMass e : Measure (CodedLooptree e))
      (Metric.closedBall (looptreeProjection e 0) 0) = ENNReal.ofReal (1 - h) := by
  dsimp only
  let e := singleJumpExcursion a h ha hh hend
  constructor
  · rw [looptreeMass_ball]
    change volume {s | excursionLoopDist (singleJumpPath a h) s 0 < (0 : ℝ)} = 0
    have hempty : {s | excursionLoopDist (singleJumpPath a h) s 0 < (0 : ℝ)} = ∅ := by
      ext s
      exact iff_of_false (not_lt_of_ge
        (excursionLoopDist_nonneg e.1 e.2 s 0)) (by simp)
    rw [hempty, measure_empty]
  · rw [looptreeMass_closedBall]
    change volume {s | excursionLoopDist (singleJumpPath a h) s 0 ≤ (0 : ℝ)} = _
    have hset : {s | excursionLoopDist (singleJumpPath a h) s 0 ≤ (0 : ℝ)} =
        Iic a ∪ Ici (jumpEnd a h ha hh hend) := by
      ext s
      have hn := excursionLoopDist_nonneg (singleJumpPath a h)
        (singleJumpPath_valid a h ha hh hend) s 0
      change excursionLoopDist (singleJumpPath a h) s 0 ≤ 0 ↔
        s ≤ a ∨ jumpEnd a h ha hh hend ≤ s
      constructor
      · intro hs
        exact (singleJump_zeroDist_iff a h ha hh hend s).1 (le_antisymm hs hn)
      · intro hs
        exact le_of_eq ((singleJump_zeroDist_iff a h ha hh hend s).2 hs)
    rw [hset]
    have hd : Disjoint (Iic a) (Ici (jumpEnd a h ha hh hend)) := by
      rw [Set.disjoint_left]
      intro s hsa hse
      have hsa' : (s : ℝ) ≤ (a : ℝ) := hsa
      have hse' : (a : ℝ) + h ≤ (s : ℝ) := hse
      linarith
    rw [measure_union hd measurableSet_Ici, unitInterval.volume_Iic,
      unitInterval.volume_Ici, ← ENNReal.ofReal_add a.2.1 (by
        change 0 ≤ 1 - ((a : ℝ) + h)
        linarith)]
    congr 1
    change (a : ℝ) + (1 - ((a : ℝ) + h)) = 1 - h
    ring

/-- Antipodal open balls have mass `2r`. -/
example (a : unitInterval) (h : ℝ) (ha : 0 < (a : ℝ)) (hh : 0 < h)
    (hend : (a : ℝ) + h ≤ 1) (r : ℝ) (hr : 0 < r) (hrh : r ≤ h / 2) :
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

/-- At radius `h / 2`, the antipodal open ball has mass `h`. -/
example (a : unitInterval) (h : ℝ) (ha : 0 < (a : ℝ)) (hh : 0 < h)
    (hend : (a : ℝ) + h ≤ 1) :
    let e := singleJumpExcursion a h ha hh hend
    let tm := jumpMid a h ha hh hend
    (looptreeMass e : Measure (CodedLooptree e))
      (Metric.ball (looptreeProjection e tm) (h / 2)) = ENNReal.ofReal h := by
  dsimp only
  let e := singleJumpExcursion a h ha hh hend
  let tm := jumpMid a h ha hh hend
  rw [show (looptreeMass e : Measure (CodedLooptree e))
      (Metric.ball (looptreeProjection e tm) (h / 2)) =
      volume {s | excursionLoopDist (singleJumpPath a h) s tm < h / 2} from
        looptreeMass_ball e tm (h / 2)]
  rw [singleJump_midBall_time_set a h ha hh hend (h / 2) (by linarith) le_rfl,
    unitInterval.volume_Ioo]
  congr 1
  ring

/-- The corresponding closed antipodal ball has full mass. -/
example (a : unitInterval) (h : ℝ) (ha : 0 < (a : ℝ)) (hh : 0 < h)
    (hend : (a : ℝ) + h ≤ 1) :
    let e := singleJumpExcursion a h ha hh hend
    let tm := jumpMid a h ha hh hend
    (looptreeMass e : Measure (CodedLooptree e))
      (Metric.closedBall (looptreeProjection e tm) (h / 2)) = 1 := by
  dsimp only
  let e := singleJumpExcursion a h ha hh hend
  let tm := jumpMid a h ha hh hend
  rw [looptreeMass_closedBall]
  change volume {s | excursionLoopDist (singleJumpPath a h) s tm ≤ h / 2} = 1
  have huniv : {s | excursionLoopDist (singleJumpPath a h) s tm ≤ h / 2} = Set.univ := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rw [singleJumpPath_dist a h ha hh hend, loopCircleDist]
    rcases le_total |singleJumpPath a h s - singleJumpPath a h tm| (h / 2) with hs | hs
    · exact (min_le_left _ _).trans hs
    · exact (min_le_right _ _).trans (by
        linarith [abs_nonneg (singleJumpPath a h s - singleJumpPath a h tm)])
  rw [huniv, measure_univ]

/-- The closed zero-radius antipodal ball is a singleton of volume zero. -/
example (a : unitInterval) (h : ℝ) (ha : 0 < (a : ℝ)) (hh : 0 < h)
    (hend : (a : ℝ) + h ≤ 1) :
    let e := singleJumpExcursion a h ha hh hend
    let tm := jumpMid a h ha hh hend
    (looptreeMass e : Measure (CodedLooptree e))
      (Metric.closedBall (looptreeProjection e tm) 0) = 0 := by
  dsimp only
  let e := singleJumpExcursion a h ha hh hend
  let tm := jumpMid a h ha hh hend
  rw [looptreeMass_closedBall]
  change volume {s | excursionLoopDist (singleJumpPath a h) s tm ≤ (0 : ℝ)} = 0
  have hset : {s | excursionLoopDist (singleJumpPath a h) s tm ≤ (0 : ℝ)} = {tm} := by
    ext s
    have hn := excursionLoopDist_nonneg (singleJumpPath a h)
      (singleJumpPath_valid a h ha hh hend) s tm
    change excursionLoopDist (singleJumpPath a h) s tm ≤ 0 ↔ s = tm
    constructor
    · intro hs
      exact (singleJump_midDist_eq_zero_iff a h ha hh hend s).1 (le_antisymm hs hn)
    · intro hs
      subst s
      rw [excursionLoopDist_self (singleJumpPath a h) (singleJumpPath_valid a h ha hh hend)]
  rw [hset, measure_singleton]

/-- The raw open bridge is specialized to the zero excursion. -/
example : (looptreeMass zeroExcursion : Measure (CodedLooptree zeroExcursion))
    (Metric.ball (looptreeProjection zeroExcursion 0) 1) =
    looptreeBallMass zeroPath 0 1 := by
  exact looptreeMass_ball_eq_looptreeBallMass zeroExcursion 0 1

/-- The raw closed bridge is specialized to the zero excursion. -/
example : (looptreeMass zeroExcursion : Measure (CodedLooptree zeroExcursion))
    (Metric.closedBall (looptreeProjection zeroExcursion 0) 1) =
    looptreeClosedBallMass zeroPath 0 1 := by
  exact looptreeMass_closedBall_eq_looptreeClosedBallMass zeroExcursion 0 1

/-- The raw open bridge is specialized to a positive-radius one-jump ball. -/
example (a : unitInterval) (h : ℝ) (ha : 0 < (a : ℝ)) (hh : 0 < h)
    (hend : (a : ℝ) + h ≤ 1) (r : ℝ) :
    let e := singleJumpExcursion a h ha hh hend
    (looptreeMass e : Measure (CodedLooptree e))
      (Metric.ball (looptreeProjection e 0) r) = looptreeBallMass e.1 0 r := by
  dsimp only
  exact looptreeMass_ball_eq_looptreeBallMass _ 0 r

/-- The raw closed bridge is specialized to the antipodal radius `h / 2`. -/
example (a : unitInterval) (h : ℝ) (ha : 0 < (a : ℝ)) (hh : 0 < h)
    (hend : (a : ℝ) + h ≤ 1) :
    let e := singleJumpExcursion a h ha hh hend
    let tm := jumpMid a h ha hh hend
    (looptreeMass e : Measure (CodedLooptree e))
      (Metric.closedBall (looptreeProjection e tm) (h / 2)) =
      looptreeClosedBallMass e.1 tm (h / 2) := by
  dsimp only
  exact looptreeMass_closedBall_eq_looptreeClosedBallMass _ _ (h / 2)

/-- Joint raw-ball measurability specializes along varying real radii. -/
example : Measurable (fun r : ℝ => looptreeBallMass zeroPath 0 r) := by
  have h : Measurable (fun r : ℝ => (zeroPath, ((0 : unitInterval), r))) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  change Measurable ((fun p : D 1 ℝ × (unitInterval × ℝ) =>
    looptreeBallMass p.1 p.2.1 p.2.2) ∘ fun r : ℝ => (zeroPath, (0, r)))
  exact measurable_looptreeBallMass.comp h

/-- Almost-everywhere transport avoids the nontrivial antipodal fibre. -/
example (a : unitInterval) (h : ℝ) (ha : 0 < (a : ℝ)) (hh : 0 < h)
    (hend : (a : ℝ) + h ≤ 1) :
    let e := singleJumpExcursion a h ha hh hend
    let tm := jumpMid a h ha hh hend
    ∀ᵐ x ∂(looptreeMass e : Measure (CodedLooptree e)), x ≠ looptreeProjection e tm := by
  dsimp only
  let e := singleJumpExcursion a h ha hh hend
  let tm := jumpMid a h ha hh hend
  apply ae_looptreeMass_of_ae_volume e (fun x => x ≠ looptreeProjection e tm)
    (measurableSet_singleton _).compl
  have hset : {s | looptreeProjection e s = looptreeProjection e tm} = {tm} := by
    ext s
    change looptreeProjection e s = looptreeProjection e tm ↔ s = tm
    rw [← dist_eq_zero, dist_looptreeProjection]
    exact singleJump_midDist_eq_zero_iff a h ha hh hend s
  rw [ae_iff]
  simp only [not_ne_iff, hset, measure_singleton]

end BGW.Looptrees.CodingMeasureExamples

namespace BGW.Looptrees

#check CodedLooptree.instMeasurableSpace
#check CodedLooptree.instBorelSpace
#check measurable_looptreeProjection
#check looptreeMass
#check coe_looptreeMass
#check looptreeMass_apply
#check looptreeMass_ball
#check looptreeMass_closedBall
#check looptreeBallMass
#check looptreeClosedBallMass
#check measurable_looptreeBallMass
#check measurable_looptreeClosedBallMass
#check looptreeMass_ball_eq_looptreeBallMass
#check looptreeMass_closedBall_eq_looptreeClosedBallMass
#check ae_looptreeMass_of_ae_volume

end BGW.Looptrees
