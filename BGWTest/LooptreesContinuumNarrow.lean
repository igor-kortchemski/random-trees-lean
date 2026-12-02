/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Looptrees

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Narrow consumer examples: continuum looptrees

The only BGW import is the optional layer `BGW.Looptrees`. These examples cover core slice B of
[CurienKortchemski2014]: the zero excursion, a continuous triangular excursion, and an excursion
with one jump, whose coded looptree is a circle.
-/

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped Classical
open BGW.Skorokhod

namespace BGW.Looptrees

/-! ## Z. Examples -/

namespace Examples

/-- Zero càdlàg path ([CurienKortchemski2014], l. 332; blueprint §1 zero test case). -/
def zeroPath : D 1 ℝ := ⟨fun _ => 0, by exact IsCadlag.const⟩

/-- The zero path satisfies the excursion hypotheses ([CurienKortchemski2014], l. 332). -/
theorem zeroPath_valid : IsLoopExcursion zeroPath := by
  refine ⟨rfl, rfl, fun _ => le_rfl, fun t => ?_⟩
  have hleft : Function.leftLim zeroPath t = zeroPath t :=
    continuous_const.continuousAt.continuousWithinAt.leftLim_eq
  rw [hleft]

/-- Bundled zero excursion, retaining the actual zero function ([CurienKortchemski2014], l. 332). -/
def zeroExcursion : LoopExcursion := ⟨zeroPath, zeroPath_valid⟩

/-- Zero coordinates, zero distance, exhaustion and one-point quotient
([CurienKortchemski2014], l. 360,435–439). -/
example : (∀ r t, excursionTotalCoord zeroPath r t = 0) ∧
    (∀ s t, excursionLoopDist zeroPath s t = 0) ∧ ExcursionExhaustion zeroPath ∧
    Subsingleton (CodedLooptree zeroExcursion) := by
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
  have hdist : ∀ s t, excursionLoopDist zeroPath s t = 0 := by
    intro s t
    simp [excursionLoopDist, excursionLoopTerm, hcoord, loopCircleDist,
      (excursionJump_nonneg zeroPath zeroPath_valid).1]
  refine ⟨hcoord, hdist, ?_, ?_⟩
  · intro t
    simpa only [hcoord, show zeroPath t = 0 from rfl] using
      (hasSum_zero : HasSum (fun _ : unitInterval => (0 : ℝ)) 0)
  · constructor
    intro x y
    obtain ⟨s, rfl⟩ := looptreeProjection_surjective zeroExcursion x
    obtain ⟨t, rfl⟩ := looptreeProjection_surjective zeroExcursion y
    apply eq_of_dist_eq_zero
    exact (dist_looptreeProjection zeroExcursion s t).trans (hdist s t)

/-- Every continuous excursion has a one-point jump-only quotient
([CurienKortchemski2014], l. 367–387,435–439). -/
example (e : LoopExcursion) (hc : Continuous (fun t : unitInterval => e.1 t)) :
    (∀ r, excursionJump e.1 r = 0) ∧ (∀ s t, excursionLoopDist e.1 s t = 0) ∧
    Subsingleton (CodedLooptree e) := by
  have hjump (r : unitInterval) : excursionJump e.1 r = 0 := by
    rw [excursionJump, hc.continuousAt.continuousWithinAt.leftLim_eq, sub_self]
  have hdist (s t : unitInterval) : excursionLoopDist e.1 s t = 0 := by
    rw [← tsum_zero]
    apply tsum_congr
    intro r
    have hs := (excursionTotalCoord_spec e.1 e.2 r s).1
    have ht := (excursionTotalCoord_spec e.1 e.2 r t).1
    have hs0 : excursionTotalCoord e.1 r s = 0 := by
      apply le_antisymm _ hs.1
      simpa [hjump r] using hs.2
    have ht0 : excursionTotalCoord e.1 r t = 0 := by
      apply le_antisymm _ ht.1
      simpa [hjump r] using ht.2
    simp [excursionLoopTerm, hjump, hs0, ht0, loopCircleDist]
  refine ⟨hjump, hdist, ?_⟩
  constructor
  intro x y
  obtain ⟨s, rfl⟩ := looptreeProjection_surjective e x
  obtain ⟨t, rfl⟩ := looptreeProjection_surjective e y
  apply eq_of_dist_eq_zero
  exact (dist_looptreeProjection e s t).trans (hdist s t)

/-- Nonzero continuous triangular excursion
([CurienKortchemski2014], l. 332; blueprint §1 second test). -/
def tentPath : D 1 ℝ := ⟨fun t => min (t : ℝ) (1 - (t : ℝ)),
  (by fun_prop : Continuous (fun t : unitInterval => min (t : ℝ) (1 - (t : ℝ)))).isCadlag⟩

/-- Validity of the continuous triangular excursion ([CurienKortchemski2014], l. 332). -/
theorem tentPath_valid : IsLoopExcursion tentPath := by
  have hc : Continuous (fun t : unitInterval => tentPath t) := by
    exact (by fun_prop : Continuous (fun t : unitInterval =>
      min (t : ℝ) (1 - (t : ℝ))))
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [tentPath]
  · norm_num [tentPath]
  · intro t
    exact le_min t.2.1 (sub_nonneg.mpr t.2.2)
  · intro t
    rw [hc.continuousAt.continuousWithinAt.leftLim_eq]

/-- Its quotient collapses, but exhaustion fails ([CurienKortchemski2014], l. 435–439,557–576). -/
example : Subsingleton (CodedLooptree ⟨tentPath, tentPath_valid⟩) ∧
    ¬ ExcursionExhaustion tentPath := by
  let e : LoopExcursion := ⟨tentPath, tentPath_valid⟩
  have hc : Continuous (fun t : unitInterval => tentPath t) := by
    exact (by fun_prop : Continuous (fun t : unitInterval =>
      min (t : ℝ) (1 - (t : ℝ))))
  have hjump (r : unitInterval) : excursionJump tentPath r = 0 := by
    rw [excursionJump, hc.continuousAt.continuousWithinAt.leftLim_eq, sub_self]
  have hdist (s t : unitInterval) : excursionLoopDist tentPath s t = 0 := by
    rw [← tsum_zero]
    apply tsum_congr
    intro r
    have hs := (excursionTotalCoord_spec tentPath tentPath_valid r s).1
    have ht := (excursionTotalCoord_spec tentPath tentPath_valid r t).1
    have hs0 : excursionTotalCoord tentPath r s = 0 := by
      apply le_antisymm _ hs.1
      simpa [hjump r] using hs.2
    have ht0 : excursionTotalCoord tentPath r t = 0 := by
      apply le_antisymm _ ht.1
      simpa [hjump r] using ht.2
    simp [excursionLoopTerm, hjump, hs0, ht0, loopCircleDist]
  have hsub : Subsingleton (CodedLooptree e) := by
    constructor
    intro x y
    obtain ⟨s, rfl⟩ := looptreeProjection_surjective e x
    obtain ⟨t, rfl⟩ := looptreeProjection_surjective e y
    apply eq_of_dist_eq_zero
    exact (dist_looptreeProjection e s t).trans (hdist s t)
  refine ⟨hsub, ?_⟩
  intro hex
  let m : unitInterval := ⟨1 / 2, by norm_num⟩
  have hcoord (r : unitInterval) : excursionTotalCoord tentPath r m = 0 := by
    by_cases hrm : r ≤ m
    · have hinf : excursionInf tentPath r m = tentPath r := by
        apply le_antisymm
        · exact excursionInf_le_aux tentPath tentPath_valid ⟨le_rfl, hrm⟩
        · apply le_excursionInf_aux tentPath hrm
          intro u hu
          have hr : (r : ℝ) ≤ 1 / 2 := hrm
          have hu' : (u : ℝ) ≤ 1 / 2 := hu.2
          have hru : (r : ℝ) ≤ (u : ℝ) := hu.1
          change min (r : ℝ) (1 - (r : ℝ)) ≤ min (u : ℝ) (1 - (u : ℝ))
          rw [min_eq_left (by linarith), min_eq_left (by linarith)]
          exact hru
      rw [excursionTotalCoord, ite_eq_left hrm, excursionAncestorCoord, hinf,
        hc.continuousAt.continuousWithinAt.leftLim_eq, sub_self, max_self]
    · rw [excursionTotalCoord, ite_eq_right hrm]
  have hzero : HasSum (fun r : unitInterval => excursionTotalCoord tentPath r m) 0 := by
    simpa only [hcoord] using (hasSum_zero : HasSum (fun _ : unitInterval => (0 : ℝ)) 0)
  have := (hex m).unique hzero
  norm_num [tentPath, m] at this

/-- One jump of height h at a followed by slope minus one and then zero;
validity will explicitly require a>0, h>0, a+h≤1
([CurienKortchemski2014], l. 332,443; blueprint §1). -/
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
          refine ⟨if a ≤ (0 : unitInterval) then max (h - ((0 : ℝ) - (a : ℝ))) 0 else 0, ?_⟩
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

/-- Single-jump coordinate and distance formulas, including the raw value at a
([CurienKortchemski2014], l. 360,367–387,443). -/
example (a : unitInterval) (h : ℝ) (ha : 0 < (a : ℝ)) (hh : 0 < h)
    (hend : (a : ℝ) + h ≤ 1) :
    (∀ r, excursionJump (singleJumpPath a h) r = if r = a then h else 0) ∧
    (∀ t, excursionTotalCoord (singleJumpPath a h) a t = singleJumpPath a h t) ∧
    (∀ s t, excursionLoopDist (singleJumpPath a h) s t =
      loopCircleDist h (singleJumpPath a h s) (singleJumpPath a h t)) ∧
    ExcursionExhaustion (singleJumpPath a h) := by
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
  have hdist (s t : unitInterval) : excursionLoopDist f s t =
      loopCircleDist h (f s) (f t) := by
    rw [excursionLoopDist]
    calc
      (∑' r, excursionLoopTerm f s t r) = excursionLoopTerm f s t a := by
        apply tsum_eq_single a
        intro r hra
        simp [excursionLoopTerm, hother r s hra, hother r t hra, loopCircleDist,
          (excursionJump_nonneg f hf).1]
      _ = loopCircleDist h (f s) (f t) := by simp [excursionLoopTerm, hjump, hcoord]
  refine ⟨hjump, hcoord, hdist, ?_⟩
  intro t
  change HasSum (fun r : unitInterval => excursionTotalCoord f r t) (f t)
  convert hasSum_ite_eq a (f t) using 1
  ext r
  by_cases hra : r = a
  · subst r
    simp [hcoord]
  · simp [hra, hother r t hra]

/-- The entire single-jump quotient is the circle of length h, with explicit
u↦π(a+u), identified endpoints and diameter h/2 ([CurienKortchemski2014], l. 443; blueprint §1). -/
example (a : unitInterval) (h : ℝ) (ha : 0 < (a : ℝ)) (hh : 0 < h)
    (hend : (a : ℝ) + h ≤ 1) :
    let e : LoopExcursion := ⟨singleJumpPath a h, singleJumpPath_valid a h ha hh hend⟩
    (∃ Φ : AddCircle h ≃ᵢ CodedLooptree e,
      ∀ (u : ℝ) (hu : u ∈ Icc 0 h),
        Φ (u : AddCircle h) = looptreeProjection e
          ⟨(a : ℝ) + u, by constructor <;> linarith [a.2.1, hu.1, hu.2]⟩) ∧
    looptreeProjection e a =
      looptreeProjection e ⟨(a : ℝ) + h, by constructor <;> linarith [a.2.1]⟩ ∧
    Metric.diam (univ : Set (CodedLooptree e)) = h / 2 := by
  dsimp only
  let f := singleJumpPath a h
  let e : LoopExcursion := ⟨f, singleJumpPath_valid a h ha hh hend⟩
  have hf : IsLoopExcursion f := e.2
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
          simp only [f, singleJumpPath, DFunLike.coe, ite_eq_left hat, ite_eq_left hu.1]
          exact max_le_max (by linarith [show (u : ℝ) ≤ (t : ℝ) from hu.2]) le_rfl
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
  have hdist (s t : unitInterval) : excursionLoopDist f s t =
      loopCircleDist h (f s) (f t) := by
    rw [excursionLoopDist]
    calc
      (∑' r, excursionLoopTerm f s t r) = excursionLoopTerm f s t a := by
        apply tsum_eq_single a
        intro r hra
        simp [excursionLoopTerm, hother r s hra, hother r t hra, loopCircleDist,
          (excursionJump_nonneg f hf).1]
      _ = loopCircleDist h (f s) (f t) := by simp [excursionLoopTerm, hjump, hcoord]
  have hpassage (u : ℝ) (hu : u ∈ Icc 0 h) :
      loopPassageTime f a u = ⟨(a : ℝ) + u, by constructor <;> linarith [a.2.1, hu.1, hu.2]⟩ := by
    let p : unitInterval := ⟨(a : ℝ) + u, by constructor <;> linarith [a.2.1, hu.1, hu.2]⟩
    change sInf {t | a ≤ t ∧ f t ≤ f a - u} = p
    have hpa : a ≤ p := by
      change (a : ℝ) ≤ (a : ℝ) + u
      linarith [hu.1]
    have hpval : f p = h - u := by
      rw [show f p = if a ≤ p then max (h - ((p : ℝ) - (a : ℝ))) 0 else 0 from rfl,
        ite_eq_left hpa]
      change max (h - (((a : ℝ) + u) - (a : ℝ))) 0 = h - u
      rw [show h - (((a : ℝ) + u) - (a : ℝ)) = h - u by ring]
      exact max_eq_left (by linarith [hu.1, hu.2])
    have hpmem : p ∈ {t | a ≤ t ∧ f t ≤ f a - u} := by
      refine ⟨hpa, ?_⟩
      rw [hpval, hfa]
    apply le_antisymm
    · exact csInf_le ⟨0, fun _ _ => zero_le⟩ hpmem
    · apply le_csInf
      · exact ⟨p, hpmem⟩
      · intro t ht
        change a ≤ t ∧ f t ≤ f a - u at ht
        by_contra htp
        have htp' : (t : ℝ) < (a : ℝ) + u := lt_of_not_ge htp
        have hval : f t = max (h - ((t : ℝ) - (a : ℝ))) 0 := by
          change (if a ≤ t then max (h - ((t : ℝ) - (a : ℝ))) 0 else 0) =
            max (h - ((t : ℝ) - (a : ℝ))) 0
          exact ite_eq_left ht.1
        have ht2 : f t ≤ h - u := by simpa only [hfa] using ht.2
        rw [hval, max_eq_left (by linarith [htp', hu.2] : 0 ≤ h - ((t : ℝ) - (a : ℝ)))] at ht2
        change (t : ℝ) < (a : ℝ) + u at htp'
        linarith
  have hja : excursionJump e.1 a = h := by simp [e, hjump]
  have hja_pos : 0 < excursionJump e.1 a := by rw [hja]; exact hh
  obtain ⟨Φ, hΦ, hΦpass⟩ : ∃ Φ : AddCircle h → CodedLooptree e, Isometry Φ ∧
      ∀ (u : ℝ), u ∈ Icc 0 h →
        Φ (u : AddCircle h) = looptreeProjection e (loopPassageTime e.1 a u) := by
    exact hja ▸ exists_loop_isometry e a hja_pos
  have hΦsurj : Function.Surjective Φ := by
    intro x
    obtain ⟨t, rfl⟩ := looptreeProjection_surjective e x
    let u := h - f t
    have hu : u ∈ Icc 0 h := by
      have hub := (excursionTotalCoord_spec f hf a t).1.2
      rw [hcoord, hjump] at hub
      have hub' : f t ≤ h := hub.trans (by simp)
      constructor
      · dsimp [u]
        linarith [hub']
      · dsimp [u]
        linarith [hf.2.2.1 t, hub']
    let p : unitInterval := ⟨(a : ℝ) + u, by constructor <;> linarith [a.2.1, hu.1, hu.2]⟩
    refine ⟨(u : AddCircle h), ?_⟩
    rw [hΦpass u hu, hpassage u hu]
    apply eq_of_dist_eq_zero
    rw [dist_looptreeProjection, hdist]
    change loopCircleDist h (f p) (f t) = 0
    have hfp : f p = f t := by
      have hpa : a ≤ p := by
        change (a : ℝ) ≤ (a : ℝ) + u
        linarith [hu.1]
      rw [show f p = if a ≤ p then max (h - ((p : ℝ) - (a : ℝ))) 0 else 0 from rfl,
        ite_eq_left hpa]
      change max (h - (((a : ℝ) + u) - (a : ℝ))) 0 = f t
      rw [show h - (((a : ℝ) + u) - (a : ℝ)) = h - u by ring,
        show h - u = f t by simp [u], max_eq_left (hf.2.2.1 t)]
    rw [hfp]
    simp [loopCircleDist, hh.le]
  choose g hg using hΦsurj
  let E : AddCircle h ≃ᵢ CodedLooptree e := IsometryEquiv.mk' Φ g hg hΦ
  refine ⟨⟨E, ?_⟩, ?_, ?_⟩
  · intro u hu
    exact hΦpass u hu |>.trans (congrArg (looptreeProjection e) (hpassage u hu))
  · apply eq_of_dist_eq_zero
    rw [dist_looptreeProjection, hdist]
    have fah : f ⟨(a : ℝ) + h, by constructor <;> linarith [a.2.1]⟩ = 0 := by
      rw [show f ⟨(a : ℝ) + h, by constructor <;> linarith [a.2.1]⟩ =
        if a ≤ ⟨(a : ℝ) + h, by constructor <;> linarith [a.2.1]⟩ then
          max (h - (((a : ℝ) + h) - (a : ℝ))) 0 else 0 from rfl]
      rw [ite_eq_left (show a ≤ ⟨(a : ℝ) + h, by constructor <;> linarith [a.2.1]⟩ from by
        change (a : ℝ) ≤ (a : ℝ) + h
        linarith)]
      norm_num
    rw [hfa, fah]
    simp [loopCircleDist, abs_of_pos hh, hh.le]
  · rw [← E.diam_univ]
    apply le_antisymm
    · apply Metric.diam_le_of_forall_dist_le (by linarith)
      intro x _ y _
      rw [dist_eq_norm]
      calc
        ‖x - y‖ ≤ |h| / 2 := AddCircle.norm_le_half_period (p := h) hh.ne'
        _ = h / 2 := by rw [abs_of_pos hh]
    · let _ : Fact (0 < h) := ⟨hh⟩
      have hbound := Metric.dist_le_diam_of_mem (Bornology.isBounded_univ.mpr inferInstance)
        (mem_univ (0 : AddCircle h)) (mem_univ ((h / 2 : ℝ) : AddCircle h))
      simpa [dist_eq_norm, AddCircle.norm_half_period_eq, abs_of_pos hh] using hbound

end Examples
end BGW.Looptrees
