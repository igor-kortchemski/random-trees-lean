/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.HeightProcessRoot
public import BGW.Skorokhod.JumpEnumeration
public import BGW.Skorokhod.PathWindowInf
public import BGW.Probability.PoissonCharacterizationBasic
public import BGW.StableTrees.ExcursionMarkovKernel
public import BGW.StableTrees.SupremumLadderRestart
import BGW.StableTrees.SupremumReflectedFamilyBasic
public import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Deterministic tools for record and descent events

Joint left-limit evaluation and the locality of path quantities under restriction.
Finite-path reversal exchanges descents with record events. Restart at an inverse-local-time
level gives stationarity and joint independence of consecutive marked windows.
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal
open BGW.Skorokhod

namespace BGW.StableTrees

/-- The running maximum is the larger of its left limit and the new value. -/
theorem supRunning_eq_max_leftLim (f : DLoc) (s : ℝ≥0) :
    supRunning f s = max (Function.leftLim (supRunning f) s) (f.1 s) := by
  have hm := monotone_supRunning f
  apply le_antisymm _ (max_le (hm.leftLim_le le_rfl) (eval_le_supRunning f le_rfl))
  apply supRunning_le
  rintro ⟨u, hu⟩
  by_cases he : u = s
  · subst u
    exact le_max_right _ _
  · exact (eval_le_supRunning f (u := u) (t := u) le_rfl).trans
      ((hm.le_leftLim (lt_of_le_of_ne hu he)).trans (le_max_left _ _))

/-- Taking the two left limits preserves the path's upper bound by its running maximum. -/
theorem leftLim_eval_le_leftLim_supRunning (f : DLoc) (s : ℝ≥0) (hs : 0 < s) :
    Function.leftLim f.1 s ≤ Function.leftLim (supRunning f) s := by
  let _ : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩
  exact le_of_tendsto_of_tendsto (f.2.tendsto_nhdsLT_leftLim s)
    ((isCadlag_supRunning f).tendsto_nhdsLT_leftLim s)
    (Eventually.of_forall fun u => eval_le_supRunning f (u := u) (t := u) le_rfl)

/-- Jointly measurable families of locally càdlàg paths have jointly measurable left limits. -/
theorem measurable_leftLim_of_cadlag {Ω : Type*} [MeasurableSpace Ω]
    {F : Ω → ℝ≥0 → ℝ} (hF : Measurable (fun p : Ω × ℝ≥0 => F p.1 p.2))
    (hc : ∀ f, IsCadlag (F f)) :
    Measurable (fun p : Ω × ℝ≥0 => Function.leftLim (F p.1) p.2) := by
  apply measurable_of_tendsto_metrizable (f := fun n : ℕ => fun p : Ω × ℝ≥0 =>
    F p.1 (p.2 - 1 / (n + 1 : ℝ≥0)))
    (fun n => hF.comp (measurable_fst.prodMk (measurable_snd.sub measurable_const)))
  apply tendsto_pi_nhds.mpr
  rintro ⟨f, t⟩
  by_cases ht : t = 0
  · subst t
    simpa only [zero_tsub, leftLim_eq_of_isBot isBot_zero] using
      (tendsto_const_nhds (x := F f 0) (f := atTop (α := ℕ)))
  · have htpos : 0 < t := pos_iff_ne_zero.mpr ht
    apply ((hc f).tendsto_nhdsLT_leftLim t).comp
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall fun n => tsub_lt_self htpos (by positivity)⟩
    simpa only [tsub_zero] using (tendsto_const_nhds (x := t)).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))

/-- Evaluate a restricted path at its original local time. -/
theorem eval_restrict_ladder (T : ℝ≥0) (f : DLoc) (s : Icc (0 : ℝ) (T : ℝ)) :
    (DLoc.restrict T f) s = f.1 ⟨s, s.2.1⟩ := rfl

/-- The canonical time of a restricted path has the same left value as the original. -/
theorem leftLim_restrict_ladder (t : ℝ≥0) (f : DLoc)
    (s : Icc (0 : ℝ) (t : ℝ)) :
    Function.leftLim (DLoc.restrict t f) s = Function.leftLim f.1 ⟨s, s.2.1⟩ := by
  by_cases hs : (s : ℝ) = 0
  · have hbot : IsBot s := fun u => by change (s : ℝ) ≤ (u : ℝ); simpa [hs] using u.2.1
    have hs0 : (⟨s, s.2.1⟩ : ℝ≥0) = 0 := Subtype.ext hs
    have hz : Function.leftLim f.1 (0 : ℝ≥0) = f.1 0 :=
      leftLim_eq_of_isBot isBot_zero
    erw [leftLim_eq_of_isBot hbot, hs0, hz]
    change f.1 ⟨s, s.2.1⟩ = f.1 0
    exact congrArg f.1 hs0
  · let inc : Icc (0 : ℝ) (t : ℝ) → ℝ≥0 := fun u => ⟨u, u.2.1⟩
    have hi : Continuous inc := Continuous.subtype_mk continuous_subtype_val _
    have hpos : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 (Ne.symm hs)
    have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨⟨0, le_rfl, t.2⟩, hpos⟩
    apply leftLim_eq_of_tendsto
    apply (f.2.tendsto_nhdsLT_leftLim (inc s)).comp
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hi.continuousAt.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact hu

/-- Constant extension is a right inverse of local restriction. -/
theorem restrict_extendToDLoc_ladder (T : ℝ≥0) (f : D (T : ℝ) ℝ) :
    DLoc.restrict T (extendToDLoc T f) = f := by
  ext u
  change f ⟨min (u : ℝ) T, le_min u.2.1 T.2, min_le_right _ _⟩ = f u
  exact congrArg f (Subtype.ext (min_eq_left u.2.2))

/-- The suffix infimum on a restriction equals the original path's window infimum. -/
theorem suffixInf_restrict_ladder {T : ℝ≥0} (f : DLoc) (s : Icc (0 : ℝ) (T : ℝ)) :
    suffixInf (DLoc.restrict T f) s = futureInf f T ⟨s, s.2.1⟩ := by
  have hs : (⟨s, s.2.1⟩ : ℝ≥0) ≤ T := s.2.2
  unfold suffixInf futureInf
  erw [min_eq_left hs]
  let e : {u : Icc (0 : ℝ) (T : ℝ) // s ≤ u} ≃
      Icc (⟨s, s.2.1⟩ : ℝ≥0) T :=
    { toFun := fun u => ⟨⟨u.1, u.1.2.1⟩, u.2, u.1.2.2⟩
      invFun := fun u => ⟨⟨u.1, u.1.2, u.2.2⟩, u.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact e.iInf_comp (g := fun u : Icc (⟨s, s.2.1⟩ : ℝ≥0) T => f.1 u.1)

/-- An event witnessed at a nonzero jump is measurable when its witness test is measurable. -/
theorem measurableSet_exists_at_jump {P : DLoc × ℝ≥0 → Prop}
    (hP : MeasurableSet {p | P p})
    (hjump : ∀ f s, P (f, s) → f.1 s ≠ Function.leftLim f.1 s) :
    MeasurableSet {f | ∃ s, P (f, s)} := by
  have he : {f | ∃ s, P (f, s)} =
      ⋃ n : ℕ, (fun f => (f, (localJumpTimeCover n f).untopD 0)) ⁻¹' {p | P p} := by
    ext f
    simp only [mem_ofPred_eq, mem_iUnion, mem_preimage]
    constructor
    · rintro ⟨s, hs⟩
      have hpos : 0 < s := by
        by_contra! h
        have he := le_antisymm h (show 0 ≤ s from bot_le)
        subst s
        exact hjump f 0 hs (leftLim_eq_of_isBot isBot_zero).symm
      obtain ⟨n, hn⟩ := localJumpTimeCover_spec.2 f s hpos (hjump f s hs)
      exact ⟨n, by simpa only [hn, WithTop.untopD_coe] using hs⟩
    · rintro ⟨n, hn⟩
      exact ⟨(localJumpTimeCover n f).untopD 0, hn⟩
  rw [he]
  exact MeasurableSet.iUnion fun n =>
    (measurable_id.prodMk ((localJumpTimeCover_spec.1 n).untopD 0)) hP

/-- Finite prefix descent event determined by a predicate on the two pieces. -/
def descentEvent (R : ℝ → Prop) (T : ℝ≥0) : Set (D (T : ℝ) ℝ) :=
  {f | ∃ s : Icc (0 : ℝ) (T : ℝ), Function.leftLim f s ≤ suffixInf f s ∧
    R (suffixInf f s - Function.leftLim f s) ∧ R (f s - suffixInf f s)}

/-- Restricting a path turns its future infima into the finite suffix infima. -/
theorem mem_descentEvent_iff {R : ℝ → Prop} (T : ℝ≥0) (f : DLoc) :
    DLoc.restrict T f ∈ descentEvent R T ↔
      ∃ s : ℝ≥0, s ≤ T ∧ Function.leftLim f.1 s ≤ futureInf f T s ∧
        R (futureInf f T s - Function.leftLim f.1 s) ∧ R (f.1 s - futureInf f T s) := by
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨⟨s, s.2.1⟩, s.2.2,
      by
        simpa only [leftLim_restrict_ladder, suffixInf_restrict_ladder, eval_restrict_ladder]
          using hs⟩
  · rintro ⟨s, hT, hs⟩
    let v : Icc (0 : ℝ) (T : ℝ) := ⟨s, s.2, hT⟩
    have hv : (⟨(v : ℝ), v.2.1⟩ : ℝ≥0) = s := rfl
    refine ⟨v, ?_⟩
    rw [leftLim_restrict_ladder, suffixInf_restrict_ladder, eval_restrict_ladder, hv]
    exact hs

private noncomputable def descentPieces (T : ℝ≥0) (p : DLoc × ℝ≥0) : ℝ × ℝ :=
  (futureInf p.1 T p.2 - Function.leftLim p.1.1 p.2, p.1.1 p.2 - futureInf p.1 T p.2)

private theorem measurable_descentPieces (T : ℝ≥0) : Measurable (descentPieces T) := by
  have hF : Measurable (fun p : DLoc × ℝ≥0 => futureInf p.1 T p.2) :=
    Measurable.comp
      (g := fun q : (ℝ≥0 × ℝ≥0) × DLoc => futureInf q.2 q.1.1 q.1.2)
      (f := fun p : DLoc × ℝ≥0 => ((T, p.2), p.1))
      measurable_futureInf_uncurry
      ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)
  have hL : Measurable (fun p : DLoc × ℝ≥0 => Function.leftLim p.1.1 p.2) :=
    measurable_leftLim_of_cadlag DLoc.measurable_eval₂ (fun f : DLoc => f.2)
  exact (hF.sub hL).prodMk (DLoc.measurable_eval₂.sub hF)

private theorem descentPieces_jump {R : ℝ → Prop} {T s : ℝ≥0} {f : DLoc}
    (hpos : ∀ x, R x → 0 < x)
    (hL : R (descentPieces T (f, s)).1) (hR : R (descentPieces T (f, s)).2) :
    f.1 s ≠ Function.leftLim f.1 s := by
  have h₁ : 0 < futureInf f T s - Function.leftLim f.1 s := hpos _ hL
  have h₂ : 0 < f.1 s - futureInf f T s := hpos _ hR
  exact ((sub_pos.mp h₁).trans (sub_pos.mp h₂)).ne'

private theorem measurableSet_local_descent {R : ℝ → Prop} (T : ℝ≥0)
    (hR : MeasurableSet {x | R x}) (hpos : ∀ x, R x → 0 < x) :
    MeasurableSet {f : DLoc | ∃ s : ℝ≥0, s ≤ T ∧
      R (futureInf f T s - Function.leftLim f.1 s) ∧ R (f.1 s - futureInf f T s)} := by
  let P (p : DLoc × ℝ≥0) : Prop :=
    p.2 ≤ T ∧ R (descentPieces T p).1 ∧ R (descentPieces T p).2
  have hP : MeasurableSet {p | P p} :=
    (measurableSet_le measurable_snd measurable_const).inter
      ((measurable_descentPieces T) (hR.prod hR))
  change MeasurableSet {f | ∃ s, P (f, s)}
  exact measurableSet_exists_at_jump hP (fun f s hf =>
    descentPieces_jump (T := T) (s := s) (f := f) hpos hf.2.1 hf.2.2)

/-- Positive tests on both pieces of a finite ancestral descent give a measurable event. -/
theorem measurableSet_descentEvent {R : ℝ → Prop} {T : ℝ≥0}
    (hR : MeasurableSet {x | R x}) (hpos : ∀ x, R x → 0 < x) :
    MeasurableSet (descentEvent R T) := by
  let B : Set DLoc := {f | ∃ s : ℝ≥0, s ≤ T ∧
    R (futureInf f T s - Function.leftLim f.1 s) ∧ R (f.1 s - futureInf f T s)}
  have he : descentEvent R T = extendToDLoc T ⁻¹' B := by
    ext f
    let g := extendToDLoc T f
    conv_lhs => rw [← restrict_extendToDLoc_ladder T f, mem_descentEvent_iff]
    change (∃ s : ℝ≥0, s ≤ T ∧ Function.leftLim g.1 s ≤ futureInf g T s ∧
      R (futureInf g T s - Function.leftLim g.1 s) ∧ R (g.1 s - futureInf g T s)) ↔
      ∃ s : ℝ≥0, s ≤ T ∧ R (futureInf g T s - Function.leftLim g.1 s) ∧
        R (g.1 s - futureInf g T s)
    constructor
    · rintro ⟨s, hs, _, h₁, h₂⟩
      exact ⟨s, hs, h₁, h₂⟩
    · rintro ⟨s, hs, h₁, h₂⟩
      exact ⟨s, hs, (sub_pos.mp (hpos _ h₁)).le, h₁, h₂⟩
  rw [he]
  exact (measurable_extendToDLoc T) (measurableSet_local_descent T hR hpos)

/-- Joint measurability of the signed jump and of the running-supremum increment. -/
theorem measurable_ladder_increments :
    Measurable (fun p : DLoc × ℝ≥0 => p.1.1 p.2 - Function.leftLim p.1.1 p.2) ∧
      Measurable (fun p : DLoc × ℝ≥0 =>
        supRunning p.1 p.2 - Function.leftLim (supRunning p.1) p.2) := by
  have hS := measurable_supRunning_uncurry.comp (measurable_swap (α := DLoc) (β := ℝ≥0))
  exact ⟨DLoc.measurable_eval₂.sub
    (measurable_leftLim_of_cadlag DLoc.measurable_eval₂ fun f : DLoc => f.2),
    hS.sub (measurable_leftLim_of_cadlag hS isCadlag_supRunning)⟩

/-- Paths coinciding on a prefix have the same two left limits there. -/
theorem leftLim_eq_of_prefix {g h : ℝ≥0 → ℝ} (hg : IsCadlag g) (hh : IsCadlag h)
    {T s : ℝ≥0} (hs : s ≤ T) (he : ∀ u, u ≤ T → g u = h u) :
    Function.leftLim g s = Function.leftLim h s := by
  by_cases h0 : s = 0
  · subst s
    rw [leftLim_eq_of_isBot isBot_zero, leftLim_eq_of_isBot isBot_zero]
    exact he 0 hs
  · let _ : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.mpr h0⟩
    apply tendsto_nhds_unique (hg.tendsto_nhdsLT_leftLim s)
    apply (hh.tendsto_nhdsLT_leftLim s).congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact (he u (hu.le.trans hs)).symm

private theorem tendsto_leftLim_right {g : ℝ≥0 → ℝ} {a : ℝ≥0}
    (h : Tendsto g (𝓝[>] a) (𝓝 (g a))) :
    Tendsto (Function.leftLim g) (𝓝[>] a) (𝓝 (g a)) := by
  apply (closed_nhds_basis (g a)).tendsto_right_iff.2
  rintro S ⟨hS, hclosed⟩
  obtain ⟨c, hac, hc⟩ :=
    (mem_nhdsGT_iff_exists_Ioo_subset' (lt_add_one a)).mp (h.eventually hS)
  filter_upwards [Ioo_mem_nhdsGT hac] with x hx
  apply hclosed.mem_of_mapClusterPt (mapClusterPt_leftLim g x)
  filter_upwards [Ioo_mem_nhdsLE_of_mem hx] with y hy using hc hy

/-- The signed jump of a reversed path at a positive time is the original signed jump. -/
theorem leftLim_reversedAt_sub (f : DLoc) {T s : ℝ≥0} (hs : s < T) :
    Function.leftLim (reversedAt T f).1 (T - s) = f.1 T - f.1 s := by
  let v := T - s
  have hv : 0 < v := tsub_pos_of_lt hs
  let _ : (𝓝[<] v).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hv⟩
  apply leftLim_eq_of_tendsto
  have hm : Tendsto (fun u : ℝ≥0 => T - u) (𝓝[<] v) (𝓝[>] s) := by
    have he : T - v = s := tsub_tsub_cancel_of_le hs.le
    rw [← he]
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(continuous_const.sub continuous_id).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact tsub_lt_tsub_left_of_le (show v ≤ T from tsub_le_self) (show u < v from hu)
  apply (tendsto_const_nhds.sub ((tendsto_leftLim_right
    (f.2.isRightContinuous s)).comp hm)).congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  erw [reversedAt_apply, reversedPath, min_eq_left ((show u < v from hu).le.trans
    (show v ≤ T from tsub_le_self))]
  rfl

/-- Prefix record event determined by a shared predicate on the two pieces. -/
def recordEvent (R : ℝ → Prop) (T : ℝ≥0) : Set DLoc :=
  {f | ∃ s : ℝ≥0, s ≤ T ∧
    0 < supRunning f s - Function.leftLim (supRunning f) s ∧
    R (supRunning f s - Function.leftLim (supRunning f) s) ∧
    R ((f.1 s - Function.leftLim f.1 s) -
      (supRunning f s - Function.leftLim (supRunning f) s))}

/-- Positive tests on both pieces of a genuine record give a measurable prefix event. -/
theorem measurableSet_recordEvent {R : ℝ → Prop} (hR : MeasurableSet {x | R x})
    (T : ℝ≥0) : MeasurableSet (recordEvent R T) := by
  apply measurableSet_exists_at_jump (P := fun p =>
    p.2 ≤ T ∧ 0 < supRunning p.1 p.2 - Function.leftLim (supRunning p.1) p.2 ∧
      R (supRunning p.1 p.2 - Function.leftLim (supRunning p.1) p.2) ∧
      R ((p.1.1 p.2 - Function.leftLim p.1.1 p.2) -
        (supRunning p.1 p.2 - Function.leftLim (supRunning p.1) p.2)))
  · exact (measurableSet_le measurable_snd measurable_const).inter
      ((measurableSet_lt measurable_const measurable_ladder_increments.2).inter
        ((measurable_ladder_increments.2 hR).inter
          ((measurable_ladder_increments.1.sub measurable_ladder_increments.2) hR)))
  · intro f s hs he
    have hle : supRunning f s ≤ Function.leftLim (supRunning f) s := by
      rw [supRunning_eq_max_leftLim]
      apply max_le le_rfl
      by_cases h0 : s = 0
      · subst s
        rw [leftLim_eq_of_isBot isBot_zero, supRunning_zero]
      · rw [he]
        exact leftLim_eval_le_leftLim_supRunning f s (pos_iff_ne_zero.mpr h0)
    exact (not_lt_of_ge hle) (sub_pos.mp hs.2.1)

private theorem recordEvent_congr {R : ℝ → Prop} {T : ℝ≥0} {f g : DLoc}
    (h : DLoc.restrict T f = DLoc.restrict T g) :
    f ∈ recordEvent R T ↔ g ∈ recordEvent R T := by
  have he (u : ℝ≥0) (hu : u ≤ T) : f.1 u = g.1 u :=
    congrArg (fun x : D (T : ℝ) ℝ => x ⟨u, u.2, hu⟩) h
  have hS (u : ℝ≥0) (hu : u ≤ T) : supRunning f u = supRunning g u := by
    unfold supRunning
    exact iSup_congr fun v : Iic u => he v (v.2.trans hu)
  have hL (u : ℝ≥0) (hu : u ≤ T) : Function.leftLim f.1 u = Function.leftLim g.1 u :=
    leftLim_eq_of_prefix f.2 g.2 hu he
  have hSL (u : ℝ≥0) (hu : u ≤ T) :
      Function.leftLim (supRunning f) u = Function.leftLim (supRunning g) u :=
    leftLim_eq_of_prefix (isCadlag_supRunning f) (isCadlag_supRunning g) hu hS
  constructor
  · rintro ⟨u, hu, hx⟩
    exact ⟨u, hu, by rwa [← he u hu, ← hL u hu, ← hS u hu, ← hSL u hu]⟩
  · rintro ⟨u, hu, hx⟩
    exact ⟨u, hu, by rwa [he u hu, hL u hu, hS u hu, hSL u hu]⟩

private theorem descentEvent_reversedAt {R : ℝ → Prop} (T : ℝ≥0) (f : DLoc)
    (hpos : ∀ x, R x → 0 < x) (hf : ∀ s, Function.leftLim f.1 s ≤ f.1 s) :
    DLoc.restrict T f ∈ descentEvent R T ↔ reversedAt T f ∈ recordEvent R T := by
  let g := reversedAt T f
  have hJ (s : ℝ≥0) (hs : s < T) :
      g.1 (T - s) - Function.leftLim g.1 (T - s) = f.1 s - Function.leftLim f.1 s := by
    dsimp [g]
    rw [leftLim_reversedAt_sub f hs, reversedAt_apply, reversedPath, min_eq_left tsub_le_self,
      tsub_tsub_cancel_of_le hs.le]
    ring
  have hS (s : ℝ≥0) (hs : s < T) :
      supRunning g (T - s) - Function.leftLim (supRunning g) (T - s) =
      futureInf f T s - min (Function.leftLim f.1 s) (futureInf f T s) := by
    dsimp [g]
    rw [supRunning_reversedAt_window_left f hs.le hf, leftLim_supRunning_reversedAt f hs hf]
    ring
  rw [mem_descentEvent_iff]
  change _ ↔ g ∈ recordEvent R T
  constructor
  · rintro ⟨s, hs, hanc, h₁, h₂⟩
    have hst : s < T := by
      refine lt_of_le_of_ne hs ?_
      rintro rfl
      simpa only [futureInf_self, sub_self, lt_irrefl] using hpos _ h₂
    refine ⟨T - s, tsub_le_self, ?_⟩
    rw [hJ s hst, hS s hst, min_eq_left hanc, sub_sub_sub_cancel_right]
    exact ⟨hpos _ h₁, h₁, h₂⟩
  · rintro ⟨u, hu, hrec, h₁, h₂⟩
    have hup : 0 < u := by
      refine pos_iff_ne_zero.mpr ?_
      rintro rfl
      rw [leftLim_eq_of_isBot isBot_zero, sub_self] at hrec
      exact lt_irrefl _ hrec
    let s := T - u
    have hs : s < T := tsub_lt_self (hup.trans_le hu) hup
    have hsu : T - s = u := tsub_tsub_cancel_of_le hu
    have heS := hS s hs
    have heJ := hJ s hs
    rw [hsu] at heS heJ
    rw [heS] at hrec h₁ h₂
    rw [heJ] at h₂
    have hanc : Function.leftLim f.1 s ≤ futureInf f T s := by
      by_contra! h
      rw [min_eq_right h.le, sub_self] at hrec
      exact lt_irrefl _ hrec
    rw [min_eq_left hanc] at h₁ h₂
    rw [sub_sub_sub_cancel_right] at h₂
    exact ⟨s, hs.le, hanc, h₁, h₂⟩

open scoped ENNReal in
/-- Reversal exchanges the two positive pieces of a descent with the record increment and
the complementary part of the signed jump. The corresponding failure probabilities agree. -/
theorem measure_descent_compl_eq_record {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    (T : ℝ≥0) {R : ℝ → Prop} (hR : MeasurableSet {x | R x}) (hpos : ∀ x, R x → 0 < x) :
    (stableLocalLaw θ : Measure DLoc) (DLoc.restrict T ⁻¹' descentEvent R T)ᶜ =
      (stableLocalLaw θ : Measure DLoc) (recordEvent R T)ᶜ := by
  let P : Measure DLoc := stableLocalLaw θ
  let B := extendToDLoc T ⁻¹' recordEvent R T
  have hB : MeasurableSet B := (measurable_extendToDLoc T) (measurableSet_recordEvent hR T)
  have he (f : DLoc) : DLoc.restrict T f ∈ B ↔ f ∈ recordEvent R T :=
    recordEvent_congr (restrict_extendToDLoc_ladder T (DLoc.restrict T f))
  have hr : (DLoc.restrict T ⁻¹' descentEvent R T)ᶜ =ᵐ[P]
      (fun f => DLoc.restrict T (reversedAt T f)) ⁻¹' Bᶜ := by
    filter_upwards [ae_leftLim_le_stableLocalLaw hθ] with f hf
    exact propext ((descentEvent_reversedAt T f hpos hf).trans (he (reversedAt T f)).symm).not
  have he' : DLoc.restrict T ⁻¹' Bᶜ = (recordEvent R T)ᶜ :=
    Set.ext fun f => (he f).not
  by_cases ht : 0 < T
  · have hm : Measurable (fun f => DLoc.restrict T (reversedAt T f)) :=
      (DLoc.measurable_restrict T).comp
        (measurable_reversedAt_uncurry.comp (measurable_const.prodMk measurable_id))
    rw [measure_congr hr, ← Measure.map_apply hm hB.compl,
      show P.map (fun f => DLoc.restrict T (reversedAt T f)) = P.map (DLoc.restrict T)
        from map_restrict_reversedAt_stableLocalLaw hθ ht,
      Measure.map_apply (DLoc.measurable_restrict T) hB.compl, he']
  · have hzero (f : DLoc) : f ∉ recordEvent R T := by
      rintro ⟨s, hs, h, _, _⟩
      have heq : s = 0 := le_antisymm (hs.trans (le_of_not_gt ht)) bot_le
      subst s
      rw [leftLim_eq_of_isBot isBot_zero, sub_self] at h
      exact lt_irrefl _ h
    apply measure_congr
    filter_upwards [ae_leftLim_le_stableLocalLaw hθ] with f hf
    exact propext
      (iff_of_true (fun h => hzero _ ((descentEvent_reversedAt T f hpos hf).mp h)) (hzero f))

open scoped ENNReal in
/-- Dividing the remaining part of a jump of size `x` by `x` transports Lebesgue measure
on pre-jump gaps in `(0,x)` to `x` times Lebesgue measure on ratios in `[0,1]`. -/
theorem map_ladder_gap_ratio {x : ℝ} (hx : 0 < x) :
    (volume.restrict (Ioo 0 x)).map (fun y => 1 - y / x) =
      ENNReal.ofReal x • (volume.restrict (Icc 0 1)) := by
  let k (y : ℝ) := 1 - y / x
  have hk : Measurable k := by dsimp [k]; fun_prop
  have hpre : k ⁻¹' Icc 0 1 = Icc 0 x := by
    ext y
    change (0 ≤ 1 - y / x ∧ 1 - y / x ≤ 1) ↔ (0 ≤ y ∧ y ≤ x)
    rw [sub_nonneg, sub_le_self_iff, le_div_iff₀ hx, zero_mul, div_le_one hx, and_comm]
  have hm : volume.map k = ENNReal.ofReal x • (volume : Measure ℝ) := by
    have he : k = (fun u : ℝ => 1 - u) ∘ (fun y : ℝ => x⁻¹ * y) := by
      funext y
      simp only [Function.comp_apply, k, div_eq_inv_mul]
    have hsub : Measurable (fun u : ℝ => 1 - u) := measurable_const.sub measurable_id
    have hmul : Measurable (fun y : ℝ => x⁻¹ * y) := measurable_const.mul measurable_id
    rw [he, ← Measure.map_map hsub hmul,
      Real.map_volume_mul_left (inv_ne_zero hx.ne'), Measure.map_smul _ hsub.aemeasurable,
      inv_inv, abs_of_pos hx, (volume.measurePreserving_sub_left (1 : ℝ)).map_eq]
  change (volume.restrict (Ioo 0 x)).map k = _
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc, ← hpre,
    ← Measure.restrict_map hk measurableSet_Icc, hm, Measure.restrict_smul]

/-- Summing Dirac masses over a measurable selection of signed jumps gives a measurable
random measure, even when the number of selected jumps is infinite. -/
theorem measurable_sum_dirac_at_jumps {M : Type*} [MeasurableSpace M]
    {P : DLoc × ℝ≥0 → Prop} {F : DLoc × ℝ≥0 → M}
    (hP : MeasurableSet {p | P p}) (hF : Measurable F)
    (hj : ∀ f s, P (f, s) → 0 < s ∧ f.1 s ≠ Function.leftLim f.1 s) :
    Measurable (fun f : DLoc => Measure.sum (fun s : {s | P (f, s)} =>
      Measure.dirac (F (f, s)))) := by
  classical
  let J (n : ℕ) (f : DLoc) := (localJumpTimeCover n f).untopD 0
  let A (n : ℕ) (f : DLoc) : Prop := P (f, J n f) ∧ ∀ k < n, J k f ≠ J n f
  have hJ (n : ℕ) : Measurable (J n) := (localJumpTimeCover_spec.1 n).untopD 0
  have hA (n : ℕ) : MeasurableSet {f | A n f} := by
    refine ((measurable_id.prodMk (hJ n)) hP).inter ?_
    have hprev : {f | ∀ k < n, J k f ≠ J n f} =
        ⋂ k : {k : ℕ // k < n}, {f | J k f ≠ J n f} := by
      ext f
      exact ⟨fun h => mem_iInter.mpr fun k => h k k.2,
        fun h k hk => mem_iInter.mp h ⟨k, hk⟩⟩
    have hm : MeasurableSet (⋂ k : {k : ℕ // k < n}, {f | J k f ≠ J n f}) :=
      MeasurableSet.iInter fun k => (measurableSet_eq_fun (hJ k) (hJ n)).compl
    change MeasurableSet {f : DLoc | ∀ k < n, J k f ≠ J n f}
    rw [hprev]
    exact hm
  apply Measure.measurable_of_measurable_coe
  intro B hB
  have he (f : DLoc) :
      (Measure.sum (fun s : {s | P (f, s)} => Measure.dirac (F (f, s)))) B =
        ∑' n : ℕ, (if A n f then Measure.dirac (F (f, J n f)) else 0) B := by
    let φ (n : {n : ℕ | A n f}) : {s | P (f, s)} := ⟨J n f, n.2.1⟩
    have hinj : Function.Injective φ := by
      intro n m h
      have hval : J n f = J m f := congrArg Subtype.val h
      apply Subtype.ext
      rcases lt_trichotomy (n : ℕ) m with hlt | he | hgt
      · exact (m.2.2 n hlt hval).elim
      · exact he
      · exact (n.2.2 m hgt hval.symm).elim
    have hsurj : Function.Surjective φ := by
      intro s
      obtain ⟨n, hn⟩ := localJumpTimeCover_spec.2 f s (hj f s s.2).1 (hj f s s.2).2
      have hex : ∃ n, J n f = s := ⟨n, by simp only [J, hn, WithTop.untopD_coe]⟩
      have hN : J (Nat.find hex) f = s := Nat.find_spec hex
      refine ⟨⟨Nat.find hex, ?_⟩, Subtype.ext hN⟩
      refine ⟨?_, fun k hk h => Nat.find_min hex hk (h.trans hN)⟩
      rw [hN]
      exact s.2
    let e := Equiv.ofBijective φ ⟨hinj, hsurj⟩
    rw [Measure.sum_apply _ hB, ← e.tsum_eq]
    change (∑' n : {n : ℕ | A n f}, Measure.dirac (F (f, J n f)) B) = _
    rw [tsum_subtype {n : ℕ | A n f} (fun n => Measure.dirac (F (f, J n f)) B)]
    apply tsum_congr
    intro n
    by_cases hn : A n f <;> simp [hn]
  simp_rw [he]
  apply Measurable.tsum
  intro n
  exact (Measure.measurable_coe hB).comp
    ((Measure.measurable_dirac.comp (hF.comp (measurable_id.prodMk (hJ n)))).ite
      (hA n) measurable_const)

/-- A translated path has the translated left limit at every positive age. -/
theorem leftLim_add_time_of_eq {f g : ℝ≥0 → ℝ} (hf : IsCadlag f) (hg : IsCadlag g)
    {a s : ℝ≥0} {c : ℝ} (hs : 0 < s) (h : ∀ u, f (a + u) = c + g u) :
    Function.leftLim f (a + s) = c + Function.leftLim g s := by
  let _ : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩
  have hmap : Tendsto (a + ·) (𝓝[<] s) (𝓝[<] (a + s)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((continuous_const.add continuous_id).tendsto s).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact add_lt_add_of_le_of_lt le_rfl (show u < s from hu)
  exact tendsto_nhds_unique ((hf.tendsto_nhdsLT_leftLim _).comp hmap)
    ((tendsto_const_nhds.add (hg.tendsto_nhdsLT_leftLim s)).congr fun u => (h u).symm)

/-- The labels at most `z` are exactly the physical times at most the finite inverse. -/
theorem ladder_label_le_iff {θ : ℝ} {f : DLoc} {z T : ℝ≥0}
    (hm : Monotone (supLocalTime θ f)) (hT : supLocalTime θ f T = z)
    (hA : supLocalTimeInverse θ f z = (T : WithTop ℝ≥0)) (s : ℝ≥0) :
    (supLocalTime θ f s).toNNReal ≤ z ↔ s ≤ T := by
  rw [Real.toNNReal_le_iff_le_coe]
  refine ⟨fun hs => ?_, fun hs => (hm hs).trans_eq hT⟩
  apply WithTop.coe_le_coe.mp
  rw [← hA]
  apply le_sInf
  rintro _ ⟨u, rfl, hu⟩
  exact WithTop.coe_le_coe.mpr (le_of_not_gt fun hus => (not_lt_of_ge ((hm hus.le).trans hs)) hu)

/-- The running maximum of a stopped path is the stopped running maximum. -/
theorem supRunning_stopLoc (f : DLoc) (T t : ℝ≥0) :
    supRunning (stopLoc T f) t = supRunning f (min t T) := by
  apply le_antisymm
  · apply supRunning_le
    intro u
    exact eval_le_supRunning f (min_le_min_right T u.2)
  · apply supRunning_le
    intro u
    have hu : (u : ℝ≥0) ≤ t ∧ (u : ℝ≥0) ≤ T := le_min_iff.mp u.2
    have h := eval_le_supRunning (stopLoc T f) hu.1
    change f.1 (min (u : ℝ≥0) T) ≤ _ at h
    rwa [min_eq_left hu.2] at h

/-- Stopping a path preserves its local time throughout the stopped prefix. -/
theorem supLocalTime_stopLoc_prefix (θ : ℝ) (f : DLoc) {T s : ℝ≥0} (hs : s ≤ T) :
    supLocalTime θ (stopLoc T f) s = supLocalTime θ f s := by
  unfold supLocalTime
  have h (k : ℕ) : supOccupation (supEps θ k) (stopLoc T f) s =
      supOccupation (supEps θ k) f s := by
    simpa only [add_zero] using
      (supOccupation_prefix_add_const (g := stopLoc T f) (h := f) (T := s) (c := 0)
        (fun u hu => by change f.1 (min u T) = f.1 u + 0; rw [min_eq_left (hu.trans hs), add_zero])
        (supEps θ k))
  simp only [h]

/-- Restricting a sum of point masses selects exactly the indices with atoms in the set. -/
theorem restrict_sum_dirac_subtype {ι E : Type*} [MeasurableSpace E] (atom : ι → E)
    {C : Set E} (hC : MeasurableSet C) :
    (Measure.sum fun i => Measure.dirac (atom i)).restrict C =
      Measure.sum fun i : {i // atom i ∈ C} => Measure.dirac (atom i) := by
  classical
  ext B hB
  rw [Measure.restrict_apply hB, Measure.sum_apply _ (hB.inter hC), Measure.sum_apply _ hB]
  change _ = ∑' i : {i : ι | atom i ∈ C}, Measure.dirac (atom i) B
  rw [tsum_subtype {i : ι | atom i ∈ C} (fun i => Measure.dirac (atom i) B)]
  apply tsum_congr
  intro i
  rw [Measure.dirac_apply' _ (hB.inter hC)]
  by_cases hi : atom i ∈ C
  · rw [indicator_of_mem (show i ∈ {j | atom j ∈ C} from hi), Measure.dirac_apply' _ hB]
    by_cases h : atom i ∈ B <;> simp [h, hi]
  · rw [indicator_of_notMem (show i ∉ {j | atom j ∈ C} from hi)]
    exact indicator_of_notMem (fun h => hi h.2) _

/-- An equivalence of the indices that preserves their atoms preserves the counting measure. -/
theorem sum_dirac_equiv {ι κ E : Type*} [MeasurableSpace E] (e : ι ≃ κ)
    {a : ι → E} {b : κ → E} (he : ∀ i, a i = b (e i)) :
    (Measure.sum fun i => Measure.dirac (a i)) =
      Measure.sum fun i => Measure.dirac (b i) := by
  ext B hB
  rw [Measure.sum_apply _ hB, Measure.sum_apply _ hB]
  simpa only [he] using e.tsum_eq (fun i => Measure.dirac (b i) B)

open BGW.Probability (windowRestrict windowShift measurable_windowRestrict)

private theorem windowRestrict_of_translated_tail {M : Type*} [MeasurableSpace M]
    {μ ν : Measure (ℝ≥0 × M)} {a b : ℝ≥0} (hab : a ≤ b)
    (h : μ.restrict (Ioi a ×ˢ univ) = ν.map (fun p => (a + p.1, p.2))) :
    windowRestrict a b μ = (windowRestrict 0 (b - a) ν).map (fun p => (a + p.1, p.2)) := by
  have hsub : Ioc a b ×ˢ (univ : Set M) ⊆ Ioi a ×ˢ univ :=
    prod_mono (fun _ hx => hx.1) subset_rfl
  have hm : Measurable (fun p : ℝ≥0 × M => (a + p.1, p.2)) := by fun_prop
  unfold windowRestrict
  rw [← Measure.restrict_restrict_of_subset hsub, h,
    Measure.restrict_map hm (measurableSet_Ioc.prod MeasurableSet.univ)]
  congr 2
  ext p
  simp only [mem_preimage, mem_prod, mem_Ioc, mem_univ, and_true,
    le_tsub_iff_left hab, lt_add_iff_pos_right]

private theorem windowRestrict_of_past {M : Type*} [MeasurableSpace M]
    {μ ν : Measure (ℝ≥0 × M)} {a b z : ℝ≥0} (hb : b ≤ z)
    (h : μ.restrict (Iic z ×ˢ univ) = ν) :
    windowRestrict a b μ = windowRestrict a b ν := by
  have hsub : Ioc a b ×ˢ (univ : Set M) ⊆ Iic z ×ˢ univ :=
    prod_mono (fun _ hx => hx.2.trans hb) subset_rfl
  unfold windowRestrict
  rw [← h, Measure.restrict_restrict_of_subset hsub]

section Windows

variable {M : Type*} [MeasurableSpace M] {θ : ℝ} {ξ : DLoc → Measure (ℝ≥0 × M)}

private noncomputable def futureLadderWindow (a b : ℝ≥0) (ξ : DLoc → Measure (ℝ≥0 × M))
    (f : DLoc) : Measure (ℝ≥0 × M) :=
  (windowRestrict 0 (b - a) (ξ f)).map (fun p => (a + p.1, p.2))

private theorem measurable_futureLadderWindow (hξ : Measurable ξ) (a b : ℝ≥0) :
    Measurable (futureLadderWindow a b ξ) :=
  (Measure.measurable_map _ (by fun_prop)).comp (measurable_windowRestrict hξ _ _)

/-- The whole-path restart law gives stationary marked windows from a pathwise tail identity. -/
theorem stationary_ladderWindows (hθ : 1 < θ ∧ θ ≤ 2) (hξ : Measurable ξ)
    (hfuture : ∀ a : ℝ≥0, ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc),
      (ξ f).restrict (Ioi a ×ˢ univ) =
        (ξ (DLoc.shiftAt (supHitting θ a) f)).map (fun p => (a + p.1, p.2)))
    (a h : ℝ≥0) :
    (stableLocalLaw θ : Measure DLoc).map (fun f => windowShift a (a + h) (ξ f)) =
      (stableLocalLaw θ : Measure DLoc).map (fun f => windowShift 0 h (ξ f)) := by
  have hm : Measurable (fun f => windowShift 0 h (ξ f)) :=
    BGW.Probability.measurable_windowShift hξ _ _
  have he : (fun f => windowShift a (a + h) (ξ f)) =ᵐ[(stableLocalLaw θ : Measure DLoc)]
      (fun f => windowShift 0 h (ξ (DLoc.shiftAt (supHitting θ a) f))) := by
    filter_upwards [hfuture a] with f hf
    have hw := windowRestrict_of_translated_tail
      (le_add_of_nonneg_right (show (0 : ℝ≥0) ≤ h from bot_le)) hf
    simp only [add_tsub_cancel_left] at hw
    unfold windowShift
    rw [hw, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext p
    simp
  rw [Measure.map_congr he]
  change (stableLocalLaw θ : Measure DLoc).map
      ((fun f => windowShift 0 h (ξ f)) ∘ DLoc.shiftAt (supHitting θ a)) = _
  rw [← Measure.map_map hm (DLoc.measurable_shiftAt (isStoppingTime_supHitting θ a)),
    map_shiftAt_supHitting hθ]

/-- An initial point measure read from the stopped path, together with restart of the tail,
gives joint independence of consecutive marked windows. -/
theorem iIndepFun_ladderWindows (hθ : 1 < θ ∧ θ ≤ 2) (hξ : Measurable ξ)
    (hfuture : ∀ a : ℝ≥0, ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc),
      (ξ f).restrict (Ioi a ×ˢ univ) =
        (ξ (DLoc.shiftAt (supHitting θ a) f)).map (fun p => (a + p.1, p.2)))
    (hpast : ∀ a : ℝ≥0, ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc),
      (ξ f).restrict (Iic a ×ˢ univ) = ξ (stopLocAt (supHitting θ a f) f))
    (n : ℕ) (t : Fin (n + 1) → ℝ≥0) (ht : Monotone t) :
    iIndepFun (fun k : Fin n => fun f => windowRestrict (t k.castSucc) (t k.succ) (ξ f))
      (stableLocalLaw θ : Measure DLoc) := by
  classical
  let P : Measure DLoc := stableLocalLaw θ
  let W (k : Fin n) (f : DLoc) := windowRestrict (t k.castSucc) (t k.succ) (ξ f)
  change iIndepFun W P
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro S sets hm
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert k S hlt ih =>
    let a := t k.castSucc
    let b := t k.succ
    let τ := supHitting θ a
    let A : Set DLoc := ⋂ j ∈ S,
      (fun f => windowRestrict (t j.castSucc) (t j.succ) (ξ (stopLocAt (τ f) f))) ⁻¹' sets j
    let B := futureLadderWindow a b ξ ⁻¹' sets k
    have hA : MeasurableSet[(isStoppingTime_supHitting θ a).measurableSpace] A := by
      apply MeasurableSet.biInter S.countable_toSet
      intro j hj
      exact ((measurable_windowRestrict hξ _ _).comp
        (measurable_stopLocAt_stopped (isStoppingTime_supHitting θ a)))
        (hm j (Finset.mem_insert_of_mem hj))
    have hB : MeasurableSet B :=
      measurable_futureLadderWindow hξ a b (hm k (Finset.mem_insert_self _ _))
    have heA : (⋂ j ∈ S, W j ⁻¹' sets j) =ᵐ[P] A := by
      filter_upwards [hpast a] with f hf
      apply propext
      simp only [A, mem_iInter, mem_preimage]
      apply forall_congr'
      intro j
      apply forall_congr'
      intro hj
      have hjk : j.succ ≤ k.castSucc := by exact_mod_cast hlt j hj
      rw [show W j f = _ from windowRestrict_of_past (ht hjk) hf]
    have heB : W k ⁻¹' sets k =ᵐ[P] DLoc.shiftAt τ ⁻¹' B := by
      filter_upwards [hfuture a] with f hf
      simp only [B, mem_preimage]
      rw [show W k f = _ from windowRestrict_of_translated_tail
        (ht (Fin.castSucc_le_succ k)) hf]
      rfl
    have hfact := (indep_shiftAt_supHitting hθ a) A (DLoc.shiftAt τ ⁻¹' B) hA ⟨B, hB, rfl⟩
    simp only [Kernel.const_apply, ae_dirac_eq, Filter.eventually_pure] at hfact
    have he : (W k ⁻¹' sets k ∩ ⋂ j ∈ S, W j ⁻¹' sets j) =ᵐ[P]
        A ∩ (DLoc.shiftAt τ ⁻¹' B) := by
      filter_upwards [heA, heB] with f h₁ h₂
      simp only [mem_inter_iff, h₁, h₂, and_comm]
    have hk : k ∉ S := fun hj => (lt_irrefl k) (hlt k hj)
    rw [Finset.prod_insert hk, Finset.set_biInter_insert, measure_congr he, hfact,
      ← measure_congr heA, ← measure_congr heB,
      ih (fun j hj => hm j (Finset.mem_insert_of_mem hj)), mul_comm]

end Windows

end BGW.StableTrees
