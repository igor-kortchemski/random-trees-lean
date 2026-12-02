/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Looptrees.ExcursionCoding
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.Order.LeftRight

/-!
# The coded looptree quotient and its actual loops

The loop pseudodistance on coding times is separated to obtain the coded looptree. First
passage below a jump level parametrizes the corresponding circle isometrically.
-/

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped Classical
open BGW.Skorokhod

namespace BGW.Looptrees

/-! ## Q. Quotient -/

private theorem continuousAt_loopDist_same_aux (f : D 1 ℝ) (hf : IsLoopExcursion f)
    (a : unitInterval) : ContinuousAt (fun t => excursionLoopDist f a t) a := by
  rw [continuousAt_iff_continuous_left_right]
  constructor
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨r, hr, hlocal⟩ := exists_local_path_ball f a (half_pos hε)
    refine ⟨r, hr, ?_⟩
    intro t ht hdist
    change t ≤ a at ht
    rcases ht.eq_or_lt with rfl | hta
    · simpa [excursionLoopDist_self f hf] using hε
    · have hft : f t ≤ Function.leftLim f a + ε / 4 := by
        have hclose := (hlocal t hdist).1 hta
        rw [Real.dist_eq] at hclose
        linarith [(abs_lt.mp hclose).2]
      have hinf : Function.leftLim f a - ε / 4 ≤ excursionInf f t a := by
        apply le_excursionInf_aux f hta.le
        intro u hu
        by_cases hua : u = a
        · subst u
          linarith [hf.2.2.2 a]
        · have hualt : u < a := lt_of_le_of_ne hu.2 hua
          have hudist : dist u a ≤ dist t a := by
            rw [Subtype.dist_eq, Subtype.dist_eq]
            change |(u : ℝ) - (a : ℝ)| ≤ |(t : ℝ) - (a : ℝ)|
            rw [abs_of_nonpos (sub_nonpos.mpr (show (u : ℝ) ≤ (a : ℝ) from hu.2)),
              abs_of_nonpos (sub_nonpos.mpr (show (t : ℝ) ≤ (a : ℝ) from ht))]
            have htu : (t : ℝ) ≤ (u : ℝ) := hu.1
            linarith only [htu]
          have hclose := (hlocal u (hudist.trans_lt hdist)).1 hualt
          rw [Real.dist_eq] at hclose
          linarith [(abs_lt.mp hclose).1]
      rw [excursionLoopDist_self f hf, Real.dist_eq, sub_zero,
        abs_of_nonneg (excursionLoopDist_nonneg f hf a t),
        excursionLoopDist_comm f hf a t]
      linarith [excursionLoopDist_le_control f hf t a hta]
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨r, hr, hlocal⟩ := exists_local_path_ball f a (half_pos hε)
    refine ⟨r, hr, ?_⟩
    intro t ht hdist
    change a ≤ t at ht
    rcases ht.eq_or_lt with heq | hat
    · have : t = a := heq.symm
      subst t
      simpa [excursionLoopDist_self f hf] using hε
    · have hleft : Function.leftLim f t ≤ f a + ε / 4 := by
        have hnebot : NeBot (𝓝[Iio t] t) := by
          rw [← mem_closure_iff_nhdsWithin_neBot, closure_Iio'
            (Set.Iio_nonempty.mpr (not_isMin_iff.mpr ⟨a, hat⟩))]
          exact Set.mem_Iic.mpr le_rfl
        let _ := hnebot
        apply le_of_tendsto ((isCadlag f).tendsto_nhdsLT_leftLim t)
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hat)] with u hut hau
        have hudist : dist u a ≤ dist t a := by
          rw [Subtype.dist_eq, Subtype.dist_eq]
          change |(u : ℝ) - (a : ℝ)| ≤ |(t : ℝ) - (a : ℝ)|
          rw [abs_of_nonneg (sub_nonneg.mpr (show (a : ℝ) ≤ (u : ℝ) from hau.le)),
            abs_of_nonneg (sub_nonneg.mpr (show (a : ℝ) ≤ (t : ℝ) from ht))]
          have hut' : (u : ℝ) < (t : ℝ) := hut
          linarith only [hut']
        have hclose := (hlocal u (hudist.trans_lt hdist)).2 hau.le
        rw [Real.dist_eq] at hclose
        linarith [(abs_lt.mp hclose).2]
      have hinf : f a - ε / 4 ≤ excursionInf f a t := by
        apply le_excursionInf_aux f hat.le
        intro u hu
        have hudist : dist u a ≤ dist t a := by
          rw [Subtype.dist_eq, Subtype.dist_eq]
          change |(u : ℝ) - (a : ℝ)| ≤ |(t : ℝ) - (a : ℝ)|
          rw [abs_of_nonneg (sub_nonneg.mpr (show (a : ℝ) ≤ (u : ℝ) from hu.1)),
            abs_of_nonneg (sub_nonneg.mpr (show (a : ℝ) ≤ (t : ℝ) from ht))]
          have hut : (u : ℝ) ≤ (t : ℝ) := hu.2
          linarith only [hut]
        have hclose := (hlocal u (hudist.trans_lt hdist)).2 hu.1
        rw [Real.dist_eq] at hclose
        linarith [(abs_lt.mp hclose).1]
      rw [excursionLoopDist_self f hf, Real.dist_eq, sub_zero,
        abs_of_nonneg (excursionLoopDist_nonneg f hf a t)]
      linarith [excursionLoopDist_le_control f hf a t hat]

/-- Joint continuity in ordinary time topology. The right case in [CurienKortchemski2014] l. 430
must read sₙ>s; no sequence-direction hypothesis is hidden here ([CurienKortchemski2014] l.
420–430). -/
theorem continuous_excursionLoopDist (f : D 1 ℝ) (hf : IsLoopExcursion f) :
    Continuous (fun p : unitInterval × unitInterval => excursionLoopDist f p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨a, b⟩
  have ha : Tendsto (fun p : unitInterval × unitInterval => excursionLoopDist f a p.1)
      (𝓝 (a, b)) (𝓝 0) := by
    have h : ContinuousAt (fun p : unitInterval × unitInterval => excursionLoopDist f a p.1)
        (a, b) := (continuousAt_loopDist_same_aux f hf a).fst'
    change Tendsto (fun p : unitInterval × unitInterval => excursionLoopDist f a p.1)
      (𝓝 (a, b)) (𝓝 (excursionLoopDist f a a)) at h
    simpa [excursionLoopDist_self f hf] using h
  have hb : Tendsto (fun p : unitInterval × unitInterval => excursionLoopDist f b p.2)
      (𝓝 (a, b)) (𝓝 0) := by
    have h : ContinuousAt (fun p : unitInterval × unitInterval => excursionLoopDist f b p.2)
        (a, b) := (continuousAt_loopDist_same_aux f hf b).snd'
    change Tendsto (fun p : unitInterval × unitInterval => excursionLoopDist f b p.2)
      (𝓝 (a, b)) (𝓝 (excursionLoopDist f b b)) at h
    simpa [excursionLoopDist_self f hf] using h
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) (by simpa using ha.add hb)
  rw [Real.dist_eq]
  have h₁ := excursionLoopDist_triangle f hf p.1 a p.2
  have h₂ := excursionLoopDist_triangle f hf a b p.2
  have h₃ := excursionLoopDist_triangle f hf a p.1 b
  have h₄ := excursionLoopDist_triangle f hf p.1 p.2 b
  have hc₁ := excursionLoopDist_comm f hf p.1 a
  have hc₂ := excursionLoopDist_comm f hf p.2 b
  calc
    |excursionLoopDist f p.1 p.2 - excursionLoopDist f a b| ≤
        excursionLoopDist f a p.1 + excursionLoopDist f b p.2 := by
      apply abs_le.mpr
      constructor <;> linarith
    _ = excursionLoopDist f a p.1 + excursionLoopDist f b p.2 := rfl

/-- Fresh carrier for the pseudometric; never replaces the metric on times
([CurienKortchemski2014] l. 435–439). -/
structure LoopCodingPoint (e : LoopExcursion) where
  /-- Represented time ([CurienKortchemski2014] l. 435–439). -/
  time : unitInterval

/-- The fresh carrier contains time zero ([CurienKortchemski2014] l. 435–439). -/
instance LoopCodingPoint.instNonempty (e : LoopExcursion) : Nonempty (LoopCodingPoint e) := ⟨⟨0⟩⟩

/-- The coding pseudometric, with explicit body ([CurienKortchemski2014] l. 412–416). -/
instance LoopCodingPoint.instPseudoMetricSpace (e : LoopExcursion) :
    PseudoMetricSpace (LoopCodingPoint e) where
  dist s t := excursionLoopDist e.1 s.time t.time
  dist_self s := excursionLoopDist_self e.1 e.2 s.time
  dist_comm s t := excursionLoopDist_comm e.1 e.2 s.time t.time
  dist_triangle s t u := excursionLoopDist_triangle e.1 e.2 s.time t.time u.time

/-- Separation quotient, carrying Mathlib's canonical metric ([CurienKortchemski2014] l.
435–439). -/
abbrev CodedLooptree (e : LoopExcursion) := SeparationQuotient (LoopCodingPoint e)

/-- Projection from the usual unit interval ([CurienKortchemski2014] l. 439). -/
def looptreeProjection (e : LoopExcursion) (t : unitInterval) : CodedLooptree e :=
  SeparationQuotient.mk (⟨t⟩ : LoopCodingPoint e)

/-- The quotient is nonempty ([CurienKortchemski2014] l. 435–439). -/
instance CodedLooptree.instNonempty (e : LoopExcursion) : Nonempty (CodedLooptree e) :=
  ⟨looptreeProjection e 0⟩

/-- The projection is onto ([CurienKortchemski2014] l. 439). -/
theorem looptreeProjection_surjective (e : LoopExcursion) :
    Function.Surjective (looptreeProjection e) := by
  intro x
  obtain ⟨⟨t⟩, rfl⟩ := SeparationQuotient.surjective_mk x
  exact ⟨t, rfl⟩

/-- Exact quotient distance ([CurienKortchemski2014] l. 435–439). -/
theorem dist_looptreeProjection (e : LoopExcursion) (s t : unitInterval) :
    dist (looptreeProjection e s) (looptreeProjection e t) = excursionLoopDist e.1 s t := by
  exact SeparationQuotient.dist_mk _ _

/-- The quotient identifies exactly the zero-distance pairs ([CurienKortchemski2014] l. 435–439). -/
theorem looptreeProjection_eq_iff (e : LoopExcursion) (s t : unitInterval) :
    looptreeProjection e s = looptreeProjection e t ↔ excursionLoopDist e.1 s t = 0 := by
  exact SeparationQuotient.mk_eq_mk.trans Metric.inseparable_iff

/-- Ordinary-time continuity of the projection ([CurienKortchemski2014] l. 439). -/
theorem continuous_looptreeProjection (e : LoopExcursion) : Continuous (looptreeProjection e) := by
  rw [continuous_iff_continuousAt]
  intro a
  have hd : ContinuousAt (fun t => excursionLoopDist e.1 a t) a :=
    (continuous_excursionLoopDist e.1 e.2).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)
  rw [Metric.continuousAt_iff] at hd ⊢
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := hd ε hε
  refine ⟨δ, hδ, fun {t} ht => ?_⟩
  rw [dist_looptreeProjection, excursionLoopDist_comm e.1 e.2 t a]
  simpa [excursionLoopDist_self e.1 e.2, Real.dist_eq,
    abs_of_nonneg (excursionLoopDist_nonneg e.1 e.2 a t)] using hclose ht

/-- Compactness through the continuous surjection, with a real instance body
([CurienKortchemski2014] l. 439). -/
instance CodedLooptree.instCompactSpace (e : LoopExcursion) : CompactSpace (CodedLooptree e) :=
  Function.Surjective.compactSpace (continuous_looptreeProjection e)
    (looptreeProjection_surjective e)


/-! ## L. Actual loops -/

/-- First weak downward passage time, used for u∈[0,Δ_s]; the endpoint u=0 gives s
([CurienKortchemski2014] l. 443). -/
def loopPassageTime (f : D 1 ℝ) (s : unitInterval) (u : ℝ) : unitInterval :=
  sInf {t | s ≤ t ∧ f t ≤ f s - u}

/-- Passage reaches the level without overshoot; the raw coordinate at u=0 is Δ_s
([CurienKortchemski2014] l. 443). -/
theorem loopPassageTime_spec (e : LoopExcursion) (s : unitInterval)
    (hs : 0 < excursionJump e.1 s) (u : ℝ) (hu : u ∈ Icc 0 (excursionJump e.1 s)) :
    e.1 (loopPassageTime e.1 s u) = e.1 s - u ∧
    excursionAncestor e.1 s (loopPassageTime e.1 s u) ∧
    excursionAncestorCoord e.1 s (loopPassageTime e.1 s u) = excursionJump e.1 s - u := by
  have _ : 0 < excursionJump e.1 s := hs
  let A : Set unitInterval := {t | s ≤ t ∧ e.1 t ≤ e.1 s - u}
  let p : unitInterval := sInf A
  change e.1 p = e.1 s - u ∧ excursionAncestor e.1 s p ∧
    excursionAncestorCoord e.1 s p = excursionJump e.1 s - u
  have hleft_nonneg : 0 ≤ Function.leftLim e.1 s := leftLim_nonneg_aux e.1 e.2 s
  have htarget_nonneg : 0 ≤ e.1 s - u := by
    have hjump : u ≤ e.1 s - Function.leftLim e.1 s := hu.2
    linarith
  have hAne : A.Nonempty := by
    refine ⟨1, le_top, ?_⟩
    change e.1 1 ≤ e.1 s - u
    rw [e.2.2.1]
    exact htarget_nonneg
  have hbdd : BddBelow A := ⟨0, fun _ _ => zero_le⟩
  obtain ⟨x, _, hxlim, hxmem⟩ := exists_seq_tendsto_sInf hAne hbdd
  have hxge (n : ℕ) : p ≤ x n := csInf_le hbdd (hxmem n)
  have hxwithin : Tendsto x atTop (𝓝[Ici p] p) :=
    tendsto_nhdsWithin_iff.mpr ⟨hxlim, Eventually.of_forall hxge⟩
  have hright : ContinuousWithinAt e.1 (Ici p) p :=
    continuousWithinAt_Ioi_iff_Ici.mp ((isCadlag e.1).isRightContinuous p)
  have hlimf : Tendsto (fun n => e.1 (x n)) atTop (𝓝 (e.1 p)) :=
    hright.tendsto.comp hxwithin
  have hp_le : e.1 p ≤ e.1 s - u :=
    le_of_tendsto hlimf (Eventually.of_forall fun n => (hxmem n).2)
  have hsp : s ≤ p := le_csInf hAne fun _ hq => hq.1
  have hbefore {q : unitInterval} (hsq : s ≤ q) (hqp : q < p) : e.1 s - u < e.1 q := by
    have hqnot : q ∉ A := fun hq => (not_le_of_gt hqp) (csInf_le hbdd hq)
    exact lt_of_not_ge fun hle => hqnot ⟨hsq, hle⟩
  have hvalue : e.1 p = e.1 s - u := by
    by_cases hu0 : u = 0
    · have hps : p = s := by
        apply le_antisymm
        · apply csInf_le hbdd
          exact ⟨le_rfl, by simp [hu0]⟩
        · exact hsp
      calc
        e.1 p = e.1 s := congrArg e.1 hps
        _ = e.1 s - u := by simp [hu0]
    · have hupos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
      have hslt : s < p := by
        apply lt_of_le_of_ne hsp
        intro hsp'
        have hp_le' : e.1 s ≤ e.1 s - u := by
          calc
            e.1 s = e.1 p := congrArg e.1 hsp'
            _ ≤ e.1 s - u := hp_le
        linarith
      have hleft : e.1 s - u ≤ Function.leftLim e.1 p := by
        have hnebot : NeBot (𝓝[Iio p] p) := by
          rw [← mem_closure_iff_nhdsWithin_neBot, closure_Iio'
            (Set.Iio_nonempty.mpr (not_isMin_iff.mpr ⟨s, hslt⟩))]
          exact Set.mem_Iic.mpr le_rfl
        let _ := hnebot
        apply ge_of_tendsto ((isCadlag e.1).tendsto_nhdsLT_leftLim p)
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hslt)] with q hqp hsq
        exact (hbefore hsq.le hqp).le
      exact le_antisymm hp_le (hleft.trans (e.2.2.2.2 p))
  have hanc : excursionAncestor e.1 s p := by
    refine ⟨hsp, ?_⟩
    have hleft_eq : Function.leftLim e.1 s = e.1 s - excursionJump e.1 s := by
      dsimp [excursionJump]
      ring
    rw [hleft_eq]
    apply le_excursionInf_aux e.1 hsp
    intro q hq
    by_cases hqp : q = p
    · subst q
      rw [hvalue]
      have hjump : u ≤ e.1 s - Function.leftLim e.1 s := hu.2
      dsimp [excursionJump]
      linarith
    · have hqlt : q < p := lt_of_le_of_ne hq.2 hqp
      have hlt := hbefore hq.1 hqlt
      have hjump : u ≤ e.1 s - Function.leftLim e.1 s := hu.2
      dsimp [excursionJump]
      linarith
  have hinf : excursionInf e.1 s p = e.1 s - u := by
    apply le_antisymm
    · have hle := excursionInf_le_aux e.1 e.2 (s := s) (t := p) (u := p) ⟨hsp, le_rfl⟩
      rwa [hvalue] at hle
    · apply le_excursionInf_aux e.1 hsp
      intro q hq
      by_cases hqp : q = p
      · subst q
        exact hvalue.ge
      · exact (hbefore hq.1 (lt_of_le_of_ne hq.2 hqp)).le
  refine ⟨hvalue, hanc, ?_⟩
  rw [excursionAncestorCoord, hinf]
  dsimp [excursionJump]
  ring

/-- Explicit zero endpoint, where s remains ancestral to all later passage times
([CurienKortchemski2014] l. 443). -/
theorem loopPassageTime_zero (e : LoopExcursion) (s : unitInterval) :
    loopPassageTime e.1 s 0 = s := by
  change sInf {t | s ≤ t ∧ e.1 t ≤ e.1 s - 0} = s
  have hmem : s ∈ {t | s ≤ t ∧ e.1 t ≤ e.1 s - 0} := ⟨le_rfl, by simp⟩
  have hbdd : BddBelow {t | s ≤ t ∧ e.1 t ≤ e.1 s - 0} := ⟨0, fun _ _ => zero_le⟩
  exact le_antisymm (csInf_le hbdd hmem) (le_csInf ⟨s, hmem⟩ fun _ ht => ht.1)


private theorem loopPassageTime_lt_value_aux (e : LoopExcursion) (s : unitInterval)
    (u : ℝ) {q : unitInterval} (hsq : s ≤ q)
    (hqp : q < loopPassageTime e.1 s u) : e.1 s - u < e.1 q := by
  have hbdd : BddBelow {t | s ≤ t ∧ e.1 t ≤ e.1 s - u} := ⟨0, fun _ _ => zero_le⟩
  exact lt_of_not_ge fun hle => (not_le_of_gt hqp) (csInf_le hbdd ⟨hsq, hle⟩)

private theorem totalCoord_passage_eq_zero_of_lt_aux (e : LoopExcursion) (s : unitInterval)
    (hs : 0 < excursionJump e.1 s) (u : ℝ) (hu : u ∈ Icc 0 (excursionJump e.1 s))
    {r : unitInterval} (hsr : s < r) :
    excursionTotalCoord e.1 r (loopPassageTime e.1 s u) = 0 := by
  let p := loopPassageTime e.1 s u
  have hspec := loopPassageTime_spec e s hs u hu
  by_cases hrp : excursionAncestor e.1 r p
  · have hleft : e.1 s - u ≤ Function.leftLim e.1 r := by
      have hnebot : NeBot (𝓝[Iio r] r) := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Iio'
          (Set.Iio_nonempty.mpr (not_isMin_iff.mpr ⟨s, hsr⟩))]
        exact Set.mem_Iic.mpr le_rfl
      let _ := hnebot
      apply ge_of_tendsto ((isCadlag e.1).tendsto_nhdsLT_leftLim r)
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hsr)] with q hqr hsq
      exact (loopPassageTime_lt_value_aux e s u hsq.le (hqr.trans_le hrp.1)).le
    have hinf : excursionInf e.1 r p ≤ e.1 s - u := by
      have hle := excursionInf_le_aux e.1 e.2 (s := r) (t := p) (u := p) ⟨hrp.1, le_rfl⟩
      rwa [hspec.1] at hle
    have hraw : excursionAncestorCoord e.1 r p = 0 := by
      dsimp [excursionAncestorCoord]
      have hlow := hrp.2
      linarith
    rw [(excursionTotalCoord_spec e.1 e.2 r p).2.1 hrp, hraw]
  · exact (excursionTotalCoord_spec e.1 e.2 r p).2.2.1 hrp

private theorem totalCoord_passage_eq_of_lt_aux (e : LoopExcursion) {r s : unitInterval}
    (hrs : r < s) (hs : 0 < excursionJump e.1 s) (u v : ℝ)
    (hu : u ∈ Icc 0 (excursionJump e.1 s)) (hv : v ∈ Icc 0 (excursionJump e.1 s)) :
    excursionTotalCoord e.1 r (loopPassageTime e.1 s u) =
      excursionTotalCoord e.1 r (loopPassageTime e.1 s v) := by
  let pu := loopPassageTime e.1 s u
  let pv := loopPassageTime e.1 s v
  have huSpec := loopPassageTime_spec e s hs u hu
  have hvSpec := loopPassageTime_spec e s hs v hv
  by_cases hru : excursionAncestor e.1 r pu
  · have hrsAnc : excursionAncestor e.1 r s :=
      excursionAncestor_chain e.1 e.2 r s pu hru huSpec.2.1 hrs.le
    have hrv : excursionAncestor e.1 r pv :=
      excursionAncestor_trans e.1 e.2 r s pv hrsAnc hvSpec.2.1
    have hinfu : excursionInf e.1 r pu = excursionInf e.1 r s :=
      excursionInf_eq_of_ancestor_chain_aux e.1 e.2 hru huSpec.2.1 hrs
    have hinfv : excursionInf e.1 r pv = excursionInf e.1 r s :=
      excursionInf_eq_of_ancestor_chain_aux e.1 e.2 hrv hvSpec.2.1 hrs
    rw [(excursionTotalCoord_spec e.1 e.2 r pu).2.1 hru,
      (excursionTotalCoord_spec e.1 e.2 r pv).2.1 hrv]
    dsimp [excursionAncestorCoord]
    rw [hinfu, hinfv]
  · have hrv : ¬ excursionAncestor e.1 r pv := by
      intro hrv
      have hrsAnc : excursionAncestor e.1 r s :=
        excursionAncestor_chain e.1 e.2 r s pv hrv hvSpec.2.1 hrs.le
      exact hru (excursionAncestor_trans e.1 e.2 r s pu hrsAnc huSpec.2.1)
    rw [(excursionTotalCoord_spec e.1 e.2 r pu).2.2.1 hru,
      (excursionTotalCoord_spec e.1 e.2 r pv).2.2.1 hrv]

/-- Loop distances, including u=0 and both identified endpoints; stated for all pairs,
which in particular covers 0≤u≤v≤Δ_s ([CurienKortchemski2014] l. 443). -/
theorem dist_looptreeProjection_passage (e : LoopExcursion) (s : unitInterval)
    (hs : 0 < excursionJump e.1 s) (u v : ℝ)
    (hu : u ∈ Icc 0 (excursionJump e.1 s)) (hv : v ∈ Icc 0 (excursionJump e.1 s)) :
    dist (looptreeProjection e (loopPassageTime e.1 s u))
      (looptreeProjection e (loopPassageTime e.1 s v)) =
        loopCircleDist (excursionJump e.1 s) u v := by
  have huSpec := loopPassageTime_spec e s hs u hu
  have hvSpec := loopPassageTime_spec e s hs v hv
  rw [dist_looptreeProjection, excursionLoopDist]
  calc
    (∑' r, excursionLoopTerm e.1 (loopPassageTime e.1 s u)
        (loopPassageTime e.1 s v) r) =
        excursionLoopTerm e.1 (loopPassageTime e.1 s u)
          (loopPassageTime e.1 s v) s := by
      apply tsum_eq_single s
      intro r hrs
      rcases lt_trichotomy r s with hrs' | rfl | hrs'
      · rw [excursionLoopTerm, totalCoord_passage_eq_of_lt_aux e hrs' hs u v hu hv]
        exact (loopCircleDist_laws (excursionJump e.1 r)
          ((excursionJump_nonneg e.1 e.2).1 r) _ _ _
          (excursionTotalCoord_spec e.1 e.2 r (loopPassageTime e.1 s v)).1
          (excursionTotalCoord_spec e.1 e.2 r (loopPassageTime e.1 s v)).1
          (excursionTotalCoord_spec e.1 e.2 r (loopPassageTime e.1 s v)).1).2.1
      · exact (hrs rfl).elim
      · rw [excursionLoopTerm, totalCoord_passage_eq_zero_of_lt_aux e s hs u hu hrs',
          totalCoord_passage_eq_zero_of_lt_aux e s hs v hv hrs']
        exact (loopCircleDist_laws (excursionJump e.1 r)
          ((excursionJump_nonneg e.1 e.2).1 r) 0 0 0
          ⟨le_rfl, ((excursionJump_nonneg e.1 e.2).1 r)⟩
          ⟨le_rfl, ((excursionJump_nonneg e.1 e.2).1 r)⟩
          ⟨le_rfl, ((excursionJump_nonneg e.1 e.2).1 r)⟩).2.1
    _ = loopCircleDist (excursionJump e.1 s) (excursionJump e.1 s - u)
        (excursionJump e.1 s - v) := by
      rw [excursionLoopTerm,
        (excursionTotalCoord_spec e.1 e.2 s (loopPassageTime e.1 s u)).2.1 huSpec.2.1,
        (excursionTotalCoord_spec e.1 e.2 s (loopPassageTime e.1 s v)).2.1 hvSpec.2.1,
        huSpec.2.2, hvSpec.2.2]
    _ = loopCircleDist (excursionJump e.1 s) u v :=
      (loopCircleDist_endpoints (excursionJump e.1 s) hs.le u v hu hv).2.1


/-- Actual isometric circle embedding with the prescribed passage parametrization;
no injectivity claim for the closed interval itself ([CurienKortchemski2014] l. 443). -/
theorem exists_loop_isometry (e : LoopExcursion) (s : unitInterval) (hs : 0 < excursionJump e.1 s) :
    ∃ Φ : AddCircle (excursionJump e.1 s) → CodedLooptree e, Isometry Φ ∧
      ∀ u : ℝ, u ∈ Icc 0 (excursionJump e.1 s) →
        Φ (u : AddCircle (excursionJump e.1 s)) =
          looptreeProjection e (loopPassageTime e.1 s u) := by
  let J := excursionJump e.1 s
  let _ : Fact (0 < J) := ⟨hs⟩
  let Φ : AddCircle J → CodedLooptree e := AddCircle.liftIco J 0
    (fun u => looptreeProjection e (loopPassageTime e.1 s u))
  have hΦ {u : ℝ} (hu : u ∈ Ico 0 (0 + J)) :
      Φ (u : AddCircle J) = looptreeProjection e (loopPassageTime e.1 s u) := by
    exact AddCircle.liftIco_coe_apply hu
  refine ⟨Φ, ?_, ?_⟩
  · apply Isometry.of_dist_eq
    intro x y
    let u : ℝ := (AddCircle.equivIco J 0 x : ℝ)
    let v : ℝ := (AddCircle.equivIco J 0 y : ℝ)
    have hu : u ∈ Ico 0 (0 + J) := (AddCircle.equivIco J 0 x).2
    have hv : v ∈ Ico 0 (0 + J) := (AddCircle.equivIco J 0 y).2
    have hx : (u : AddCircle J) = x := AddCircle.coe_equivIco
    have hy : (v : AddCircle J) = y := AddCircle.coe_equivIco
    have huIcc : u ∈ Icc 0 J := ⟨hu.1, by simpa using hu.2.le⟩
    have hvIcc : v ∈ Icc 0 J := ⟨hv.1, by simpa using hv.2.le⟩
    rw [← hx, ← hy, hΦ hu, hΦ hv, dist_looptreeProjection_passage e s hs u v huIcc hvIcc,
      loopCircleDist_eq_addCircle_dist J hs u v huIcc hvIcc]
  · intro u hu
    by_cases huJ : u = J
    · subst u
      have hcoe : (J : AddCircle J) = 0 := by
        simp
      rw [hcoe]
      have hzero : (0 : ℝ) ∈ Ico 0 (0 + J) := ⟨le_rfl, by rw [zero_add]; exact hs⟩
      have hzeroApp : Φ 0 = looptreeProjection e (loopPassageTime e.1 s 0) := by
        convert hΦ hzero using 1
      rw [hzeroApp]
      apply eq_of_dist_eq_zero
      have h0 : (0 : ℝ) ∈ Icc 0 J := ⟨le_rfl, hs.le⟩
      have hJ : J ∈ Icc 0 J := ⟨hs.le, le_rfl⟩
      rw [dist_looptreeProjection_passage e s hs 0 J h0 hJ]
      exact (loopCircleDist_endpoints J hs.le 0 0 h0 h0).1
    · have hult : u < 0 + J := by simpa using lt_of_le_of_ne hu.2 huJ
      exact hΦ ⟨hu.1, hult⟩

end BGW.Looptrees
