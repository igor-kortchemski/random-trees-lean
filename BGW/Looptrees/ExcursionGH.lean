/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Skorokhod.JumpEnumeration
public import BGW.Looptrees.ExcursionQuotient
public import Mathlib.Topology.MetricSpace.GromovHausdorff

/-!
# Gromov–Hausdorff measurability of coded looptrees

This file measures the loop-distance sum, constructs finite dyadic GH approximants,
and obtains the looptree GH map as their pointwise limit without using stable trees.
-/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical NNReal
open BGW.Skorokhod

namespace BGW.Looptrees

/-- Local Borel structure, matching RootedUnderlyingGH.lean:31.
Blueprint §4. -/
local instance ghMeasurableSpace : MeasurableSpace GromovHausdorff.GHSpace :=
  borel GromovHausdorff.GHSpace

/-- Compatibility of the local structure with the metric topology.
Blueprint §4. -/
local instance ghBorelSpace : BorelSpace GromovHausdorff.GHSpace := ⟨rfl⟩

private theorem measurable_excursionInf_aux :
    Measurable (fun p : D 1 ℝ × (unitInterval × unitInterval) =>
      excursionInf p.1 p.2.1 p.2.2) := by
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense unitInterval
  let : Countable S := hSc
  let sample (f : D 1 ℝ) (s t : unitInterval) : Option S → ℝ
    | none => f t
    | some q => if s ≤ q.1 ∧ q.1 ≤ t then f q.1 else f t
  have hb (f : D 1 ℝ) (s t : unitInterval) : BddBelow (Set.range (sample f s t)) := by
    apply (isBounded_range f).bddBelow.mono
    rintro _ ⟨q, rfl⟩
    cases q with
    | none => exact ⟨t, rfl⟩
    | some q =>
      dsimp [sample]
      split_ifs
      · exact ⟨q.1, rfl⟩
      · exact ⟨t, rfl⟩
  have heq (f : D 1 ℝ) (s t : unitInterval) (hst : s ≤ t) :
      excursionInf f s t = ⨅ q, sample f s t q := by
    have himg : BddBelow (f '' Icc s t) :=
      (isBounded_range f).bddBelow.mono (image_subset_range _ _)
    have hne : (f '' Icc s t).Nonempty := ⟨f t, t, ⟨hst, le_rfl⟩, rfl⟩
    apply le_antisymm
    · apply le_ciInf
      intro q
      apply csInf_le himg
      cases q with
      | none => exact ⟨t, ⟨hst, le_rfl⟩, rfl⟩
      | some q =>
        dsimp [sample]
        split_ifs with h
        · exact ⟨q.1, h, rfl⟩
        · exact ⟨t, ⟨hst, le_rfl⟩, rfl⟩
    · apply le_csInf hne
      rintro _ ⟨u, hu, rfl⟩
      by_cases hut : u = t
      · subst u
        exact ciInf_le (hb f s t) none
      · have hut' : u < t := lt_of_le_of_ne hu.2 hut
        obtain ⟨v, _hvanti, hvwin, hvlim⟩ := hSd.exists_seq_strictAnti_tendsto_of_lt hut'
        have hlim : Tendsto (fun n => f (v n)) atTop (𝓝 (f u)) := by
          apply (continuousWithinAt_Ioi_iff_Ici.mp
            ((isCadlag f).isRightContinuous u)).tendsto.comp
          exact tendsto_nhdsWithin_iff.mpr
            ⟨hvlim, Eventually.of_forall fun n => (hvwin n).1.1.le⟩
        apply ge_of_tendsto hlim
        apply Eventually.of_forall
        intro n
        have hmem : v n ∈ S := (hvwin n).2
        have hwin : s ≤ v n ∧ v n ≤ t :=
          ⟨hu.1.trans (hvwin n).1.1.le, (hvwin n).1.2.le⟩
        simpa [sample, hwin] using (ciInf_le (hb f s t) (some ⟨v n, hmem⟩))
  have hsample (q : Option S) :
      Measurable (fun p : D 1 ℝ × (unitInterval × unitInterval) =>
        sample p.1 p.2.1 p.2.2 q) := by
    have ht : Measurable (fun p : D 1 ℝ × (unitInterval × unitInterval) => p.1 p.2.2) :=
      BGW.Skorokhod.measurable_eval₂.comp (measurable_fst.prodMk measurable_snd.snd)
    cases q with
    | none => exact ht
    | some q =>
      have hc : Measurable
          (fun _ : D 1 ℝ × (unitInterval × unitInterval) => ((q.1 : unitInterval) : ℝ)) :=
        measurable_const
      have hsR : Measurable
          (fun p : D 1 ℝ × (unitInterval × unitInterval) => (p.2.1 : ℝ)) :=
        measurable_subtype_coe.comp measurable_snd.fst
      have htR : Measurable
          (fun p : D 1 ℝ × (unitInterval × unitInterval) => (p.2.2 : ℝ)) :=
        measurable_subtype_coe.comp measurable_snd.snd
      have hwin : MeasurableSet {p : D 1 ℝ × (unitInterval × unitInterval) |
          p.2.1 ≤ q.1 ∧ q.1 ≤ p.2.2} :=
        (measurableSet_le hsR hc).inter (measurableSet_le hc htR)
      exact Measurable.ite hwin
        ((BGW.Skorokhod.measurable_eval q.1).comp measurable_fst) ht
  have hrep : (fun p : D 1 ℝ × (unitInterval × unitInterval) =>
      excursionInf p.1 p.2.1 p.2.2) =
      fun p => if p.2.1 ≤ p.2.2 then ⨅ q, sample p.1 p.2.1 p.2.2 q else 0 := by
    funext p
    split_ifs with h
    · exact heq _ _ _ h
    · simp [excursionInf, Icc_eq_empty_of_lt (lt_of_not_ge h)]
  rw [hrep]
  exact Measurable.ite (measurableSet_le measurable_snd.fst measurable_snd.snd)
    (Measurable.iInf hsample) measurable_const

/-- Excursion hypotheses form a Borel event; needed for the off-excursion branch.
[CurienKortchemski2014] l. 326–332; blueprint §5. -/
theorem measurableSet_isLoopExcursion : MeasurableSet {f : D 1 ℝ | IsLoopExcursion f} := by
  have heq : {f : D 1 ℝ | IsLoopExcursion f} =
      {f | f 0 = 0} ∩ {f | f 1 = 0} ∩
      {f | 0 ≤ excursionInf f 0 1} ∩
      {f | ∀ n, Function.leftLim f (unitJumpTimeCover n f) ≤
        f (unitJumpTimeCover n f)} := by
    ext f
    simp only [mem_ofPred_eq, mem_inter_iff]
    constructor
    · rintro ⟨h0, h1, hnonneg, hj⟩
      refine ⟨⟨⟨h0, h1⟩, ?_⟩, fun n => hj _⟩
      apply le_csInf
      · exact ⟨f 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
      · rintro _ ⟨t, _ht, rfl⟩
        exact hnonneg t
    · rintro ⟨⟨⟨h0, h1⟩, hinf⟩, hj⟩
      refine ⟨h0, h1, ?_, ?_⟩
      · intro t
        apply le_trans hinf
        apply csInf_le
        · exact (isBounded_range f).bddBelow.mono (image_subset_range _ _)
        · exact ⟨t, ⟨t.2.1, t.2.2⟩, rfl⟩
      · intro t
        by_contra h
        have hne : f t ≠ Function.leftLim f t := fun heq => h (heq ▸ le_rfl)
        obtain ⟨n, hn⟩ := unitJumpTimeCover_spec.2 f t hne
        exact h (hn ▸ hj n)
  rw [heq]
  apply MeasurableSet.inter
  · apply MeasurableSet.inter
    · apply MeasurableSet.inter
      · exact measurableSet_eq_fun (BGW.Skorokhod.measurable_eval 0) measurable_const
      · exact measurableSet_eq_fun (BGW.Skorokhod.measurable_eval 1) measurable_const
    · have htime : Measurable
          (fun _ : D 1 ℝ => ((0 : unitInterval), (1 : unitInterval))) := measurable_const
      have hp : Measurable (fun f : D 1 ℝ =>
          (f, ((0 : unitInterval), (1 : unitInterval)))) := measurable_id.prodMk htime
      have hc := measurable_excursionInf_aux.comp hp
      have hinf : Measurable (fun f : D 1 ℝ => excursionInf f 0 1) := by
        change Measurable (fun f : D 1 ℝ => excursionInf f 0 1) at hc
        exact hc
      exact measurableSet_le measurable_const hinf
  · simp only [ofPred_forall]
    apply MeasurableSet.iInter
    intro n
    exact measurableSet_le
      (measurable_unitLeftLim.comp (measurable_id.prodMk (unitJumpTimeCover_spec.1 n)))
      (BGW.Skorokhod.measurable_eval₂.comp
        (measurable_id.prodMk (unitJumpTimeCover_spec.1 n)))

/-- Joint interval-infimum measurability, including s>t (sInf empty = 0).
[CurienKortchemski2014] l. 339; blueprint §5. -/
theorem measurable_excursionInf :
    Measurable (fun p : D 1 ℝ × (unitInterval × unitInterval) =>
      excursionInf p.1 p.2.1 p.2.2) :=
  measurable_excursionInf_aux

/-- Joint measurability of one circle contribution, before any uncountable summation.
[CurienKortchemski2014] l. 367–387; blueprint §5. -/
theorem measurable_excursionLoopTerm :
    Measurable (fun p : D 1 ℝ × (unitInterval × unitInterval × unitInterval) =>
      excursionLoopTerm p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hjump : Measurable (fun p : D 1 ℝ × unitInterval => excursionJump p.1 p.2) :=
    BGW.Skorokhod.measurable_eval₂.sub measurable_unitLeftLim
  have coord : Measurable (fun p : D 1 ℝ × (unitInterval × unitInterval) =>
      excursionTotalCoord p.1 p.2.1 p.2.2) := by
    have hl : Measurable (fun p : D 1 ℝ × (unitInterval × unitInterval) =>
        Function.leftLim p.1 p.2.1) :=
      measurable_unitLeftLim.comp (measurable_fst.prodMk measurable_snd.fst)
    exact Measurable.ite (measurableSet_le measurable_snd.fst measurable_snd.snd)
      ((measurable_excursionInf.sub hl).max measurable_const) measurable_const
  have hs : Measurable (fun p : D 1 ℝ × (unitInterval × unitInterval × unitInterval) =>
      excursionTotalCoord p.1 p.2.2.2 p.2.1) :=
    coord.comp (measurable_fst.prodMk (measurable_snd.snd.snd.prodMk measurable_snd.fst))
  have ht : Measurable (fun p : D 1 ℝ × (unitInterval × unitInterval × unitInterval) =>
      excursionTotalCoord p.1 p.2.2.2 p.2.2.1) :=
    coord.comp (measurable_fst.prodMk
      (measurable_snd.snd.snd.prodMk measurable_snd.snd.fst))
  have hj : Measurable (fun p : D 1 ℝ × (unitInterval × unitInterval × unitInterval) =>
      excursionJump p.1 p.2.2.2) :=
    hjump.comp (measurable_fst.prodMk measurable_snd.snd.snd)
  have habs := continuous_abs.measurable.comp (hs.sub ht)
  exact habs.min (hj.sub habs)

/-- First occurrence only; deduplicate before summing. The covering sequence is not
asserted injective. [CurienKortchemski2014] l. 375–387; blueprint §5. -/
def enumeratedLoopTerm (n : ℕ) (f : D 1 ℝ) (s t : unitInterval) : ℝ :=
  if ∀ k < n, unitJumpTimeCover k f ≠ unitJumpTimeCover n f then
    excursionLoopTerm f s t (unitJumpTimeCover n f) else 0

/-- Measurable enumerated summand for variable endpoints.
[CurienKortchemski2014] l. 375–387; blueprint §5. -/
theorem measurable_enumeratedLoopTerm (n : ℕ) :
    Measurable (fun p : D 1 ℝ × (unitInterval × unitInterval) =>
      enumeratedLoopTerm n p.1 p.2.1 p.2.2) := by
  have hfirst : MeasurableSet {p : D 1 ℝ × (unitInterval × unitInterval) |
      ∀ k < n, unitJumpTimeCover k p.1 ≠ unitJumpTimeCover n p.1} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      (measurableSet_eq_fun
        ((unitJumpTimeCover_spec.1 k).comp measurable_fst)
        ((unitJumpTimeCover_spec.1 n).comp measurable_fst)).compl
  exact Measurable.ite hfirst
    (measurable_excursionLoopTerm.comp (measurable_fst.prodMk
      (measurable_snd.fst.prodMk (measurable_snd.snd.prodMk
        ((unitJumpTimeCover_spec.1 n).comp measurable_fst))))) measurable_const

private theorem dedup_hasSum {α : Type*} [DecidableEq α] (a : α → ℝ) (τ : ℕ → α)
    (hcover : Function.support a ⊆ Set.range τ) (ha : Summable a) :
    HasSum (fun n => if ∀ k < n, τ k ≠ τ n then a (τ n) else 0) (∑' x, a x) := by
  let E : ℕ → ℝ := fun n => if ∀ k < n, τ k ≠ τ n then a (τ n) else 0
  let φ : Function.support E → α := fun n => τ n
  have hfirst {n} (hn : E n ≠ 0) : ∀ k < n, τ k ≠ τ n := by
    by_contra h
    exact hn (ite_eq_right h)
  have hval {n} (hn : E n ≠ 0) : E n = a (τ n) := ite_eq_left (hfirst hn)
  have hinj : Function.Injective φ := by
    intro n m heq
    apply Subtype.ext
    by_contra hnm
    rcases lt_or_gt_of_ne hnm with hlt | hgt
    · exact hfirst m.2 n hlt heq
    · exact hfirst n.2 m hgt heq.symm
  have hsurj : Function.support a ⊆ Set.range φ := by
    intro x hx
    obtain ⟨n₀, hn₀⟩ := hcover hx
    have hex : ∃ n, τ n = x := ⟨n₀, hn₀⟩
    let n := Nat.find hex
    have hn : τ n = x := Nat.find_spec hex
    have hfn : ∀ k < n, τ k ≠ τ n := by
      intro k hk he
      exact Nat.find_min hex hk (he.trans hn)
    have hEn : E n = a x := by dsimp [E]; rw [ite_eq_left hfn, hn]
    refine ⟨⟨n, fun hz => hx (hEn ▸ hz)⟩, hn⟩
  exact (hasSum_iff_hasSum_of_ne_zero_bij φ hinj hsurj
    (fun n => (hval n.2).symm)).mp ha.hasSum

private theorem term_zero_of_no_jump (e : LoopExcursion) (s t r : unitInterval)
    (hj : e.1 r = Function.leftLim e.1 r) : excursionLoopTerm e.1 s t r = 0 := by
  have hΔ : excursionJump e.1 r = 0 := by simp [excursionJump, hj]
  have hs := (excursionTotalCoord_spec e.1 e.2 r s).1
  have ht := (excursionTotalCoord_spec e.1 e.2 r t).1
  rw [hΔ] at hs ht
  have hsz : excursionTotalCoord e.1 r s = 0 := le_antisymm hs.2 hs.1
  have htz : excursionTotalCoord e.1 r t = 0 := le_antisymm ht.2 ht.1
  simp [excursionLoopTerm, hΔ, hsz, htz, loopCircleDist]

/-- Reindex the summable excursion terms without repetitions; no exhaustion premise.
[CurienKortchemski2014] l. 375–405; blueprint §5. -/
theorem enumeratedLoopTerm_hasSum (e : LoopExcursion) (s t : unitInterval) :
    HasSum (fun n => enumeratedLoopTerm n e.1 s t) (excursionLoopDist e.1 s t) := by
  change HasSum (fun n => if ∀ k < n, unitJumpTimeCover k e.1 ≠ unitJumpTimeCover n e.1
    then excursionLoopTerm e.1 s t (unitJumpTimeCover n e.1) else 0)
    (∑' r, excursionLoopTerm e.1 s t r)
  apply dedup_hasSum _ (fun n => unitJumpTimeCover n e.1) _
    (summable_excursionLoopTerm _ e.2 s t)
  intro r hr
  exact unitJumpTimeCover_spec.2 e.1 r (fun hj => hr (term_zero_of_no_jump e s t r hj))

private theorem dedup_tsum {α : Type*} [DecidableEq α] (a : α → ℝ) (τ : ℕ → α)
    (hcover : Function.support a ⊆ Set.range τ) :
    (∑' n, if ∀ k < n, τ k ≠ τ n then a (τ n) else 0) = ∑' x, a x := by
  let E : ℕ → ℝ := fun n => if ∀ k < n, τ k ≠ τ n then a (τ n) else 0
  let φ : Function.support E → α := fun n => τ n
  have hfirst {n} (hn : E n ≠ 0) : ∀ k < n, τ k ≠ τ n := by
    by_contra h
    exact hn (ite_eq_right h)
  have hval {n} (hn : E n ≠ 0) : E n = a (τ n) := ite_eq_left (hfirst hn)
  have hinj : Function.Injective φ := by
    intro n m heq
    apply Subtype.ext
    by_contra hnm
    rcases lt_or_gt_of_ne hnm with hlt | hgt
    · exact hfirst m.2 n hlt heq
    · exact hfirst n.2 m hgt heq.symm
  have hsurj : Function.support a ⊆ Set.range φ := by
    intro x hx
    obtain ⟨n₀, hn₀⟩ := hcover hx
    have hex : ∃ n, τ n = x := ⟨n₀, hn₀⟩
    let n := Nat.find hex
    have hn : τ n = x := Nat.find_spec hex
    have hfn : ∀ k < n, τ k ≠ τ n := by
      intro k hk he
      exact Nat.find_min hex hk (he.trans hn)
    have hEn : E n = a x := by dsimp [E]; rw [ite_eq_left hfn, hn]
    refine ⟨⟨n, fun hz => hx (hEn ▸ hz)⟩, hn⟩
  exact (tsum_eq_tsum_of_ne_zero_bij φ hinj hsurj (fun n => (hval n.2).symm)).symm

private theorem raw_term_zero_of_no_jump (f : D 1 ℝ) (s t r : unitInterval)
    (hj : f r = Function.leftLim f r) : excursionLoopTerm f s t r = 0 := by
  have htotal (u : unitInterval) : excursionTotalCoord f r u = 0 := by
    by_cases hru : r ≤ u
    · have hb : BddBelow (f '' Icc r u) :=
        (isBounded_range f).bddBelow.mono (image_subset_range _ _)
      have hi : excursionInf f r u ≤ f r := csInf_le hb ⟨r, ⟨le_rfl, hru⟩, rfl⟩
      simp only [excursionTotalCoord, ite_eq_left hru, excursionAncestorCoord]
      exact max_eq_right (sub_nonpos.mpr (hj ▸ hi))
    · simp [excursionTotalCoord, hru]
  simp [excursionLoopTerm, htotal, excursionJump, hj, loopCircleDist]

/-- Joint measurability of the raw totalized sum on every cadlag path. This makes
no metric or summability claim off excursions: reindexing preserves Mathlib's totalized
tsum, including nonsummable cases. [CurienKortchemski2014] l. 375–387; blueprint §5. -/
theorem measurable_excursionLoopDist_raw :
    Measurable (fun p : D 1 ℝ × (unitInterval × unitInterval) =>
      excursionLoopDist p.1 p.2.1 p.2.2) := by
  have heq : (fun p : D 1 ℝ × (unitInterval × unitInterval) =>
      excursionLoopDist p.1 p.2.1 p.2.2) =
      fun p => ∑' n, enumeratedLoopTerm n p.1 p.2.1 p.2.2 := by
    funext p
    apply Eq.symm
    change (∑' n, if ∀ k < n, unitJumpTimeCover k p.1 ≠ unitJumpTimeCover n p.1 then
      excursionLoopTerm p.1 p.2.1 p.2.2 (unitJumpTimeCover n p.1) else 0) =
      ∑' r, excursionLoopTerm p.1 p.2.1 p.2.2 r
    apply dedup_tsum
    intro r hr
    exact unitJumpTimeCover_spec.2 p.1 r
      (fun hj => hr (raw_term_zero_of_no_jump p.1 _ _ r hj))
  rw [heq]
  exact Measurable.tsum measurable_enumeratedLoopTerm

/-- Joint distance measurability on bundled excursions and ordinary coding times.
[CurienKortchemski2014] l. 375–387; blueprint §5. -/
theorem measurable_excursionLoopDist :
    Measurable (fun p : LoopExcursion × (unitInterval × unitInterval) =>
      excursionLoopDist p.1.1 p.2.1 p.2.2) := by
  exact measurable_excursionLoopDist_raw.comp
    ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)

/-- Equivalent moving-time form used to measure finite distance matrices.
[CurienKortchemski2014] l. 375–387; blueprint §5. -/
theorem measurable_excursionLoopDist_at {Ω : Type*} [MeasurableSpace Ω]
    (f : Ω → D 1 ℝ) (s t : Ω → unitInterval)
    (hf : Measurable f) (hs : Measurable s) (ht : Measurable t) :
    Measurable (fun ω => excursionLoopDist (f ω) (s ω) (t ω)) := by
  exact measurable_excursionLoopDist_raw.comp (hf.prodMk (hs.prodMk ht))

/-- The GH class of the coded looptree; the one-point space off loop excursions.
[CurienKortchemski2014] l. 435–439; blueprint §4 and §6. -/
-- The requested bare PUnit leaves an unresolved source-universe metavariable.
-- Minimal elaboration fix: PUnit.{1} : Type, with no mathematical change.
noncomputable def looptreeGH (f : D 1 ℝ) : GromovHausdorff.GHSpace :=
  if h : IsLoopExcursion f then GromovHausdorff.toGHSpace (CodedLooptree ⟨f, h⟩)
  else GromovHausdorff.toGHSpace PUnit.{1}

/-- Finite pseudodistance matrices, allowing zero distances between distinct labels.
The finite-matrix construction in blueprint §5; [CurienKortchemski2014] l. 435–439. -/
abbrev FiniteLoopMatrix (n : ℕ) :=
  {d : Fin (n+1) → Fin (n+1) → ℝ //
    (∀ i, d i i = 0) ∧ (∀ i j, d i j = d j i) ∧
    (∀ i j k, d i k ≤ d i j + d j k)}

/-- Fresh finite carrier; never install a new metric on Fin itself.
Blueprint §5; [CurienKortchemski2014] l. 435–439. -/
structure FiniteLoopPoint {n : ℕ} (d : FiniteLoopMatrix n) where
  /-- Matrix label. Blueprint §5. -/
  label : Fin (n+1)

/-- Matrix pseudometric with its actual distance body.
Blueprint §5. -/
instance {n : ℕ} (d : FiniteLoopMatrix n) : PseudoMetricSpace (FiniteLoopPoint d) where
  dist x y := d.1 x.label y.label
  dist_self x := d.2.1 x.label
  dist_comm x y := d.2.2.1 x.label y.label
  dist_triangle x y z := d.2.2.2 x.label y.label z.label

/-- Finiteness of the fresh carrier. Blueprint §5. -/
instance {n : ℕ} (d : FiniteLoopMatrix n) : Finite (FiniteLoopPoint d) :=
  Finite.of_injective (fun x => x.label) (by intro x y h; cases x; cases y; cases h; rfl)

/-- Nonempty label set. Blueprint §5. -/
instance {n : ℕ} (d : FiniteLoopMatrix n) : Nonempty (FiniteLoopPoint d) := ⟨⟨0⟩⟩

/-- Finite separated quotient. Blueprint §5. -/
instance {n : ℕ} (d : FiniteLoopMatrix n) : Finite (SeparationQuotient (FiniteLoopPoint d)) :=
  Finite.of_surjective SeparationQuotient.mk SeparationQuotient.surjective_mk

/-- GH class of the separated finite pseudometric matrix, with explicit body.
Blueprint §5; [CurienKortchemski2014] l. 435–439. -/
def finiteLoopMatrixGH {n : ℕ} (d : FiniteLoopMatrix n) : GromovHausdorff.GHSpace :=
  GromovHausdorff.toGHSpace (SeparationQuotient (FiniteLoopPoint d))

private theorem dist_toGHSpace (X Y : Type*) [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    dist (GromovHausdorff.toGHSpace X) (GromovHausdorff.toGHSpace Y) =
      GromovHausdorff.ghDist X Y := rfl

private theorem finiteLoopMatrixGH_dist_le {n : ℕ} (d d' : FiniteLoopMatrix n) :
    dist (finiteLoopMatrixGH d) (finiteLoopMatrixGH d') ≤ 3 * dist d d' / 2 := by
  rw [finiteLoopMatrixGH, finiteLoopMatrixGH, dist_toGHSpace]
  let rep : SeparationQuotient (FiniteLoopPoint d) → FiniteLoopPoint d :=
    fun x => Classical.choose (SeparationQuotient.surjective_mk x)
  have hrep (x : SeparationQuotient (FiniteLoopPoint d)) : SeparationQuotient.mk (rep x) = x :=
    Classical.choose_spec (SeparationQuotient.surjective_mk x)
  let s : Set (SeparationQuotient (FiniteLoopPoint d)) := Set.univ
  let Φ : s → SeparationQuotient (FiniteLoopPoint d') :=
    fun x => SeparationQuotient.mk ⟨(rep x.1).label⟩
  have hentry (i j : Fin (n+1)) : |d.1 i j - d'.1 i j| ≤ dist d d' := by
    rw [← Real.dist_eq]
    calc
      dist (d.1 i j) (d'.1 i j) ≤ dist (d.1 i) (d'.1 i) := dist_le_pi_dist _ _ j
      _ ≤ dist d.1 d'.1 := dist_le_pi_dist _ _ i
      _ = dist d d' := rfl
  have hΦdist (x y : s) : dist (Φ x) (Φ y) = d'.1 (rep x.1).label (rep y.1).label := rfl
  have hxdist (x y : s) : dist x.1 y.1 = d.1 (rep x.1).label (rep y.1).label := by
    conv_lhs => rw [← hrep x.1, ← hrep y.1]
    rfl
  calc
    GromovHausdorff.ghDist (SeparationQuotient (FiniteLoopPoint d))
        (SeparationQuotient (FiniteLoopPoint d')) ≤ 0 + dist d d' / 2 + dist d d' := by
      refine GromovHausdorff.ghDist_le_of_approx_subsets Φ ?_ ?_ ?_
      · intro x
        exact ⟨x, Set.mem_univ _, by simp⟩
      · intro z
        obtain ⟨w, rfl⟩ := SeparationQuotient.surjective_mk z
        let x : SeparationQuotient (FiniteLoopPoint d) :=
          SeparationQuotient.mk (⟨w.label⟩ : FiniteLoopPoint d)
        refine ⟨⟨x, Set.mem_univ _⟩, ?_⟩
        have hzero : d.1 w.label (rep x).label = 0 := by
          have h := hrep x
          change SeparationQuotient.mk (rep x) =
            SeparationQuotient.mk (⟨w.label⟩ : FiniteLoopPoint d) at h
          have hi := SeparationQuotient.mk_eq_mk.mp h
          rw [d.2.2.1 w.label (rep x).label]
          exact Metric.inseparable_iff.mp hi
        change dist (SeparationQuotient.mk w)
          (SeparationQuotient.mk ⟨(rep x).label⟩) ≤ dist d d'
        change d'.1 w.label (rep x).label ≤ dist d d'
        have h := (abs_le.mp (hentry w.label (rep x).label)).1
        have hnonneg : 0 ≤ d'.1 w.label (rep x).label := by
          change 0 ≤ dist (⟨w.label⟩ : FiniteLoopPoint d')
            (⟨(rep x).label⟩ : FiniteLoopPoint d')
          exact dist_nonneg
        rw [hzero] at h
        linarith
      · intro x y
        change |dist x.1 y.1 - dist (Φ x) (Φ y)| ≤ dist d d'
        rw [hxdist, hΦdist]
        exact hentry _ _
    _ = 3 * dist d d' / 2 := by ring

/-- Dependence on finitely many matrix entries is continuous, including degeneracies.
Blueprint §5. -/
theorem continuous_finiteLoopMatrixGH (n : ℕ) :
    Continuous (@finiteLoopMatrixGH n) := by
  rw [continuous_iff_continuousAt]
  intro d
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε / 2, by positivity, ?_⟩
  intro d' hd
  have hb := finiteLoopMatrixGH_dist_le d' d
  calc
    dist (finiteLoopMatrixGH d') (finiteLoopMatrixGH d) ≤ 3 * dist d' d / 2 := hb
    _ < ε := by linarith

/-- Deterministic dyadic labels including both endpoints.
[CurienKortchemski2014] l. 439; blueprint §5. -/
def loopDyadicTime (n : ℕ) (i : Fin (2^n+1)) : unitInterval :=
  ⟨(i : ℝ) / (2^n : ℕ), by positivity, by
    apply (div_le_one (by positivity : (0 : ℝ) < (2^n : ℕ))).mpr
    exact_mod_cast (Nat.le_of_lt_succ i.isLt)⟩

/-- The actual finite distance matrix; zero matrix off excursions.
[CurienKortchemski2014] l. 375–387, 439; blueprint §5. -/
def loopDyadicMatrix (n : ℕ) (f : D 1 ℝ) : FiniteLoopMatrix (2^n) :=
  if h : IsLoopExcursion f then
    ⟨fun i j => excursionLoopDist f (loopDyadicTime n i) (loopDyadicTime n j),
      (fun i => excursionLoopDist_self f h _),
      (fun i j => excursionLoopDist_comm f h _ _),
      (fun i j k => excursionLoopDist_triangle f h _ _ _)⟩
  else ⟨fun _ _ => 0, (fun _ => rfl), (fun _ _ => rfl), (by intros; simp)⟩

/-- Matrix measurability uses the Borel excursion event and measurable distance entries.
[CurienKortchemski2014] l. 375–387, 439; blueprint §5. -/
theorem measurable_loopDyadicMatrix (n : ℕ) : Measurable (loopDyadicMatrix n) := by
  classical
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  have hentry := measurable_excursionLoopDist_at (fun f => f)
    (fun _ => loopDyadicTime n i) (fun _ => loopDyadicTime n j)
    measurable_id measurable_const measurable_const
  have hm : Measurable (fun f => if IsLoopExcursion f then
      excursionLoopDist f (loopDyadicTime n i) (loopDyadicTime n j) else 0) :=
    Measurable.ite measurableSet_isLoopExcursion hentry
      (measurable_const : Measurable (fun _ : D 1 ℝ => (0 : ℝ)))
  have heq : (fun f => (loopDyadicMatrix n f).1 i j) =
      (fun f => if IsLoopExcursion f then
        excursionLoopDist f (loopDyadicTime n i) (loopDyadicTime n j) else 0) := by
    funext f
    by_cases hf : IsLoopExcursion f <;> simp [loopDyadicMatrix, hf]
  change Measurable (fun f => (loopDyadicMatrix n f).1 i j)
  rw [heq]
  exact hm

/-- Actual finite GH approximation; the zero matrix separates to one point.
[CurienKortchemski2014] l. 435–439; blueprint §5. -/
def loopGridGH (n : ℕ) (f : D 1 ℝ) : GromovHausdorff.GHSpace :=
  finiteLoopMatrixGH (loopDyadicMatrix n f)

/-- Measurability of each finite GH class.
[CurienKortchemski2014] l. 435–439; blueprint §5. -/
theorem measurable_loopGridGH (n : ℕ) : Measurable (loopGridGH n) := by
  exact (continuous_finiteLoopMatrixGH (2^n)).measurable.comp (measurable_loopDyadicMatrix n)

private theorem exists_loopDyadicTime_dist_le (n : ℕ) (t : unitInterval) :
    ∃ i : Fin (2^n+1), dist t (loopDyadicTime n i) ≤ 1 / (2^n : ℕ) := by
  have hN : (0 : ℝ) < (2^n : ℕ) := by positivity
  have hx : 0 ≤ (t : ℝ) * (2^n : ℕ) := mul_nonneg t.2.1 hN.le
  have hxN : (t : ℝ) * (2^n : ℕ) ≤ (2^n : ℕ) := by
    simpa using mul_le_mul_of_nonneg_right t.2.2 (Nat.cast_nonneg (2^n))
  let k := Nat.floor ((t : ℝ) * (2^n : ℕ))
  have hkN : k ≤ 2^n := Nat.floor_le_of_le hxN
  let i : Fin (2^n+1) := ⟨k, Nat.lt_succ_of_le hkN⟩
  refine ⟨i, ?_⟩
  have hk : (k : ℝ) ≤ (t : ℝ) * (2^n : ℕ) := Nat.floor_le hx
  have hk1 : (t : ℝ) * (2^n : ℕ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hb : |(t : ℝ) * (2^n : ℕ) - (k : ℝ)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  rw [Subtype.dist_eq, Real.dist_eq]
  change |(t : ℝ) - (k : ℝ) / (2^n : ℕ)| ≤ 1 / (2^n : ℕ)
  calc
    |(t : ℝ) - (k : ℝ) / (2^n : ℕ)| =
        |((t : ℝ) * (2^n : ℕ) - (k : ℝ)) / (2^n : ℕ)| := by
      congr 1
      field_simp
    _ = |(t : ℝ) * (2^n : ℕ) - (k : ℝ)| / (2^n : ℕ) := by
      rw [abs_div, abs_of_pos hN]
    _ ≤ 1 / (2^n : ℕ) := (div_le_div_iff_of_pos_right hN).2 hb

/-- Pointwise GH convergence via continuity, compactness, and dyadic density;
off excursions both sides are the one-point class. No coding continuity is assumed.
[CurienKortchemski2014] l. 439; blueprint §5. -/
theorem tendsto_loopGridGH (f : D 1 ℝ) :
    Tendsto (fun n => loopGridGH n f) atTop (𝓝 (looptreeGH f)) := by
  classical
  by_cases hf : IsLoopExcursion f
  · let e : LoopExcursion := ⟨f, hf⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hu : UniformContinuous (looptreeProjection e) :=
      CompactSpace.uniformContinuous_of_continuous (continuous_looptreeProjection e)
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp hu (ε / 2) (by linarith)
    have hinv : Tendsto (fun n : ℕ => (1 / (2^n : ℕ) : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt _root_.one_lt_two)
    have hev : ∀ᶠ n in atTop, (1 / (2^n : ℕ) : ℝ) < δ :=
      (tendsto_order.1 hinv).2 δ hδ
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    refine ⟨N, fun n hn => ?_⟩
    have hnδ : (1 / (2^n : ℕ) : ℝ) < δ := hN n hn
    simp only [looptreeGH, dite_eq_left hf]
    rw [loopGridGH, finiteLoopMatrixGH, dist_toGHSpace]
    let d : FiniteLoopMatrix (2^n) := loopDyadicMatrix n f
    let rep : SeparationQuotient (FiniteLoopPoint d) → FiniteLoopPoint d :=
      fun x => Classical.choose (SeparationQuotient.surjective_mk x)
    have hrep (x : SeparationQuotient (FiniteLoopPoint d)) :
        SeparationQuotient.mk (rep x) = x := Classical.choose_spec
      (SeparationQuotient.surjective_mk x)
    let s : Set (SeparationQuotient (FiniteLoopPoint d)) := Set.univ
    let Φ : s → CodedLooptree e :=
      fun x => looptreeProjection e (loopDyadicTime n (rep x.1).label)
    have hxdist (x y : s) : dist x.1 y.1 = d.1 (rep x.1).label (rep y.1).label := by
      conv_lhs => rw [← hrep x.1, ← hrep y.1]
      rfl
    have hΦdist (x y : s) :
        dist (Φ x) (Φ y) = d.1 (rep x.1).label (rep y.1).label := by
      change dist (looptreeProjection e (loopDyadicTime n (rep x.1).label))
        (looptreeProjection e (loopDyadicTime n (rep y.1).label)) = _
      rw [dist_looptreeProjection]
      simp [d, loopDyadicMatrix, hf, e]
    calc
      GromovHausdorff.ghDist (SeparationQuotient (FiniteLoopPoint d)) (CodedLooptree e) ≤
          0 + 0 / 2 + ε / 2 := by
        refine GromovHausdorff.ghDist_le_of_approx_subsets Φ ?_ ?_ ?_
        · intro x
          exact ⟨x, Set.mem_univ _, by simp⟩
        · intro x
          obtain ⟨t, rfl⟩ := looptreeProjection_surjective e x
          obtain ⟨i, hi⟩ := exists_loopDyadicTime_dist_le n t
          let y : SeparationQuotient (FiniteLoopPoint d) :=
            SeparationQuotient.mk (⟨i⟩ : FiniteLoopPoint d)
          refine ⟨⟨y, Set.mem_univ _⟩, ?_⟩
          have hjy : Φ ⟨y, Set.mem_univ _⟩ =
              looptreeProjection e (loopDyadicTime n i) := by
            change looptreeProjection e (loopDyadicTime n (rep y).label) = _
            apply (looptreeProjection_eq_iff e _ _).mpr
            have heq : d.1 (rep y).label i = 0 := by
              have h := hrep y
              change SeparationQuotient.mk (rep y) =
                SeparationQuotient.mk (⟨i⟩ : FiniteLoopPoint d) at h
              exact Metric.inseparable_iff.mp (SeparationQuotient.mk_eq_mk.mp h)
            simpa [d, loopDyadicMatrix, hf, e] using heq
          rw [hjy]
          exact (huc (hi.trans_lt hnδ)).le
        · intro x y
          change |dist x.1 y.1 - dist (Φ x) (Φ y)| ≤ 0
          rw [hxdist, hΦdist, sub_self, abs_zero]
      _ = ε / 2 := by ring
      _ < ε := by linarith
  · have hpoint (n : ℕ) : loopGridGH n f = GromovHausdorff.toGHSpace PUnit.{1} := by
      let X := SeparationQuotient (FiniteLoopPoint (loopDyadicMatrix n f))
      have hs : Subsingleton X := by
        constructor
        intro x y
        obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk x
        obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk y
        apply SeparationQuotient.mk_eq_mk.mpr
        apply Metric.inseparable_iff.mpr
        change (loopDyadicMatrix n f).1 x.label y.label = 0
        simp [loopDyadicMatrix, hf]
      let _ : Subsingleton X := hs
      let _ : Unique X :=
        { default := SeparationQuotient.mk ⟨0⟩
          uniq := fun _ => Subsingleton.elim _ _ }
      rw [loopGridGH, finiteLoopMatrixGH]
      apply GromovHausdorff.toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr
      exact ⟨{ toEquiv := Equiv.equivPUnit X, isometry_toFun := isometry_subsingleton }⟩
    simp only [looptreeGH, dite_eq_right hf]
    rw [show (fun n => loopGridGH n f) =
      fun _ => GromovHausdorff.toGHSpace PUnit.{1} from funext hpoint]
    exact tendsto_const_nhds

/-- The deterministic total GH map is Borel measurable on the existing D Borel space.
Target uses precisely borel GHSpace, via the local instance above.
[CurienKortchemski2014] l. 435–439; blueprint §4, §5 and §6. -/
theorem measurable_looptreeGH : Measurable looptreeGH := by
  apply measurable_of_tendsto_metrizable measurable_loopGridGH
  exact tendsto_pi_nhds.mpr tendsto_loopGridGH

end BGW.Looptrees
