/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.AddressedNermanRatioAuxModel
import BGW.BranchingRandomWalk.AddressedNermanRatioAuxRegular
import Mathlib.Data.List.GetD

/-! # Law-free raw data for the critical `d`-ary ladder -/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace BGW.BranchingRandomWalk
open BGW.LocallyFinite
open AddressedNermanRatio
open AddressedNermanRatio.BranchingProcess
namespace CriticalDaryLadderNermanAux

open scoped Classical in
/-- Tilt-one age scaled by the d-ary critical tilt. -/
@[expose] def daryLadderAge (d : ℕ) (u v : Address) (ω : ReproductionField) : ℝ :=
  -(sharedShiftCriticalTilt d * position 0 ω v) -
    -(sharedShiftCriticalTilt d * position 0 ω u)

open scoped Classical in
/-- Reproduction at an original address, with the d-ary tilt-one age. -/
@[expose] def daryLadderReproduction (d : ℕ) (u : Address) (ω : ReproductionField) : Reproduction :=
  let c := ladderChildrenList ω u
  ofActive c.length (fun i => daryLadderAge d u (c.get i) ω)

open scoped Classical in
/-- Weighted strict-record crossing sum for the d-ary tilt-one age. -/
@[expose] def daryWeightedCrossing (d : ℕ) (ω : ReproductionField) (K : ℝ → ℝ)
    (u : Address) (t : ℝ) : ℝ :=
  if 0 ≤ t then ∑' v : Address,
    {v | v ∈ ladderChildren ω u ∧ t < daryLadderAge d u v ω}.indicator
      (fun v => K (t - daryLadderAge d u v ω)) v
  else 0

/-- One original litter and its three d-ary characteristics. -/
@[expose] def daryRawJointDatum (d : ℕ) (ω : ReproductionField) (a : Address) : LadderDatum :=
  (daryLadderReproduction d a ω, daryWeightedCrossing d ω (fun _ => 1) a,
    daryWeightedCrossing d ω Real.exp a,
    daryWeightedCrossing d ω (fun x => -x * Real.exp x) a)

/-- The represented reproduction field before fillers are attached. -/
@[expose] def daryRawJointField (d : ℕ) (ω : ReproductionField) : ReproductionField :=
  fun u => daryLadderReproduction d (rawAddress ω u) ω

open scoped Classical in
/-- Select represented raw data or the root datum of an independent filler. -/
@[expose] def darySelectedJointDatum (d : ℕ) (p : LadderSample) (u : Address) : LadderDatum :=
  if Present (tree (daryRawJointField d p.1)) u then
    daryRawJointDatum d p.1 (rawAddress p.1 u)
  else daryRawJointDatum d (p.2 u) []

/-- Translation preserves the d-ary tilt-one age. -/
private theorem daryDescendantLadderAge (d : ℕ) (ω : ReproductionField) (a b c : Address) :
    daryLadderAge d (a ++ b) (a ++ c) ω =
      daryLadderAge d b c (criticalDescendantField ω a) := by
  unfold daryLadderAge
  rw [descendant_position, descendant_position]
  ring

/-- Translation preserves a d-ary strict-record litter. -/
private theorem daryDescendantReproduction (d : ℕ) (ω : ReproductionField) {a : Address}
    (ha : Present (tree ω) a) (b : Address) :
    daryLadderReproduction d (a ++ b) ω =
      daryLadderReproduction d b (criticalDescendantField ω a) := by
  unfold daryLadderReproduction
  rw [descendant_ladderChildrenList ω ha b]
  refine Prod.ext (List.length_map ..) (funext fun i => ?_)
  simp only [ofActive_displacement]
  by_cases hi : i < (ladderChildrenList (criticalDescendantField ω a) b).length
  · rw [dite_eq_left (by simpa only [List.length_map] using hi), dite_eq_left hi]
    simp only [List.get_eq_getElem, List.getElem_map]
    exact daryDescendantLadderAge d ω a b _
  · rw [dite_eq_right (by simpa only [List.length_map] using hi), dite_eq_right hi]

theorem ladderChildren_root (ω : ReproductionField) :
    ladderChildren ω [] = criticalStoppedLine 0 ω := by
  ext v
  cases v <;> simp [ladderChildren, criticalStoppedLine]

private theorem daryRawJointField_count (d : ℕ) (ω : ReproductionField) (u : Address) :
    (daryRawJointField d ω u).1 = (ladderChildrenList ω (rawAddress ω u)).length := rfl

private theorem daryRawAddress_snoc (ω : ReproductionField) (u : Address) (j : ℕ) :
    rawAddress ω (u ++ [j]) =
      (ladderChildrenList ω (rawAddress ω u)).getD (j - 1) [] := by
  simp [address, List.foldl_append]

private theorem daryPresentFirstChild (d : ℕ) (ω : ReproductionField) (j : ℕ) :
    Present (tree (daryRawJointField d ω)) [j] ↔ 1 ≤ j ∧ j - 1 < (ladderChildrenList ω []).length
      := by
  simpa [address] using present_snoc_iff_index (ladderChildrenList ω) (daryRawJointField d ω)
    (daryRawJointField_count d ω) [] j

private theorem daryRepresentedSubtree (d : ℕ) (ω : ReproductionField) (j : ℕ)
    (hj : 1 ≤ j) (hj' : j - 1 < (ladderChildrenList ω []).length)
    (a : Address) (ha : a = (ladderChildrenList ω []).getD (j - 1) [])
    (hap : Present (tree ω) a) (u : Address) :
    let v := criticalDescendantField ω a
    (Present (tree (daryRawJointField d ω)) (j :: u) ↔ Present (tree (daryRawJointField d v)) u) ∧
      (Present (tree (daryRawJointField d v)) u → rawAddress ω (j :: u) = a ++ rawAddress v u) := by
  intro v
  induction u using List.reverseRecOn with
  | nil => exact ⟨iff_of_true ((daryPresentFirstChild d ω j).2 ⟨hj, hj'⟩) (present_nil _),
      fun _ => by simpa [address] using ha.symm⟩
  | append_singleton u k ih =>
    obtain ⟨hp, haeq⟩ := ih
    rw [← List.cons_append,
      present_snoc_iff_index _ _ (daryRawJointField_count d ω),
      present_snoc_iff_index _ _ (daryRawJointField_count d v)]
    have he (hu : Present (tree (daryRawJointField d v)) u) :
        ladderChildrenList ω (rawAddress ω (j :: u)) =
          (ladderChildrenList v (rawAddress v u)).map (a ++ ·) := by
      rw [haeq hu, descendant_ladderChildrenList ω hap]
    constructor
    · rw [hp]
      refine and_congr_right fun hu => ?_
      rw [he hu, List.length_map]
    · rintro ⟨hu, _, hk⟩
      rw [daryRawAddress_snoc, daryRawAddress_snoc, he hu,
        List.getD_eq_getElem _ _ hk,
        List.getD_eq_getElem _ _ (by simpa only [List.length_map] using hk),
        List.getElem_map]

private theorem daryDescendedCrossing (d : ℕ) (ω : ReproductionField) {a : Address}
    (ha : Present (tree ω) a) (K : ℝ → ℝ) (b : Address) :
    daryWeightedCrossing d ω K (a ++ b) = daryWeightedCrossing d (criticalDescendantField ω a) K b
      := by
  classical
  funext t
  by_cases ht : 0 ≤ t
  · rw [daryWeightedCrossing, daryWeightedCrossing, ite_eq_left ht, ite_eq_left ht,
      ← tsum_subtype, ← tsum_subtype]
    let S := {w | w ∈ ladderChildren ω (a ++ b) ∧ t < daryLadderAge d (a ++ b) w ω}
    let v := criticalDescendantField ω a
    let T := {w | w ∈ ladderChildren v b ∧ t < daryLadderAge d b w v}
    have hS : S = (a ++ ·) '' T := by
      ext w
      constructor
      · rintro ⟨hw, hage⟩
        rw [descendant_ladderChildren ω ha] at hw
        obtain ⟨z, hz, rfl⟩ := hw
        rw [daryDescendantLadderAge d] at hage
        exact ⟨z, ⟨hz, hage⟩, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨descendant_ladderChildren ω ha b ▸ Set.mem_image_of_mem (a ++ ·) hz.1,
          daryDescendantLadderAge d ω a b z ▸ hz.2⟩
    let e : T → S := fun w => ⟨a ++ w.val, hS ▸ Set.mem_image_of_mem (a ++ ·) w.property⟩
    have he : Bijective e := by
      refine ⟨fun x y h => Subtype.ext (List.append_cancel_left (congrArg Subtype.val h)), ?_⟩
      rintro ⟨w, hw⟩
      rcases (hS ▸ hw : w ∈ (a ++ ·) '' T) with ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
    change (∑' w : S, K (t - daryLadderAge d (a ++ b) w.val ω)) =
      ∑' w : T, K (t - daryLadderAge d b w.val v)
    rw [← (Equiv.ofBijective e he).tsum_eq (fun w : S => K (t - daryLadderAge d (a ++ b) w.val ω))]
    exact tsum_congr fun w => by
      change K (t - daryLadderAge d (a ++ b) (a ++ w.val) ω) = _
      rw [daryDescendantLadderAge d]
  · simp only [daryWeightedCrossing, ite_eq_right ht]

private theorem daryDescendedDatum (d : ℕ) (ω : ReproductionField) {a : Address}
    (ha : Present (tree ω) a) (b : Address) :
    daryRawJointDatum d ω (a ++ b) = daryRawJointDatum d (criticalDescendantField ω a) b := by
  have h₁ := daryDescendantReproduction d ω ha b
  have h₂ := daryDescendedCrossing d ω ha (fun _ => 1) b
  have h₃ := daryDescendedCrossing d ω ha Real.exp b
  have h₄ := daryDescendedCrossing d ω ha (fun x => -x * Real.exp x) b
  exact Prod.ext h₁ (Prod.ext h₂ (Prod.ext h₃ h₄))

/-- A present first child can be read in its translated field, using its own address fillers. -/
theorem darySelectedJointDatum_cons_active (d : ℕ) (p : ReproductionField × (Address →
  ReproductionField))
    (j : ℕ) (u : Address) (hj : 1 ≤ j) (hj' : j - 1 < (ladderChildrenList p.1 []).length) :
    let a := (ladderChildrenList p.1 []).getD (j - 1) []
    darySelectedJointDatum d p (j :: u) =
      darySelectedJointDatum d (criticalDescendantField p.1 a, fun v => p.2 (j :: v)) u := by
  classical
  intro a
  have hm : a ∈ ladderChildren p.1 [] := by
    have hm' : a ∈ ladderChildrenList p.1 [] := by
      change (ladderChildrenList p.1 []).getD (j - 1) [] ∈ _
      rw [List.getD_eq_getElem _ _ hj']
      exact List.getElem_mem _
    by_cases hf : (ladderChildren p.1 []).Finite
    · simpa [ladderChildrenList, hf] using hm'
    · simp [ladderChildrenList, hf] at hm'
  obtain ⟨hp, he⟩ := daryRepresentedSubtree d p.1 j hj hj' a rfl hm.2.2.1 u
  unfold darySelectedJointDatum
  by_cases h : Present (tree (daryRawJointField d (criticalDescendantField p.1 a))) u
  · rw [ite_eq_left (hp.mpr h), ite_eq_left h, he h, daryDescendedDatum d p.1 hm.2.2.1]
  · rw [ite_eq_right (mt hp.mp h), ite_eq_right h]

/-- An absent first child and all of its extensions read their preassigned fillers. -/
theorem darySelectedJointDatum_cons_inactive (d : ℕ) (p : ReproductionField × (Address →
  ReproductionField))
    (j : ℕ) (u : Address) (h : ¬ (1 ≤ j ∧ j - 1 < (ladderChildrenList p.1 []).length)) :
    darySelectedJointDatum d p (j :: u) = daryRawJointDatum d (p.2 (j :: u)) [] := by
  classical
  have hc : ¬ Present (tree (daryRawJointField d p.1)) [j] := mt (daryPresentFirstChild d p.1 j).mp
    h
  unfold darySelectedJointDatum
  exact ite_eq_right (fun hu => hc ⟨hu.1, hu.2.1, present_nil _⟩)

/-- The root datum is determined by the reproduction read in the first-line observation. -/
theorem daryRawJointDatum_observation (d : ℕ) (ω : ReproductionField) :
    daryRawJointDatum d (firstLineObservation ω).2 [] = daryRawJointDatum d ω [] := by
  classical
  let m := (firstLineObservation ω).2
  have hline : ladderChildren m [] = ladderChildren ω [] := by
    rw [ladderChildren_root, ladderChildren_root]
    exact firstLineObservation_line ω
  have hage (v : Address) (hv : v ∈ ladderChildren ω []) :
      daryLadderAge d [] v m = daryLadderAge d [] v ω := by
    rw [ladderChildren_root] at hv
    have he : position 0 m v = position 0 ω v := firstLineObservation_position ω hv
    simp only [daryLadderAge, position_nil, mul_zero, neg_zero, sub_zero, he]
  have hlist : ladderChildrenList m [] = ladderChildrenList ω [] := by
    unfold ladderChildrenList
    rw [hline]
  have hmem (i : Fin (ladderChildrenList ω []).length) :
      (ladderChildrenList ω []).get i ∈ ladderChildren ω [] := by
    have hm := List.get_mem (ladderChildrenList ω []) i
    by_cases hf : (ladderChildren ω []).Finite
    · simpa [ladderChildrenList, hf] using hm
    · simp [ladderChildrenList, hf] at hm
  have hrep : daryLadderReproduction d [] m = daryLadderReproduction d [] ω := by
    unfold daryLadderReproduction
    rw [hlist]
    exact congrArg (ofActive (ladderChildrenList ω []).length)
      (funext fun i => hage _ (hmem i))
  have hcross (K : ℝ → ℝ) : daryWeightedCrossing d m K [] = daryWeightedCrossing d ω K [] := by
    funext t
    by_cases ht : 0 ≤ t
    · simp only [daryWeightedCrossing, ite_eq_left ht]
      apply tsum_congr
      intro v
      by_cases hv : v ∈ ladderChildren ω []
      · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hline, hage v hv]
      · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hline, hv, false_and, ite_false]
    · simp only [daryWeightedCrossing, ite_eq_right ht]
  exact Prod.ext hrep (Prod.ext (hcross (fun _ => 1))
    (Prod.ext (hcross Real.exp) (hcross (fun x => -x * Real.exp x))))

private theorem daryCrossingTerm_left {a t : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    ∃ l : ℝ, Tendsto (fun x => (Set.Ico 0 a).indicator f x) (𝓝[<] t) (𝓝 l) := by
  by_cases ht : 0 < t ∧ t ≤ a
  · refine ⟨f t, (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_⟩
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht.1), self_mem_nhdsWithin] with x h0 hxt
    exact (Set.indicator_of_mem (show x ∈ Set.Ico 0 a from ⟨h0.le, hxt.trans_le ht.2⟩) f).symm
  · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
    by_cases h : t ≤ 0
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact (Set.indicator_of_notMem (fun hx' => (not_lt_of_ge hx'.1) (hx.trans_le h)) _).symm
    · have ha : a < t := lt_of_not_ge (fun ha => ht ⟨lt_of_not_ge h, ha⟩)
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ha)] with x hx
      exact (Set.indicator_of_notMem (fun hx' => (not_lt_of_ge hx.le) hx'.2) _).symm

private theorem daryCrossingTerm_right {a t : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun x => (Set.Ico 0 a).indicator f x) (𝓝[>] t)
      (𝓝 ((Set.Ico 0 a).indicator f t)) := by
  by_cases ht : t ∈ Set.Ico (0 : ℝ) a
  · rw [Set.indicator_of_mem ht]
    refine (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht.2), self_mem_nhdsWithin] with x hxa htx
    exact (Set.indicator_of_mem (show x ∈ Set.Ico 0 a from ⟨ht.1.trans htx.le, hxa⟩) f).symm
  · rw [Set.indicator_of_notMem ht]
    refine tendsto_const_nhds.congr' ?_
    by_cases h : t < 0
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h)] with x hx
      exact (Set.indicator_of_notMem (fun hx' => (not_lt_of_ge hx'.1) hx) _).symm
    · have ha : a ≤ t := le_of_not_gt (fun ha => ht ⟨le_of_not_gt h, ha⟩)
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (Set.indicator_of_notMem (fun hx' => (not_lt_of_ge (ha.trans hx.le)) hx'.2) _).symm

private theorem daryWeightedCrossing_eq_sum (d : ℕ) (ω : ReproductionField) (K : ℝ → ℝ) (u :
  Address)
    (hf : (ladderChildren ω u).Finite) (t : ℝ) :
    daryWeightedCrossing d ω K u t = ∑ v ∈ hf.toFinset,
      (Set.Ico 0 (daryLadderAge d u v ω)).indicator (fun x => K (x - daryLadderAge d u v ω)) t := by
  classical
  by_cases ht : 0 ≤ t
  · rw [daryWeightedCrossing, ite_eq_left ht]
    symm
    rw [sum_eq_tsum_indicator]
    apply tsum_congr
    intro v
    by_cases hv : v ∈ ladderChildren ω u <;>
      simp [Set.indicator_apply, hf.coe_toFinset, ht, hv]
  · simp [daryWeightedCrossing, ht]

/-- On a finite litter the weighted crossing path has left limits and is right-continuous. -/
theorem daryWeightedCrossing_limits (d : ℕ) (ω : ReproductionField) (K : ℝ → ℝ) (u : Address)
    (hK : Continuous K) (hf : (ladderChildren ω u).Finite) :
    DPath (daryWeightedCrossing d ω K u) ∧
      ∀ t : ℝ, Tendsto (daryWeightedCrossing d ω K u) (𝓝[>] t)
        (𝓝 (daryWeightedCrossing d ω K u t)) := by
  classical
  let f (v : Address) := (Set.Ico 0 (daryLadderAge d u v ω)).indicator
    (fun x => K (x - daryLadderAge d u v ω))
  have hc (v : Address) : Continuous fun x => K (x - daryLadderAge d u v ω) :=
    hK.comp (continuous_id.sub continuous_const)
  have he : daryWeightedCrossing d ω K u = fun t => ∑ v ∈ hf.toFinset, f v t :=
    funext (daryWeightedCrossing_eq_sum d ω K u hf)
  have hr (t : ℝ) : Tendsto (daryWeightedCrossing d ω K u) (𝓝[>] t)
      (𝓝 (daryWeightedCrossing d ω K u t)) := by
    rw [he]
    exact tendsto_finsetSum _ fun v _ => daryCrossingTerm_right (hc v)
  refine ⟨(dPath_iff _).2 fun t => ⟨?_, daryWeightedCrossing d ω K u t, hr t⟩, hr⟩
  choose l hl using fun v : Address => daryCrossingTerm_left (t := t) (hc v)
  refine ⟨∑ v ∈ hf.toFinset, l v, ?_⟩
  rw [he]
  exact tendsto_finsetSum _ fun v _ => hl v

open MeasureTheory
open BGW.LocallyFinite

/-- Coordinate selection uses the discrete measurable space of addresses. -/
local instance : MeasurableSpace Address := ⊤

/-- Finite child enumerations use the discrete measurable space of address lists. -/
local instance : MeasurableSpace (List Address) := ⊤

local instance : MeasurableSingletonClass Address :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

local instance : MeasurableSingletonClass (List Address) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- A measurable address can be substituted into measurable sections. -/
private theorem measurable_address_select {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {a : Ω → Address} {f : Address → Ω → E}
    (ha : Measurable a) (hf : ∀ u, Measurable (f u)) :
    Measurable fun ω => f (a ω) ω :=
  (measurable_from_prod_countable_right (f := fun p => f p.1 p.2) hf).comp
    (ha.prodMk measurable_id)

open scoped Classical in
/-- Listing a finite set, with an empty list for infinite sets, is measurable. -/
private theorem measurable_sorted_addresses :
    Measurable (fun S : Set Address =>
      if h : S.Finite then h.toFinset.sort (· ≤ ·) else []) := by
  classical
  apply measurable_of_measurable_on_compl_countable {S : Set Address | S.Finite}
    Set.Countable.ofPred_finite
  convert (measurable_const (a := ([] : List Address))) using 1
  funext S
  exact dite_eq_right S.property

/-- The addressed fold is obtained by finitely many measurable address selections. -/
private theorem measurable_address_fold {Ω : Type*} [MeasurableSpace Ω]
    (children : Ω → Address → List Address)
    (hm : ∀ a, Measurable (fun ω => children ω a)) (u : Address) :
    Measurable (fun ω => u.foldl (fun a j => (children ω a).getD (j - 1) []) []) := by
  induction u using List.reverseRecOn with
  | nil => exact measurable_const
  | append_singleton u j ih =>
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact (measurable_of_countable (fun l : List Address => l.getD (j - 1) [])).comp
        (measurable_address_select ih hm)

open scoped Classical in
private theorem measurable_selected_section {E : Type*} [MeasurableSpace E]
    {u : Address} {rawTree : ReproductionField → Tree}
    {addr : ReproductionField → Address} {f : Address → ReproductionField × ℝ → E}
    (ht : Measurable rawTree) (ha : Measurable addr) (hf : ∀ a, Measurable (f a)) :
    Measurable (fun p : (ReproductionField × (Address → ReproductionField)) × ℝ =>
      if Present (rawTree p.1.1) u then f (addr p.1.1) (p.1.1, p.2)
      else f [] (p.1.2 u, p.2)) := by
  classical
  have hm : Measurable (fun p : (ReproductionField × (Address → ReproductionField)) × ℝ =>
      p.1.1) := measurable_fst.comp measurable_fst
  exact (measurable_address_select (ha.comp hm)
    (fun a => (hf a).comp (hm.prodMk measurable_snd))).ite
      ((measurableSet_present u).preimage (ht.comp hm))
      ((hf []).comp (((measurable_pi_apply u).comp (measurable_snd.comp measurable_fst)).prodMk
        measurable_snd))


open scoped Classical in
private theorem measurable_addressed_data {E : Type*} [MeasurableSpace E]
    (children : ReproductionField → Address → List Address)
    (r : Address → ReproductionField → Reproduction)
    (f : Address → ReproductionField × ℝ → E)
    (hc : ∀ a, Measurable (fun ω => children ω a))
    (hr : ∀ a, Measurable (r a)) (hf : ∀ a, Measurable (f a)) (u : Address) :
    Measurable (fun p : (ReproductionField × (Address → ReproductionField)) × ℝ =>
      let addr := fun ω (v : Address) =>
        v.foldl (fun a j => (children ω a).getD (j - 1) []) []
      if Present (tree (fun v => r (addr p.1.1 v) p.1.1)) u then
        f (addr p.1.1 u) (p.1.1, p.2)
      else f [] (p.1.2 u, p.2)) := by
  exact measurable_selected_section
    (measurable_tree.comp (Measurable.of_eval fun v =>
      measurable_address_select (measurable_address_fold children hc v) hr))
    (measurable_address_fold children hc u) hf

/-- Sorted children and the corresponding ages give a measurable litter. -/
private theorem measurable_sorted_litter {Ω : Type*} [MeasurableSpace Ω]
    {children : Ω → List Address} (hc : Measurable children)
    (age : Address → Ω → ℝ) (ha : ∀ v, Measurable (age v)) :
    Measurable (fun ω => ofActive (children ω).length
      (fun i => age ((children ω).get i) ω)) := by
  convert measurable_ofActive_count
    ((measurable_of_countable List.length).comp hc)
    (a := fun ω i => age ((children ω).getD i []) ω)
    (fun i => measurable_address_select
      ((measurable_of_countable (fun l : List Address => l.getD i [])).comp hc) ha) using 1
  funext ω
  congr 1
  funext i
  rw [List.getD_eq_getElem _ _ i.isLt]
  rfl

/-- The d-ary ladder children list, reproduction, age and weighted crossing are measurable. -/
private theorem measurable_daryChildrenList (_d : ℕ) (a : Address) :
    Measurable (fun ω : ReproductionField => ladderChildrenList ω a) :=
  measurable_sorted_addresses.comp (measurable_ladderChildren a)

private theorem measurable_daryAge (d : ℕ) (u v : Address) :
    Measurable (fun ω : ReproductionField => daryLadderAge d u v ω) :=
  ((measurable_const.mul (measurable_position 0 v)).neg).sub
    ((measurable_const.mul (measurable_position 0 u)).neg)

/-- Raw d-ary reproduction is measurable at every original address. -/
theorem measurable_daryLadderReproduction (d : ℕ) (a : Address) :
    Measurable (daryLadderReproduction d a) :=
  measurable_sorted_litter (measurable_daryChildrenList d a) _ (measurable_daryAge d a)

/-- Raw d-ary weighted crossings are jointly measurable on field and age. -/
theorem measurable_daryWeightedCrossing (d : ℕ) (K : ℝ → ℝ) (hK : Measurable K)
    (a : Address) : Measurable (fun p : ReproductionField × ℝ =>
      daryWeightedCrossing d p.1 K a p.2) := by
  apply measurable_crossing_sum _ _ _ (measurable_ladderChildren a) (measurable_daryAge d a)
  intro v
  exact hK.comp (measurable_snd.sub ((measurable_daryAge d a v).comp measurable_fst))

open scoped Classical in
/-- Selected addressed d-ary weighted crossings are measurable, including fillers. -/
theorem measurable_darySelectedWeighted (d : ℕ) (K : ℝ → ℝ) (hK : Measurable K)
    (u : Address) : Measurable (fun p : LadderSample × ℝ =>
      if Present (tree (daryRawJointField d p.1.1)) u then
        daryWeightedCrossing d p.1.1 K (rawAddress p.1.1 u) p.2
      else daryWeightedCrossing d (p.1.2 u) K [] p.2) := by
  classical
  apply measurable_addressed_data ladderChildrenList (daryLadderReproduction d)
    (fun a p => daryWeightedCrossing d p.1 K a p.2)
    (measurable_daryChildrenList d) (measurable_daryLadderReproduction d)
  exact fun a => measurable_daryWeightedCrossing d K hK a

open scoped Classical in
/-- Selected addressed d-ary reproduction is measurable, including fillers. -/
theorem measurable_darySelectedReproduction (d : ℕ) (u : Address) :
    Measurable (fun p : LadderSample =>
      if Present (tree (daryRawJointField d p.1)) u then
        daryLadderReproduction d (rawAddress p.1 u) p.1
      else daryLadderReproduction d [] (p.2 u)) := by
  classical
  have h := measurable_addressed_data ladderChildrenList (daryLadderReproduction d)
    (fun a p => daryLadderReproduction d a p.1)
    (measurable_daryChildrenList d) (measurable_daryLadderReproduction d)
    (fun a => (measurable_daryLadderReproduction d a).comp measurable_fst) u
  have hz : Measurable (fun p : LadderSample => (p, (0 : ℝ))) :=
    measurable_id.prodMk measurable_const
  unfold daryRawJointField
  convert h.comp hz using 1
  funext p
  simp only [Function.comp_def]
  have haddr (v : Address) : rawAddress p.1 v = v.foldl
      (fun a j => (ladderChildrenList p.1 a).getD (j - 1) []) [] := rfl
  rw [← haddr]
  split_ifs <;> try rfl
  all_goals simp_all


/-- The selected reproduction and three d-ary characteristics are jointly measurable. -/
theorem measurable_darySelectedJointDatum (d : ℕ) (u : Address) :
    Measurable (fun p : LadderSample => darySelectedJointDatum d p u) := by
  classical
  have hr : Measurable (fun p : LadderSample => (darySelectedJointDatum d p u).1) := by
    convert measurable_darySelectedReproduction d u using 1
    funext p
    unfold darySelectedJointDatum daryRawJointDatum
    split_ifs <;> try rfl
  have hc : Measurable (fun p : LadderSample × ℝ =>
      (darySelectedJointDatum d p.1 u).2.1 p.2) := by
    convert measurable_darySelectedWeighted d (fun _ => 1) measurable_const u using 1
    funext p
    unfold darySelectedJointDatum daryRawJointDatum
    split_ifs <;> try rfl
  have he : Measurable (fun p : LadderSample × ℝ =>
      (darySelectedJointDatum d p.1 u).2.2.1 p.2) := by
    convert measurable_darySelectedWeighted d Real.exp Real.measurable_exp u using 1
    funext p
    unfold darySelectedJointDatum daryRawJointDatum
    split_ifs <;> try rfl
  have hh : Measurable (fun p : LadderSample × ℝ =>
      (darySelectedJointDatum d p.1 u).2.2.2 p.2) := by
    convert measurable_darySelectedWeighted d (fun x => -x * Real.exp x) (by fun_prop) u using 1
    funext p
    unfold darySelectedJointDatum daryRawJointDatum
    split_ifs <;> try rfl
  exact measurable_joint_of_eval hr hc he hh

end CriticalDaryLadderNermanAux
end BGW.BranchingRandomWalk
