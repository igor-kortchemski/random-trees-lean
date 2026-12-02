/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.AddressedNermanRatioAuxLocality
public import BGW.BranchingRandomWalk.AddressedNermanRatioAuxRegroup
public import BGW.BranchingRandomWalk.AddressedNermanRatioAuxExploration
import Mathlib.Data.List.GetD

/-!
# Local joint data and recursive readdressing
-/

public section

noncomputable section

open BGW.LocallyFinite MeasureTheory Function

namespace BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess

/-- One litter and its three local characteristic functions. -/
abbrev LadderDatum := Reproduction × (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)

open scoped Classical in
/-- Read the reproduction and characteristics at an original vertex. -/
@[expose] def rawDatum (ω : ReproductionField) (a : Address) : LadderDatum :=
  (ladderReproduction a ω, weightedCrossing ω (fun _ => 1) a,
    weightedCrossing ω Real.exp a, fun t =>
      ladderCrossingSum (fun u v p => (ladderAge u v p.1 - p.2) *
        Real.exp (p.2 - ladderAge u v p.1)) a (ω, t))

/-- The original address represented by a new ladder address. -/
abbrev rawAddress (ω : ReproductionField) :=
  address (ladderChildrenList ω)

/-- The raw readdressed reproduction field before filling absent coordinates. -/
abbrev rawField (ω : ReproductionField) : ReproductionField :=
  fun u => ladderReproduction (rawAddress ω u) ω

open scoped Classical in
/-- Select the represented original vertex, or the independent root filler when absent. -/
@[expose] def selectedDatum (p : ReproductionField × (Address → ReproductionField))
    (u : Address) : LadderDatum :=
  if Present (tree (rawField p.1)) u then rawDatum p.1 (rawAddress p.1 u)
    else rawDatum (p.2 u) []

/-- The root children are precisely the zero-start strict lower line. -/
theorem ladderChildren_root (ω : ReproductionField) :
    ladderChildren ω [] = criticalStoppedLine 0 ω := by
  ext v
  cases v <;> simp [ladderChildren, criticalStoppedLine]

private theorem rawField_count (ω : ReproductionField) (u : Address) :
    (rawField ω u).1 = (ladderChildrenList ω (rawAddress ω u)).length := rfl

private theorem rawAddress_snoc (ω : ReproductionField) (u : Address) (j : ℕ) :
    rawAddress ω (u ++ [j]) =
      (ladderChildrenList ω (rawAddress ω u)).getD (j - 1) [] := by
  simp [address, List.foldl_append]

private theorem present_firstChild (ω : ReproductionField) (j : ℕ) :
    Present (tree (rawField ω)) [j] ↔ 1 ≤ j ∧ j - 1 < (ladderChildrenList ω []).length := by
  simpa [address] using present_snoc_iff_index (ladderChildrenList ω) (rawField ω)
    (rawField_count ω) [] j

private theorem representedSubtree (ω : ReproductionField) (j : ℕ)
    (hj : 1 ≤ j) (hj' : j - 1 < (ladderChildrenList ω []).length)
    (a : Address) (ha : a = (ladderChildrenList ω []).getD (j - 1) [])
    (hap : Present (tree ω) a) (u : Address) :
    let v := criticalDescendantField ω a
    (Present (tree (rawField ω)) (j :: u) ↔ Present (tree (rawField v)) u) ∧
      (Present (tree (rawField v)) u → rawAddress ω (j :: u) = a ++ rawAddress v u) := by
  intro v
  induction u using List.reverseRecOn with
  | nil => exact ⟨iff_of_true ((present_firstChild ω j).2 ⟨hj, hj'⟩) (present_nil _),
      fun _ => by simpa [address] using ha.symm⟩
  | append_singleton u k ih =>
    obtain ⟨hp, haeq⟩ := ih
    rw [← List.cons_append,
      present_snoc_iff_index _ _ (rawField_count ω),
      present_snoc_iff_index _ _ (rawField_count v)]
    have he (hu : Present (tree (rawField v)) u) :
        ladderChildrenList ω (rawAddress ω (j :: u)) =
          (ladderChildrenList v (rawAddress v u)).map (a ++ ·) := by
      rw [haeq hu, descendant_ladderChildrenList ω hap]
    constructor
    · rw [hp]
      refine and_congr_right fun hu => ?_
      rw [he hu, List.length_map]
    · rintro ⟨hu, _, hk⟩
      rw [rawAddress_snoc, rawAddress_snoc, he hu, List.getD_eq_getElem _ _ hk,
        List.getD_eq_getElem _ _ (by simpa only [List.length_map] using hk), List.getElem_map]

private theorem descendedCrossing (ω : ReproductionField) {a : Address}
    (ha : Present (tree ω) a) (K : ℝ → ℝ) (b : Address) :
    weightedCrossing ω K (a ++ b) = weightedCrossing (criticalDescendantField ω a) K b := by
  classical
  funext t
  by_cases ht : 0 ≤ t
  · rw [weightedCrossing, weightedCrossing, ite_eq_left ht, ite_eq_left ht,
      ← tsum_subtype, ← tsum_subtype]
    let S := {w | w ∈ ladderChildren ω (a ++ b) ∧ t < ladderAge (a ++ b) w ω}
    let v := criticalDescendantField ω a
    let T := {w | w ∈ ladderChildren v b ∧ t < ladderAge b w v}
    have hS : S = (a ++ ·) '' T := by
      ext w
      constructor
      · rintro ⟨hw, hage⟩
        rw [descendant_ladderChildren ω ha] at hw
        obtain ⟨z, hz, rfl⟩ := hw
        rw [descendant_ladderAge] at hage
        exact ⟨z, ⟨hz, hage⟩, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨descendant_ladderChildren ω ha b ▸ Set.mem_image_of_mem (a ++ ·) hz.1,
          descendant_ladderAge ω a b z ▸ hz.2⟩
    let e : T → S := fun w => ⟨a ++ w.val, hS ▸ Set.mem_image_of_mem (a ++ ·) w.property⟩
    have he : Bijective e := by
      refine ⟨fun x y h => Subtype.ext (List.append_cancel_left (congrArg Subtype.val h)), ?_⟩
      rintro ⟨w, hw⟩
      rcases (hS ▸ hw : w ∈ (a ++ ·) '' T) with ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
    change (∑' w : S, K (t - ladderAge (a ++ b) w.val ω)) =
      ∑' w : T, K (t - ladderAge b w.val v)
    rw [← (Equiv.ofBijective e he).tsum_eq (fun w : S => K (t - ladderAge (a ++ b) w.val ω))]
    exact tsum_congr fun w => by
      change K (t - ladderAge (a ++ b) (a ++ w.val) ω) = _
      rw [descendant_ladderAge]
  · simp only [weightedCrossing, ite_eq_right ht]

/-- The remainder coordinate is the signed-age weight `-x * exp x`. -/
theorem rawDatum_remainder (ω : ReproductionField) (a : Address) :
    (rawDatum ω a).2.2.2 = weightedCrossing ω (fun x => -x * Real.exp x) a := by
  classical
  funext t
  simp only [rawDatum, ladderCrossingSum, weightedCrossing, neg_sub]

private theorem descendedDatum (ω : ReproductionField) {a : Address}
    (ha : Present (tree ω) a) (b : Address) :
    rawDatum ω (a ++ b) = rawDatum (criticalDescendantField ω a) b := by
  have h₁ := descendant_ladderReproduction ω ha b
  have h₂ := descendedCrossing ω ha (fun _ => 1) b
  have h₃ := descendedCrossing ω ha Real.exp b
  have h₄ := descendedCrossing ω ha (fun x => -x * Real.exp x) b
  exact Prod.ext h₁ (Prod.ext h₂ (Prod.ext h₃
    ((rawDatum_remainder _ _).trans (h₄.trans (rawDatum_remainder _ _).symm))))

/-- A present first child can be read in its translated field, using its own address fillers. -/
theorem selectedDatum_cons_active (p : ReproductionField × (Address → ReproductionField))
    (j : ℕ) (u : Address) (hj : 1 ≤ j) (hj' : j - 1 < (ladderChildrenList p.1 []).length) :
    let a := (ladderChildrenList p.1 []).getD (j - 1) []
    selectedDatum p (j :: u) =
      selectedDatum (criticalDescendantField p.1 a, fun v => p.2 (j :: v)) u := by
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
  obtain ⟨hp, he⟩ := representedSubtree p.1 j hj hj' a rfl hm.2.2.1 u
  unfold selectedDatum
  by_cases h : Present (tree (rawField (criticalDescendantField p.1 a))) u
  · rw [ite_eq_left (hp.mpr h), ite_eq_left h, he h, descendedDatum p.1 hm.2.2.1]
  · rw [ite_eq_right (mt hp.mp h), ite_eq_right h]

/-- An absent first child and all of its extensions read their preassigned fillers. -/
theorem selectedDatum_cons_inactive (p : ReproductionField × (Address → ReproductionField))
    (j : ℕ) (u : Address) (h : ¬ (1 ≤ j ∧ j - 1 < (ladderChildrenList p.1 []).length)) :
    selectedDatum p (j :: u) = rawDatum (p.2 (j :: u)) [] := by
  classical
  have hc : ¬ Present (tree (rawField p.1)) [j] := mt (present_firstChild p.1 j).mp h
  unfold selectedDatum
  exact ite_eq_right (fun hu => hc ⟨hu.1, hu.2.1, present_nil _⟩)

/-- The root datum is determined by the reproduction read in the first-line observation. -/
theorem rawDatum_observation (ω : ReproductionField) :
    rawDatum (firstLineObservation ω).2 [] = rawDatum ω [] := by
  classical
  let m := (firstLineObservation ω).2
  have hline : ladderChildren m [] = ladderChildren ω [] := by
    rw [ladderChildren_root, ladderChildren_root]
    exact firstLineObservation_line ω
  have hage (v : Address) (hv : v ∈ ladderChildren ω []) :
      ladderAge [] v m = ladderAge [] v ω := by
    rw [ladderChildren_root] at hv
    have he : position 0 m v = position 0 ω v := firstLineObservation_position ω hv
    simp only [ladderAge, position_nil, mul_zero, neg_zero, sub_zero, he]
  have hlist : ladderChildrenList m [] = ladderChildrenList ω [] := by
    unfold ladderChildrenList
    rw [hline]
  have hmem (i : Fin (ladderChildrenList ω []).length) :
      (ladderChildrenList ω []).get i ∈ ladderChildren ω [] := by
    have hm := List.get_mem (ladderChildrenList ω []) i
    by_cases hf : (ladderChildren ω []).Finite
    · simpa [ladderChildrenList, hf] using hm
    · simp [ladderChildrenList, hf] at hm
  have hrep : ladderReproduction [] m = ladderReproduction [] ω := by
    unfold ladderReproduction
    rw [hlist]
    exact congrArg (ofActive (ladderChildrenList ω []).length)
      (funext fun i => hage _ (hmem i))
  have hcross (K : ℝ → ℝ) : weightedCrossing m K [] = weightedCrossing ω K [] := by
    funext t
    by_cases ht : 0 ≤ t
    · simp only [weightedCrossing, ite_eq_left ht]
      apply tsum_congr
      intro v
      by_cases hv : v ∈ ladderChildren ω []
      · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hline, hage v hv]
      · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hline, hv, false_and, ite_false]
    · simp only [weightedCrossing, ite_eq_right ht]
  exact Prod.ext hrep (Prod.ext (hcross (fun _ => 1)) (Prod.ext (hcross Real.exp)
    ((rawDatum_remainder _ _).trans ((hcross _).trans (rawDatum_remainder _ _).symm))))

/-- Joint ladder data are measurable coordinatewise on the coupled sample. -/
theorem measurable_selectedDatum (u : Address) :
    Measurable (fun p => selectedDatum p u) := by
  classical
  have hr : Measurable (fun p => (selectedDatum p u).1) := by
    convert measurable_selectedLadderReproduction u using 1
    funext p
    unfold selectedDatum selectedLadderData
    dsimp only
    split_ifs <;> first | rfl | rename_i h h'; first | exact (h h').elim | exact (h' h).elim
  have hc : Measurable (fun p : (ReproductionField × (Address → ReproductionField)) × ℝ =>
      (selectedDatum p.1 u).2.1 p.2) := by
    convert measurable_ladderCrossingSum (fun _ _ _ => 1) (fun _ _ => measurable_const) u using 1
    funext p
    unfold selectedDatum selectedLadderData
    dsimp only
    split_ifs <;> first | rfl | rename_i h h'; first | exact (h h').elim | exact (h' h).elim
  have he : Measurable (fun p : (ReproductionField × (Address → ReproductionField)) × ℝ =>
      (selectedDatum p.1 u).2.2.1 p.2) := by
    convert measurable_ladderCrossingSum (fun a v p => Real.exp (p.2 - ladderAge a v p.1))
      (fun a v => (measurable_snd.sub
        ((measurable_ladderAge a v).comp measurable_fst)).exp) u using 1
    funext p
    unfold selectedDatum selectedLadderData
    dsimp only
    split_ifs <;> first | rfl | rename_i h h'; first | exact (h h').elim | exact (h' h).elim
  have hh : Measurable (fun p : (ReproductionField × (Address → ReproductionField)) × ℝ =>
      (selectedDatum p.1 u).2.2.2 p.2) := by
    convert measurable_ladderCrossingSum (fun a v p => (ladderAge a v p.1 - p.2) *
      Real.exp (p.2 - ladderAge a v p.1))
      (fun a v => by
        have hm : Measurable (fun p : ReproductionField × ℝ => ladderAge a v p.1) :=
          (measurable_ladderAge a v).comp measurable_fst
        exact (hm.sub measurable_snd).mul (measurable_snd.sub hm).exp) u using 1
    funext p
    unfold selectedDatum selectedLadderData
    dsimp only
    split_ifs <;> first | rfl | rename_i h h'; first | exact (h h').elim | exact (h' h).elim
  exact measurable_joint_of_eval hr hc he hh

end BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess
