/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.AddressedNermanRatioAuxTree

/-!
# Translation of the ladder process into a descendant field

Appending a present prefix identifies strict lower exits in its descendant field
with strict lower exits above the corresponding original-tree address.
-/

public section

noncomputable section

open BGW.LocallyFinite Function

namespace BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess

/-- Appending a prefix adds its position to the position read in the remaining field. -/
theorem descendant_position (ω : ReproductionField) (a b : Address) :
    position 0 ω (a ++ b) =
      position 0 ω a + position 0 (criticalDescendantField ω a) b := by
  have h (x : ℝ) : position x ω (a ++ b) =
      position (position x ω a) (criticalDescendantField ω a) b := by
    induction a generalizing x ω with
    | nil => rfl
    | cons j a ih =>
      simp only [List.cons_append, position_cons, criticalDescendantField_cons]
      exact ih _ _
  rw [h 0, position_eq_add_sum_increments (position 0 ω a),
    position_eq_add_sum_increments 0 (criticalDescendantField ω a) b, zero_add]

/-- Presence along an appended address is presence of the prefix and of the remaining path. -/
theorem descendant_present (ω : ReproductionField) (a b : Address) :
    Present (tree ω) (a ++ b) ↔
      Present (tree ω) a ∧ Present (tree (criticalDescendantField ω a)) b := by
  induction a generalizing ω with
  | nil => simp [criticalDescendantField]
  | cons j a ih =>
    simp only [List.cons_append, present_cons, degree_tree, criticalDescendantField_cons]
    by_cases h : 1 ≤ j ∧ j ≤ (ω []).1
    · rw [child_tree_eq _ h, ih]
      tauto
    · tauto

private theorem take_append_length (a b : Address) (k : ℕ) :
    (a ++ b).take (a.length + k) = a ++ b.take k := by
  rw [List.take_append, List.take_of_length_le (by omega)]
  congr 2
  omega

/-- Strict lower-exit sets are transported by appending the prefix. -/
theorem descendant_ladderChildren (ω : ReproductionField) {a : Address}
    (ha : Present (tree ω) a) (b : Address) :
    ladderChildren ω (a ++ b) = (a ++ ·) '' ladderChildren (criticalDescendantField ω a) b := by
  ext v
  constructor
  · intro h
    obtain ⟨c, rfl⟩ := h.1
    rw [List.append_assoc] at h ⊢
    refine ⟨b ++ c, ⟨List.prefix_append _ _, ?_,
      (descendant_present _ _ _).mp h.2.2.1 |>.2, ?_, ?_⟩, rfl⟩
    · simpa only [List.length_append, Nat.add_lt_add_iff_left] using h.2.1
    · intro k hbk hkc
      have hle := h.2.2.2.1 (a.length + k)
        (by simpa only [List.length_append] using Nat.add_le_add_left hbk a.length)
        (by simpa only [List.length_append] using Nat.add_lt_add_left hkc a.length)
      rw [take_append_length, descendant_position, descendant_position] at hle
      linarith
    · have hl := h.2.2.2.2
      rw [descendant_position ω a (b ++ c), descendant_position ω a b] at hl
      linarith
  · rintro ⟨v, hv, rfl⟩
    refine ⟨(List.prefix_append_right_inj a).mpr hv.1, ?_,
      (descendant_present _ _ _).mpr ⟨ha, hv.2.2.1⟩, ?_, ?_⟩
    · simpa only [List.length_append, Nat.add_lt_add_iff_left] using hv.2.1
    · intro k hbk hkv
      have ha' : a.length ≤ k := by simp only [List.length_append] at hbk; omega
      obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le ha'
      rw [take_append_length, descendant_position, descendant_position]
      have hl := hv.2.2.2.1 l
        (by simp only [List.length_append] at hbk; omega)
        (by simp only [List.length_append] at hkv; omega)
      linarith
    · rw [descendant_position, descendant_position]
      exact add_lt_add_right hv.2.2.2.2 _

/-- A fixed original prefix preserves the relative lexicographic order of its descendants. -/
theorem descendant_ladderChildrenList (ω : ReproductionField) {a : Address}
    (ha : Present (tree ω) a) (b : Address) :
    ladderChildrenList ω (a ++ b) =
      (ladderChildrenList (criticalDescendantField ω a) b).map (a ++ ·) := by
  classical
  let S := ladderChildren (criticalDescendantField ω a) b
  let e : Address ↪ Address := ⟨(a ++ ·), fun _ _ h => List.append_cancel_left h⟩
  have he : ladderChildren ω (a ++ b) = e '' S := descendant_ladderChildren ω ha b
  by_cases hS : S.Finite
  · have hT : (ladderChildren ω (a ++ b)).Finite := he ▸ hS.image e
    rw [ladderChildrenList, dite_eq_left hT, ladderChildrenList, dite_eq_left hS]
    have hF : hT.toFinset = hS.toFinset.map e := by
      apply Finset.coe_injective
      rw [hT.coe_toFinset, Finset.coe_map, hS.coe_toFinset, he]
    rw [hF]
    symm
    have hm : StrictMono (a ++ · : Address → Address) := fun _ _ h =>
      List.append_left_lt h
    exact StrictMonoOn.map_finsetSort e hS.toFinset (hm.strictMonoOn _)
  · have hT : ¬ (ladderChildren ω (a ++ b)).Finite := fun hf =>
      hS ((he ▸ hf).of_finite_image e.injective.injOn)
    rw [ladderChildrenList, dite_eq_right hT, ladderChildrenList, dite_eq_right hS, List.map_nil]

/-- Translation preserves the age elapsed along a ladder edge. -/
theorem descendant_ladderAge (ω : ReproductionField) (a b c : Address) :
    ladderAge (a ++ b) (a ++ c) ω = ladderAge b c (criticalDescendantField ω a) := by
  unfold ladderAge
  rw [descendant_position, descendant_position]
  ring

/-- A translated local litter keeps its size and all active ages. -/
theorem descendant_ladderReproduction (ω : ReproductionField) {a : Address}
    (ha : Present (tree ω) a) (b : Address) :
    ladderReproduction (a ++ b) ω = ladderReproduction b (criticalDescendantField ω a) := by
  unfold ladderReproduction
  rw [descendant_ladderChildrenList ω ha b]
  refine Prod.ext (List.length_map ..) (funext fun i => ?_)
  simp only [ofActive_displacement]
  by_cases hi : i < (ladderChildrenList (criticalDescendantField ω a) b).length
  · rw [dite_eq_left (by simpa only [List.length_map] using hi), dite_eq_left hi]
    simp only [List.get_eq_getElem, List.getElem_map]
    exact descendant_ladderAge ω a b _
  · rw [dite_eq_right (by simpa only [List.length_map] using hi), dite_eq_right hi]

end BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess
