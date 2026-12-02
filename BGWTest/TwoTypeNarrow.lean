/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Multitype.TwoType.NoncrossingPartitionCollapse

/-!
# Narrow checks for two-type trees

These examples check the size-three cell, the direct collapse and both equivalence round trips,
the explicit [KortchemskiMarzouk2015NonCrossing] weight and normalized-mass formulas,
and law transport on a concrete weight.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BGW.Multitype.TwoType

private def evenPath : SizeCell .even 3 :=
  ⟨⟨BGW.PlaneTree.node [BGW.PlaneTree.node [BGW.PlaneTree.node []]], .even⟩, rfl, by
    simp [size]⟩

private def evenTwoOddLeaves : SizeCell .even 3 :=
  ⟨⟨BGW.PlaneTree.node [BGW.PlaneTree.leaf, BGW.PlaneTree.leaf], .even⟩, rfl, by
    simp [size, BGW.PlaneTree.leaf]⟩

private theorem eq_leaf_of_size_eq_one {t : BGW.PlaneTree} (ht : t.size = 1) :
    t = BGW.PlaneTree.leaf := by
  cases t with
  | node ts =>
    cases ts with
    | nil => rfl
    | cons s ss =>
      simp only [BGW.PlaneTree.size_node, List.map_cons, List.sum_cons] at ht
      have hs := BGW.PlaneTree.size_pos s
      omega

private theorem eq_singleton_path_of_size_eq_two {t : BGW.PlaneTree} (ht : t.size = 2) :
    t = BGW.PlaneTree.node [BGW.PlaneTree.leaf] := by
  cases t with
  | node ts =>
    have hsum : (ts.map BGW.PlaneTree.size).sum = 1 := by
      simp only [BGW.PlaneTree.size_node] at ht
      omega
    cases ts with
    | nil => simp at hsum
    | cons s ss =>
      cases ss with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
        rw [eq_leaf_of_size_eq_one hsum]
      | cons u us =>
        simp only [List.map_cons, List.sum_cons] at hsum
        have hs := BGW.PlaneTree.size_pos s
        have hu := BGW.PlaneTree.size_pos u
        omega

private theorem eq_size_three_cases {t : BGW.PlaneTree} (ht : t.size = 3) :
    t = BGW.PlaneTree.node [BGW.PlaneTree.node [BGW.PlaneTree.node []]] ∨
      t = BGW.PlaneTree.node [BGW.PlaneTree.leaf, BGW.PlaneTree.leaf] := by
  cases t with
  | node ts =>
    have hsum : (ts.map BGW.PlaneTree.size).sum = 2 := by
      simp only [BGW.PlaneTree.size_node] at ht
      omega
    cases ts with
    | nil => simp at hsum
    | cons s ss =>
      cases ss with
      | nil =>
        left
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
        rw [eq_singleton_path_of_size_eq_two hsum]
        simp [BGW.PlaneTree.leaf]
      | cons u us =>
        cases us with
        | nil =>
          right
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
          have hsum' : s.size + u.size = 2 := by simpa using hsum
          have hs : s.size = 1 := by
            have hs' := BGW.PlaneTree.size_pos s
            have hu := BGW.PlaneTree.size_pos u
            omega
          have hu : u.size = 1 := by
            have hs' := BGW.PlaneTree.size_pos s
            omega
          rw [eq_leaf_of_size_eq_one hs, eq_leaf_of_size_eq_one hu]
        | cons v vs =>
          simp only [List.map_cons, List.sum_cons] at hsum
          have hs := BGW.PlaneTree.size_pos s
          have hu := BGW.PlaneTree.size_pos u
          have hv := BGW.PlaneTree.size_pos v
          omega

private theorem sizeThreeCell_eq (t : SizeCell .even 3) :
    t = evenPath ∨ t = evenTwoOddLeaves := by
  rcases eq_size_three_cases t.2.2 with ht | ht
  · left
    apply Subtype.ext
    apply TwoTypeTree.ext
    · exact ht
    · exact t.2.1
  · right
    apply Subtype.ext
    apply TwoTypeTree.ext
    · exact ht
    · exact t.2.1

private theorem evenPath_ne_evenTwoOddLeaves : evenPath ≠ evenTwoOddLeaves := by
  intro h
  have ht := congrArg (fun t : SizeCell .even 3 => t.1.tree.children) h
  simp [evenPath, evenTwoOddLeaves, BGW.PlaneTree.leaf] at ht

private theorem sum_sizeThreeCell (w : VertexType → ℕ → ℝ≥0) :
    (∑ t : SizeCell .even 3, twoTypeWeight w t) =
      twoTypeWeight w evenPath + twoTypeWeight w evenTwoOddLeaves := by
  classical
  have hu : (Finset.univ : Finset (SizeCell .even 3)) = {evenPath, evenTwoOddLeaves} := by
    ext t
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact sizeThreeCell_eq t
  rw [hu, Finset.sum_pair evenPath_ne_evenTwoOddLeaves]

private theorem twoTypeWeight_noncrossingPartition_evenTwoOddLeaves (w : ℕ → ℝ≥0) (c : ℝ≥0) :
    twoTypeWeight (noncrossingPartitionWeights w c) evenTwoOddLeaves =
      (c ^ 3)⁻¹ * w 1 * w 1 := by
  simp [evenTwoOddLeaves, twoTypeWeight, parityWeights, noncrossingPartitionWeights,
    BGW.PlaneTree.leaf, BGW.Combinatorics.NonCrossingPartition.withUnitLeaf,
    Function.update, mul_assoc]

private theorem twoTypeWeight_noncrossingPartition_evenPath (w : ℕ → ℝ≥0) (c : ℝ≥0) :
    twoTypeWeight (noncrossingPartitionWeights w c) evenPath =
      (c ^ 2)⁻¹ * w 2 * (c ^ 1)⁻¹ := by
  simp [evenPath, twoTypeWeight, parityWeights, noncrossingPartitionWeights,
    BGW.Combinatorics.NonCrossingPartition.withUnitLeaf, Function.update, mul_assoc]

private theorem weight_withUnitLeaf_collapsedTwoOddLeaves (w : ℕ → ℝ≥0) :
    BGW.PlaneTree.weight
        (fun k => (BGW.Combinatorics.NonCrossingPartition.withUnitLeaf w k : ℝ≥0∞))
        (BGW.PlaneTree.node [BGW.PlaneTree.node [BGW.PlaneTree.leaf]]) =
      (w 1 : ℝ≥0∞) * w 1 := by
  simp [BGW.PlaneTree.weight_node, BGW.PlaneTree.leaf,
    BGW.Combinatorics.NonCrossingPartition.withUnitLeaf, Function.update]

example : jsCollapseEven (BGW.PlaneTree.node [BGW.PlaneTree.leaf, BGW.PlaneTree.leaf]) =
    BGW.PlaneTree.node [BGW.PlaneTree.node [BGW.PlaneTree.leaf]] :=
  jsCollapseEven_twoOddLeaves

example : jsCollapseEven BGW.PlaneTree.leaf = BGW.PlaneTree.leaf := jsCollapseEven_leaf

example : jsExpandEven BGW.PlaneTree.leaf = BGW.PlaneTree.leaf := by
  calc
    jsExpandEven BGW.PlaneTree.leaf = jsExpandEven (jsCollapseEven BGW.PlaneTree.leaf) :=
      congrArg jsExpandEven jsCollapseEven_leaf.symm
    _ = BGW.PlaneTree.leaf := jsExpandEven_jsCollapseEven BGW.PlaneTree.leaf

example : jsExpandEven (BGW.PlaneTree.node [BGW.PlaneTree.node [BGW.PlaneTree.leaf]]) =
    BGW.PlaneTree.node [BGW.PlaneTree.leaf, BGW.PlaneTree.leaf] := by
  calc
    jsExpandEven (BGW.PlaneTree.node [BGW.PlaneTree.node [BGW.PlaneTree.leaf]]) =
        jsExpandEven (jsCollapseEven
          (BGW.PlaneTree.node [BGW.PlaneTree.leaf, BGW.PlaneTree.leaf])) :=
      congrArg jsExpandEven jsCollapseEven_twoOddLeaves.symm
    _ = BGW.PlaneTree.node [BGW.PlaneTree.leaf, BGW.PlaneTree.leaf] :=
      jsExpandEven_jsCollapseEven _


example : (jsCollapseSizeEquiv 3).symm (jsCollapseSizeEquiv 3 evenTwoOddLeaves) =
    evenTwoOddLeaves :=
  (jsCollapseSizeEquiv 3).symm_apply_apply evenTwoOddLeaves

example : jsCollapseSizeEquiv 3 ((jsCollapseSizeEquiv 3).symm
    (jsCollapseSizeEquiv 3 evenTwoOddLeaves)) = jsCollapseSizeEquiv 3 evenTwoOddLeaves :=
  (jsCollapseSizeEquiv 3).apply_symm_apply (jsCollapseSizeEquiv 3 evenTwoOddLeaves)

example (w : ℕ → ℝ≥0) (c : ℝ≥0) :
    twoTypeWeight (noncrossingPartitionWeights w c) evenTwoOddLeaves = (c ^ 3)⁻¹ * w 1 * w 1 :=
  twoTypeWeight_noncrossingPartition_evenTwoOddLeaves w c

example (w : ℕ → ℝ≥0) (c : ℝ≥0)
    (h : 0 < ∑ t : SizeCell .even 3, twoTypeWeight (noncrossingPartitionWeights w c) t) :
    sizePMF (noncrossingPartitionWeights w c) .even 3 h evenTwoOddLeaves =
      (((c ^ 3)⁻¹ * w 1 * w 1 : ℝ≥0) : ℝ≥0∞) /
        ((twoTypeWeight (noncrossingPartitionWeights w c) evenPath +
          ((c ^ 3)⁻¹ * w 1 * w 1 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
  rw [sizePMF_apply, sum_sizeThreeCell, twoTypeWeight_noncrossingPartition_evenTwoOddLeaves]

private def unitWeights : ℕ → ℝ≥0 := fun _ => 1

private theorem unitNormalizer_pos :
    0 < ∑ t : SizeCell .even 3, twoTypeWeight (noncrossingPartitionWeights unitWeights 1) t := by
  rw [sum_sizeThreeCell, twoTypeWeight_noncrossingPartition_evenPath, twoTypeWeight_noncrossingPartition_evenTwoOddLeaves]
  simp [unitWeights]

example :
    (sizePMF (noncrossingPartitionWeights unitWeights 1) .even 3 unitNormalizer_pos).map
        (jsCollapseSizeEquiv 3) =
      BGW.PlaneTree.simplyGeneratedPMF
        (BGW.Combinatorics.NonCrossingPartition.withUnitLeaf unitWeights) 3
        (sum_weight_withUnitLeaf_ne_zero_from_noncrossingPartition unitWeights (by norm_num) 3
          unitNormalizer_pos) :=
  map_sizePMF_noncrossingPartitionWeights_jsCollapse unitWeights (by norm_num) 3 unitNormalizer_pos

example : sizePMF (noncrossingPartitionWeights unitWeights 1) .even 3 unitNormalizer_pos evenTwoOddLeaves =
    (2⁻¹ : ℝ≥0∞) := by
  rw [sizePMF_apply, sum_sizeThreeCell, twoTypeWeight_noncrossingPartition_evenPath,
    twoTypeWeight_noncrossingPartition_evenTwoOddLeaves]
  norm_num [unitWeights]

end BGW.Multitype.TwoType
