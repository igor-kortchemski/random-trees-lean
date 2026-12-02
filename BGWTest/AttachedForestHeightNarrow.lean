/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.AttachedForestHeight

/-!
# Narrow consumer checks for attached-forest heights

These examples check the empty forest, a tree with two incomparable maximum-degree vertices, the
joint depth/height event, and first-maximum erasure on the same tied degree word.
-/

@[expose] public section

namespace BGW.PlaneTree

noncomputable section

private def tiedFixture : PlaneTree :=
  node [node [leaf, leaf, leaf], node [leaf, leaf, leaf]]

private theorem maxDegreeVertex_leaf : maxDegreeVertex leaf = [] := by
  symm
  apply maxDegreeVertex_unique (isVertex_nil _)
  · rfl
  · intro v _ _
    cases v with
    | nil => exact le_rfl
    | cons a v => exact le_of_lt (show [] < a :: v from List.Lex.nil)

private theorem maxDegreeFringe_leaf : maxDegreeFringe leaf = leaf := by
  have hf := fringe_maxDegreeVertex leaf
  rw [maxDegreeVertex_leaf] at hf
  exact Option.some.inj (hf.symm.trans (rfl : leaf.fringe? [] = some leaf))

private theorem tied_degrees : tiedFixture.degrees = [2, 3, 0, 0, 0, 3, 0, 0, 0] := by
  decide

private theorem tied_vertex : maxDegreeVertex tiedFixture = [0] := by
  have hget : tiedFixture.vertices[LocallyFinite.firstMaxIndex tiedFixture.degrees]? =
      some [0] := by
    rw [tied_degrees]
    decide
  exact (Option.some.inj
    (hget.symm.trans (maxDegreeVertex_eq_getElem?_firstMaxIndex tiedFixture))).symm

private theorem tied_fringe : maxDegreeFringe tiedFixture = node [leaf, leaf, leaf] := by
  have hf := fringe_maxDegreeVertex tiedFixture
  rw [tied_vertex] at hf
  exact Option.some.inj (hf.symm.trans
    (rfl : tiedFixture.fringe? [0] = some (node [leaf, leaf, leaf])))

private theorem tied_attachedForest : attachedForest tiedFixture = [leaf, leaf, leaf] := by
  simp [attachedForest, tied_fringe]

private theorem tied_depth : maxDegreeDepth tiedFixture = 1 := by
  simp [maxDegreeDepth, tied_vertex]

private theorem tied_attachedHeight : attachedForestHeight tiedFixture = 0 := by
  rw [attachedForestHeight_eq_foldr_max, tied_attachedForest]
  decide

private theorem tied_treeHeight : tiedFixture.treeHeight = 2 := by
  decide

private theorem tied_shifted : maxDegreeDepth tiedFixture + 1 +
    attachedForestHeight tiedFixture = tiedFixture.treeHeight := by
  rw [tied_depth, tied_attachedHeight, tied_treeHeight]

private theorem tied_jointPredicate : tiedFixture.attachedForest ≠ [] ∧
    tiedFixture.maxDegreeDepth = 1 ∧ 0 ≤ tiedFixture.attachedForestHeight := by
  exact ⟨by simp [tied_attachedForest], tied_depth, by simp [tied_attachedHeight]⟩

/-- Test: the empty attached forest has height zero, and the stronger shifted bound would
be false without a nonemptiness hypothesis. -/
example :
    attachedForest leaf = [] ∧ attachedForestHeight leaf = 0 ∧
      maxDegreeDepth leaf + 1 + attachedForestHeight leaf = 1 ∧ leaf.treeHeight = 0 := by
  have hforest : attachedForest leaf = [] := by simp [attachedForest, maxDegreeFringe_leaf]
  refine ⟨hforest, ?_, ?_, by decide⟩
  · rw [attachedForestHeight_eq_foldr_max, hforest]
    rfl
  · simp [maxDegreeDepth, maxDegreeVertex_leaf, hforest, attachedForestHeight]

/-- Test: two incomparable tied degree-three children select address `[0]` and attain the
sharp bound `1 + 1 + 0 = 2`; the attached forest is nonempty despite having height zero. -/
example :
    (node [node [leaf, leaf, leaf], node [leaf, leaf, leaf]]).degrees =
        [2, 3, 0, 0, 0, 3, 0, 0, 0] ∧
      maxDegreeVertex (node [node [leaf, leaf, leaf], node [leaf, leaf, leaf]]) = [0] ∧
      attachedForest (node [node [leaf, leaf, leaf], node [leaf, leaf, leaf]]) =
        [leaf, leaf, leaf] ∧
      maxDegreeDepth (node [node [leaf, leaf, leaf], node [leaf, leaf, leaf]]) = 1 ∧
      attachedForestHeight (node [node [leaf, leaf, leaf], node [leaf, leaf, leaf]]) = 0 ∧
      (node [node [leaf, leaf, leaf], node [leaf, leaf, leaf]]).treeHeight = 2 ∧
      maxDegreeDepth (node [node [leaf, leaf, leaf], node [leaf, leaf, leaf]]) + 1 +
        attachedForestHeight (node [node [leaf, leaf, leaf], node [leaf, leaf, leaf]]) =
          (node [node [leaf, leaf, leaf], node [leaf, leaf, leaf]]).treeHeight := by
  exact ⟨tied_degrees, tied_vertex, tied_attachedForest, tied_depth, tied_attachedHeight,
    tied_treeHeight, tied_shifted⟩

end

end BGW.PlaneTree

namespace BGW.LocallyFinite

open PlaneTree

/-- Test: the incomparable-tie fixture belongs to the joint depth-one, height-zero event. -/
example :
    (PlaneTree.node [PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf, PlaneTree.leaf],
        PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf, PlaneTree.leaf]]).toLocallyFinite ∈
      finiteDepthAttachedForestHeightEvent 1 0 := by
  apply (toLocallyFinite_mem_finiteDepthAttachedForestHeightEvent_iff _ _ _).mpr
  exact tied_jointPredicate

/-- Test: tied maxima use first erasure and the first DFS maximum. -/
example :
    firstMaxIndex [2, 3, 0, 0, 0, 3, 0, 0, 0] = 1 ∧
      BGW.Probability.WordStatistics.deleteMaxCounts [2, 3, 0, 0, 0, 3, 0, 0, 0] =
        [2, 0, 0, 0, 3, 0, 0, 0] := by
  constructor <;> decide

end BGW.LocallyFinite
