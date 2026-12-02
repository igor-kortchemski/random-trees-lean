/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Tree.DFS
public import BGW.Probability.WordStatistics.DeleteMaximum

/-!
# Degree statistics of a finite plane tree

The maximum and second maximum are read from the root-first DFS degree word. First-maximum
deletion preserves the residual order, and the bridge identity expresses the maximum as the
negated sum of the residual increments.
Provenance: donor `arXiv-2503.07530v2`.
Revision: `a406f0387164ec7ce22108a97aa634c129b6b8c8`.
Sources:
`SubcriticalCauchy/DegreeStatistics.lean`.
`SubcriticalCauchy/DeleteMaximum.lean`.
`SubcriticalCauchy/MaxDegree.lean`.
-/

@[expose] public section

namespace BGW.PlaneTree

open BGW.Probability.WordStatistics

/-- The largest outdegree of a finite plane tree, read from its DFS degree word. -/
def maxDegree (t : PlaneTree) : ℕ := listMaxDegree t.degrees

/-- The second-largest outdegree, preserving multiplicity at tied maxima. -/
def secondMaxDegree (t : PlaneTree) : ℕ := listSecondMaxDegree t.degrees

/-- The tree maximum is the list maximum of the DFS degree word. -/
private theorem maxDegree_eq_listMaxDegree (t : PlaneTree) :
    maxDegree t = listMaxDegree t.degrees := by
  rfl

/-- The second-largest tree outdegree is at most the largest outdegree. -/
theorem secondMaxDegree_le_maxDegree (t : PlaneTree) : secondMaxDegree t ≤ maxDegree t := by
  exact listSecondMaxDegree_le t.degrees

/-- On a tree degree word, the maximum is the negated sum after first-maximum deletion. -/
theorem maxDegree_tree_eq_neg_deleted_sum (t : PlaneTree) :
    (maxDegree t : ℤ) = -(deletedMaximumWord t.degrees).sum := by
  apply BGW.Probability.WordStatistics.maxDegree_eq_neg_deleted_sum
  rw [length_degrees]
  exact sum_degrees_add_one t

end BGW.PlaneTree
