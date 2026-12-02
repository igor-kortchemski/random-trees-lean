/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.Dissection.DualTree
public import BGW.Combinatorics.Dissection.DualTreeAux9
public import BGW.Combinatorics.Dissection.DualTreeAux15

/-!
# Internal evaluation support for ordered dual trees

This module deliberately exposes the finite, fuel-based maximal-child evaluator for narrow
finite checks. It is not re-exported by the public `DualTree` interface.
-/

@[expose] public section

namespace BGW.Combinatorics.Dissection.Internal

private theorem dualTree_eq_spanTree {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n) :
    dualTree hn D = spanTree (top hn D) := by
  obtain ⟨label, hr, ha, hro, hco⟩ := isFaceSuccessorDual_dualTree hn D
  obtain ⟨he, hg, ho⟩ := ordered_span_label hn label hr ha hro hco
  exact eq_spanTree_of_ordered_label hn _ he hg ho

/-- Compute the dual through the finite enumeration of the maximal subintervals. -/
theorem dualTree_eq_evaluate {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n) :
    dualTree hn D = evaluateSpanTree D n (0, Fin.last n) := by
  rw [dualTree_eq_spanTree]
  exact spanTree_eq_evaluate (top hn D) n (by simp)

end BGW.Combinatorics.Dissection.Internal
