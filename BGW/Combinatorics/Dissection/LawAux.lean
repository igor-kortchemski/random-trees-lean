/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.Dissection.DualTree
import BGW.Combinatorics.Dissection.DualTreeEval

/-!
# Evaluator-backed chord computations for dissection transport

The two ordered-dual formulas characterize the quadrilateral split by either chord. They
support narrow test examples for weighted dissection transport, while the evaluator
used to compute them remains a proof-only import.
-/

@[expose] public section

namespace BGW.Combinatorics.Dissection

open BGW.Combinatorics.Dissection.Internal
open BGW.PlaneTree

/-- The quadrilateral split by the `(0,2)` chord, for test computations. -/
private def quadrilateral02 : PolygonDissection 3 :=
  PolygonDissection.singleton s(0,2) (by
    let _ : Decidable (IsDiagonal (n := 3) s(0,2)) := by
      unfold IsDiagonal IsBoundary boundarySide
      infer_instance
    decide)

/-- The quadrilateral split by the `(1,3)` chord, for test computations. -/
private def quadrilateral13 : PolygonDissection 3 :=
  PolygonDissection.singleton s(1,3) (by
    let _ : Decidable (IsDiagonal (n := 3) s(1,3)) := by
      unfold IsDiagonal IsBoundary boundarySide
      infer_instance
    decide)

/-- The ordered dual of a quadrilateral split by the `(0,2)` chord. -/
private theorem dualTree_quadrilateral02 :
    dualTree (by decide) quadrilateral02 =
      node [leaf, node [leaf, leaf]] := by
  rw [dualTree_eq_evaluate]
  let D : PolygonDissection 3 := quadrilateral02
  have h03 : childPairs D (0,3) = [(0,1), (1,3)] := by decide
  have h13 : childPairs D (1,3) = [(1,2), (2,3)] := by decide
  have h01 : childPairs D (0,1) = [] := childPairs_unit D (0,1) (by decide)
  have h12 : childPairs D (1,2) = [] := childPairs_unit D (1,2) (by decide)
  have h23 : childPairs D (2,3) = [] := childPairs_unit D (2,3) (by decide)
  change evaluateSpanTree D 3 (0,3) = _
  simp only [evaluateSpanTree, h03, h13, h01, h12, h23, List.map_cons, List.map_nil]
  rfl

/-- The ordered dual of a quadrilateral split by the `(1,3)` chord. -/
private theorem dualTree_quadrilateral13 :
    dualTree (by decide) quadrilateral13 =
      node [node [leaf, leaf], leaf] := by
  rw [dualTree_eq_evaluate]
  let D : PolygonDissection 3 := quadrilateral13
  have h03 : childPairs D (0,3) = [(0,2), (2,3)] := by decide
  have h02 : childPairs D (0,2) = [(0,1), (1,2)] := by decide
  have h01 : childPairs D (0,1) = [] := childPairs_unit D (0,1) (by decide)
  have h12 : childPairs D (1,2) = [] := childPairs_unit D (1,2) (by decide)
  have h23 : childPairs D (2,3) = [] := childPairs_unit D (2,3) (by decide)
  change evaluateSpanTree D 3 (0,3) = _
  simp only [evaluateSpanTree, h03, h02, h01, h12, h23, List.map_cons, List.map_nil]
  rfl

/-- Every quadrilateral whose only diagonal is `(0,2)` has the corresponding ordered dual. -/
theorem dualTree_of_diagonals_eq_singleton_02 {D : PolygonDissection 3}
    (hD : D.diagonals = {s(0,2)}) :
    dualTree (by decide) D = node [leaf, node [leaf, leaf]] := by
  have h : D = quadrilateral02 := PolygonDissection.ext hD
  subst D
  exact dualTree_quadrilateral02

/-- Every quadrilateral whose only diagonal is `(1,3)` has the corresponding ordered dual. -/
theorem dualTree_of_diagonals_eq_singleton_13 {D : PolygonDissection 3}
    (hD : D.diagonals = {s(1,3)}) :
    dualTree (by decide) D = node [node [leaf, leaf], leaf] := by
  have h : D = quadrilateral13 := PolygonDissection.ext hD
  subst D
  exact dualTree_quadrilateral13

end BGW.Combinatorics.Dissection
