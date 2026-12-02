/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Combinatorics.Dissection.Basic
import BGW.Combinatorics.Dissection.DualTree
import BGW.Combinatorics.Dissection.DualTreeEval

/-!
# Narrow dissection consumer

Compiled examples exercise the public face and ordered-dual APIs, the leaf-tree equivalence,
the [CurienHaasKortchemski2015] reflection and planting adapters, and explicit evaluator
computations on small figures.
-/

namespace BGW.Combinatorics.Dissection

open BGW.Combinatorics.Dissection.Internal

open BGW.PlaneTree

example : (faces (PolygonDissection.empty 2)).card = 1 := faces_empty (by decide)

example : faceDegree (rootFace (PolygonDissection.empty 2)) = 3 :=
  faceDegree_rootFace_empty (by decide)

example : faceDegree (rootFace (PolygonDissection.empty 3)) = 4 :=
  faceDegree_rootFace_empty (by decide)

example : (node [leaf, node [leaf, leaf]]).degreeCount 0 = 3 := by decide

example : (node [node [leaf, leaf], leaf]).degreeCount 0 = 3 := by decide

example : (node [leaf, node [leaf, leaf]]).rootDegree = 2 := by decide

example : (node [node [leaf, leaf], leaf]).rootDegree = 2 := by decide

example {n : ℕ} (D : PolygonDissection n) : reflect (reflect D) = D := reflect_reflect D

example {n : ℕ} : Sym2.map Neg.neg (clockwiseRootSide n) = rootSide n := mapNeg_clockwiseRootSide

example {n : ℕ} : negDart (clockwiseRootDart n) = rootDart n := negDart_clockwiseRootDart

example (D : ClockwiseDissection 4) :
    (rootFace ((reflectToClockwise (n := 3)).symm D)).image negDart =
      clockwiseFaceOf D (clockwiseRootDart 3) :=
  rootFace_negDart (by decide) D

example {n : ℕ} (hn : 2 ≤ n) {D : PolygonDissection n} {t : BGW.PlaneTree}
    (ht : IsFaceSuccessorDual hn D t) (u : t.Vertex) (i : ExternalSide n)
    (hu : Classical.choose ht u = Sum.inr i) :
    (t.fringe? u.1).map BGW.PlaneTree.rootDegree = some 0 :=
  outdegree_external_of_isFaceSuccessorDual hn ht u i hu

example (t : BGW.PlaneTree) : plantEquiv.symm (plantEquiv t) = t :=
  Equiv.symm_apply_apply plantEquiv t

example (t : PlantedTree) : plantEquiv (plantEquiv.symm t) = t :=
  Equiv.apply_symm_apply plantEquiv t

example (t : BGW.PlaneTree) : unplantTree (plantTree t) = t :=
  unplantTree_plantTree t

example {n : ℕ} (D : PolygonDissection n) :
    (reflectToClockwise (n := n)).symm (reflectToClockwise D) = D :=
  Equiv.symm_apply_apply reflectToClockwise D


example : dualTree (n := 2) (by decide) (PolygonDissection.empty 2) = node [leaf, leaf] := by
  exact dualTree_empty (by decide)

example : dualTree (n := 3) (by decide) (PolygonDissection.empty 3) =
    node [leaf, leaf, leaf] := by
  exact dualTree_empty (by decide)

private theorem diagonal02 : IsDiagonal (n := 3) s(0,2) := by
  let _ : Decidable (IsDiagonal (n := 3) s(0,2)) := by
    unfold IsDiagonal IsBoundary boundarySide
    infer_instance
  decide

private theorem diagonal13 : IsDiagonal (n := 3) s(1,3) := by
  let _ : Decidable (IsDiagonal (n := 3) s(1,3)) := by
    unfold IsDiagonal IsBoundary boundarySide
    infer_instance
  decide

private def quad02 : PolygonDissection 3 := PolygonDissection.singleton s(0,2) diagonal02
private def quad13 : PolygonDissection 3 := PolygonDissection.singleton s(1,3) diagonal13

private theorem quad02_dual :
    dualTree (by decide) quad02 = node [leaf, node [leaf, leaf]] := by
  rw [dualTree_eq_evaluate]
  have h03 : childPairs quad02 (0,3) = [(0,1), (1,3)] := by decide
  have h13 : childPairs quad02 (1,3) = [(1,2), (2,3)] := by decide
  have h01 : childPairs quad02 (0,1) = [] := childPairs_unit quad02 (0,1) (by decide)
  have h12 : childPairs quad02 (1,2) = [] := childPairs_unit quad02 (1,2) (by decide)
  have h23 : childPairs quad02 (2,3) = [] := childPairs_unit quad02 (2,3) (by decide)
  change evaluateSpanTree quad02 3 (0,3) = _
  simp only [evaluateSpanTree, h03, h13, h01, h12, h23, List.map_cons, List.map_nil]
  rfl

example : dualDegreeMultiset quad02 = ({2,2,0,0,0} : Multiset ℕ) := by
  rw [← degrees_dualTree (by decide), quad02_dual]
  decide

example : (dualTree (by decide) quad02).rootDegree = 2 := by
  rw [quad02_dual]
  decide

private theorem quad13_dual :
    dualTree (by decide) quad13 = node [node [leaf, leaf], leaf] := by
  rw [dualTree_eq_evaluate]
  have h03 : childPairs quad13 (0,3) = [(0,2), (2,3)] := by decide
  have h02 : childPairs quad13 (0,2) = [(0,1), (1,2)] := by decide
  have h01 : childPairs quad13 (0,1) = [] := childPairs_unit quad13 (0,1) (by decide)
  have h12 : childPairs quad13 (1,2) = [] := childPairs_unit quad13 (1,2) (by decide)
  have h23 : childPairs quad13 (2,3) = [] := childPairs_unit quad13 (2,3) (by decide)
  change evaluateSpanTree quad13 3 (0,3) = _
  simp only [evaluateSpanTree, h03, h02, h01, h12, h23, List.map_cons, List.map_nil]
  rfl

example : dualDegreeMultiset quad13 = ({2,2,0,0,0} : Multiset ℕ) := by
  rw [← degrees_dualTree (by decide), quad13_dual]
  decide

example : (dualTree (by decide) quad13).rootDegree = 2 := by
  rw [quad13_dual]
  decide


example {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n) :
    equivLeafTree hn D = dualLeafTree hn D := equivLeafTree_apply hn D

example {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n) :
    (equivLeafTree hn).symm (dualLeafTree hn D) = D := equivLeafTree_symm_dualLeafTree hn D

example {n : ℕ} (hn : 2 ≤ n) (t : LeafTree n) :
    dualLeafTree hn ((equivLeafTree hn).symm t) = t := dualLeafTree_equivLeafTree_symm hn t

example {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n) :
    (dualTree hn D).degreeCount 0 = n ∧ (dualTree hn D).degreeCount 1 = 0 :=
  ⟨degreeCount_zero_dualTree hn D, degreeCount_one_dualTree hn D⟩

example {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n) :
    (dualTree hn D).rootDegree = faceDegree (rootFace D) - 1 := rootDegree_dualTree hn D

example {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n) :
    ∑ F ∈ faces D, (faceDegree F - 2) = n - 1 := sum_faceDegree_sub_two hn D

example {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n) :
    clockwiseSuccessorDualTree hn (reflectToClockwise D) = dualTree hn D := clockwiseSuccessorDualTree_reflectToClockwise hn D

example {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n+1)) :
    (clockwiseSuccessorDualTree hn D).degreeCount 0 = n ∧ (clockwiseSuccessorDualTree hn D).degreeCount 1 = 0 :=
  ⟨degreeCount_zero_clockwiseSuccessorDualTree hn D, degreeCount_one_clockwiseSuccessorDualTree hn D⟩

example {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n+1)) :
    (clockwiseSuccessorPlantedDualTree hn D).1.children = [clockwiseSuccessorDualTree hn D] ∧
      (clockwiseSuccessorPlantedDualTree hn D).1.rootDegree = 1 ∧
      (clockwiseSuccessorPlantedDualTree hn D).1.degreeCount 0 = n ∧
      (clockwiseSuccessorPlantedDualTree hn D).1.degreeCount 1 = 1 :=
  ⟨children_clockwiseSuccessorPlantedDualTree hn D, (clockwiseSuccessorPlantedDualTree hn D).2,
    degreeCount_zero_clockwiseSuccessorPlantedDualTree hn D, degreeCount_one_clockwiseSuccessorPlantedDualTree hn D⟩

example (t : PlantedTree) : plantTree (unplantTree t) = t := plantTree_unplantTree t

private def octagon : ClockwiseDissection 8 where
  dissection :=
    { diagonals := {s(1,7), s(1,6), s(2,4), s(4,6)}
      isDiagonal := by
        let _ : DecidablePred (IsDiagonal (n := 7)) := fun e => by
          unfold IsDiagonal IsBoundary boundarySide
          infer_instance
        decide
      noncrossing := by
        let _ : DecidableRel (Cross (n := 7)) := fun e f => by
          unfold Cross CyclicBetween
          infer_instance
        decide }

private def pictured : BGW.PlaneTree :=
  let cherry := node [leaf,leaf]
  node [leaf, node [node [leaf,cherry,cherry],leaf]]

private theorem mirrored_octagon :
    (clockwiseSuccessorDualTree (n := 7) (by decide) octagon).mirror = pictured := by
  unfold clockwiseSuccessorDualTree
  rw [dualTree_eq_evaluate]
  let D : PolygonDissection 7 := (reflectToClockwise (n := 7)).symm octagon
  have h07 : childPairs D (0,7) = [(0,6), (6,7)] := by decide
  have h06 : childPairs D (0,6) = [(0,1), (1,6)] := by decide
  have h16 : childPairs D (1,6) = [(1,3), (3,5), (5,6)] := by decide
  have h13 : childPairs D (1,3) = [(1,2), (2,3)] := by decide
  have h35 : childPairs D (3,5) = [(3,4), (4,5)] := by decide
  have h01 : childPairs D (0,1) = [] := childPairs_unit D (0,1) (by decide)
  have h12 : childPairs D (1,2) = [] := childPairs_unit D (1,2) (by decide)
  have h23 : childPairs D (2,3) = [] := childPairs_unit D (2,3) (by decide)
  have h34 : childPairs D (3,4) = [] := childPairs_unit D (3,4) (by decide)
  have h45 : childPairs D (4,5) = [] := childPairs_unit D (4,5) (by decide)
  have h56 : childPairs D (5,6) = [] := childPairs_unit D (5,6) (by decide)
  have h67 : childPairs D (6,7) = [] := childPairs_unit D (6,7) (by decide)
  change (evaluateSpanTree D 7 (0,7)).mirror = pictured
  simp only [evaluateSpanTree, h07, h06, h16, h13, h35, h01, h12, h23, h34, h45, h56, h67,
    List.map_cons, List.map_nil]
  have hm (ts : List BGW.PlaneTree) : (node ts).mirror = node (ts.map mirror).reverse := by
    exact fold_node _ ts
  simp [pictured, leaf, hm]

private theorem octagon_certificate : IsClockwiseMirroredPlantedDual (n := 7) octagon (plantTree pictured) :=
  (isClockwiseMirroredPlantedDual_iff_eq_plant_mirror (by decide) octagon _).mpr
    (congrArg plantTree mirrored_octagon.symm)

example :
    Classical.choose octagon_certificate.2 ⟨[], isVertex_nil (plantTree pictured).1⟩ =
      Sum.inr 0 :=
  (Classical.choose_spec octagon_certificate.2).1

end BGW.Combinatorics.Dissection
