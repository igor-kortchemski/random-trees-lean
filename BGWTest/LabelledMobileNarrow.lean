/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.RandomMaps.LabelledMobile
import all BGW.RandomMaps.LabelledMobileAuxBase
import all BGW.RandomMaps.LabelledMobileAuxContour
import all BGW.RandomMaps.LabelledMobileAuxForward
import all BGW.RandomMaps.LabelledMobileAuxInsertion
import all BGW.RandomMaps.LabelledMobileAuxReconstruction
import all BGW.RandomMaps.LabelledMobileAuxDartCycles
import all BGW.RandomMaps.LabelledMobileAuxBridgeLaw
import all BGW.RandomMaps.LabelledMobileAuxForwardFaces
import Mathlib.Tactic.FinCases

/-!
# Narrow checks for the labelled mobile correspondence

The one-edge cell tests both root directions and both directions of the correspondence.
The quotient checks exercise the public constructors, equality criteria, and eliminators.
The chain and repeated-corner cells check the dart rotations and the weighted law.
The figure uses the white labels in Mar18b, with the internal labels from JS collapse.
-/

open BGW BGW.PlaneTree BGW.RandomMaps
open scoped BigOperators ENNReal NNReal LabelBridge LabelledMobileCell OrientedPointedMapCell
  RootedPointedMapCell OrientedRootedMapCell MobileShapeCell ShapeBridgeSignCell
  RootedPointedBipartiteMap OrientedRootedPointedBipartiteMap OrientedRootedBipartiteMap

namespace BGWTest.LabelledMobileNarrow

noncomputable section

example : Fintype (LabelBridge 2) := inferInstance
example : Fintype (LabelledMobileCell 2 1) := inferInstance
example : Finite (RootedPointedBipartiteMap 1) := inferInstance
example : Finite (OrientedRootedPointedBipartiteMap 1) := inferInstance
example : Finite (OrientedRootedBipartiteMap 1) := inferInstance
example : Fintype (OrientedPointedMapCell 2 1) := inferInstance
example : Fintype (RootedPointedMapCell 2 1) := inferInstance
example : Fintype (OrientedRootedMapCell 2 1) := inferInstance
example : Fintype (MobileShapeCell 2 1) := inferInstance
example : Fintype (ShapeBridgeSignCell 2 1) := inferInstance

private def zeroLabelled (t : PlaneTree) : WellLabelledPlaneTree where
  tree := t
  label := fun _ => 0
  label_root := rfl
  label_first := fun _ _ => by decide
  label_step := fun _ _ _ => by decide
  label_last := fun _ _ => rfl

private def oneEdge : LabelledMobileCell 2 1 :=
  ⟨zeroLabelled (PlaneTree.node [PlaneTree.leaf]), by decide, by decide⟩

private def oneEdgeDescending : OrientedPointedMapCell 2 1 :=
  bdgjsMap (by decide) oneEdge true

private def oneEdgeAscending : OrientedPointedMapCell 2 1 :=
  bdgjsMap (by decide) oneEdge false

example : bdgjsTree (by decide) oneEdgeDescending = oneEdge ∧
    bdgjsTree (by decide) oneEdgeAscending = oneEdge :=
  ⟨bdgjsTree_bdgjsMap (by decide) _ _, bdgjsTree_bdgjsMap (by decide) _ _⟩

example : bdgjsSign (by decide) oneEdgeDescending = true ∧
    bdgjsSign (by decide) oneEdgeAscending = false :=
  ⟨bdgjsSign_bdgjsMap (by decide) _ _, bdgjsSign_bdgjsMap (by decide) _ _⟩

example (M : OrientedPointedMapCell 2 1) :
    bdgjsMap (by decide) (bdgjsTree (by decide) M) (bdgjsSign (by decide) M) = M :=
  bdgjsMap_bdgjsTree (by decide) M

example : oneEdgeDescending ≠ oneEdgeAscending := bdgjsMap_true_ne_false (by decide) oneEdge

example : oneEdgeAscending.1 = reverseRootOrientation oneEdgeDescending.1 :=
  bdgjsMap_not (by decide) oneEdge true

example : forgetRootOrientation oneEdgeDescending.1 = forgetRootOrientation oneEdgeAscending.1 :=
  forgetRootOrientation_bdgjsMap (by decide) oneEdge true

example {m : ℕ} (R S : RawOrientedPointedMap m) (h : RawOrientedMapIso R S) :
    OrientedRootedPointedBipartiteMap.ofRaw R = OrientedRootedPointedBipartiteMap.ofRaw S :=
  OrientedRootedPointedBipartiteMap.ofRaw_eq_iff.mpr h

example {m : ℕ} (R S : RawRootedPointedMap m) (h : RawRootedMapIso R S) :
    RootedPointedBipartiteMap.ofRaw R = RootedPointedBipartiteMap.ofRaw S :=
  RootedPointedBipartiteMap.ofRaw_eq_iff.mpr h

example {m : ℕ} (R S : RawOrientedRootedMap m) (h : RawOrientedRootedMapIso R S) :
    OrientedRootedBipartiteMap.ofRaw R = OrientedRootedBipartiteMap.ofRaw S :=
  OrientedRootedBipartiteMap.ofRaw_eq_iff.mpr h

example {m : ℕ} (R : RawOrientedPointedMap m) :
    OrientedRootedPointedBipartiteMap.elim (fun _ => m) (fun _ _ _ => rfl)
      (OrientedRootedPointedBipartiteMap.ofRaw R) = m := rfl

example {m : ℕ} (R : RawRootedPointedMap m) :
    RootedPointedBipartiteMap.elim (fun _ => m) (fun _ _ _ => rfl)
      (RootedPointedBipartiteMap.ofRaw R) = m := rfl

example {m : ℕ} (R : RawOrientedRootedMap m) :
    OrientedRootedBipartiteMap.elim (fun _ => m) (fun _ _ _ => rfl)
      (OrientedRootedBipartiteMap.ofRaw R) = m := rfl

private def labelledCheck (t : PlaneTree) (f : List ℕ → ℤ) : Bool :=
  t.vertices.all fun a =>
    let k := ((t.fringe? a).map PlaneTree.rootDegree).getD 0
    if k = 0 then true else
      decide (f a - 1 ≤ f (a ++ [0]) ∧ f (a ++ [k - 1]) = f a) &&
        (List.range (k - 1)).all (fun i => decide (f (a ++ [i]) - 1 ≤ f (a ++ [i + 1])))

private theorem labelledCheck_at {t : PlaneTree} {f : List ℕ → ℤ}
    (h : labelledCheck t f = true) (u : t.Vertex) (hu : 0 < outdegree u) :
    (f u.1 - 1 ≤ f (u.1 ++ [0]) ∧ f (u.1 ++ [outdegree u - 1]) = f u.1) ∧
      ∀ i, i + 1 < outdegree u → f (u.1 ++ [i]) - 1 ≤ f (u.1 ++ [i + 1]) := by
  have hv := List.all_eq_true.mp h u.1 ((mem_vertices_iff t u.1).mpr u.2)
  change (if ((t.fringe? u.1).map PlaneTree.rootDegree).getD 0 = 0 then true else _) = true at hv
  simp only [fringe_subtree, Option.map_some, Option.getD_some] at hv
  have hne : (subtree u).rootDegree ≠ 0 := Nat.ne_of_gt hu
  simp only [ite_eq_right hne, Bool.and_eq_true, decide_eq_true_eq] at hv
  refine ⟨hv.1, fun i hi => ?_⟩
  have hi' : i < (subtree u).rootDegree - 1 := by
    change i < outdegree u - 1
    omega
  exact of_decide_eq_true (List.all_eq_true.mp hv.2 i (List.mem_range.mpr hi'))

private def checkedLabels (t : PlaneTree) (f : List ℕ → ℤ)
    (hroot : f [] = 0) (h : labelledCheck t f = true) : WellLabelledPlaneTree :=
  { tree := t
    label := fun u => f u.1
    label_root := hroot
    label_first := fun u hu => (labelledCheck_at h u hu).1.1
    label_step := fun u i hi => (labelledCheck_at h u (by omega)).2 i hi
    label_last := fun u hu => (labelledCheck_at h u hu).1.2 }

private theorem checkedMinimum (L : WellLabelledPlaneTree) (b : ℤ) (u : L.tree.Vertex)
    (hu : L.label u = b) (h : ∀ v, b ≤ L.label v) : minLabel L = b := by
  unfold minLabel
  apply le_antisymm
  · exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, hu⟩)
  · apply Finset.le_min'
    intro a ha
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp ha
    exact h v

private def chain : LabelledMobileCell 4 1 :=
  ⟨zeroLabelled (PlaneTree.node [PlaneTree.node [PlaneTree.node [PlaneTree.leaf]]]),
    by decide, by decide⟩

private def repeatedTree : PlaneTree :=
  PlaneTree.node [PlaneTree.leaf, PlaneTree.node [PlaneTree.leaf]]

private def repeatedLabel : List ℕ → ℤ
  | [0] => -1
  | _ => 0

private def repeated : LabelledMobileCell 4 2 :=
  ⟨checkedLabels repeatedTree repeatedLabel rfl (by decide), by decide, by decide⟩

private theorem repeatedMin : minLabel repeated.1 = -1 := by
  let l : repeated.1.tree.Vertex := ⟨[0], ⟨PlaneTree.leaf, rfl⟩⟩
  apply checkedMinimum repeated.1 (-1) l rfl
  intro v
  have h : repeatedTree.vertices.all (fun a => decide (-1 ≤ repeatedLabel a)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h v.1 ((mem_vertices_iff repeatedTree v.1).mpr v.2))

private theorem chainMin : minLabel chain.1 = 0 :=
  checkedMinimum chain.1 0 ⟨[], isVertex_nil _⟩ rfl (fun _ => le_rfl)

private theorem sourceLabel_dfs {n K : ℕ} (T : LabelledMobileCell n K) (i : Fin (n - 1)) :
    whiteContourLabel T.1 (cellSource T i) = T.1.label (T.1.tree.dfsEquiv
      ⟨i.1, by have := i.2; have := T.2.1; omega⟩) :=
  bdgjs_whiteContour_label T.1 (sourceCorner T.1 (cellSource T i))

private theorem castCellSuccessor {n K : ℕ} (T : LabelledMobileCell n K)
    (i : Fin (n - 1)) :
    cellSuccessor T i =
      if whiteContourLabel T.1 (cellSource T i) = minLabel T.1 then none else
        ((List.range (n - 1)).map (fun s =>
          (⟨(i.1 + 1 + s) % (n - 1), Nat.mod_lt _ i.pos⟩ : Fin (n - 1)))).find?
            (fun j => decide (whiteContourLabel T.1 (cellSource T j) =
              whiteContourLabel T.1 (cellSource T i) - 1)) := by
  let l := cyclicWhiteContour T.1 (cellSource T i)
  let e := Fin.cast (congrArg (fun k : ℕ => k - 1) T.2.1)
  have hmap : l.map e = ((List.range (n - 1)).map fun s =>
      (⟨(i.1 + 1 + s) % (n - 1), Nat.mod_lt _ i.pos⟩ : Fin (n - 1))) := by
    apply List.ext_getElem (by simp [l, cyclicWhiteContour, T.2.1])
    intro k _ _
    apply Fin.ext
    simp only [l, cyclicWhiteContour, List.getElem_map, List.getElem_range, e, Fin.val_cast]
    change (i.1 + 1 + k) % (T.1.tree.size - 1) = _
    rw [T.2.1]
  have he (j : Fin (T.1.tree.size - 1)) : cellSource T (e j) = j := Fin.ext rfl
  unfold cellSuccessor bdgjsSuccessor
  by_cases h : whiteContourLabel T.1 (cellSource T i) = minLabel T.1
  · rw [ite_eq_left h, ite_eq_left h]
    rfl
  · rw [ite_eq_right h, ite_eq_right h, ← hmap, List.find?_map]
    simp only [Function.comp_def, he]
    rfl

private theorem chainSuccessors (i : Fin 3) : cellSuccessor chain i = none := by
  rw [castCellSuccessor, sourceLabel_dfs, chainMin]
  rfl

private theorem repeatedLabels (i : Fin 3) :
    whiteContourLabel repeated.1 (cellSource repeated i) = (![0, -1, 0] : Fin 3 → ℤ) i := by
  rw [sourceLabel_dfs]
  fin_cases i <;> rfl

private theorem repeatedSuccessors (i : Fin 3) :
    cellSuccessor repeated i = (![some 1, none, some 1] : Fin 3 → Option (Fin 3)) i := by
  rw [castCellSuccessor, repeatedMin]
  simp only [repeatedLabels]
  fin_cases i <;> decide

private def dartAddress {n K : ℕ} (_hn : 2 ≤ n) (T : LabelledMobileCell n K)
    (d : Fin (2 * (n - 1))) : Option (List ℕ) :=
  (cellDartVertex T d).map (fun v => v.1.1)

private theorem dartAddress_eq_iff {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K) (a b) :
    dartAddress hn T a = dartAddress hn T b ↔
      cellDartVertex T a = cellDartVertex T b := by
  unfold dartAddress
  apply Function.Injective.eq_iff
  exact Option.map_injective (fun _ _ h => Subtype.ext (Subtype.ext h))

private theorem dartAddress_via_corner {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (d : Fin (2 * (n - 1))) :
    dartAddress hn T d = (cellCorner T d).map (fun j =>
      (rightmostLeafProjection T.1 (sourceCorner T.1 (cellSource T j))).1.1) := by
  unfold dartAddress cellDartVertex
  rw [Option.map_map]
  apply congrArg (fun f => (cellCorner T d).map f)
  funext j
  exact congrArg (fun v : LeafVertex T.1.tree => v.1.1)
    (bdgjs_whiteContour_projection T.1 (sourceCorner T.1 (cellSource T j)))

private theorem repeatedAddresses (d : Fin 6) :
    dartAddress (by decide) repeated d =
      (![some [1, 0], some [0], some [0], none, some [1, 0], some [0]] :
        Fin 6 → Option (List ℕ)) d := by
  rw [dartAddress_via_corner]
  obtain ⟨i, rfl | rfl⟩ := source_or_target (N := 3) d
  · rw [cellCorner_source]
    fin_cases i <;> rfl
  · rw [cellCorner_target, repeatedSuccessors]
    fin_cases i <;> rfl

private def repeatedCorner (i : Fin 4) : Fin repeated.1.tree.size :=
  Fin.cast repeated.2.1.symm i

example :
    (List.finRange 4).map (fun i =>
      (bdgjsWhiteContourLeaf repeated.1 (repeatedCorner i)).1.1) =
        [[1, 0], [0], [1, 0], [1, 0]] := by
  have h (i : Fin 4) : (bdgjsWhiteContourLeaf repeated.1 (repeatedCorner i)).1.1 =
      (![[1, 0], [0], [1, 0], [1, 0]] : Fin 4 → List ℕ) i := by
    rw [bdgjs_whiteContour_projection]
    fin_cases i <;> rfl
  simp only [h]
  decide

private theorem chainAddresses (d : Fin 6) :
    dartAddress (by decide) chain d =
      (![some [0, 0, 0], none, some [0, 0, 0], none, some [0, 0, 0], none] :
        Fin 6 → Option (List ℕ)) d := by
  rw [dartAddress_via_corner]
  obtain ⟨i, rfl | rfl⟩ := source_or_target (N := 3) d
  · rw [cellCorner_source]
    fin_cases i <;> rfl
  · rw [cellCorner_target, chainSuccessors]
    fin_cases i <;> rfl

private def fixtureCorner {m : ℕ} (s : Fin m → Option (Fin m)) (j : Fin m) :
    List (Fin (2 * m)) :=
  (((List.finRange m).map (precedingCorner j)).filter (fun i => s i == some j)).map targetDart ++
    [sourceDart j]

private theorem fixtureVertexDarts {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K)
    (d : Fin (2 * (n - 1))) (s : Fin (n - 1) → Option (Fin (n - 1)))
    (ad : Fin (2 * (n - 1)) → Option (List ℕ)) (hs : cellSuccessor T = s)
    (ha : dartAddress hn T = ad) :
    insertedVertexDarts hn T (cellDartVertex T d) =
      if (ad d).isNone then ((List.finRange (n - 1)).filter fun i => (s i).isNone).reverse.map
        targetDart
      else ((List.finRange (n - 1)).flatMap (fixtureCorner s)).filter (fun x => ad x == ad d) := by
  have hc : cornerDarts T = fixtureCorner s := by
    funext j
    rw [cornerDarts_eq, hs]
    rfl
  have hd : (ad d).isNone = (cellDartVertex T d).isNone := by
    rw [← ha]
    simp [dartAddress]
  rw [hd]
  cases h : cellDartVertex T d with
  | none => simp [insertedVertexDarts, hs]
  | some u =>
    simp only [insertedVertexDarts, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, hc]
    apply List.filter_congr
    intro x _
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, beq_iff_eq]
    rw [← ha, dartAddress_eq_iff, h]

private theorem repeatedRotation (ε : Bool) (d : Fin 6) :
    (bdgjsRawMap (by decide) repeated ε).rotation.vertex d =
      (![4, 5, 1, 3, 0, 2] : Fin 6 → Fin 6) d := by
  change cyclicListSuccessor (insertedVertexDarts (by decide) repeated
    (cellDartVertex repeated d)) d = _
  rw [fixtureVertexDarts (by decide) repeated d _ _ (funext repeatedSuccessors)
    (funext repeatedAddresses)]
  fin_cases d <;> decide

private theorem chainRotation (ε : Bool) (d : Fin 6) :
    (bdgjsRawMap (by decide) chain ε).rotation.vertex d =
      (![2, 5, 4, 1, 0, 3] : Fin 6 → Fin 6) d := by
  change cyclicListSuccessor (insertedVertexDarts (by decide) chain
    (cellDartVertex chain d)) d = _
  rw [fixtureVertexDarts (by decide) chain d _ _ (funext chainSuccessors) (funext chainAddresses)]
  fin_cases d <;> decide

private theorem repeatedFace (ε : Bool) (d : Fin 6) :
    facePerm (bdgjsRawMap (by decide) repeated ε).rotation d =
      (![5, 4, 3, 1, 2, 0] : Fin 6 → Fin 6) d := by
  change (bdgjsRawMap (by decide) repeated ε).rotation.vertex (pairedDartPerm 3 d) = _
  rw [repeatedRotation]
  fin_cases d <;> decide

example (ε : Bool) :
    let R := bdgjsRawMap (by decide) repeated ε
    ∃ d e : Fin 6, d ≠ e ∧ orbit (facePerm R.rotation) d = orbit (facePerm R.rotation) e ∧
      orbit R.rotation.vertex d = orbit R.rotation.vertex e := by
  intro R
  refine ⟨1, 2, by decide, Quotient.sound ?_, Quotient.sound ?_⟩
  · have h : ((facePerm R.rotation) ^ 2) 1 = 2 := by
      rw [pow_succ, pow_one, Equiv.Perm.mul_apply]
      rw [repeatedFace, repeatedFace]
      rfl
    rw [← h]
    exact (Equiv.Perm.SameCycle.refl (facePerm R.rotation) 1).pow_right
  · have h : R.rotation.vertex 2 = 1 := repeatedRotation ε 2
    rw [← h]
    exact ((Equiv.Perm.SameCycle.refl R.rotation.vertex 2).pow_left (n := 1))

example (ε : Bool) : bdgjsTree (by decide) (bdgjsMap (by decide) repeated ε) = repeated ∧
    bdgjsSign (by decide) (bdgjsMap (by decide) repeated ε) = ε :=
  ⟨bdgjsTree_bdgjsMap (by decide) _ _, bdgjsSign_bdgjsMap (by decide) _ _⟩

private def figureTree : PlaneTree :=
  let l := PlaneTree.leaf
  PlaneTree.node [l, l, PlaneTree.node [PlaneTree.node [PlaneTree.node [l, l, l, l]], l],
    PlaneTree.node [PlaneTree.node [l, l, l], l]]

private def figureLabel : List ℕ → ℤ
  | [0] | [2, 0, 0, 0] | [2, 0, 0, 2] | [3, 0] | [3, 0, 2] => -1
  | [1] | [2, 0, 0, 1] | [3, 0, 0] => -2
  | [2] | [2, 1] => 1
  | _ => 0

private def figure : LabelledMobileCell 17 11 :=
  ⟨checkedLabels figureTree figureLabel rfl (by decide), by decide, by decide⟩

private def figureLeaves : List (List ℕ) :=
  [[3, 1], [0], [1], [2, 1], [2, 0, 0, 3], [2, 0, 0, 0], [2, 0, 0, 1], [2, 0, 0, 2],
    [3, 0, 2], [3, 0, 0], [3, 0, 1]]

example : figureLeaves.map figureLabel = [0, -1, -2, 1, 0, -1, -2, -1, -1, -2, 0] := by
  decide

private theorem figureMin : minLabel figure.1 = -2 := by
  let l : figure.1.tree.Vertex := ⟨[1], ⟨PlaneTree.leaf, rfl⟩⟩
  apply checkedMinimum figure.1 (-2) l rfl
  intro v
  have h : figureTree.vertices.all (fun a => decide (-2 ≤ figureLabel a)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h v.1 ((mem_vertices_iff figureTree v.1).mpr v.2))

private theorem figureLabels (i : Fin 16) :
    whiteContourLabel figure.1 (cellSource figure i) =
      (![0, -1, -2, 1, 0, 0, -1, -2, -1, 0, 1, 0, -1, -2, 0, -1] :
        Fin 16 → ℤ) i := by
  rw [sourceLabel_dfs]
  fin_cases i <;> rfl

private theorem figureSuccessors :
    cellSuccessor figure 0 = some 1 ∧ cellSuccessor figure 1 = some 2 := by
  simp only [castCellSuccessor, figureMin, figureLabels]
  decide

private theorem sourceDistance {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K)
    (ε : Bool) (i : Fin (n - 1)) :
    rawDistance (bdgjsRawMap hn T ε) (sourceDart i) =
      whiteContourLabel T.1 (cellSource T i) - (minLabel T.1 - 1) := by
  rw [rawDistance_forward, cellDartVertex, cellCorner_source]
  rfl

example (ε : Bool) :
    let R := bdgjsRawMap (by decide) repeated ε
    rawDistance R (0 : Fin 6) = 2 ∧ rawDistance R (2 : Fin 6) = 1 := by
  change rawDistance _ (sourceDart (0 : Fin 3)) = 2 ∧
    rawDistance _ (sourceDart (1 : Fin 3)) = 1
  simp only [sourceDistance, repeatedLabels, repeatedMin]
  decide

example : (bdgjsRawMap (by decide) repeated true).rootDart = (0 : Fin 6) := rfl

example : isDescent (bdgjsRawMap (by decide) oneEdge true)
      (bdgjsRawMap (by decide) oneEdge true).rootDart = true ∧
    isDescent (bdgjsRawMap (by decide) oneEdge false)
      (bdgjsRawMap (by decide) oneEdge false).rootDart = false :=
  ⟨rawForward_isDescent_source (by decide) oneEdge true 0,
    rawForward_isDescent_target (by decide) oneEdge false 0⟩

example :
    let R := bdgjsRawMap (by decide) figure true
    ((mapSimpleGraph R.rotation).dist R.point R.point : ℤ) ::
      ([0, 1, 2, 3, 4, 6, 7, 8, 12, 13, 14] : List (Fin 16)).map
        (fun i => rawDistance R (sourceDart i)) = [0, 3, 2, 1, 4, 3, 2, 1, 2, 2, 1, 3] := by
  simp only [SimpleGraph.dist_self, Int.natCast_zero, sourceDistance, figureLabels, figureMin,
    List.map_cons, List.map_nil]
  decide

example :
    let R := bdgjsRawMap (by decide) figure true
    R.rootDart = sourceDart (0 : Fin 16) ∧
      cellCorner figure (R.rotation.edge R.rootDart) = some 1 ∧
      cellCorner figure (R.rotation.edge (sourceDart (1 : Fin 16))) = some 2 := by
  change sourceDart (0 : Fin 16) = sourceDart (0 : Fin 16) ∧
    cellCorner figure (pairedDartPerm 16 (sourceDart 0)) = some 1 ∧
    cellCorner figure (pairedDartPerm 16 (sourceDart 1)) = some 2
  rw [paired_source, paired_source, cellCorner_target, cellCorner_target]
  exact ⟨rfl, figureSuccessors⟩

private theorem faceDegree_cycle {m : ℕ} (R : BDGJSRotationSystem m) (d : Fin (2 * m)) :
    faceDegree (orbit (facePerm R) d) = (dartCycle (facePerm R) d).length := by
  classical
  let q := facePerm R
  let L := dartCycle q d
  have h := dartCycle_nodup_mem q d
  let E : {c // orbit q c = orbit q d} ≃ {c // c ∈ L.toFinset} :=
    { toFun := fun c => ⟨c.1, List.mem_toFinset.mpr ((h.2 c.1).mpr
        (Quotient.eq.mp c.2).symm)⟩
      invFun := fun c => ⟨c.1, Quotient.sound ((h.2 c.1).mp (List.mem_toFinset.mp c.2)).symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change Nat.card {c // orbit q c = orbit q d} = L.length
  rw [Nat.card_congr E, Nat.card_eq_fintype_card, Fintype.card_coe,
    List.toFinset_card_of_nodup h.1]

private theorem chainFace (ε : Bool) (d : Fin 6) :
    facePerm (bdgjsRawMap (by decide) chain ε).rotation d =
      (![5, 2, 1, 4, 3, 0] : Fin 6 → Fin 6) d := by
  change (bdgjsRawMap (by decide) chain ε).rotation.vertex (pairedDartPerm 3 d) = _
  rw [chainRotation]
  fin_cases d <;> decide

example (ε : Bool) (f : OrbitClass (facePerm (bdgjsRawMap (by decide) chain ε).rotation)) :
    faceDegree f = 2 := by
  refine Quotient.inductionOn f ?_
  intro d
  change faceDegree (orbit (facePerm (bdgjsRawMap (by decide) chain ε).rotation) d) = 2
  rw [faceDegree_cycle]
  unfold dartCycle
  rw [show ((facePerm (bdgjsRawMap (by decide) chain ε).rotation) : Fin 6 → Fin 6) =
    ![5, 2, 1, 4, 3, 0] from funext (chainFace ε)]
  fin_cases d <;> decide

example (ε : Bool) :
    let R := (bdgjsRawMap (by decide) repeated ε).rotation
    faceDegree (orbit (facePerm R) (1 : Fin 6)) = 4 ∧
      faceDegree (orbit (facePerm R) (0 : Fin 6)) = 2 := by
  dsimp only
  rw [faceDegree_cycle, faceDegree_cycle]
  unfold dartCycle
  rw [show ((facePerm (bdgjsRawMap (by decide) repeated ε).rotation) : Fin 6 → Fin 6) =
    ![5, 4, 3, 1, 2, 0] from funext (repeatedFace ε)]
  decide

private theorem leaves_of_small_unary (t : PlaneTree) :
    (PlaneTree.node [t]).degreeCount 0 = t.degreeCount 0 := by
  simp [PlaneTree.degreeCount, PlaneTree.degrees_node]

private theorem smallSizeOne (t : PlaneTree) (ht : t.size = 1) : t = PlaneTree.leaf := by
  cases t with
  | node ts =>
    cases ts with
    | nil => rfl
    | cons s ss =>
      have hp := s.size_pos
      simp only [size_node, List.map_cons, List.sum_cons] at ht
      omega

private theorem smallSizeTwo (t : PlaneTree) (ht : t.size = 2) :
    t = PlaneTree.node [PlaneTree.leaf] := by
  cases t with
  | node ts =>
    rcases ts with _ | ⟨a, _ | ⟨b, bs⟩⟩
    · simp at ht
    · have ha := smallSizeOne a (by
        rw [size_node, List.map_singleton, List.sum_singleton] at ht
        omega)
      rw [ha]
    · have ha := a.size_pos
      have hb := b.size_pos
      simp only [size_node, List.map_cons, List.sum_cons] at ht
      omega

private theorem smallSizeThree (t : PlaneTree) (ht : t.size = 3) (hl : t.degreeCount 0 = 2) :
    t = PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf] := by
  cases t with
  | node ts =>
    rcases ts with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
    · simp at ht
    · have ha := smallSizeTwo a (by
        rw [size_node, List.map_singleton, List.sum_singleton] at ht
        omega)
      rw [ha] at hl
      exact (by decide : (PlaneTree.node [PlaneTree.node [PlaneTree.leaf]]).degreeCount 0 ≠ 2)
        hl |>.elim
    · have ha := a.size_pos
      have hb := b.size_pos
      simp only [size_node, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil] at ht
      rw [smallSizeOne a (by omega), smallSizeOne b (by omega)]
    · have ha := a.size_pos
      have hb := b.size_pos
      have hc := c.size_pos
      simp only [size_node, List.map_cons, List.sum_cons] at ht
      omega

private def threeShapes : Fin 3 → MobileShapeCell 4 2 :=
  ![⟨PlaneTree.node [PlaneTree.node [PlaneTree.leaf], PlaneTree.leaf], by decide, by decide⟩,
    ⟨repeatedTree, by decide, by decide⟩,
    ⟨PlaneTree.node [PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf]], by decide, by decide⟩]

private theorem threeShapes_surjective : Function.Surjective threeShapes := by
  rintro ⟨t, ht, hl⟩
  cases t with
  | node ts =>
    rcases ts with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, ds⟩⟩⟩⟩
    · simp at ht
    · have ha : a.size = 3 := by
        rw [size_node, List.map_singleton, List.sum_singleton] at ht
        omega
      have h := smallSizeThree a ha (by rwa [leaves_of_small_unary] at hl)
      exact ⟨2, Subtype.ext (congrArg (fun s => PlaneTree.node [s]) h.symm)⟩
    · have ha := a.size_pos
      have hb := b.size_pos
      simp only [size_node, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil] at ht
      by_cases h : a.size = 1
      · refine ⟨1, Subtype.ext ?_⟩
        change node [leaf, node [leaf]] = node [a, b]
        rw [smallSizeOne a h, smallSizeTwo b (by omega)]
      · refine ⟨0, Subtype.ext ?_⟩
        change node [node [leaf], leaf] = node [a, b]
        rw [smallSizeTwo a (by omega), smallSizeOne b (by omega)]
    · have ha := a.size_pos
      have hb := b.size_pos
      have hc := c.size_pos
      simp only [size_node, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil] at ht
      rw [smallSizeOne a (by omega), smallSizeOne b (by omega), smallSizeOne c (by omega)] at hl
      exact ((by decide : (PlaneTree.node
        [PlaneTree.leaf, PlaneTree.leaf, PlaneTree.leaf]).degreeCount 0 ≠ 2) hl).elim
    · have ha := a.size_pos
      have hb := b.size_pos
      have hc := c.size_pos
      have hd := d.size_pos
      simp only [size_node, List.map_cons, List.sum_cons] at ht
      omega

private def threeShapeEquiv : Fin 3 ≃ MobileShapeCell 4 2 :=
  Equiv.ofBijective threeShapes ⟨by
    have h : ∀ i j, (threeShapes i).1.degrees = (threeShapes j).1.degrees → i = j := by decide
    exact fun i j he => h i j (congrArg (fun t : MobileShapeCell 4 2 => t.1.degrees) he),
    threeShapes_surjective⟩

private theorem shapeWeight (s : MobileShapeCell 4 2) (p : ℕ → ℝ≥0∞) :
    s.1.weight p = p 2 * p 1 * p 0 ^ 2 := by
  obtain ⟨i, rfl⟩ := threeShapes_surjective s
  fin_cases i <;>
    simp [threeShapes, repeatedTree, PlaneTree.weight_node, pow_two, mul_assoc, mul_comm,
      mul_left_comm]

private theorem tripleBridges (s : MobileShapeCell 4 2) :
    Nat.card (BridgeChoices s.1) = 3 := by
  have h := congrArg ENNReal.toNNReal (weight_eq_prod_outdegree s.1
    (fun k => (Nat.card (LabelBridge k) : ℝ≥0∞)))
  simp only [ENNReal.toNNReal_prod, ENNReal.toNNReal_natCast] at h
  rw [← card_BridgeChoices_product, shapeWeight, card_labelBridge (by decide : 1 ≤ (2 : ℕ)),
    card_labelBridge (by decide : 1 ≤ (1 : ℕ)), card_labelBridge_zero] at h
  norm_num [ENNReal.toNNReal_mul] at h
  exact_mod_cast h.symm

private theorem repeatedCellCard : Fintype.card (OrientedLabelledMobileCell 4 2) = 18 := by
  classical
  have h3 : Nat.card (MobileShapeCell 4 2) = 3 := by
    rw [← Nat.card_congr threeShapeEquiv, Nat.card_fin]
  rw [← Nat.card_eq_fintype_card, ← Nat.card_congr (bridgeSignEquiv 4 2), Nat.card_sigma]
  simp only [Nat.card_prod, tripleBridges, Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card (α := MobileShapeCell 4 2), h3, smul_eq_mul]

private theorem repeatedCellWeight (q : ℕ → ℝ≥0) (T : LabelledMobileCell 4 2) :
    labelledMobileWeight q T = q 2 * q 1 := by
  let s : MobileShapeCell 4 2 := ⟨T.1.tree, T.2⟩
  have hb : bridgeChoiceWeight T.1 = 3 := by
    rw [bridgeChoiceWeight, ← card_BridgeChoices_product]
    exact_mod_cast (tripleBridges s)
  unfold labelledMobileWeight
  rw [show T.1.tree = s.1 from rfl, shapeWeight, hb]
  norm_num [mobileTheta, ENNReal.toNNReal_mul]
  field_simp
  change (3 : ℝ≥0) * q 2 * q 1 = q 2 * q 1 * 3
  ac_rfl

example (q : ℕ → ℝ≥0) (ε : Bool) :
    pointedMapWeight q (bdgjsMap (by decide) repeated ε) = q 2 * q 1 := by
  rw [bdgjs_weight, repeatedCellWeight]

private theorem repeatedTotalWeight (q : ℕ → ℝ≥0) :
    (∑ x : OrientedLabelledMobileCell 4 2, labelledMobileWeight q x.1) = 18 * (q 2 * q 1) := by
  simp only [repeatedCellWeight, Finset.sum_const, Finset.card_univ, repeatedCellCard, nsmul_eq_mul,
    Nat.cast_ofNat]

private theorem repeatedPositive (q : ℕ → ℝ≥0) (h₁ : 0 < q 1) (h₂ : 0 < q 2) :
    0 < ∑ x : OrientedLabelledMobileCell 4 2, labelledMobileWeight q x.1 := by
  rw [repeatedTotalWeight]
  positivity

private theorem repeatedAtom (q : ℕ → ℝ≥0) (h₁ : 0 < q 1) (h₂ : 0 < q 2)
    (x : OrientedLabelledMobileCell 4 2) :
    BGW.Probability.weightedFinitePMFNNReal
      (fun x : OrientedLabelledMobileCell 4 2 => labelledMobileWeight q x.1)
      (repeatedPositive q h₁ h₂) x = (1 / 18 : ℝ≥0∞) := by
  unfold BGW.Probability.weightedFinitePMFNNReal
  rw [BGW.Probability.weightedFinitePMF_apply, ← ENNReal.ofNNReal_finsetSum, repeatedTotalWeight]
  change (labelledMobileWeight q x.1 : ℝ≥0∞) / ↑(18 * (q 2 * q 1) : ℝ≥0) = _
  rw [repeatedCellWeight]
  simp only [ENNReal.coe_mul, ENNReal.coe_ofNat, ENNReal.div_eq_inv_mul]
  have hn : (q 2 : ℝ≥0∞) * (q 1 : ℝ≥0∞) ≠ 0 := by positivity
  have ht : (q 2 : ℝ≥0∞) * (q 1 : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top
  rw [ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by simp)),
    mul_assoc, ENNReal.inv_mul_cancel hn ht, mul_one]

example (q : ℕ → ℝ≥0) (h₁ : 0 < q 1) (h₂ : 0 < q 2) (ε : Bool) :
    BGW.Probability.weightedFinitePMFNNReal (pointedMapWeight q)
      (by rw [bdgjs_sum_weight (by decide : 2 ≤ 4)]; exact repeatedPositive q h₁ h₂)
      (bdgjsMap (by decide) repeated ε) = (1 / 18 : ℝ≥0∞) := by
  rw [← bdgjs_law_atom (by decide) q (repeatedPositive q h₁ h₂)]
  exact repeatedAtom q h₁ h₂ (repeated, ε)

example (ε : Bool) :
    BGW.Probability.weightedFinitePMFNNReal
      (fun x : OrientedLabelledMobileCell 4 2 => labelledMobileWeight (fun _ => 1) x.1)
      (repeatedPositive (fun _ => 1) zero_lt_one zero_lt_one) (repeated, ε) = (1 / 18 : ℝ≥0∞) :=
  repeatedAtom (fun _ => 1) zero_lt_one zero_lt_one (repeated, ε)

example : (∑ x : OrientedLabelledMobileCell 4 2, labelledMobileWeight (fun _ => 0) x.1) = 0 := by
  rw [repeatedTotalWeight]
  simp

end

end BGWTest.LabelledMobileNarrow
