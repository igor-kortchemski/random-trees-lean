/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Tree.ContourVertices
import BGW.Multitype.TwoType.JansonStefansson
import all BGW.RandomMaps.LabelledMobileAuxJS

/-!
# The white contour and the collapse DFS

At a white vertex the JS collapse replaces the sequence of black children by a last-child
chain. The contour at white visits projects to the rightmost leaf along this chain.
-/

open BGW.PlaneTree
open BGW.Multitype.TwoType (jsCollapseEven jsCollapseOdd jsCollapseEven_node jsCollapseOdd_node
  jsChain appendLastChild)
namespace BGW.RandomMaps

/-- Address of the rightmost leaf, used to identify a DFS position with a white corner. -/
private def rightmostLeafAddress : PlaneTree → List ℕ :=
  PlaneTree.fold fun cs => match cs.reverse with
    | [] => []
    | c :: _ => (cs.length - 1) :: c

private theorem rightmostLeafAddress_node (ts : List PlaneTree) (s : PlaneTree) :
    rightmostLeafAddress (node (ts ++ [s])) =
      ts.length :: rightmostLeafAddress s := by
  simp [rightmostLeafAddress, PlaneTree.fold_node, List.reverse_append]

private theorem fringe_rightmostLeafAddress (t : PlaneTree) :
    t.fringe? (rightmostLeafAddress t) = some leaf := by
  induction t with
  | node ts ih =>
    cases ts using List.reverseRecOn with
    | nil => rfl
    | append_singleton ts s =>
      rw [rightmostLeafAddress_node, fringe?_node_cons]
      simpa using ih s (by simp)

private theorem vertexContour_parity (t : PlaneTree) (i : ℕ) (hi : i < t.vertexContour.length) :
    t.vertexContour[i].length % 2 = i % 2 := by
  induction i with
  | zero =>
    have h := head?_vertexContour t
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi, Option.some.injEq] at h
    simp [h]
  | succ i ih =>
    have hi' : i < t.vertexContour.length := by omega
    have hprev := ih hi'
    have hadj := List.isChain_iff_getElem.mp (isChain_vertexContour t) i hi
    have hdist := graphDist_add_two_lca t.vertexContour[i] t.vertexContour[i + 1]
    omega

private def whiteAddresses (t : PlaneTree) : List (List ℕ) :=
  t.vertexContour.filter (fun a => a.length % 2 == 0)

private def blackAddresses (t : PlaneTree) : List (List ℕ) :=
  t.vertexContour.filter (fun a => a.length % 2 == 1)

private def projectedAddress (t : PlaneTree) (a : List ℕ) : List ℕ :=
  a ++ ((t.fringe? a).map rightmostLeafAddress).getD []

private def projectedDFS (t : PlaneTree) : List (List ℕ) :=
  t.vertices.map (projectedAddress t)

private theorem whiteAddresses_node (ts : List PlaneTree) :
    whiteAddresses (node ts) =
      [] :: (ts.mapIdx (fun i s => (blackAddresses s).map (i :: ·) ++ [[]])).flatten := by
  rw [whiteAddresses, vertexContour_node, List.filter_cons]
  simp only [List.length_nil, Nat.zero_mod, beq_self_eq_true, ↓reduceIte,
    List.filter_flatten]
  congr 1
  apply congrArg List.flatten
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp only [List.getElem_map, List.getElem_mapIdx, List.filter_append, List.filter_map]
  congr 2
  apply List.filter_congr
  intro a _
  simp only [Function.comp_apply, List.length_cons]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  omega

private theorem blackAddresses_node (ts : List PlaneTree) :
    blackAddresses (node ts) =
      (ts.mapIdx (fun i s => (whiteAddresses s).map (i :: ·))).flatten := by
  rw [blackAddresses, vertexContour_node, List.filter_cons]
  simp only [List.length_nil, Nat.zero_mod, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    List.filter_flatten]
  apply congrArg List.flatten
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp only [List.getElem_map, List.getElem_mapIdx, List.filter_append, List.filter_map]
  simp only [List.filter_cons, List.length_nil, Nat.zero_mod, Nat.reduceBEq,
    Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.append_nil, whiteAddresses]
  congr 1
  apply List.filter_congr
  intro a _
  simp only [Function.comp_apply, List.length_cons]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  omega

private theorem projectedDFS_node (ts : List PlaneTree) :
    projectedDFS (node ts) =
      rightmostLeafAddress (node ts) ::
        (ts.mapIdx (fun i s => (projectedDFS s).map (i :: ·))).flatten := by
  rw [projectedDFS, vertices_node, List.map_cons, List.map_flatten]
  change rightmostLeafAddress (node ts) :: _ = _
  congr 1
  apply congrArg List.flatten
  apply List.ext_getElem (by simp)
  intro i hi hj
  have hit : i < ts.length := by simpa using hj
  simp only [List.getElem_map, List.getElem_mapIdx, projectedDFS, List.map_map]
  apply List.map_congr_left
  intro a _
  simp [projectedAddress, List.getElem?_eq_getElem hit]

private def shiftFirst : List ℕ → List ℕ
  | [] => []
  | i :: a => (i + 1) :: a

private theorem whiteAddresses_cons (s : PlaneTree) (ss : List PlaneTree) :
    whiteAddresses (node (s :: ss)) =
      ([] :: (blackAddresses s).map (0 :: ·)) ++
        (whiteAddresses (node ss)).map shiftFirst := by
  rw [whiteAddresses_node, whiteAddresses_node]
  simp only [List.mapIdx_cons, List.flatten_cons, List.map_cons, shiftFirst, List.cons_append,
    List.map_flatten, List.append_assoc, List.nil_append]
  congr 3
  apply congrArg List.flatten
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp [List.getElem_map, List.getElem_mapIdx, List.map_map, shiftFirst, Function.comp_def]

private theorem jsEvenAddress_shiftFirst (s : PlaneTree) (ss : List PlaneTree) (a : List ℕ) :
    jsEvenAddress (node (s :: ss)) (shiftFirst a) =
      s.rootDegree :: jsEvenAddress (node ss) a := by
  cases a with
  | nil => simp [shiftFirst, jsEvenAddress_node_nil]
  | cons i a =>
    rw [shiftFirst, jsEvenAddress_node_cons, jsEvenAddress_node_cons]
    simp

private theorem jsOddAddress_blackAddresses (ts : List PlaneTree)
    (ih : ∀ s ∈ ts, (whiteAddresses s).map (jsEvenAddress s) =
      projectedDFS (jsCollapseEven s)) :
    (blackAddresses (node ts)).map (jsOddAddress (node ts)) =
      (ts.mapIdx (fun i s => (projectedDFS (jsCollapseEven s)).map (i :: ·))).flatten := by
  rw [blackAddresses_node, List.map_flatten]
  apply congrArg List.flatten
  apply List.ext_getElem (by simp)
  intro i hi hj
  have hit : i < ts.length := by simpa using hj
  simp only [List.getElem_map, List.getElem_mapIdx]
  rw [← ih ts[i] (List.getElem_mem hit), List.map_map, List.map_map]
  apply List.map_congr_left
  intro a _
  rw [Function.comp_apply, Function.comp_apply, jsOddAddress_node_cons,
    List.getElem?_eq_getElem hit]

private theorem jsEvenAddress_whiteAddresses_pair (t : PlaneTree) :
    (whiteAddresses t).map (jsEvenAddress t) = projectedDFS (jsCollapseEven t) ∧
      (blackAddresses t).map (jsOddAddress t) =
        (t.children.mapIdx (fun i u =>
          (projectedDFS (jsCollapseEven u)).map (i :: ·))).flatten := by
  induction t with
  | node ts ih =>
    have h : ∀ ts : List PlaneTree,
        (∀ s ∈ ts, (blackAddresses s).map (jsOddAddress s) =
          (s.children.mapIdx (fun i u =>
            (projectedDFS (jsCollapseEven u)).map (i :: ·))).flatten) →
        (whiteAddresses (node ts)).map (jsEvenAddress (node ts)) =
          projectedDFS (jsCollapseEven (node ts)) := by
      intro ts hs
      induction ts with
      | nil => rfl
      | cons s ss ihss =>
        let tail := jsCollapseEven (node ss)
        have htree : jsCollapseEven (node (s :: ss)) =
            node (s.children.map jsCollapseEven ++ [tail]) := by
          rw [jsCollapseEven_node, List.map_cons, jsChain_step, jsAppend_eq]
          cases s with
          | node rs => simp only [jsCollapseOdd_node, children_node, tail, jsCollapseEven_node]
        have hright (l : List PlaneTree) :
            rightmostLeafAddress (jsCollapseEven (node l)) = l.map PlaneTree.rootDegree := by
          rw [jsCollapseEven_node]
          induction l with
          | nil => rfl
          | cons u us ihu =>
            rw [List.map_cons, jsChain_step, jsAppend_eq, rightmostLeafAddress_node]
            have hd : (jsCollapseOdd u).children.length = u.rootDegree :=
              rootDegree_jsCollapseOdd jsCollapseOdd_node u
            rw [hd, ihu, List.map_cons]
        have heven : (whiteAddresses (node ss)).map (jsEvenAddress (node ss)) =
            projectedDFS tail := ihss (fun u hu => hs u (List.mem_cons_of_mem _ hu))
        have hfirst (a : List ℕ) :
            jsEvenAddress (node (s :: ss)) (0 :: a) = jsOddAddress s a := by
          simp [jsEvenAddress_node_cons]
        rw [whiteAddresses_cons, List.map_append, List.map_cons, jsEvenAddress_node_nil,
          List.map_map, List.map_map, htree, projectedDFS_node, List.mapIdx_concat,
          List.flatten_append, List.flatten_singleton, ← List.cons_append]
        simp only [List.length_map, ← htree, hright]
        congr 1
        congr 1
        · have hmap :
              (blackAddresses s).map (jsEvenAddress (node (s :: ss)) ∘ (0 :: ·)) =
                (blackAddresses s).map (jsOddAddress s) :=
              List.map_congr_left (fun a _ => hfirst a)
          rw [hmap, hs s List.mem_cons_self]
          apply congrArg List.flatten
          apply List.ext_getElem (by simp)
          intro i hi hj
          simp only [List.getElem_map, List.getElem_mapIdx]
        · rw [← heven, List.map_map]
          apply List.map_congr_left
          intro a _
          simp [jsEvenAddress_shiftFirst, PlaneTree.rootDegree]
    constructor
    · exact h ts (fun s hs => (ih s hs).2)
    · simpa only [children_node] using
        jsOddAddress_blackAddresses ts (fun s hs => (ih s hs).1)

private theorem jsEvenAddress_whiteAddresses (t : PlaneTree) :
    (whiteAddresses t).map (jsEvenAddress t) = projectedDFS (jsCollapseEven t) :=
  (jsEvenAddress_whiteAddresses_pair t).1

private theorem getElem?_filter_alternate {α : Type*} (p : α → Bool)
    (l : List α) (hp : ∀ i (hi : i < l.length), p l[i] = (i % 2 == 0)) (j : ℕ) :
    (l.filter p)[j]? = l[2 * j]? := by
  cases l with
  | nil => simp
  | cons a l =>
    have ha : p a = true := hp 0 (by simp)
    cases l with
    | nil =>
      simp only [List.filter_cons, ha, List.filter_nil, ↓reduceIte]
      cases j <;> simp
    | cons b l =>
      have hb : p b = false := hp 1 (by simp)
      have hl (i : ℕ) (hi : i < l.length) : p l[i] = (i % 2 == 0) := by
        have hp' := hp (i + 2) (by simp only [List.length_cons]; omega)
        have hmod : (i + 2) % 2 = i % 2 := by omega
        simpa only [List.getElem_cons_succ, hmod] using hp'
      cases j with
      | zero => simp [ha]
      | succ j =>
        rw [show 2 * (j + 1) = 2 * j + 2 by omega]
        simpa only [List.filter_cons, ha, hb, ↓reduceIte, Bool.false_eq_true,
          List.getElem?_cons_succ] using getElem?_filter_alternate p l hl j
termination_by l.length

private theorem getElem?_whiteAddresses (t : PlaneTree) (j : ℕ) :
    (whiteAddresses t)[j]? = t.vertexContour[2 * j]? :=
  getElem?_filter_alternate _ _ (fun i hi => by rw [vertexContour_parity t i hi]) j

end BGW.RandomMaps
