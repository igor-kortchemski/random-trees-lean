/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.NongenericLocation
public import BGW.Spine.CondensationTree

/-! Canonical DFS recursion and finite transport for `BGW.Spine.CondensationDepth`. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter ProbabilityTheory
open scoped Topology ENNReal
open BGW
open BGW.LocallyFinite
open BGW.StableTrees.LeafConditioning (finiteTreeEvent)

namespace BGW.Spine

/-- Climb reversed parent addresses until a next sibling exists. -/
private def dfsNext.ascend (T : Extended.Tree) : Address → Address
  | [] => []
  | j :: revParent =>
      if ((j + 1 : ℕ) : ℕ∞) ≤ T.val revParent.reverse then revParent.reverse ++ [j + 1]
      else dfsNext.ascend T revParent

/-- One DFS successor; `[]` is the junk successor after the last vertex of a finite tree. -/
private def dfsNext (T : Extended.Tree) (u : Address) : Address :=
  if T.val u ≠ 0 then u ++ [1] else dfsNext.ascend T u.reverse

/-- Address at zero-based DFS index `k`, with one-based child labels; `k = 0` is the root.
Finite exhaustion repeats `[]`; an infinite earlier branch can prevent visits to later siblings. -/
@[no_expose] def dfsAddress (T : Extended.Tree) : ℕ → Address
  | 0 => []
  | 1 => dfsNext T []
  | k + 2 =>
      let u := dfsAddress T (k + 1)
      if u = [] then [] else dfsNext T u

/-- First DFS visit to `u`, or `none` if no visit exists; zero is a valid root index. -/
def firstDfsIndexOf (T : Extended.Tree) (u : Address) : Option ℕ := by
  classical
  exact if h : ∃ k, dfsAddress T k = u then some (Nat.find h) else none

private theorem dfsNext_ascend_child (T : Extended.Tree) (j : ℕ) :
    ∀ w : Address, dfsNext.ascend T (w ++ [j]) =
      if dfsNext.ascend (Extended.child T j) w = [] then dfsNext.ascend T [j]
      else j :: dfsNext.ascend (Extended.child T j) w
  | [] => by simp [dfsNext.ascend]
  | x :: w => by
      by_cases hs : ((x + 1 : ℕ) : ℕ∞) ≤ (Extended.child T j).val w.reverse
      · have hT : ((x + 1 : ℕ) : ℕ∞) ≤ T.val (w ++ [j]).reverse := by simpa using hs
        have hS : dfsNext.ascend (Extended.child T j) (x :: w) =
            w.reverse ++ [x + 1] := by
          rw [dfsNext.ascend]
          simp only [hs, ite_true]
        calc
          dfsNext.ascend T (x :: (w ++ [j])) = (w ++ [j]).reverse ++ [x + 1] := by
            rw [dfsNext.ascend]
            simp only [hT, ite_true]
          _ = j :: (w.reverse ++ [x + 1]) := by simp
          _ = if dfsNext.ascend (Extended.child T j) (x :: w) = [] then
                dfsNext.ascend T [j]
              else j :: dfsNext.ascend (Extended.child T j) (x :: w) := by
            rw [hS]
            simp
      · have hT : ¬((x + 1 : ℕ) : ℕ∞) ≤ T.val (w ++ [j]).reverse := by simpa using hs
        have hS : dfsNext.ascend (Extended.child T j) (x :: w) =
            dfsNext.ascend (Extended.child T j) w := by
          rw [dfsNext.ascend]
          simp only [hs, ite_false]
        calc
          dfsNext.ascend T (x :: (w ++ [j])) = dfsNext.ascend T (w ++ [j]) := by
            rw [dfsNext.ascend]
            simp only [hT, ite_false]
          _ = if dfsNext.ascend (Extended.child T j) w = [] then
                dfsNext.ascend T [j] else j :: dfsNext.ascend (Extended.child T j) w :=
            dfsNext_ascend_child T j w
          _ = if dfsNext.ascend (Extended.child T j) (x :: w) = [] then
                dfsNext.ascend T [j]
              else j :: dfsNext.ascend (Extended.child T j) (x :: w) := by
            rw [hS]

private theorem dfsNext_child (T : Extended.Tree) (j : ℕ) (u : Address) :
    dfsNext T (j :: u) =
      if dfsNext (Extended.child T j) u = [] then dfsNext.ascend T [j]
      else j :: dfsNext (Extended.child T j) u := by
  by_cases h : T.val (j :: u) ≠ 0
  · have hc : (Extended.child T j).val u ≠ 0 := h
    simp [dfsNext, h]
  · have hc : ¬(Extended.child T j).val u ≠ 0 := h
    simp [dfsNext, h, List.reverse_cons, dfsNext_ascend_child]



private def tailAddress : Address → Address
  | [] => []
  | j :: u => (j + 1) :: u

private theorem positiveAddress_tailAddress (u : List ℕ) :
    PlaneTree.positiveAddress (tailAddress u) = tailAddress (PlaneTree.positiveAddress u) := by
  cases u <;> simp [tailAddress, PlaneTree.positiveAddress, Nat.add_comm]

private def forestVertices (q : ℕ) (ts : List PlaneTree) : List (List ℕ) :=
  (ts.mapIdx fun i t => t.vertices.map (fun u => (q + i) :: u)).flatten

private theorem vertices_node_forest (ts : List PlaneTree) :
    (PlaneTree.node ts).vertices = [] :: forestVertices 0 ts := by
  simp [PlaneTree.vertices_node, forestVertices]

private theorem forestVertices_cons (q : ℕ) (s : PlaneTree) (ss : List PlaneTree) :
    forestVertices q (s :: ss) = s.vertices.map (fun u => q :: u) ++
      forestVertices (q + 1) ss := by
  simp [forestVertices, List.mapIdx_cons, Nat.add_comm, Nat.add_left_comm]

private theorem forestVertices_succ (q : ℕ) (ts : List PlaneTree) :
    forestVertices (q + 1) ts = (forestVertices q ts).map tailAddress := by
  induction ts generalizing q with
  | nil => simp [forestVertices]
  | cons s ss ih =>
      rw [forestVertices_cons, forestVertices_cons, ih]
      simp only [List.map_append, List.map_map, Function.comp_def]
      congr 1

private theorem vertices_cons_getElem? (s : PlaneTree) (ss : List PlaneTree) (r : ℕ) :
    (PlaneTree.node (s :: ss)).vertices[r + 1]? =
      if r < s.size then (s.vertices[r]?).map (fun u => 0 :: u)
      else ((PlaneTree.node ss).vertices[r + 1 - s.size]?).map tailAddress := by
  have hlen : (s.vertices.map (fun u => 0 :: u)).length = s.size := by simp
  rw [vertices_node_forest, List.getElem?_cons_succ, forestVertices_cons]
  by_cases hr : r < s.size
  · rw [List.getElem?_append_left (by simpa using hr)]
    simp only [hr, ite_true, List.getElem?_map]
  · rw [List.getElem?_append_right (by simpa using hr), hlen]
    have hshift := forestVertices_succ 0 ss
    rw [hshift, List.getElem?_map]
    rw [vertices_node_forest]
    have hr' : r + 1 - s.size = (r - s.size) + 1 := by omega
    simp only [hr, ite_false, hr', List.getElem?_cons_succ]

private theorem vertices_cons_tail_bound (s : PlaneTree) (ss : List PlaneTree) (r : ℕ)
    (hr : r + 1 < (PlaneTree.node (s :: ss)).vertices.length) (hlt : ¬r < s.size) :
    r + 1 - s.size < (PlaneTree.node ss).vertices.length := by
  let v := (PlaneTree.node (s :: ss)).vertices[r + 1]'hr
  have hsumm : some v = ((PlaneTree.node ss).vertices[r + 1 - s.size]?).map tailAddress := by
    calc
      some v = (PlaneTree.node (s :: ss)).vertices[r + 1]? :=
        (List.getElem?_eq_getElem hr).symm
      _ = if r < s.size then (s.vertices[r]?).map (fun u => 0 :: u)
          else ((PlaneTree.node ss).vertices[r + 1 - s.size]?).map tailAddress :=
        vertices_cons_getElem? s ss r
      _ = ((PlaneTree.node ss).vertices[r + 1 - s.size]?).map tailAddress := by
        simp only [hlt, ite_false]
  cases hv : (PlaneTree.node ss).vertices[r + 1 - s.size]? with
  | none =>
      rw [hv] at hsumm
      have hnone : some v = none := by simpa only [Option.map_none] using hsumm
      cases hnone
  | some w => exact (List.getElem?_eq_some_iff.mp hv).1

private theorem vertices_cons_getElem (s : PlaneTree) (ss : List PlaneTree) (r : ℕ)
    (hr : r + 1 < (PlaneTree.node (s :: ss)).vertices.length) :
    (PlaneTree.node (s :: ss)).vertices[r + 1]'hr =
      if h : r < s.size then 0 :: s.vertices[r]'(by simpa using h)
      else tailAddress ((PlaneTree.node ss).vertices[r + 1 - s.size]'
        (vertices_cons_tail_bound s ss r hr h)) := by
  let v := (PlaneTree.node (s :: ss)).vertices[r + 1]'hr
  by_cases hlt : r < s.size
  · have hsumm : some v = (s.vertices[r]?).map (fun u => 0 :: u) := by
      calc
        some v = (PlaneTree.node (s :: ss)).vertices[r + 1]? :=
          (List.getElem?_eq_getElem hr).symm
        _ = if r < s.size then (s.vertices[r]?).map (fun u => 0 :: u)
            else ((PlaneTree.node ss).vertices[r + 1 - s.size]?).map tailAddress :=
          vertices_cons_getElem? s ss r
        _ = (s.vertices[r]?).map (fun u => 0 :: u) := by simp only [hlt, ite_true]
    rw [List.getElem?_eq_getElem (by simpa using hlt)] at hsumm
    have heq : v = 0 :: s.vertices[r]'(by simpa using hlt) := Option.some.inj hsumm
    change v = _
    simp only [hlt, dite_true]
    exact heq
  · have hsumm : some v = ((PlaneTree.node ss).vertices[r + 1 - s.size]?).map tailAddress := by
      calc
        some v = (PlaneTree.node (s :: ss)).vertices[r + 1]? :=
          (List.getElem?_eq_getElem hr).symm
        _ = if r < s.size then (s.vertices[r]?).map (fun u => 0 :: u)
            else ((PlaneTree.node ss).vertices[r + 1 - s.size]?).map tailAddress :=
          vertices_cons_getElem? s ss r
        _ = ((PlaneTree.node ss).vertices[r + 1 - s.size]?).map tailAddress := by
          simp only [hlt, ite_false]
    cases hv : (PlaneTree.node ss).vertices[r + 1 - s.size]? with
    | none =>
        rw [hv] at hsumm
        have hnone : some v = none := by simpa only [Option.map_none] using hsumm
        cases hnone
    | some w =>
        rw [hv] at hsumm
        have heq : v = tailAddress w := Option.some.inj hsumm
        have hw := (List.getElem?_eq_some_iff.mp hv).2
        change v = _
        simp only [hlt, dite_false]
        rw [heq, hw]

private theorem child_ofTree_depth (T : LocallyFinite.Tree) (j : ℕ) :
    Extended.child (Extended.ofTree T) j = Extended.ofTree (LocallyFinite.child T j) := by
  apply Subtype.ext
  funext u
  simp

private theorem child_ofPlaneTree_cons (s : PlaneTree) (ss : List PlaneTree) :
    Extended.child (Extended.ofPlaneTree (PlaneTree.node (s :: ss))) 1 =
      Extended.ofPlaneTree s := by
  rw [Extended.ofPlaneTree, child_ofTree_depth]
  congr 1
  exact PlaneTree.child_toLocallyFinite 0 (by simp)

private theorem offspring_tailAddress (s : PlaneTree) (ss : List PlaneTree) (j : ℕ)
    (u : Address) (hj : 1 ≤ j) :
    (Extended.ofPlaneTree (PlaneTree.node (s :: ss))).val (tailAddress (j :: u)) =
      (Extended.ofPlaneTree (PlaneTree.node ss)).val (j :: u) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  simp [Extended.ofPlaneTree, PlaneTree.toLocallyFinite,
    PlaneTree.offspringAt, tailAddress]

private theorem ofPlaneTree_val_nil (t : PlaneTree) :
    (Extended.ofPlaneTree t).val [] = (t.rootDegree : ℕ∞) := by
  simpa [Extended.degree] using Extended.degree_ofPlaneTree t

private theorem dfsNext_ascend_tail (s : PlaneTree) (ss : List PlaneTree) (j : ℕ)
    (hj : 1 ≤ j) : ∀ w : Address,
      dfsNext.ascend (Extended.ofPlaneTree (PlaneTree.node (s :: ss))) (w ++ [j + 1]) =
        tailAddress (dfsNext.ascend (Extended.ofPlaneTree (PlaneTree.node ss)) (w ++ [j]))
  | [] => by
      simp only [List.nil_append, dfsNext.ascend, List.reverse_nil, ofPlaneTree_val_nil]
      simp only [PlaneTree.rootDegree_node]
      by_cases h : ((j + 1 + 1 : ℕ) : ℕ∞) ≤
          (((PlaneTree.node (s :: ss)).children.length : ℕ) : ℕ∞)
      · have hr : ((j + 1 : ℕ) : ℕ∞) ≤
            (((PlaneTree.node ss).children.length : ℕ) : ℕ∞) := by
          have hn : j + 1 + 1 ≤ (PlaneTree.node (s :: ss)).children.length := by
            exact_mod_cast h
          simp only [PlaneTree.children_node, List.length_cons] at hn
          have hn' : j + 1 ≤ ss.length := by omega
          simp only [PlaneTree.children_node]
          exact_mod_cast hn' 
        simp only [PlaneTree.children_node] at h hr
        simp only [h, hr, ite_true, tailAddress]
      · have hr : ¬((j + 1 : ℕ) : ℕ∞) ≤
            (((PlaneTree.node ss).children.length : ℕ) : ℕ∞) := by
          have hn : ¬j + 1 + 1 ≤ (PlaneTree.node (s :: ss)).children.length := by
            exact_mod_cast h
          simp only [PlaneTree.children_node, List.length_cons] at hn
          have hn' : ¬j + 1 ≤ ss.length := by omega
          simp only [PlaneTree.children_node]
          exact_mod_cast hn' 
        simp only [PlaneTree.children_node] at h hr
        simp only [h, hr, ite_false, tailAddress]
  | x :: w => by
      by_cases hs : ((x + 1 : ℕ) : ℕ∞) ≤
          (Extended.ofPlaneTree (PlaneTree.node ss)).val (w ++ [j]).reverse
      · have hT : ((x + 1 : ℕ) : ℕ∞) ≤
            (Extended.ofPlaneTree (PlaneTree.node (s :: ss))).val (w ++ [j + 1]).reverse := by
          rw [show (w ++ [j + 1]).reverse = tailAddress ((w ++ [j]).reverse) by
            cases w <;> simp [tailAddress]]
          rw [show (w ++ [j]).reverse = j :: w.reverse by simp]
          rw [offspring_tailAddress s ss j w.reverse hj]
          simpa using hs
        have hS : dfsNext.ascend (Extended.ofPlaneTree (PlaneTree.node ss)) (x :: (w ++ [j])) =
            (w ++ [j]).reverse ++ [x + 1] := by
          rw [dfsNext.ascend]
          simp only [hs, ite_true]
        calc
          dfsNext.ascend (Extended.ofPlaneTree (PlaneTree.node (s :: ss)))
              (x :: (w ++ [j + 1])) = (w ++ [j + 1]).reverse ++ [x + 1] := by
            rw [dfsNext.ascend]
            simp only [hT, ite_true]
          _ = tailAddress ((w ++ [j]).reverse ++ [x + 1]) := by
            cases w <;> simp [tailAddress]
          _ = tailAddress (dfsNext.ascend (Extended.ofPlaneTree (PlaneTree.node ss))
              (x :: (w ++ [j]))) := by rw [hS]
      · have hT : ¬((x + 1 : ℕ) : ℕ∞) ≤
            (Extended.ofPlaneTree (PlaneTree.node (s :: ss))).val (w ++ [j + 1]).reverse := by
          rw [show (w ++ [j + 1]).reverse = tailAddress ((w ++ [j]).reverse) by
            cases w <;> simp [tailAddress]]
          rw [show (w ++ [j]).reverse = j :: w.reverse by simp]
          rw [offspring_tailAddress s ss j w.reverse hj]
          simpa using hs
        have hS : dfsNext.ascend (Extended.ofPlaneTree (PlaneTree.node ss)) (x :: (w ++ [j])) =
            dfsNext.ascend (Extended.ofPlaneTree (PlaneTree.node ss)) (w ++ [j]) := by
          rw [dfsNext.ascend]
          simp only [hs, ite_false]
        calc
          dfsNext.ascend (Extended.ofPlaneTree (PlaneTree.node (s :: ss)))
              (x :: (w ++ [j + 1])) = dfsNext.ascend (Extended.ofPlaneTree
              (PlaneTree.node (s :: ss))) (w ++ [j + 1]) := by
            rw [dfsNext.ascend]
            simp only [hT, ite_false]
          _ = tailAddress (dfsNext.ascend (Extended.ofPlaneTree (PlaneTree.node ss))
              (w ++ [j])) := dfsNext_ascend_tail s ss j hj w
          _ = tailAddress (dfsNext.ascend (Extended.ofPlaneTree (PlaneTree.node ss))
              (x :: (w ++ [j]))) := by rw [hS]

private theorem dfsNext_tail_cons_positive (s : PlaneTree) (ss : List PlaneTree)
    (j : ℕ) (v : List ℕ) :
    dfsNext (Extended.ofPlaneTree (PlaneTree.node (s :: ss)))
        (tailAddress (PlaneTree.positiveAddress (j :: v))) =
      tailAddress (dfsNext (Extended.ofPlaneTree (PlaneTree.node ss))
        (PlaneTree.positiveAddress (j :: v))) := by
  rw [PlaneTree.positiveAddress_cons]
  change dfsNext (Extended.ofPlaneTree (PlaneTree.node (s :: ss)))
      ((j + 1 + 1) :: PlaneTree.positiveAddress v) =
    tailAddress (dfsNext (Extended.ofPlaneTree (PlaneTree.node ss))
      ((j + 1) :: PlaneTree.positiveAddress v))
  by_cases h : (Extended.ofPlaneTree (PlaneTree.node ss)).val
      ((j + 1) :: PlaneTree.positiveAddress v) ≠ 0
  · have hT : (Extended.ofPlaneTree (PlaneTree.node (s :: ss))).val
        ((j + 1 + 1) :: PlaneTree.positiveAddress v) ≠ 0 := by
      rw [show (j + 1 + 1) :: PlaneTree.positiveAddress v =
        tailAddress ((j + 1) :: PlaneTree.positiveAddress v) by rfl]
      rwa [offspring_tailAddress s ss (j + 1) _ (by omega)]
    unfold dfsNext
    simp [h, hT, tailAddress, Nat.add_assoc]
  · have hT : ¬(Extended.ofPlaneTree (PlaneTree.node (s :: ss))).val
        ((j + 1 + 1) :: PlaneTree.positiveAddress v) ≠ 0 := by
      rw [show (j + 1 + 1) :: PlaneTree.positiveAddress v =
        tailAddress ((j + 1) :: PlaneTree.positiveAddress v) by rfl]
      rwa [offspring_tailAddress s ss (j + 1) _ (by omega)]
    unfold dfsNext
    simp [h, hT, List.reverse_cons]
    exact dfsNext_ascend_tail s ss (j + 1) (by omega) (PlaneTree.positiveAddress v).reverse

private theorem getElem_vertices_ne_nil (t : PlaneTree) {k : ℕ} (hk : k < t.size)
    (hk0 : k ≠ 0) : t.vertices[k]'(by simpa using hk) ≠ [] := by
  intro hz
  have hzroot : t.vertices[0]'(by simpa using t.size_pos) = [] := by cases t; simp
  have heq := (PlaneTree.nodup_vertices t).getElem_inj_iff.mp
    (show t.vertices[k]'(by simpa using hk) = t.vertices[0]'(by simpa using t.size_pos) by
      rw [hz, hzroot])
  exact hk0 heq

private theorem dfsNext_tail_getElem (s : PlaneTree) (ss : List PlaneTree) (r : ℕ)
    (hr : r < (PlaneTree.node ss).size) (hr0 : r ≠ 0) :
    dfsNext (Extended.ofPlaneTree (PlaneTree.node (s :: ss)))
        (tailAddress (PlaneTree.positiveAddress ((PlaneTree.node ss).vertices[r]'
          (by simpa only [PlaneTree.length_vertices] using hr)))) =
      tailAddress (dfsNext (Extended.ofPlaneTree (PlaneTree.node ss))
        (PlaneTree.positiveAddress ((PlaneTree.node ss).vertices[r]'
          (by simpa only [PlaneTree.length_vertices] using hr)))) := by
  have hne := getElem_vertices_ne_nil (PlaneTree.node ss) hr hr0
  obtain ⟨j, v, hv⟩ := List.exists_cons_of_ne_nil hne
  rw [hv]
  exact dfsNext_tail_cons_positive s ss j v

private theorem dfsNext_ofPlaneTree_getElem (t : PlaneTree) :
    ∀ (k : ℕ) (hk : k < t.size), dfsNext (Extended.ofPlaneTree t)
      (PlaneTree.positiveAddress (t.vertices[k]'(by simpa using hk))) =
      if h : k + 1 < t.size then
        PlaneTree.positiveAddress (t.vertices[k + 1]'
          (by simpa only [PlaneTree.length_vertices] using h))
      else [] := by
  intro k hk
  cases t with
  | node ts =>
    cases k with
    | zero =>
        cases ts with
        | nil =>
            simp [dfsNext, dfsNext.ascend, ofPlaneTree_val_nil, PlaneTree.rootDegree_node]
        | cons s ss =>
            have hbound : 1 < (PlaneTree.node (s :: ss)).size := by
              rw [PlaneTree.size_node]
              simp only [List.map_cons, List.sum_cons]
              have hs := PlaneTree.size_pos s
              omega
            have hnext := vertices_cons_getElem s ss 0
              (by simpa only [PlaneTree.length_vertices] using hbound)
            have hnext' : (PlaneTree.node (s :: ss)).vertices[1]'
                (by simpa only [PlaneTree.length_vertices] using hbound) =
                0 :: s.vertices[0]'(by simpa using PlaneTree.size_pos s) := by
              simp only [PlaneTree.size_pos s, dite_true, zero_add] at hnext
              exact hnext
            have hzero : (PlaneTree.node (s :: ss)).vertices[0]'
                (by simp) = [] := by simp only [PlaneTree.vertices_node, List.getElem_cons_zero]
            calc
              dfsNext (Extended.ofPlaneTree (PlaneTree.node (s :: ss)))
                  (PlaneTree.positiveAddress ((PlaneTree.node (s :: ss)).vertices[0]'
                    (by simp))) = [1] := by
                rw [hzero]
                simp [dfsNext, ofPlaneTree_val_nil, PlaneTree.rootDegree_node]
              _ = if h : 0 + 1 < (PlaneTree.node (s :: ss)).size then
                  PlaneTree.positiveAddress ((PlaneTree.node (s :: ss)).vertices[0 + 1]'
                    (by simpa only [PlaneTree.length_vertices] using h)) else [] := by
                split_ifs with hlt
                · rw [hnext']
                  cases s
                  simp [PlaneTree.positiveAddress]
                · exact (hlt hbound).elim
    | succ k =>
        cases ts with
        | nil =>
            change k + 1 < 1 at hk
            omega
        | cons s ss =>
            have hcur := vertices_cons_getElem s ss k
              (by simpa only [PlaneTree.length_vertices] using hk)
            by_cases hks : k < s.size
            · have hcur' : (PlaneTree.node (s :: ss)).vertices[k + 1]'
                  (by simpa only [PlaneTree.length_vertices] using hk) =
                  0 :: s.vertices[k]'(by simpa using hks) := by
                simpa only [hks, dite_true] using hcur
              rw [hcur', PlaneTree.positiveAddress_cons, Nat.zero_add, dfsNext_child,
                child_ofPlaneTree_cons]
              have ih := dfsNext_ofPlaneTree_getElem s k hks
              rw [ih]
              by_cases hn : k + 1 < s.size
              · have hnroot : PlaneTree.positiveAddress
                    (s.vertices[k + 1]'(by simpa only [PlaneTree.length_vertices] using hn)) ≠ [] :=
                  fun hz => getElem_vertices_ne_nil s hn (by omega) (List.map_eq_nil_iff.mp hz)
                have hglobal : k + 2 < (PlaneTree.node (s :: ss)).size := by
                  rw [PlaneTree.size_node]
                  simp only [List.map_cons, List.sum_cons] at hn ⊢
                  omega
                have hnext := vertices_cons_getElem s ss (k + 1)
                  (by simpa only [PlaneTree.length_vertices] using hglobal)
                have hnext' : (PlaneTree.node (s :: ss)).vertices[k + 2]'
                    (by simpa only [PlaneTree.length_vertices] using hglobal) =
                    0 :: s.vertices[k + 1]'
                      (by simpa only [PlaneTree.length_vertices] using hn) := by
                  simpa only [hn, dite_true] using hnext
                simp only [hn, hnroot, hglobal, dite_true, reduceIte]
                rw [hnext', PlaneTree.positiveAddress_cons, Nat.zero_add]
              · have hlast : k + 1 = s.size := by
                  rw [PlaneTree.size_node] at hk
                  simp only [List.map_cons, List.sum_cons] at hk
                  omega
                simp only [hn, dite_false, ite_true]
                cases ss with
                | nil =>
                    simp [hlast, dfsNext.ascend, ofPlaneTree_val_nil, PlaneTree.rootDegree_node,
                      PlaneTree.size_node]
                    omega
                | cons r rs =>
                    have hsize : (PlaneTree.node (s :: (r :: rs))).size =
                        s.size + (PlaneTree.node (r :: rs)).size := by
                      rw [PlaneTree.size_node, PlaneTree.size_node]
                      simp only [List.map_cons, List.sum_cons]
                      omega
                    have hglobal : k + 2 < (PlaneTree.node (s :: (r :: rs))).size := by
                      have hk' : k + 2 = s.size + 1 := by omega
                      rw [hk', hsize]
                      have hR : 2 ≤ (PlaneTree.node (r :: rs)).size := by
                        rw [PlaneTree.size_node]
                        simp only [List.map_cons, List.sum_cons]
                        have hr := PlaneTree.size_pos r
                        omega
                      omega
                    have hnext := vertices_cons_getElem? s (r :: rs) (k + 1)
                    simp only [hlast, lt_irrefl, ite_false] at hnext
                    have hnextExplicit : (PlaneTree.node (s :: (r :: rs))).vertices[k + 2]'
                        (by simpa only [PlaneTree.length_vertices] using hglobal) = [1] := by
                      have hopt :
                          (PlaneTree.node (s :: (r :: rs))).vertices[k + 2]? = some [1] := by
                        calc
                          (PlaneTree.node (s :: (r :: rs))).vertices[k + 2]? =
                              (PlaneTree.node (s :: (r :: rs))).vertices[s.size + 1]? := by
                            simp only [show k + 2 = s.size + 1 by omega]
                          _ = ((PlaneTree.node (r :: rs)).vertices[s.size + 1 - s.size]?).map
                              tailAddress := hnext
                          _ = some [1] := by
                            cases r
                            simp [PlaneTree.vertices_node, tailAddress]
                      rw [List.getElem?_eq_getElem
                        (by simpa only [PlaneTree.length_vertices] using hglobal)] at hopt
                      exact Option.some.inj hopt
                    simp only [hglobal, dite_true]
                    rw [show dfsNext.ascend
                      (Extended.ofPlaneTree (PlaneTree.node (s :: (r :: rs)))) [1] = [2] by
                        simp [dfsNext.ascend, ofPlaneTree_val_nil, PlaneTree.rootDegree_node]
                        exact_mod_cast (show 1 < rs.length + 1 + 1 by omega)]
                    rw [hnextExplicit]
                    rfl
            · have hsize : (PlaneTree.node (s :: ss)).size =
                  s.size + (PlaneTree.node ss).size := by
                rw [PlaneTree.size_node, PlaneTree.size_node]
                simp only [List.map_cons, List.sum_cons]
                omega
              have htail : k + 1 - s.size < (PlaneTree.node ss).size := by
                rw [hsize] at hk
                omega
              have hcur' : (PlaneTree.node (s :: ss)).vertices[k + 1]'
                  (by simpa only [PlaneTree.length_vertices] using hk) =
                  tailAddress ((PlaneTree.node ss).vertices[k + 1 - s.size]'
                    (by simpa only [PlaneTree.length_vertices] using htail)) := by
                simpa only [hks, dite_false] using hcur
              rw [hcur', positiveAddress_tailAddress,
                dfsNext_tail_getElem s ss (k + 1 - s.size) htail (by omega)]
              have ih := dfsNext_ofPlaneTree_getElem (PlaneTree.node ss)
                (k + 1 - s.size) htail
              rw [ih]
              by_cases hn : (k + 1 - s.size) + 1 < (PlaneTree.node ss).size
              · have hglobal : k + 2 < (PlaneTree.node (s :: ss)).size := by
                  rw [hsize]
                  omega
                have hnext := vertices_cons_getElem s ss (k + 1)
                  (by simpa only [PlaneTree.length_vertices] using hglobal)
                have hnext' : (PlaneTree.node (s :: ss)).vertices[k + 1 + 1]'
                    (by simpa only [PlaneTree.length_vertices] using hglobal) =
                    tailAddress ((PlaneTree.node ss).vertices[(k + 1 - s.size) + 1]'
                      (by simpa only [PlaneTree.length_vertices] using hn)) := by
                  rw [hnext]
                  split_ifs with hh
                  · exfalso
                    omega
                  · simp only [show k + 1 + 1 - s.size = (k + 1 - s.size) + 1 by omega]
                simp only [hn, hglobal, dite_true]
                rw [hnext', positiveAddress_tailAddress]
              · have hglobal : ¬k + 2 < (PlaneTree.node (s :: ss)).size := by
                  rw [PlaneTree.size_node] at hn ⊢
                  simp only [List.map_cons, List.sum_cons] at hn ⊢
                  omega
                simp only [hglobal, hn, dite_false, tailAddress]
  termination_by t.size
  decreasing_by
    all_goals simp_wf
    all_goals subst_vars
    all_goals rw [PlaneTree.size_node]
    all_goals simp only [List.map_cons, List.sum_cons]
    all_goals have hs := PlaneTree.size_pos s
    all_goals omega

/-- The finite embedding has the usual DFS addresses before exhaustion. -/
theorem dfsAddress_ofPlaneTree (t : PlaneTree) {k : ℕ} (hk : k < t.size) :
    dfsAddress (Extended.ofPlaneTree t) k =
      PlaneTree.positiveAddress (t.vertices[k]'(by simpa using hk)) := by
  induction k using Nat.twoStepInduction with
  | zero => cases t; simp [dfsAddress]
  | one =>
      have hnext := dfsNext_ofPlaneTree_getElem t 0 t.size_pos
      have hz : t.vertices[0]'(by simpa using t.size_pos) = [] := by cases t; simp
      rw [hz] at hnext
      simpa [dfsAddress, hk, PlaneTree.positiveAddress] using hnext
  | more k ih0 ih1 =>
      have hprev : k + 1 < t.size := by omega
      have hnil : dfsAddress (Extended.ofPlaneTree t) (k + 1) ≠ [] := by
        rw [ih1 hprev]
        exact fun hz => getElem_vertices_ne_nil t hprev (by omega) (List.map_eq_nil_iff.mp hz)
      rw [dfsAddress]
      split_ifs with hz
      · exact (hnil hz).elim
      · rw [ih1 hprev]
        have hnext := dfsNext_ofPlaneTree_getElem t (k + 1) hprev
        rw [show k + 1 + 1 = k + 2 by omega] at hnext
        simpa only [hk, dite_true] using hnext

/-- The selected finite maximum has the first-maximum DFS index. -/
theorem firstDfsIndexOf_ofPlaneTree_maxDegreeVertex (t : PlaneTree) :
    firstDfsIndexOf (Extended.ofPlaneTree t)
      (PlaneTree.positiveAddress (PlaneTree.maxDegreeVertex t)) =
        some (firstMaxIndex t.degrees) := by
  classical
  let r := firstMaxIndex t.degrees
  have hm := PlaneTree.maxDegreeVertex_eq_getElem?_firstMaxIndex t
  have hr : r < t.size := by
    have h := (List.getElem?_eq_some_iff.mp hm).1
    simpa only [PlaneTree.length_vertices, r] using h
  have hget : t.vertices[r]'(by simpa only [PlaneTree.length_vertices] using hr) =
      PlaneTree.maxDegreeVertex t := (List.getElem?_eq_some_iff.mp hm).2
  have hvisit : dfsAddress (Extended.ofPlaneTree t) r =
      PlaneTree.positiveAddress (PlaneTree.maxDegreeVertex t) := by
    rw [dfsAddress_ofPlaneTree t hr, hget]
  let h : ∃ k, dfsAddress (Extended.ofPlaneTree t) k =
      PlaneTree.positiveAddress (PlaneTree.maxDegreeVertex t) := ⟨r, hvisit⟩
  have hopt : firstDfsIndexOf (Extended.ofPlaneTree t)
      (PlaneTree.positiveAddress (PlaneTree.maxDegreeVertex t)) =
      some (Nat.find h) := by simp [firstDfsIndexOf, h]
  have hle : Nat.find h ≤ r := Nat.find_le hvisit
  have hfin : Nat.find h < t.size := hle.trans_lt hr
  have hfind := Nat.find_spec h
  have haddr : t.vertices[Nat.find h]'(by simpa only [PlaneTree.length_vertices] using hfin) =
      t.vertices[r]'(by simpa only [PlaneTree.length_vertices] using hr) := by
    apply List.map_injective_iff.mpr Nat.succ_injective
    calc
      PlaneTree.positiveAddress
          (t.vertices[Nat.find h]'(by simpa only [PlaneTree.length_vertices] using hfin)) =
          dfsAddress (Extended.ofPlaneTree t) (Nat.find h) :=
        (dfsAddress_ofPlaneTree t hfin).symm
      _ = PlaneTree.positiveAddress (PlaneTree.maxDegreeVertex t) := hfind
      _ = PlaneTree.positiveAddress (t.vertices[r]'
          (by simpa only [PlaneTree.length_vertices] using hr)) :=
        congrArg PlaneTree.positiveAddress hget.symm
  have hidx : Nat.find h = r := (PlaneTree.nodup_vertices t).getElem_inj_iff.mp haddr
  exact hopt.trans (congrArg some hidx)


end BGW.Spine
