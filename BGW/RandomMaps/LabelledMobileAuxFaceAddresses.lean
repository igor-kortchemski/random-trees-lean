/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.RandomMaps.LabelledMobileAuxInverseContour
import all BGW.RandomMaps.LabelledMobileAuxJS
import all BGW.RandomMaps.LabelledMobileAuxWhite

/-!
# Black contour addresses after JS expansion

The black corner between two white visits corresponds to the parent of the next
DFS vertex. Thus that black vertex occurs once for each of its original children.
-/

open BGW.PlaneTree
open BGW.Multitype.TwoType (jsExpandEven jsExpandPair)

noncomputable section
namespace BGW.RandomMaps

private def dfsParentAddresses (t : PlaneTree) : List (List ℕ) :=
  t.vertices.tail.map List.dropLast

private theorem dfsParentAddresses_node (ts : List PlaneTree) :
    dfsParentAddresses (node ts) =
      (ts.mapIdx (fun i s => [] :: (dfsParentAddresses s).map (i :: ·))).flatten := by
  unfold dfsParentAddresses
  rw [vertices_node, List.tail_cons, List.map_flatten, map_mapIdx_apply]
  apply congrArg List.flatten
  apply List.ext_getElem (by simp)
  intro i hi hj
  have ht : i < ts.length := by simpa using hi
  simp only [List.getElem_mapIdx]
  generalize ts[i] = s
  cases s with
  | node ss =>
    rw [vertices_node, List.tail_cons, List.map_cons, List.map_cons]
    congr 1
    simp only [List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro a ha
    rw [List.dropLast_cons_of_ne_nil]
    intro he
    subst a
    have hnd := nodup_vertices (node ss)
    rw [vertices_node] at hnd
    exact hnd.notMem ha

private theorem blackAddresses_cons (s : PlaneTree) (ss : List PlaneTree) :
    blackAddresses (node (s :: ss)) =
      (whiteAddresses s).map (0 :: ·) ++ (blackAddresses (node ss)).map shiftFirst := by
  rw [blackAddresses_node, blackAddresses_node]
  simp only [List.mapIdx_cons, List.flatten_cons, List.map_flatten]
  congr 1
  apply congrArg List.flatten
  apply List.ext_getElem (by simp)
  intro i _ _
  simp only [List.getElem_map, List.getElem_mapIdx, List.map_map, Function.comp_def, shiftFirst]

private theorem whiteAddresses_map_odd (ts : List PlaneTree) :
    (whiteAddresses (node ts)).map (jsOddAddress (node ts)) =
      (ts.mapIdx (fun i s =>
        [] :: ((blackAddresses s).map (jsEvenAddress s)).map (i :: ·))).flatten ++ [[]] := by
  rw [whiteAddresses_node, List.map_cons, List.map_flatten, jsOddAddress_node_nil,
    map_mapIdx_apply, flatten_cons_blocks]
  congr 1
  apply congrArg List.flatten
  apply List.ext_getElem (by simp)
  intro i hi hj
  have hit : i < ts.length := by simpa using hi
  simp only [List.getElem_mapIdx, List.map_append, List.map_singleton, jsOddAddress_node_nil,
    List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro a _
  rw [jsOddAddress_node_cons, List.getElem?_eq_getElem hit]

private theorem blackAddresses_expand_owners (t : PlaneTree) :
    (blackAddresses (jsExpandEven t)).map (jsEvenAddress (jsExpandEven t)) =
      dfsParentAddresses t := by
  induction t with
  | node ts ih =>
    cases ts using List.reverseRecOn with
    | nil => rfl
    | append_singleton ts r =>
      let S := node (ts.map jsExpandEven)
      let U := jsExpandEven r
      have hS : S.rootDegree = ts.length := by simp [S, PlaneTree.rootDegree]
      have hex : jsExpandEven (node (ts ++ [r])) = node (S :: U.children) := by
        simp [jsExpandEven, jsExpandPair, List.map_map, Function.comp_def, S, U]
      rw [hex, blackAddresses_cons, List.map_append, List.map_map, List.map_map]
      have hfirst : (whiteAddresses S).map (jsEvenAddress (node (S :: U.children)) ∘ (0 :: ·))
          = (whiteAddresses S).map (jsOddAddress S) := by
        apply List.map_congr_left
        intro a _
        rw [Function.comp_apply, jsEvenAddress_node_cons]
        rfl
      have htail :
          (blackAddresses (node U.children)).map
            (jsEvenAddress (node (S :: U.children)) ∘ shiftFirst) =
          ((blackAddresses U).map (jsEvenAddress U)).map (ts.length :: ·) := by
        rw [List.map_map]
        have h := List.map_congr_left (l := blackAddresses (node U.children))
          (f := jsEvenAddress (node (S :: U.children)) ∘ shiftFirst)
          (g := (ts.length :: ·) ∘ jsEvenAddress (node U.children)) (fun a _ => by
            simp only [Function.comp_apply, jsEvenAddress_shiftFirst, hS])
        rw [h, node_children]
      rw [hfirst, htail, ih r (by simp), dfsParentAddresses_node, List.mapIdx_concat,
        List.flatten_append, List.flatten_singleton]
      unfold S
      rw [whiteAddresses_map_odd, List.append_assoc, List.singleton_append]
      congr 1
      apply congrArg List.flatten
      apply List.ext_getElem (by simp)
      intro i hi hj
      have hi' : i < ts.length := by simpa using hi
      simp only [List.getElem_mapIdx, List.getElem_map,
        ih ts[i] (List.mem_append_left _ (List.getElem_mem hi'))]

private theorem getElem?_blackAddresses (t : PlaneTree) (j : ℕ) :
    (blackAddresses t)[j]? = t.vertexContour[2 * j + 1]? := by
  let p := fun a : List ℕ => a.length % 2 == 1
  have h : (t.vertexContour.tail.filter p)[j]? = t.vertexContour.tail[2 * j]? := by
    apply getElem?_filter_alternate
    intro i hi
    have hi' : i + 1 < t.vertexContour.length := by simp only [List.length_tail] at hi; omega
    have he : t.vertexContour.tail[i]'hi = t.vertexContour[i + 1]'hi' := by
      exact List.getElem_tail hi
    rw [he]
    simp only [p, vertexContour_parity t (i + 1) hi']
    rcases (show i % 2 = 0 ∨ i % 2 = 1 by omega) with he' | he'
    · rw [he', show (i + 1) % 2 = 1 by omega]
      rfl
    · rw [he', show (i + 1) % 2 = 0 by omega]
      rfl
  have he := head?_vertexContour t
  obtain ⟨l, hl⟩ := List.head?_eq_some_iff.mp he
  unfold blackAddresses
  rw [hl] at h ⊢
  simpa [p] using h

end BGW.RandomMaps
