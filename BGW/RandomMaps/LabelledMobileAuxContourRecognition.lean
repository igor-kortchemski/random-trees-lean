/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.RandomMaps.LabelledMobileAuxInverseContour

/-!
# Recognizing an ordered tree from its labelled contour

If distinct vertices have distinct names, the return visits to the root split
the contour into the ordered contours of the child subtrees.
-/

open BGW.PlaneTree

namespace BGW.RandomMaps

private theorem flatMap_with_separator_inj {A : Type*} (r : A) (xs ys : List (List A))
    (hx : ∀ x ∈ xs, r ∉ x) (hy : ∀ y ∈ ys, r ∉ y)
    (h : xs.flatMap (· ++ [r]) = ys.flatMap (· ++ [r])) : xs = ys := by
  classical
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have hlen := congrArg List.length h
      simp only [List.flatMap_nil, List.flatMap_cons, List.length_nil, List.length_append,
        List.length_singleton] at hlen
      omega
  | cons x xs ih =>
    cases ys with
    | nil =>
      have hlen := congrArg List.length h
      simp only [List.flatMap_nil, List.flatMap_cons, List.length_nil, List.length_append,
        List.length_singleton] at hlen
      omega
    | cons y ys =>
      simp only [List.flatMap_cons] at h
      let keep (a : A) := decide (a ≠ r)
      have ht (l s : List A) (hl : r ∉ l) : ((l ++ [r]) ++ s).takeWhile keep = l := by
        have hp : ∀ a ∈ l, keep a := fun a ha => decide_eq_true (fun he => hl (he ▸ ha))
        rw [List.append_assoc, List.takeWhile_append_of_pos hp]
        simp [keep]
      have he := congrArg (List.takeWhile keep) h
      rw [ht x _ (hx x List.mem_cons_self), ht y _ (hy y List.mem_cons_self)] at he
      subst y
      have hh := congrArg (List.drop (x ++ [r]).length) h
      rw [List.drop_left, List.drop_left] at hh
      exact congrArg (x :: ·) (ih ys (fun w hw => hx w (List.mem_cons_of_mem _ hw))
        (fun w hw => hy w (List.mem_cons_of_mem _ hw)) hh)

private theorem child_address_valid (cs : List PlaneTree) (i : ℕ) (hi : i < cs.length)
    {a : List ℕ} (ha : cs[i].IsVertex a) : (node cs).IsVertex (i :: a) := by
  obtain ⟨s, hs⟩ := ha
  refine ⟨s, ?_⟩
  rwa [fringe?_node_cons, List.getElem?_eq_getElem hi, Option.bind_some]

private theorem vertexContour_map_blocks {A : Type*} (cs : List PlaneTree)
    (f : List ℕ → A) :
    (node cs).vertexContour.map f = f [] ::
      (cs.mapIdx (fun i c => c.vertexContour.map (fun a => f (i :: a)))).flatMap (· ++ [f []]) := by
  rw [vertexContour_node, List.map_cons, List.map_flatten, map_mapIdx_apply,
    List.flatMap, map_mapIdx_apply]
  congr 2
  apply List.ext_getElem (by simp)
  intro i _ _
  simp only [List.getElem_mapIdx, List.map_append, List.map_map, List.map_singleton,
    Function.comp_def]

private theorem tree_eq_of_injective_contour_labels {A : Type*} (s t : PlaneTree)
    (f g : List ℕ → A)
    (hf : Set.InjOn f {a | s.IsVertex a}) (hg : Set.InjOn g {a | t.IsVertex a})
    (h : s.vertexContour.map f = t.vertexContour.map g) : s = t := by
  induction s generalizing t f g with
  | node cs ih =>
    cases t with
    | node ds =>
      rw [vertexContour_map_blocks, vertexContour_map_blocks] at h
      obtain ⟨hr, h⟩ := List.cons.inj h
      let F := cs.mapIdx (fun i c => c.vertexContour.map (fun a => f (i :: a)))
      let G := ds.mapIdx (fun i c => c.vertexContour.map (fun a => g (i :: a)))
      change F.flatMap (· ++ [f []]) = G.flatMap (· ++ [g []]) at h
      have havoid {cs : List PlaneTree} {f : List ℕ → A}
          (hf : Set.InjOn f {a | (node cs).IsVertex a}) :
          ∀ b ∈ cs.mapIdx (fun i c => c.vertexContour.map (fun a => f (i :: a))),
            f [] ∉ b := by
        intro b hb hroot
        obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hb
        obtain ⟨a, ha, he⟩ := List.mem_map.mp hroot
        have hv := child_address_valid cs i hi ((mem_vertexContour_iff cs[i] a).mp ha)
        have heq := hf hv (isVertex_nil _) he
        cases heq
      rw [← hr] at h
      have hb : F = G := flatMap_with_separator_inj (f []) F G (havoid hf)
        (by rw [hr]; exact havoid hg) h
      congr 1
      apply List.ext_getElem
      · have hlen := congrArg List.length hb
        simpa only [F, G, List.length_mapIdx] using hlen
      · intro i hi hj
        have hEq := congrArg (fun l : List (List A) => l[i]?) hb
        have hF : i < F.length := by simpa only [F, List.length_mapIdx] using hi
        have hG : i < G.length := by simpa only [G, List.length_mapIdx] using hj
        rw [List.getElem?_eq_getElem hF, List.getElem?_eq_getElem hG] at hEq
        have he := Option.some.inj hEq
        simp only [F, G, List.getElem_mapIdx] at he
        exact ih cs[i] (List.getElem_mem hi) ds[i] (fun a => f (i :: a)) (fun a => g (i :: a))
          (fun _ ha _ hb he => List.cons.inj (hf (child_address_valid cs i hi ha)
            (child_address_valid cs i hi hb) he) |>.2)
          (fun _ ha _ hb he => List.cons.inj (hg (child_address_valid ds i hj ha)
            (child_address_valid ds i hj hb) he) |>.2) he

end BGW.RandomMaps
