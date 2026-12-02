/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.RandomMaps.LabelledMobileAuxContour

/-!
# Recovering child bounds from the DFS labels

Consecutive child subtrees give adjacent DFS blocks. The last-child identity
makes the label at the end of each block equal to its first label.
-/

open BGW.PlaneTree

noncomputable section
namespace BGW.RandomMaps

private theorem rightmost_label_of_last {t : PlaneTree} (f : t.Vertex → ℤ)
    (hlast : ∀ (u : t.Vertex) (h : 0 < outdegree u),
      f (childVertex u ⟨outdegree u - 1, Nat.sub_lt h zero_lt_one⟩) = f u)
    (u : t.Vertex) :
    f ⟨u.1 ++ rightmostLeafAddress (subtree u), isVertex_rightmostLeaf u⟩ = f u := by
  let s := subtree u
  have hsub : subtree u = s := rfl
  clear_value s
  induction s generalizing u with
  | node ts ih =>
    cases ts using List.reverseRecOn with
    | nil =>
      have hc : rightmostLeafAddress (subtree u) = [] := by rw [hsub]; rfl
      exact congrArg f (Subtype.ext (by simp [hc]))
    | append_singleton ts s =>
      have hd : outdegree u = ts.length + 1 := by simp [outdegree, hsub]
      let c := childVertex u ⟨outdegree u - 1, Nat.sub_lt (by omega) zero_lt_one⟩
      have hc : c.1 = u.1 ++ [ts.length] := by change _ ++ [outdegree u - 1] = _; simp [hd]
      have hfr := fringe_subtree c
      rw [hc, fringe?_append, fringe_subtree, hsub, Option.bind_some, fringe?_node_cons] at hfr
      have hs : subtree c = s := by simpa using (Option.some.inj (by simpa using hfr)).symm
      refine (congrArg f (Subtype.ext ?_)).trans
        ((ih s (by simp) c hs).trans (hlast u (by omega)))
      change u.1 ++ rightmostLeafAddress (subtree u) =
        c.1 ++ rightmostLeafAddress (subtree c)
      rw [hsub, rightmostLeafAddress_node, hc, hs, List.append_assoc]
      rfl

private def addressLabelOf {t : PlaneTree} (f : t.Vertex → ℤ) (a : List ℕ) : ℤ := by
  classical
  exact if h : t.IsVertex a then f ⟨a, h⟩ else 0

private theorem addressLabelOf_vertex {t : PlaneTree} (f : t.Vertex → ℤ) (u : t.Vertex) :
    addressLabelOf f u.1 = f u := dite_eq_left u.2

private theorem dfs_child_bounds {t : PlaneTree} (f : t.Vertex → ℤ)
    (hchain : t.vertices.IsChain (fun a b => addressLabelOf f b ≥ addressLabelOf f a - 1))
    (hlast : ∀ (u : t.Vertex) (h : 0 < outdegree u),
      f (childVertex u ⟨outdegree u - 1, Nat.sub_lt h zero_lt_one⟩) = f u)
    (u : t.Vertex) :
    (∀ h : 0 < outdegree u, f (childVertex u ⟨0, h⟩) ≥ f u - 1) ∧
    (∀ (i : ℕ) (hi : i + 1 < outdegree u),
      f (childVertex u ⟨i + 1, hi⟩) ≥ f (childVertex u ⟨i, by omega⟩) - 1) := by
  classical
  let g := addressLabelOf f
  let j := t.dfsEquiv.symm u
  have hj : t.vertices[j.1]? = some u.1 := by rw [getElem?_vertices_dfsEquiv,
    Equiv.apply_symm_apply]
  obtain ⟨ts, ht⟩ : ∃ ts, subtree u = node ts := by cases subtree u; exact ⟨_, rfl⟩
  have hd : outdegree u = ts.length := by simp [outdegree, ht]
  let block (i : ℕ) (s : PlaneTree) := s.vertices.map ((u.1 ++ [i]) ++ ·)
  let blocks := [u.1] :: ts.mapIdx block
  have hflatten : ((node ts).vertices.map (u.1 ++ ·)) = blocks.flatten := by
    simp only [vertices_node, blocks, List.map_cons, List.append_nil, List.map_flatten,
      List.flatten_cons, List.singleton_append]
    congr 1
    apply congrArg List.flatten
    apply List.ext_getElem (by simp)
    intro i _ _
    simp only [List.getElem_map, List.getElem_mapIdx, List.map_map, block,
      Function.comp_def, List.append_assoc, List.singleton_append]
  have hb (i : ℕ) (hi : i < ts.length) :
      blocks[i + 1]'(by simpa [blocks] using hi) = block i ts[i] := by
    simp only [blocks, List.getElem_cons_succ, List.getElem_mapIdx]
  have hhead (i : ℕ) (hi : i < ts.length) :
      (block i ts[i]).head? = some (u.1 ++ [i]) := by
    have h (s : PlaneTree) : s.vertices.head? = some [] := by cases s; simp
    simp [block, List.head?_map, h]
  have hlast' (i : ℕ) (hi : i < ts.length) :
      (block i ts[i]).getLast? = some ((u.1 ++ [i]) ++ rightmostLeafAddress ts[i]) := by
    simp [block, List.getLast?_map, vertices_last_rightmostLeaf]
  have hchild (i : ℕ) (hi : i < ts.length) :
      g (u.1 ++ [i]) = f (childVertex u ⟨i, by omega⟩) :=
    addressLabelOf_vertex f (childVertex u ⟨i, by omega⟩)
  have hend (i : ℕ) (hi : i < ts.length) :
      g ((u.1 ++ [i]) ++ rightmostLeafAddress ts[i]) =
        f (childVertex u ⟨i, by omega⟩) := by
    let c := childVertex u ⟨i, by omega⟩
    have hc := fringe_subtree c
    change t.fringe? (u.1 ++ [i]) = _ at hc
    rw [fringe?_append, fringe_subtree, ht, Option.bind_some, fringe?_node_cons,
      List.getElem?_eq_getElem hi] at hc
    change g (c.1 ++ rightmostLeafAddress ts[i]) = f c
    rw [Option.some.inj hc]
    exact (addressLabelOf_vertex f ⟨_, isVertex_rightmostLeaf c⟩).trans
      (rightmost_label_of_last f hlast c)
  have hne : [] ∉ blocks := by
    intro he
    rcases List.mem_cons.mp he with h | h
    · simp at h
    · obtain ⟨i, hi, heq⟩ := List.mem_mapIdx.mp h
      have hh := hhead i hi
      rw [heq] at hh
      simp at hh
  have hh := hchain.drop j.1
  obtain ⟨r, hr⟩ := vertices_fringe_prefix hj ((fringe_subtree u).trans (congrArg some ht))
  change _ = t.vertices.drop j.1 at hr
  rw [← hr, hflatten] at hh
  have h := (List.isChain_flatten hne).mp hh.left_of_append |>.2
  have hstep := List.isChain_iff_getElem.mp h
  constructor
  · intro hpos
    have hi : 0 < ts.length := by omega
    have hh := hstep 0 (by simpa [blocks] using hi) u.1 (by simp [blocks])
      (u.1 ++ [0]) (by rw [hb 0 hi, hhead 0 hi]; rfl)
    change g (u.1 ++ [0]) ≥ g u.1 - 1 at hh
    rw [hchild 0 hi, show g u.1 = f u from addressLabelOf_vertex f u] at hh
    exact hh
  · intro i hi
    have h₀ : i < ts.length := by omega
    have h₁ : i + 1 < ts.length := by omega
    have hh := hstep (i + 1) (by simpa [blocks] using h₁)
      ((u.1 ++ [i]) ++ rightmostLeafAddress ts[i]) (by rw [hb i h₀, hlast' i h₀]; rfl)
      (u.1 ++ [i + 1]) (by rw [hb (i + 1) h₁, hhead (i + 1) h₁]; rfl)
    change g (u.1 ++ [i + 1]) ≥ g ((u.1 ++ [i]) ++ rightmostLeafAddress ts[i]) - 1 at hh
    rwa [hchild (i + 1) h₁, hend i h₀] at hh

end BGW.RandomMaps
