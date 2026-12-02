/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.RandomMaps.ScoopAuxGlueBase
import all BGW.RandomMaps.ScoopAuxGlueContour
import all BGW.RandomMaps.ScoopAuxSplitWalk

/-!
# Successive white corners of the gluing contour

The successor formula relates consecutive white corners to the global edge and face
permutations.
-/

noncomputable section

open BGW.PlaneTree BGW.Looptrees

namespace BGW.RandomMaps.ScoopData

private theorem child_contour_exit (ts : List PlaneTree) (i : ℕ) {s : PlaneTree}
    (hi : ts[i]? = some s) :
    ∃ pre post, (node ts).vertexContour = pre ++ s.vertexContour.map (List.cons i) ++ post ∧
      (∀ u ∈ pre, u.head? ≠ some i) ∧ post.head? = some [] := by
  induction ts generalizing i with
  | nil => simp at hi
  | cons t ts ih =>
    rw [RawBoundaryMap.prependChild_contour]
    cases i with
    | zero =>
      have ht : t = s := by simpa using hi
      subst t
      exact ⟨[[]], (node ts).vertexContour.map RawBoundaryMap.shiftChild, rfl, by simp, by simp
        [RawBoundaryMap.shiftChild]⟩
    | succ i =>
      obtain ⟨pre, post, h, hpre, hpost⟩ := ih i (by simpa using hi)
      refine ⟨[] :: (t.vertexContour.map (List.cons 0) ++ pre.map RawBoundaryMap.shiftChild),
        post.map RawBoundaryMap.shiftChild, ?_, ?_, ?_⟩
      · simp [h, List.map_map, Function.comp_def, RawBoundaryMap.shiftChild, List.append_assoc]
      · intro u hu
        simp only [List.mem_cons, List.mem_append, List.mem_map] at hu
        rcases hu with rfl | ⟨v, _, rfl⟩ | ⟨v, hv, rfl⟩
        · simp
        · simp
        · cases v with
          | nil => simp [RawBoundaryMap.shiftChild]
          | cons k v =>
            have hne : k ≠ i := by simpa using hpre (k :: v) hv
            simpa [RawBoundaryMap.shiftChild] using hne
      · simp [List.head?_map, hpost, RawBoundaryMap.shiftChild]

private theorem fringe_contour_exit {t s : PlaneTree} (u : List ℕ)
    (hu : t.fringe? u = some s) :
    ∃ pre post, t.vertexContour = pre ++ s.vertexContour.map (u ++ ·) ++ post ∧
      u ∉ pre ∧ (u = [] → pre = []) ∧ (u ≠ [] → post.head? = some u.dropLast) := by
  induction u generalizing t with
  | nil =>
    have ht : t = s := by simpa using hu
    subst t
    exact ⟨[], [], by simp, by simp, fun _ => rfl, by simp⟩
  | cons i u ih =>
    cases t with
    | node ts =>
      rw [fringe?_node_cons, Option.bind_eq_some_iff] at hu
      obtain ⟨sub, hsub, hs⟩ := hu
      obtain ⟨pre, post, hc, hpre, hpost⟩ := child_contour_exit ts i hsub
      obtain ⟨pre', post', hc', hn, hroot, hl⟩ := ih hs
      refine ⟨pre ++ pre'.map (List.cons i), post'.map (List.cons i) ++ post, ?_, ?_,
        by simp, ?_⟩
      · simp [hc, hc', List.map_map, Function.comp_def, List.append_assoc]
      · rw [List.mem_append]
        intro hm
        rcases hm with hm | hm
        · exact hpre _ hm rfl
        · obtain ⟨v, hv, heq⟩ := List.mem_map.mp hm
          exact hn ((List.cons.inj heq).2 ▸ hv)
      · intro _
        by_cases hz : u = []
        · subst u
          have hh : post' = [] := by
            have hsub' : sub = s := by simpa using hs
            subst sub
            rw [hroot rfl] at hc'
            simpa using hc'
          simp [hh, hpost]
        · rw [List.head?_append, List.head?_map, hl hz]
          simp [List.dropLast_cons_of_ne_nil hz]

private theorem outgoing_corner_prefix {t s : PlaneTree} {u : List ℕ}
    (hu : t.fringe? u = some s) (hne : u ≠ []) (j : ℕ) (hj : j ≤ s.children.length) :
    ∃ a z, t.vertexContour = a ++ u ::
      (if j < s.children.length then u ++ [j] else u.dropLast) :: z ∧ a.count u = j := by
  obtain ⟨pre, post, ht, hpre, _, hp⟩ := fringe_contour_exit u hu
  let c := s.children
  let blocks := c.mapIdx fun i q => q.vertexContour.map (fun v => u ++ i :: v) ++ [u]
  have hlen : blocks.length = c.length := by simp [blocks]
  have hs : s.vertexContour.map (u ++ ·) = u :: blocks.flatten := by
    conv_lhs => rw [← node_children s, vertexContour_node]
    simp only [List.map_cons, List.append_nil, List.map_flatten]
    congr 2
    apply List.ext_getElem (by simp [blocks, c])
    intro i hi hi'
    simp [blocks, c, List.map_map, Function.comp_def]
  rw [hs] at ht
  have hblock (i : ℕ) (hi : i < blocks.length) :
      ∃ a, blocks[i] = a ++ [u] ∧ a.count u = 0 := by
    have hi' : i < c.length := by simpa only [hlen] using hi
    refine ⟨c[i].vertexContour.map (fun v => u ++ i :: v), by simp [blocks], ?_⟩
    apply List.count_eq_zero_of_not_mem
    intro h
    obtain ⟨_, _, hv⟩ := List.mem_map.mp h
    have hlength := congrArg List.length hv
    simp at hlength
  have hsplit (i : ℕ) (hi : i ≤ blocks.length) :
      ∃ a, u :: (blocks.take i).flatten = a ++ [u] ∧ a.count u = i := by
    induction i with
    | zero => exact ⟨[], rfl, rfl⟩
    | succ i ih =>
      have hi' : i < blocks.length := by omega
      obtain ⟨a, ha, hca⟩ := ih hi'.le
      obtain ⟨q, hq, hcq⟩ := hblock i hi'
      refine ⟨a ++ [u] ++ q, ?_, by simp [List.count_append, hca, hcq]⟩
      rw [List.take_succ_eq_append_getElem hi', List.flatten_append, ← List.cons_append,
        ha, List.flatten_singleton, hq]
      simp only [List.append_assoc]
  obtain ⟨a, ha, hca⟩ := hsplit j (by simpa [hlen] using hj)
  have ht' : t.vertexContour = (pre ++ a) ++ u :: ((blocks.drop j).flatten ++ post) := by
    rw [ht]
    conv_lhs => rw [← List.take_append_drop j blocks]
    rw [List.flatten_append, ← List.cons_append, ha]
    simp [List.append_assoc]
  have hcount : (pre ++ a).count u = j := by
    simp [List.count_append, List.count_eq_zero_of_not_mem hpre, hca]
  by_cases hjc : j < c.length
  · have hjb : j < blocks.length := hlen ▸ hjc
    have hhead : blocks[j].head? = some (u ++ [j]) := by
      simp [blocks, List.head?_append, List.head?_map]
    obtain ⟨rest, hrest⟩ := List.head?_eq_some_iff.mp hhead
    refine ⟨pre ++ a, rest ++ (blocks.drop (j + 1)).flatten ++ post, ?_, hcount⟩
    rw [ht', List.drop_eq_getElem_cons hjb, List.flatten_cons, hrest]
    simp [hjc, c, List.append_assoc]
  · have hd : blocks.drop j = [] := List.drop_eq_nil_of_le (by omega)
    obtain ⟨rest, hrest⟩ := List.head?_eq_some_iff.mp (hp hne)
    exact ⟨pre ++ a, rest, by rw [ht', hd, hrest]; simp [c] at hjc ⊢; simp [hjc], hcount⟩

private theorem contour_outgoing_corner (D : ScoopData) (i : ℕ)
    (hi : i < D.1.1.size - 1) :
    D.1.1.vertexContour.getD (2 * (i + 1)) [] =
      if D.stepVisit i < childCount D.1.1 (D.stepBlack i).1.1 then
        (D.stepBlack i).1.1 ++ [D.stepVisit i] else (D.stepBlack i).1.1.dropLast := by
  let b := D.stepBlack i
  let j := D.stepVisit i
  have hb : D.stepAddress i = b.1.1 := by
    dsimp only [b]
    rw [D.stepBlack_eq_stepAddress i hi]
  have hj := D.stepVisit_lt_perimeter i hi
  rw [D.fillingRep_perimeter] at hj
  obtain ⟨s, hs⟩ := b.1.2
  have hn : b.1.1 ≠ [] := by
    intro h
    obtain ⟨k, hk⟩ := b.2
    simp [h] at hk
  have hdeg : childCount D.1.1 b.1.1 = s.children.length := by
    simp [childCount, hs, rootDegree]
  change j < childCount D.1.1 b.1.1 + 1 at hj
  obtain ⟨a, z, hc, hcount⟩ := outgoing_corner_prefix hs hn j (by omega)
  have hn' : a.length < D.1.1.vertexContour.length := by simp [hc]
  have hget : D.1.1.vertexContour[a.length] = b.1.1 := by
    apply (List.getElem?_eq_some_iff.mp ?_).2
    rw [hc]
    simp
  have hidx : D.1.1.vertexContour.idxOfNth b.1.1 j = a.length := by
    have htake : D.1.1.vertexContour.take a.length = a := by simp [hc]
    have hcount' : (D.1.1.vertexContour.take a.length).count b.1.1 = j :=
      htake.symm ▸ hcount
    rw [← hcount', ← List.countBefore_eq_count_take, ← hget]
    exact List.idxOfNth_countBefore_getElem
  have hpos : 2 * i + 1 < D.1.1.vertexContour.length := by simp; omega
  have hget' : D.1.1.vertexContour[2 * i + 1] = b.1.1 := by
    rw [← List.getD_eq_getElem _ _ hpos]
    exact hb
  have hidx' : D.1.1.vertexContour.idxOfNth b.1.1 j = 2 * i + 1 := by
    dsimp only [j]
    rw [stepVisit, hb, ← List.countBefore_eq_count_take, ← hget']
    exact List.idxOfNth_countBefore_getElem
  have he : 2 * (i + 1) = a.length + 1 := by omega
  change _ = if j < childCount D.1.1 b.1.1 then b.1.1 ++ [j] else b.1.1.dropLast
  rw [he, hdeg, List.getD_eq_getElem?_getD, hc, List.getElem?_append_right (by omega)]
  simp

private theorem contour_even_mod_succ (D : ScoopData) (i : ℕ)
    (hi : i < D.1.1.size - 1) :
    D.1.1.vertexContour.getD (2 * ((i + 1) % (D.1.1.size - 1))) [] =
      D.1.1.vertexContour.getD (2 * (i + 1)) [] := by
  by_cases hj : i + 1 < D.1.1.size - 1
  · rw [Nat.mod_eq_of_lt hj]
  · have he : i + 1 = D.1.1.size - 1 := by omega
    have hl := getLast?_vertexContour D.1.1
    rw [List.getLast?_eq_getElem?, length_vertexContour, Nat.add_sub_cancel] at hl
    rw [he, Nat.mod_self, Nat.mul_zero, List.getD_eq_getElem?_getD,
      List.getD_eq_getElem?_getD, hl]
    have hh := head?_vertexContour D.1.1
    rw [List.head?_eq_getElem?] at hh
    rw [hh]

private theorem contour_next_white_corner (D : ScoopData) (i : ℕ)
    (hi : i < D.1.1.size - 1) :
    let b := D.stepBlack i
    let j := (D.stepVisit i + 1) % (childCount D.1.1 b.1.1 + 1)
    D.1.1.vertexContour.getD (2 * D.visitStep b j) [] =
      D.1.1.vertexContour.getD (2 * ((i + 1) % (D.1.1.size - 1))) [] := by
  let b := D.stepBlack i
  let k := childCount D.1.1 b.1.1
  let j := (D.stepVisit i + 1) % (k + 1)
  obtain ⟨hj, hb, hv⟩ := D.visitStep_valid b j (Nat.mod_lt _ (Nat.succ_pos k))
  have hin := D.contour_incoming_corner b _ j hj hb hv
  change D.1.1.vertexContour.getD (2 * D.visitStep b j) [] = _
  rw [List.getD_eq_getElem?_getD, hin, Option.getD_some, D.contour_even_mod_succ i hi,
    D.contour_outgoing_corner i hi]
  have hs := D.stepVisit_lt_perimeter i hi
  rw [D.fillingRep_perimeter] at hs
  change D.stepVisit i < k + 1 at hs
  change (if j = 0 then b.1.1.dropLast else b.1.1 ++ [j - 1]) =
    if D.stepVisit i < k then b.1.1 ++ [D.stepVisit i] else b.1.1.dropLast
  by_cases he : D.stepVisit i < k
  · have hmod : j = D.stepVisit i + 1 := Nat.mod_eq_of_lt (by omega)
    simp [he, hmod]
  · have hh : D.stepVisit i + 1 = k + 1 := by omega
    have hmod : j = 0 := by simp [j, hh]
    simp [he, hmod]

end BGW.RandomMaps.ScoopData

end
