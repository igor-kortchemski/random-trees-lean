/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.RandomMaps.ScoopAuxGlueBase
import all BGW.RandomMaps.ScoopAuxSplitFill
import all BGW.RandomMaps.ScoopAuxSplitTree
import all BGW.RandomMaps.ScoopAuxSplitCount

/-!
# The incoming corner at each black contour visit

The incoming corner identifies the vertex-permutation power carrying an external filling dart
to its prescribed tree contour visit.
-/

noncomputable section

open BGW.PlaneTree BGW.Looptrees

namespace BGW.RandomMaps.ScoopData

private theorem incoming_corner_prefix {t s : PlaneTree} {u : List ℕ}
    (hu : t.fringe? u = some s) (hne : u ≠ []) (j : ℕ) (hj : j ≤ s.children.length) :
    ∃ a z, t.vertexContour =
      a ++ (if j = 0 then u.dropLast else u ++ [j - 1]) :: u :: z ∧ a.count u = j := by
  obtain ⟨pre, post, ht, hpre, _, hp⟩ := RawBoundaryMap.fringe_vertexContour_block u hu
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
      ∃ a, blocks[i] = a ++ [u ++ [i], u] ∧ a.count u = 0 := by
    have hi' : i < c.length := by simpa only [hlen] using hi
    obtain ⟨a, ha⟩ := List.getLast?_eq_some_iff.mp (getLast?_vertexContour c[i])
    refine ⟨a.map (fun v => u ++ i :: v), ?_, ?_⟩
    · simp [blocks, ha, List.append_assoc]
    · apply List.count_eq_zero_of_not_mem
      intro h
      obtain ⟨v, _, hv⟩ := List.mem_map.mp h
      have hlength := congrArg List.length hv
      simp at hlength
  have hcount (i : ℕ) (hi : i ≤ blocks.length) : ((blocks.take i).flatten).count u = i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hi' : i < blocks.length := by omega
      obtain ⟨a, ha, hn⟩ := hblock i hi'
      have hne' : u ++ [i] ≠ u := by
        intro h
        have hlength := congrArg List.length h
        simp at hlength
      rw [List.take_succ_eq_append_getElem hi', List.flatten_append, List.count_append,
        ih (by omega), List.flatten_singleton, ha, List.count_append, hn]
      simp [hne']
  cases j with
  | zero =>
    obtain ⟨a, ha⟩ := List.getLast?_eq_some_iff.mp (hp hne)
    refine ⟨a, blocks.flatten ++ post, ?_, ?_⟩
    · simp [ht, ha]
    · apply List.count_eq_zero_of_not_mem
      exact fun hm => hpre (by simp [ha, hm])
  | succ j =>
    have hj' : j < blocks.length := by
      rw [hlen]
      change j < s.children.length
      omega
    obtain ⟨a, ha, hn⟩ := hblock j hj'
    have hsplit : blocks = blocks.take j ++ blocks[j] :: blocks.drop (j + 1) := by
      conv_lhs => rw [← List.take_append_drop j blocks]
      rw [List.drop_eq_getElem_cons hj']
    refine ⟨pre ++ [u] ++ (blocks.take j).flatten ++ a,
      (blocks.drop (j + 1)).flatten ++ post, ?_, ?_⟩
    · rw [ht]
      conv_lhs => rw [hsplit]
      simp [ha, List.append_assoc]
    · simp [List.count_append, List.count_eq_zero_of_not_mem hpre, hcount j hj'.le, hn]

private theorem contour_incoming_corner (D : ScoopData) (b : BlackVertex D.1.1)
    (i j : ℕ) (hi : i < D.1.1.size - 1) (hb : D.stepAddress i = b.1.1)
    (hj : D.stepVisit i = j) :
    D.1.1.vertexContour[2 * i]? =
      some (if j = 0 then b.1.1.dropLast else b.1.1 ++ [j - 1]) := by
  have hb' : D.stepBlack i = b := by
    apply Subtype.ext
    apply Subtype.ext
    rw [D.stepBlack_eq_stepAddress i hi]
    exact hb
  have hjlt := D.stepVisit_lt_perimeter i hi
  rw [D.fillingRep_perimeter, hb', hj] at hjlt
  obtain ⟨s, hs⟩ := b.1.2
  have hne : b.1.1 ≠ [] := by
    intro h
    obtain ⟨k, hk⟩ := b.2
    simp [h] at hk
  have hdeg : childCount D.1.1 b.1.1 = s.children.length := by
    simp [childCount, hs, rootDegree]
  obtain ⟨a, z, hc, hcount⟩ := incoming_corner_prefix hs hne j (by omega)
  let w := if j = 0 then b.1.1.dropLast else b.1.1 ++ [j - 1]
  change D.1.1.vertexContour = a ++ w :: b.1.1 :: z at hc
  have hw : w ≠ b.1.1 := by
    intro h
    have hlength := congrArg List.length h
    by_cases hzero : j = 0
    · simp [w, hzero, List.length_dropLast] at hlength
      have := List.length_pos_iff.mpr hne
      omega
    · simp [w, hzero] at hlength
  have hn : a.length + 1 < D.1.1.vertexContour.length := by
    simp [hc]
  have hget : D.1.1.vertexContour[a.length + 1] = b.1.1 := by
    have he : D.1.1.vertexContour[a.length + 1]? = some b.1.1 := by
      rw [hc, List.getElem?_append_right (by omega)]
      simp
    exact (List.getElem?_eq_some_iff.mp he).2
  have hidx : D.1.1.vertexContour.idxOfNth b.1.1 j = a.length + 1 := by
    have htake : D.1.1.vertexContour.take (a.length + 1) = a ++ [w] := by
      rw [hc, List.take_append]
      simp
    have hc' : (D.1.1.vertexContour.take (a.length + 1)).count b.1.1 = j := by
      rw [htake, List.count_append, hcount]
      simp [hw]
    rw [← hc', ← List.countBefore_eq_count_take, ← hget]
    exact List.idxOfNth_countBefore_getElem
  have hpos : 2 * i + 1 < D.1.1.vertexContour.length := by
    rw [length_vertexContour]
    omega
  have hget' : D.1.1.vertexContour[2 * i + 1] = b.1.1 := by
    rw [← List.getD_eq_getElem _ _ hpos]
    exact hb
  have hidx' : D.1.1.vertexContour.idxOfNth b.1.1 j = 2 * i + 1 := by
    rw [← hj, stepVisit, hb, ← List.countBefore_eq_count_take, ← hget']
    exact List.idxOfNth_countBefore_getElem
  have he : 2 * i = a.length := by omega
  rw [he, hc, List.getElem?_append_right le_rfl]
  simp [w]

end BGW.RandomMaps.ScoopData


namespace BGW.RandomMaps.RawBoundaryMap

variable {m : ℕ} (R : RawBoundaryMap m)

private theorem split_walk_at_visit (b : BlackVertex R.scoopTree) (i j : ℕ)
    (hi : i < R.scoopTree.size - 1) (hb : R.scoopSplit.stepAddress i = b.1.1)
    (hj : R.scoopSplit.stepVisit i = j) :
    ((R.fillingEquiv (R.componentEquiv b)).symm
      (((R.rawFilling (R.componentEquiv b)).externalWalk j).1)).1 =
        (R.externalWalk i).1 := by
  let c := R.componentEquiv b
  have hi' : i < R.perimeter := by rw [R.size_scoopTree] at hi; omega
  obtain ⟨b', hb', hcomp⟩ := R.scoopTree_contour_odd ⟨i, hi'⟩
  have hbb : b = b' := by
    apply Subtype.ext
    apply Subtype.ext
    rw [← hb, ScoopData.stepAddress, List.getD_eq_getElem?_getD]
    exact congrArg (fun x : Option (List ℕ) => x.getD []) hb'
  have hcomp' : c = orbit R.scoopPerm (R.externalWalk i) :=
    (congrArg R.componentEquiv hbb).trans hcomp
  have hc := ScoopData.contour_incoming_corner R.scoopSplit b i j hi hb hj
  obtain ⟨w, hw, hwv⟩ := R.scoopTree_contour_even ⟨i, hi'⟩
  have hjlt : j < childCount R.scoopTree b.1.1 + 1 := by
    have hB : R.scoopSplit.stepBlack i = b := by
      apply Subtype.ext
      apply Subtype.ext
      rw [R.scoopSplit.stepBlack_eq_stepAddress i hi]
      exact hb
    have h := R.scoopSplit.stepVisit_lt_perimeter i hi
    rwa [R.scoopSplit.fillingRep_perimeter, hB, hj] at h
  let k := (blackCycle R.scoopTree b)[j]'(by rw [length_blackCycle]; exact hjlt)
  have hkw : k = w := by
    apply Subtype.ext
    apply Subtype.ext
    exact (R.blackCycle_address b j (by rw [length_blackCycle]; exact hjlt)).trans
      (Option.some.inj (hc.symm.trans hw))
  have hcycle : orbit R.scoopPerm ((R.scoopPerm ^ j) (R.firstDart c)) = c := by
    exact (Quotient.sound (s := Equiv.Perm.SameCycle.setoid R.scoopPerm)
      ((Equiv.Perm.SameCycle.refl _ _).pow_right (n := j)).symm).trans (R.orbit_firstDart c)
  have hlocal : (R.scoopPerm ^ j) (R.firstDart c) = R.externalWalk i := by
    apply R.externalDart_eq_of_incidence
    · exact (R.exteriorEquiv_blackCycle b ⟨j, hjlt⟩).symm.trans
        ((congrArg (fun v => (R.exteriorEquiv v).1) hkw).trans hwv)
    · exact hcycle.trans hcomp'
  rw [(R.rawFilling c).externalWalk_apply, ← zpow_natCast,
    R.fillingFace_zpow, R.filling_edge_root, ← R.scoopPerm_zpow_apply,
    zpow_natCast, hlocal]

private theorem split_walk_mod_succ (i : ℕ) (hi : i < R.perimeter) :
    (R.externalWalk ((i + 1) % R.perimeter)).1 =
      R.rotation.facePerm (R.externalWalk i).1 := by
  have hstep : (R.externalWalk (i + 1)).1 = R.rotation.facePerm (R.externalWalk i).1 := by
    rw [R.externalWalk_apply, R.externalWalk_apply, pow_succ', Equiv.Perm.mul_apply]
  by_cases hj : i + 1 < R.perimeter
  · rwa [Nat.mod_eq_of_lt hj]
  · have he : i + 1 = R.perimeter := by omega
    rw [he, Nat.mod_self, ← R.externalWalk_period, ← he, hstep]

private theorem firstDart_rootComponent :
    (R.firstDart R.rootComponent).1 = R.rotation.edge R.rootDart := by
  obtain ⟨i, _, _, hwalk, hmin⟩ := R.firstDart_eq_externalWalk R.rootComponent
  have hi : i = 0 := by
    by_contra h
    exact hmin 0 (Nat.pos_of_ne_zero h) rfl
  rw [hwalk, hi, R.externalWalk_apply, pow_zero, Equiv.Perm.one_apply]

end BGW.RandomMaps.RawBoundaryMap

end
