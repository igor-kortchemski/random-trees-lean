/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.FactorizationBrownianReductionsAuxCorners
public import BGW.Laminations.FactorizationBrownianReductionsAuxSpanning
public import BGW.Laminations.CadlagApproximation

/-!
# Black subtrees and level successors of the [FerayKortchemski2018] black word

The black vertices of the fringe subtree at the `l`th black vertex form the contiguous block
`[l, l + b)` of the black DFS list, where `b` is the black count of the fringe. Consequently the
level successor of `l` in the reduced black word is `l + b`, and the hidden-word prefix sums
increase by the white count of the fringe on that block. The first and last black corners of a
nonroot black vertex with a child give a dotted chord, in the orientation last-to-first. All
statements are implementation support for the [FerayKortchemski2018] deterministic criterion.
-/

@[expose] public section

open BGW BGW.Combinatorics BGW.Combinatorics.NonCrossing BGW.Multitype.TwoType
open BGW.Combinatorics.NonCrossingPartition

namespace BGW.Laminations.LongCycleFactorization.AuxSubtree

open BGW.Laminations

/-- Prefixing by an even address commutes with the even-depth filter. -/
private theorem filter_even_map_append {v : List ℕ} (hv : v.length % 2 = 0)
    (l : List (List ℕ)) :
    (l.map fun u => v ++ u).filter (fun u => decide (u.length % 2 = 0)) =
      (l.filter fun u => decide (u.length % 2 = 0)).map fun u => v ++ u := by
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro u _
  simp only [Function.comp_apply, List.length_append, decide_eq_decide]
  omega

/-- The black DFS list of a tree starts at its root. -/
private theorem evenDepthAddresses_eq_cons (s : PlaneTree) :
    ∃ R, evenDepthAddresses s = [] :: R := by
  cases s with
  | node ts =>
      unfold evenDepthAddresses
      rw [PlaneTree.vertices_node, List.filter_cons_of_pos (by simp)]
      exact ⟨_, rfl⟩

/-- One black address per black vertex. -/
theorem length_evenDepthAddresses (s : PlaneTree) :
    (evenDepthAddresses s).length = blackVertexCount s := by
  simp [evenDepthAddresses, blackVertexCount, List.countP_eq_length_filter]

/-- The hidden word sums to the white count. -/
theorem sum_parityDegrees_fst (t : PlaneTree) :
    (parityDegrees t).1.sum = whiteVertexCount t := by
  rw [(parityDegrees_sums t).1]
  have h := congrArg List.length (AuxCoding.fringeRoots_eq_parityDegrees t).2
  simpa only [whiteVertexCount, List.countP_eq_length_filter, List.length_map] using h.symm

/-- The black addresses of the fringe at the `l`th black vertex form a contiguous block starting
at index `l`. -/
private theorem evenDepth_block (t : PlaneTree) {l : ℕ} (hl : l < (evenDepthAddresses t).length)
    {s : PlaneTree} (hs : t.fringe? (evenDepthAddresses t)[l] = some s) :
    ∃ X Y : List (List ℕ), X.length = l ∧
      evenDepthAddresses t =
        X ++ (evenDepthAddresses s).map (fun u => (evenDepthAddresses t)[l] ++ u) ++ Y := by
  set v := (evenDepthAddresses t)[l] with hvdef
  have hvmem : v ∈ evenDepthAddresses t := List.getElem_mem hl
  have hvV : v ∈ t.vertices := (List.mem_filter.mp hvmem).1
  have hvE : v.length % 2 = 0 := by simpa using (List.mem_filter.mp hvmem).2
  set i := t.vertices.idxOf v
  have hi : i < t.vertices.length := List.idxOf_lt_length_of_mem hvV
  have hiv : t.vertices[i]? = some v := by
    rw [List.getElem?_eq_getElem hi]
    exact congrArg some (List.getElem_idxOf hi)
  obtain ⟨R, hR⟩ := PlaneTree.vertices_fringe_prefix hiv hs
  have hsplit : t.vertices = t.vertices.take i ++ (s.vertices.map fun u => v ++ u) ++ R := by
    rw [List.append_assoc, hR, List.take_append_drop]
  set E : List ℕ → Bool := fun u => decide (u.length % 2 = 0) with hE
  set X := (t.vertices.take i).filter E
  have hED : evenDepthAddresses t =
      X ++ (evenDepthAddresses s).map (fun u => v ++ u) ++ R.filter E := by
    change t.vertices.filter E = _
    conv_lhs => rw [hsplit]
    rw [List.filter_append, List.filter_append, filter_even_map_append hvE]
    rfl
  obtain ⟨R', hR'⟩ := evenDepthAddresses_eq_cons s
  have hXlt : X.length < (evenDepthAddresses t).length := by
    rw [hED, hR']
    simp
  have hXget : (evenDepthAddresses t)[X.length] = v := by
    simp only [hED, hR', List.map_cons, List.append_nil, List.cons_append,
      List.append_assoc]
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp
  have hnd : (evenDepthAddresses t).Nodup := (PlaneTree.nodup_vertices t).filter _
  have hXl : X.length = l :=
    (hnd.getElem_inj_iff (hi := hXlt) (hj := hl)).mp (hXget.trans hvdef)
  exact ⟨X, R.filter E, hXl, hED⟩

/-- Grandchild degrees of a shifted address are computed in the fringe. -/
private theorem grandchildDegreeAt_append {t s : PlaneTree} {v : List ℕ}
    (hs : t.fringe? v = some s) (w : List ℕ) :
    grandchildDegreeAt t (v ++ w) = grandchildDegreeAt s w := by
  simp only [grandchildDegreeAt, PlaneTree.fringe?_append, hs, Option.bind_some]

/-- Fringe root degrees of a shifted address are computed in the fringe. -/
private theorem fringeRootDegree_append {t s : PlaneTree} {v : List ℕ}
    (hs : t.fringe? v = some s) (w : List ℕ) :
    AuxCoding.fringeRootDegree t (v ++ w) = AuxCoding.fringeRootDegree s w := by
  simp only [AuxCoding.fringeRootDegree, PlaneTree.fringe?_append, hs, Option.bind_some]

/-- A first-hitting time of a level below the start of a tree excursion block is its end. -/
private theorem levelSuccessor_eq_of_block {xa xs xb : List ℤ} (hxs : IsTreeExcursion xs)
    {m : ℕ} (h : IsLevelSuccessor (xa ++ xs ++ xb) xa.length m) :
    m = xa.length + xs.length := by
  obtain ⟨hlm, hsum, hfirst⟩ := h
  have htake (k : ℕ) (hk : k ≤ xs.length) :
      ((xa ++ xs ++ xb).take (xa.length + k)).sum = xa.sum + (xs.take k).sum := by
    rw [List.append_assoc, List.take_append, List.take_of_length_le (by omega),
      Nat.add_sub_cancel_left, List.take_append_of_le_length hk, List.sum_append]
  have htl : ((xa ++ xs ++ xb).take xa.length).sum = xa.sum := by
    simp
  rw [htl] at hsum hfirst
  rcases lt_trichotomy m (xa.length + xs.length) with hm | hm | hm
  · exfalso
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hlm
    rw [htake k (by omega)] at hsum
    have := hxs.2.2 k (by omega)
    omega
  · exact hm
  · exfalso
    apply hfirst (xa.length + xs.length) (Nat.le_add_right _ _) hm
    rw [htake _ le_rfl, List.take_length, hxs.2.1]
    ring

/-- The level successor of the `l`th black vertex closes its black fringe block, and the
hidden-word prefix sums increase by the white count of the fringe on that block. -/
theorem levelSuccessor_fringe (t : PlaneTree) {l m : ℕ} (hl : l < (evenDepthAddresses t).length)
    {s : PlaneTree} (hs : t.fringe? (evenDepthAddresses t)[l] = some s)
    (hm : IsLevelSuccessor (blackIncrements t) l m) :
    m = l + blackVertexCount s ∧
      ((parityDegrees t).1.take m).sum =
        ((parityDegrees t).1.take l).sum + whiteVertexCount s := by
  obtain ⟨X, Y, hXl, hED⟩ := evenDepth_block t hl hs
  set v := (evenDepthAddresses t)[l]
  set g : List ℕ → ℤ := fun u => (grandchildDegreeAt t u : ℤ) - 1
  have hxs : ((evenDepthAddresses s).map fun u => v ++ u).map g = blackIncrements s := by
    rw [List.map_map]
    unfold blackIncrements
    apply List.map_congr_left
    intro w _
    simp only [Function.comp_apply, g, grandchildDegreeAt_append hs]
  have hx : blackIncrements t = X.map g ++ blackIncrements s ++ Y.map g := by
    change (evenDepthAddresses t).map g = _
    rw [hED, List.map_append, List.map_append, hxs]
  have hlen : (blackIncrements s).length = blackVertexCount s := by
    simp [blackIncrements, length_evenDepthAddresses]
  have hXg : (X.map g).length = l := by rw [List.length_map, hXl]
  rw [hx, ← hXg] at hm
  have hmeq := levelSuccessor_eq_of_block (AuxCoding.isTreeExcursion_blackIncrements_aux s) hm
  rw [hXg, hlen] at hmeq
  refine ⟨hmeq, ?_⟩
  set d := AuxCoding.fringeRootDegree t
  have hds : ((evenDepthAddresses s).map fun u => v ++ u).map d = (parityDegrees s).1 := by
    rw [List.map_map, ← (AuxCoding.fringeRoots_eq_parityDegrees s).1]
    apply List.map_congr_left
    intro w _
    simp only [Function.comp_apply, d, fringeRootDegree_append hs]
  have hH : (parityDegrees t).1 = X.map d ++ (parityDegrees s).1 ++ Y.map d := by
    rw [← (AuxCoding.fringeRoots_eq_parityDegrees t).1, hED, List.map_append, List.map_append,
      hds]
  have hXd : (X.map d).length = l := by rw [List.length_map, hXl]
  have hHlen : (parityDegrees s).1.length = blackVertexCount s := by
    rw [← (AuxCoding.fringeRoots_eq_parityDegrees s).1, List.length_map,
      length_evenDepthAddresses]
  have h1 : (X.map d ++ (parityDegrees s).1 ++ Y.map d).take l = X.map d := by
    rw [List.append_assoc, List.take_append, List.take_of_length_le (by omega), hXd,
      Nat.sub_self, List.take_zero, List.append_nil]
  have h2 : (X.map d ++ (parityDegrees s).1 ++ Y.map d).take (l + blackVertexCount s) =
      X.map d ++ (parityDegrees s).1 := by
    rw [List.append_assoc, List.take_append, List.take_of_length_le (by omega), hXd,
      Nat.add_sub_cancel_left, List.take_append, ← hHlen, List.take_length, Nat.sub_self,
      List.take_zero, List.append_nil]
  rw [hH, hmeq, h1, h2, List.sum_append, sum_parityDegrees_fst]

/-- The first and last black corners of a nonroot black vertex with a child are the two ends of a
dotted chord, recorded in the orientation last-to-first. -/
theorem lastFirst_mem_dottedRel {n : ℕ} (P : NonCrossingPartition n)
    {v : List ℕ} (hv : v ∈ evenDepthAddresses (blackCornerDualTreeEquiv n P).1) (hv0 : v ≠ [])
    {s : PlaneTree} (hs : (blackCornerDualTreeEquiv n P).1.fringe? v = some s)
    (hs1 : 1 ≤ s.rootDegree) :
    ∃ i j : Fin n, i.1 = (contourBlackCorners (blackCornerDualTreeEquiv n P).1).idxOf v ∧
      j.1 = i.1 + (s.size - 1) ∧ (labelTime j, labelTime i) ∈ AuxSpanning.dottedRel P := by
  let T := blackCornerDualTreeEquiv n P
  let L := contourBlackCorners T.1
  have hvT : v ∈ evenDepthAddresses T.1 := hv
  have hvL : v ∈ L := AuxCoding.mem_contourBlackCorners_of_evenDepth hvT hv0
  have hlen : L.length = n := length_contourBlackCorners T
  obtain ⟨A₀, B, V, W, hF, hLast, -⟩ := AuxCorners.black_split T.1 hvT hv0 hs
  have hiLt : L.idxOf v < L.length := List.idxOf_lt_length_of_mem hvL
  let i : Fin n := ⟨L.idxOf v, by rw [← hlen]; exact hiLt⟩
  have hiv : contourBlackCorner T i = v := by
    change L[L.idxOf v] = v
    exact List.getElem_idxOf hiLt
  have hrev : L.reverse.idxOf v < L.reverse.length :=
    List.idxOf_lt_length_of_mem (List.mem_reverse.mpr hvL)
  have hrevlen : L.reverse.length = n := by simp [hlen]
  let j : Fin n := ⟨L.length - 1 - L.reverse.idxOf v, by rw [← hrevlen]; omega⟩
  have hjv : contourBlackCorner T j = v := by
    change L[L.length - 1 - L.reverse.idxOf v] = v
    rw [← List.getElem_reverse hrev]
    exact List.getElem_idxOf hrev
  have hjval : j.1 = i.1 + (s.size - 1) := by
    change L.length - 1 - L.reverse.idxOf v = L.idxOf v + (s.size - 1)
    change L.idxOf v = _ at hF
    change L.length - 1 - L.reverse.idxOf v = _ at hLast
    rw [hLast, hF]
  have hpart (a b : Fin n) : b ∈ P.1.part a ↔ contourBlackCorner T a = contourBlackCorner T b := by
    rw [← blackCornerPartitionOfTree_blackCornerDualTreeEquiv P]
    exact mem_blackCornerPartitionOfTree_part_iff T a b
  have hfirst (k : Fin n) (hk : contourBlackCorner T k = v) : L.idxOf v ≤ k.1 := by
    apply AuxCoding.idxOf_le_of_getElem L (by simpa only [hlen] using k.isLt)
    exact hk
  have hlast (k : Fin n) (hk : contourBlackCorner T k = v) :
      k.1 ≤ L.length - 1 - L.reverse.idxOf v := by
    apply AuxCoding.getElem_le_last_occurrence L (by simpa only [hlen] using k.isLt)
    exact hk
  have hiMem : i ∈ P.1.part j := (hpart j i).mpr (hjv.trans hiv.symm)
  have hsucc : cyclicSuccessor (P.1.part j) j = i := by
    have hB : (P.1.part j).Nonempty := ⟨j, P.1.mem_part (Finset.mem_univ j)⟩
    have hnone : ¬((P.1.part j).filter (fun k => j < k)).Nonempty := by
      rintro ⟨k, hk⟩
      have hk' := Finset.mem_filter.mp hk
      have hkv : contourBlackCorner T k = v := ((hpart j k).mp hk'.1).symm.trans hjv
      exact (not_le_of_gt hk'.2) (hlast k hkv)
    rw [cyclicSuccessor_of_not_exists_gt hB hnone]
    apply le_antisymm
    · exact Finset.min'_le _ _ hiMem
    · apply Finset.le_min'
      intro k hk
      exact hfirst k (((hpart j k).mp hk).symm.trans hjv)
  have hsSize : 1 < s.size := by
    cases s with
    | node ts =>
      cases ts with
      | nil => simp [PlaneTree.rootDegree] at hs1
      | cons u ts =>
        simp only [PlaneTree.size_node, List.map_cons, List.sum_cons]
        have hu := PlaneTree.size_pos u
        omega
  have hne : i ≠ j := by
    intro h
    have hval := congrArg Fin.val h
    rw [hjval] at hval
    omega
  obtain ⟨s', hs', hcard⟩ := (blackCornerDualTreeEquiv_degrees P).1 j (by rw [hjv]; exact hv0)
  rw [hjv] at hs'
  have hss : s' = s := Option.some.inj (hs'.symm.trans hs)
  subst s'
  have hcard2 : 2 ≤ (P.1.part j).card := by omega
  refine ⟨i, j, rfl, hjval, ⟨j, hcard2, ?_⟩⟩
  rw [hsucc]

end BGW.Laminations.LongCycleFactorization.AuxSubtree
