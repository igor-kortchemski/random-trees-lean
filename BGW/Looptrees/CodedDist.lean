/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Looptrees.DiscreteDist
public import BGW.Looptrees.DiscreteCoding
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Distances coded by the Łukasiewicz path

The exact distance between two vertices of a finite discrete looptree splits through their
most recent common ancestor. Reflection identifies the cycle positions with the coordinates
of the Łukasiewicz path. The same formulas give ancestral, successor and LCA upper bounds.
-/

@[expose] public section

open BGW.PlaneTree

namespace BGW.Looptrees

open scoped Classical

private theorem pos_self (w : List ℕ) : cyclePosition w w = 0 := by
  simp [cyclePosition]

private theorem pos_of_not_prefix {w u : List ℕ} (h : ¬ w <+: u) : cyclePosition w u = 0 := by
  simp [cyclePosition, h]

private theorem pos_of_prefix_of_prefix {w u v : List ℕ}
    (hwu : w <+: u) (hwv : w <+: v) (huv : u <+: v) (hne : w ≠ u) :
    cyclePosition w u = cyclePosition w v := by
  obtain ⟨s, rfl⟩ := huv
  have hlt : w.length < u.length := by
    have hle := hwu.length_le
    by_contra h
    have heq : w = u := hwu.eq_of_length (by omega)
    exact hne heq
  simp only [cyclePosition, hwu, hwv, ↓reduceIte]
  rw [List.getElem?_append_left hlt]

private theorem strict_pos_bounds (τ : PlaneTree) (i j : Fin τ.size)
    (hij : (τ.dfsEquiv i).1 <+: (τ.dfsEquiv j).1) (hne : i ≠ j) :
    1 ≤ cyclePosition (τ.dfsEquiv i).1 (τ.dfsEquiv j).1 ∧
      cyclePosition (τ.dfsEquiv i).1 (τ.dfsEquiv j).1 ≤ childCount τ (τ.dfsEquiv i).1 := by
  have haddr : (τ.dfsEquiv i).1 ≠ (τ.dfsEquiv j).1 := by
    intro h
    exact hne (τ.dfsEquiv.injective (Subtype.ext h))
  have hx := ancestorCoord_mem_Icc τ (τ.dfsEquiv j).2 hij haddr
  rw [ancestorCoord] at hx
  split at hx
  · rcases hx with ⟨hx1, hx2⟩
    omega
  · rename_i hcond
    exact (hcond ⟨hij, haddr⟩).elim

private theorem ancestorCoord_toNat (τ : PlaneTree) (i j : Fin τ.size)
    (hij : (τ.dfsEquiv i).1 <+: (τ.dfsEquiv j).1) (hne : i ≠ j) :
    (lukasiewiczCoord τ i j).toNat = ancestorCoord τ (τ.dfsEquiv i).1 (τ.dfsEquiv j).1 := by
  rw [lukasiewiczCoord_eq_ancestorCoord τ i j hij hne, Int.toNat_natCast]

private theorem reflect_pos_of_strict (τ : PlaneTree) (i j : Fin τ.size)
    (hij : (τ.dfsEquiv i).1 <+: (τ.dfsEquiv j).1) (hne : i ≠ j) :
    (childCount τ (τ.dfsEquiv i).1 + 1 -
        cyclePosition (τ.dfsEquiv i).1 (τ.dfsEquiv j).1) %
        (childCount τ (τ.dfsEquiv i).1 + 1) =
      (lukasiewiczCoord τ i j).toNat := by
  have hb := strict_pos_bounds τ i j hij hne
  rw [Nat.mod_eq_of_lt (by omega), ancestorCoord_toNat τ i j hij hne]
  rw [ancestorCoord]
  have haddr : (τ.dfsEquiv i).1 ≠ (τ.dfsEquiv j).1 := fun h =>
    hne (τ.dfsEquiv.injective (Subtype.ext h))
  simp [hij, haddr]

private theorem reflect_eq_coord_self (τ : PlaneTree) (i : Fin τ.size) :
    (childCount τ (τ.dfsEquiv i).1 + 1 - cyclePosition (τ.dfsEquiv i).1 (τ.dfsEquiv i).1) %
        (childCount τ (τ.dfsEquiv i).1 + 1) = (lukasiewiczCoord τ i i).toNat := by
  rw [pos_self]
  simp [lukasiewiczCoord]

private theorem index_eq_of_prefix_of_prefix {τ : PlaneTree} {i j : Fin τ.size}
    (hij : (τ.dfsEquiv i).1 <+: (τ.dfsEquiv j).1)
    (hji : (τ.dfsEquiv j).1 <+: (τ.dfsEquiv i).1) : i = j := by
  apply τ.dfsEquiv.injective
  apply Subtype.ext
  exact hij.eq_of_length (hij.length_le.antisymm hji.length_le)

private theorem coded_term_middle (τ : PlaneTree) (i j m : Fin τ.size)
    (hm : (τ.dfsEquiv m).1 = lca (τ.dfsEquiv i).1 (τ.dfsEquiv j).1) :
    cycleDist (childCount τ (τ.dfsEquiv m).1 + 1)
        (cyclePosition (τ.dfsEquiv m).1 (τ.dfsEquiv i).1)
        (cyclePosition (τ.dfsEquiv m).1 (τ.dfsEquiv j).1) =
      cycleDist (childCount τ (τ.dfsEquiv m).1 + 1)
        (lukasiewiczCoord τ m i).toNat (lukasiewiczCoord τ m j).toNat := by
  have hmi : (τ.dfsEquiv m).1 <+: (τ.dfsEquiv i).1 := by rw [hm]; exact lca_prefix_left _ _
  have hmj : (τ.dfsEquiv m).1 <+: (τ.dfsEquiv j).1 := by rw [hm]; exact lca_prefix_right _ _
  let a : Fin (childCount τ (τ.dfsEquiv m).1 + 1) :=
    ⟨cyclePosition (τ.dfsEquiv m).1 (τ.dfsEquiv i).1,
      cyclePosition_lt_childCount_add_one _ (τ.dfsEquiv i).2⟩
  let b : Fin (childCount τ (τ.dfsEquiv m).1 + 1) :=
    ⟨cyclePosition (τ.dfsEquiv m).1 (τ.dfsEquiv j).1,
      cyclePosition_lt_childCount_add_one _ (τ.dfsEquiv j).2⟩
  rw [← cycleDist_reflect a b]
  change cycleDist _ ((childCount τ (τ.dfsEquiv m).1 + 1 - cyclePosition _ _) % _) _ = _
  by_cases hi : m = i
  · subst i
    rw [reflect_eq_coord_self]
    by_cases hj : m = j
    · subst j
      rw [reflect_eq_coord_self]
    · rw [reflect_pos_of_strict τ m j hmj hj]
  · rw [reflect_pos_of_strict τ m i hmi hi]
    by_cases hj : m = j
    · subst j
      rw [reflect_eq_coord_self]
    · rw [reflect_pos_of_strict τ m j hmj hj]

private theorem coded_term_left (τ : PlaneTree) (i j l : Fin τ.size)
    (hli : (τ.dfsEquiv l).1 <+: (τ.dfsEquiv i).1) (hne : l ≠ i)
    (hlj : ¬ (τ.dfsEquiv l).1 <+: (τ.dfsEquiv j).1) :
    cycleDist (childCount τ (τ.dfsEquiv l).1 + 1)
        (cyclePosition (τ.dfsEquiv l).1 (τ.dfsEquiv i).1)
        (cyclePosition (τ.dfsEquiv l).1 (τ.dfsEquiv j).1) =
      cycleDist (childCount τ (τ.dfsEquiv l).1 + 1) 0 (lukasiewiczCoord τ l i).toNat := by
  let a : Fin (childCount τ (τ.dfsEquiv l).1 + 1) :=
    ⟨cyclePosition (τ.dfsEquiv l).1 (τ.dfsEquiv i).1,
      cyclePosition_lt_childCount_add_one _ (τ.dfsEquiv i).2⟩
  let b : Fin (childCount τ (τ.dfsEquiv l).1 + 1) :=
    ⟨cyclePosition (τ.dfsEquiv l).1 (τ.dfsEquiv j).1,
      cyclePosition_lt_childCount_add_one _ (τ.dfsEquiv j).2⟩
  rw [← cycleDist_reflect a b]
  change cycleDist _ ((childCount τ (τ.dfsEquiv l).1 + 1 - cyclePosition _ _) % _)
    ((childCount τ (τ.dfsEquiv l).1 + 1 - cyclePosition _ _) % _) = _
  rw [pos_of_not_prefix hlj, reflect_pos_of_strict τ l i hli hne]
  simpa using cycleDist_comm (childCount τ (τ.dfsEquiv l).1 + 1) (lukasiewiczCoord τ l i).toNat 0

private theorem coded_term_right (τ : PlaneTree) (i j l : Fin τ.size)
    (hlj : (τ.dfsEquiv l).1 <+: (τ.dfsEquiv j).1) (hne : l ≠ j)
    (hli : ¬ (τ.dfsEquiv l).1 <+: (τ.dfsEquiv i).1) :
    cycleDist (childCount τ (τ.dfsEquiv l).1 + 1)
        (cyclePosition (τ.dfsEquiv l).1 (τ.dfsEquiv i).1)
        (cyclePosition (τ.dfsEquiv l).1 (τ.dfsEquiv j).1) =
      cycleDist (childCount τ (τ.dfsEquiv l).1 + 1) 0 (lukasiewiczCoord τ l j).toNat := by
  rw [cycleDist_comm, coded_term_left τ j i l hlj hne hli, cycleDist_comm]

private theorem addr_ne_of_ne {τ : PlaneTree} {i j : Fin τ.size} (h : i ≠ j) :
    (τ.dfsEquiv i).1 ≠ (τ.dfsEquiv j).1 := by
  intro heq
  exact h (τ.dfsEquiv.injective (Subtype.ext heq))

private theorem coded_term (τ : PlaneTree) (i j m l : Fin τ.size)
    (hm : (τ.dfsEquiv m).1 = lca (τ.dfsEquiv i).1 (τ.dfsEquiv j).1) :
    cycleDist (childCount τ (τ.dfsEquiv l).1 + 1)
        (cyclePosition (τ.dfsEquiv l).1 (τ.dfsEquiv i).1)
        (cyclePosition (τ.dfsEquiv l).1 (τ.dfsEquiv j).1) =
      (if l = m then cycleDist (childCount τ (τ.dfsEquiv m).1 + 1)
          (lukasiewiczCoord τ m i).toNat (lukasiewiczCoord τ m j).toNat else 0) +
      (if (τ.dfsEquiv m).1 <+: (τ.dfsEquiv l).1 ∧ l ≠ m ∧
          (τ.dfsEquiv l).1 <+: (τ.dfsEquiv i).1 ∧ l ≠ i then
        cycleDist (childCount τ (τ.dfsEquiv l).1 + 1) 0 (lukasiewiczCoord τ l i).toNat else 0) +
      if (τ.dfsEquiv m).1 <+: (τ.dfsEquiv l).1 ∧ l ≠ m ∧
          (τ.dfsEquiv l).1 <+: (τ.dfsEquiv j).1 ∧ l ≠ j then
        cycleDist (childCount τ (τ.dfsEquiv l).1 + 1) 0
          (lukasiewiczCoord τ l j).toNat else 0 := by
  have hmi : (τ.dfsEquiv m).1 <+: (τ.dfsEquiv i).1 := by rw [hm]; exact lca_prefix_left _ _
  have hmj : (τ.dfsEquiv m).1 <+: (τ.dfsEquiv j).1 := by rw [hm]; exact lca_prefix_right _ _
  by_cases hlm : l = m
  · subst l
    simpa using coded_term_middle τ i j m hm
  have hlmaddr := addr_ne_of_ne hlm
  by_cases hli : l = i
  · subst l
    have hij : ¬ (τ.dfsEquiv i).1 <+: (τ.dfsEquiv j).1 := by
      intro h
      apply hlm
      apply τ.dfsEquiv.injective
      apply Subtype.ext
      rw [hm, (lca_eq_left_iff _ _).mpr h]
    simp [hlm, hij, pos_self, pos_of_not_prefix, cycleDist_self]
  by_cases hlj : l = j
  · subst l
    have hji : ¬ (τ.dfsEquiv j).1 <+: (τ.dfsEquiv i).1 := by
      intro h
      apply hlm
      apply τ.dfsEquiv.injective
      apply Subtype.ext
      rw [hm, lca_comm, (lca_eq_left_iff _ _).mpr h]
    simp [hlm, hli, hji, pos_self, pos_of_not_prefix, cycleDist_self]
  have hliaddr := addr_ne_of_ne hli
  have hljaddr := addr_ne_of_ne hlj
  by_cases hlip : (τ.dfsEquiv l).1 <+: (τ.dfsEquiv i).1
  · rcases List.prefix_or_prefix_of_prefix hlip hmi with hlm' | hml
    · have hli_eq : cyclePosition (τ.dfsEquiv l).1 (τ.dfsEquiv i).1 =
          cyclePosition (τ.dfsEquiv l).1 (τ.dfsEquiv m).1 :=
        (pos_of_prefix_of_prefix hlm' hlip hmi hlmaddr).symm
      have hlj_eq : cyclePosition (τ.dfsEquiv l).1 (τ.dfsEquiv j).1 =
          cyclePosition (τ.dfsEquiv l).1 (τ.dfsEquiv m).1 :=
        (pos_of_prefix_of_prefix hlm' (hlm'.trans hmj) hmj hlmaddr).symm
      have hnot : ¬ (τ.dfsEquiv m).1 <+: (τ.dfsEquiv l).1 := by
        intro h
        exact hlmaddr (h.eq_of_length (h.length_le.antisymm hlm'.length_le)).symm
      simp [hlm, hli, hlj, hnot, hli_eq, hlj_eq, cycleDist_self]
    · have hljp : ¬ (τ.dfsEquiv l).1 <+: (τ.dfsEquiv j).1 := by
        intro h
        have hback : (τ.dfsEquiv l).1 <+: (τ.dfsEquiv m).1 := by
          rw [hm]
          exact (prefix_lca_iff _ _ _).mpr ⟨hlip, h⟩
        exact hlmaddr (hml.eq_of_length (hml.length_le.antisymm hback.length_le)).symm
      simp [hlm, hli, hlj, hml, hlip, hljp, coded_term_left τ i j l hlip hli hljp]
  · by_cases hljp : (τ.dfsEquiv l).1 <+: (τ.dfsEquiv j).1
    · rcases List.prefix_or_prefix_of_prefix hljp hmj with hlm' | hml
      · exact (hlip (hlm'.trans hmi)).elim
      · simp [hlm, hli, hlj, hml, hlip, hljp, coded_term_right τ i j l hljp hlj hlip]
    · simp [hlm, hli, hlj, hlip, hljp, pos_of_not_prefix, cycleDist_self]

/-- [CurienKortchemski2014] eq. (def2discret), l. 1060: with `u_m` the most recent common ancestor
of `u_i` and `u_j`,
`d′(u_i, u_j) = δ_m(x_m^i, x_m^j) + Σ_{u_m ≺ u_l ≺ u_i} δ_l(0, x_l^i)
+ Σ_{u_m ≺ u_l ≺ u_j} δ_l(0, x_l^j)`, where `δ_l` is the cycle distance on `k(u_l) + 1` points
(`x_m^m = 0`). -/
theorem dist_loopPrime_eq_lca (τ : PlaneTree) (i j m : Fin τ.size)
    (hm : (τ.dfsEquiv m).1 = lca (τ.dfsEquiv i).1 (τ.dfsEquiv j).1) :
    (loopPrimeGraph τ).dist ⟨τ.dfsEquiv i⟩ ⟨τ.dfsEquiv j⟩ =
      cycleDist (childCount τ (τ.dfsEquiv m).1 + 1)
          (lukasiewiczCoord τ m i).toNat (lukasiewiczCoord τ m j).toNat +
        (∑ l : Fin τ.size with (τ.dfsEquiv m).1 <+: (τ.dfsEquiv l).1 ∧ l ≠ m ∧
            (τ.dfsEquiv l).1 <+: (τ.dfsEquiv i).1 ∧ l ≠ i,
          cycleDist (childCount τ (τ.dfsEquiv l).1 + 1) 0 (lukasiewiczCoord τ l i).toNat) +
        ∑ l : Fin τ.size with (τ.dfsEquiv m).1 <+: (τ.dfsEquiv l).1 ∧ l ≠ m ∧
            (τ.dfsEquiv l).1 <+: (τ.dfsEquiv j).1 ∧ l ≠ j,
          cycleDist (childCount τ (τ.dfsEquiv l).1 + 1) 0 (lukasiewiczCoord τ l j).toNat := by
  rw [dist_loopPrime_eq_sum, ← τ.dfsEquiv.sum_comp]
  simp_rw [coded_term τ i j m _ hm]
  simp only [Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

/-- [CurienKortchemski2014] eq. (ddiscret), l. 1056: for `u_i ≼ u_j`,
`d′(u_i, u_j) = Σ_{u_i ≼ u_l ≺ u_j} δ_l(0, x_l^j)`. -/
theorem dist_loopPrime_eq_of_prefix (τ : PlaneTree) (i j : Fin τ.size)
    (hij : (τ.dfsEquiv i).1 <+: (τ.dfsEquiv j).1) :
    (loopPrimeGraph τ).dist ⟨τ.dfsEquiv i⟩ ⟨τ.dfsEquiv j⟩ =
      ∑ l : Fin τ.size with (τ.dfsEquiv i).1 <+: (τ.dfsEquiv l).1 ∧
          (τ.dfsEquiv l).1 <+: (τ.dfsEquiv j).1 ∧ l ≠ j,
        cycleDist (childCount τ (τ.dfsEquiv l).1 + 1) 0 (lukasiewiczCoord τ l j).toNat := by
  by_cases hne : i = j
  · subst j
    rw [SimpleGraph.dist_self]
    symm
    apply Finset.sum_eq_zero
    intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    exact (hl.2.2 (index_eq_of_prefix_of_prefix hl.2.1 hl.1)).elim
  have hm : (τ.dfsEquiv i).1 = lca (τ.dfsEquiv i).1 (τ.dfsEquiv j).1 :=
    (lca_eq_left_iff _ _).mpr hij |>.symm
  rw [dist_loopPrime_eq_lca τ i j i hm]
  have hleft : (∑ l : Fin τ.size with (τ.dfsEquiv i).1 <+: (τ.dfsEquiv l).1 ∧ l ≠ i ∧
      (τ.dfsEquiv l).1 <+: (τ.dfsEquiv i).1 ∧ l ≠ i,
      cycleDist (childCount τ (τ.dfsEquiv l).1 + 1) 0 (lukasiewiczCoord τ l i).toNat) = 0 := by
    apply Finset.sum_eq_zero
    intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    exact (hl.2.1 (τ.dfsEquiv.injective (Subtype.ext
      (hl.1.eq_of_length (hl.1.length_le.antisymm hl.2.2.1.length_le)).symm))).elim
  rw [hleft, add_zero]
  let S := Finset.univ.filter (fun l : Fin τ.size =>
    (τ.dfsEquiv i).1 <+: (τ.dfsEquiv l).1 ∧ l ≠ i ∧
      (τ.dfsEquiv l).1 <+: (τ.dfsEquiv j).1 ∧ l ≠ j)
  let T := Finset.univ.filter (fun l : Fin τ.size =>
    (τ.dfsEquiv i).1 <+: (τ.dfsEquiv l).1 ∧
      (τ.dfsEquiv l).1 <+: (τ.dfsEquiv j).1 ∧ l ≠ j)
  have hiS : i ∉ S := by simp [S]
  have hT : T = insert i S := by
    ext l
    simp only [T, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨hil, hlj, hne⟩
      by_cases hli : l = i
      · exact Or.inl hli
      · exact Or.inr ⟨hil, hli, hlj, hne⟩
    · rintro (rfl | ⟨hil, hli, hlj, hne⟩)
      · refine ⟨List.prefix_rfl, hij, ?_⟩
        intro hij'
        subst j
        exact hne rfl
      · exact ⟨hil, hlj, hne⟩
  change _ + ∑ l ∈ S, _ = ∑ l ∈ T, _
  rw [hT, Finset.sum_insert hiS]
  simp [lukasiewiczCoord, add_comm]

private def childStart (ts : List PlaneTree) (a : ℕ) : ℕ :=
  1 + PlaneForest.size (ts.take a)

private theorem vertices_node_childStart {ts : List PlaneTree} {a : ℕ} (ha : a < ts.length) :
    (PlaneTree.node ts).vertices[childStart ts a]? = some [a] := by
  let f := fun (i : ℕ) (t : PlaneTree) => t.vertices.map (fun u => i :: u)
  have hsplit : ts.mapIdx f = (ts.take a).mapIdx f ++
      (ts.drop a).mapIdx (fun i t => f (i + a) t) := by
    apply List.mapIdx_eq_append_iff.mpr
    exact ⟨ts.take a, ts.drop a, (List.take_append_drop a ts).symm, rfl, by
      simp [List.length_take_of_le ha.le]⟩
  have hmap (l : List PlaneTree) (n : ℕ) :
      (l.mapIdx (fun i t => t.vertices.map (fun u => (i + n) :: u))).map List.length =
        l.map PlaneTree.size := by
    induction l generalizing n with
    | nil => simp
    | cons t tail ih =>
      simp only [List.mapIdx_cons, List.map_cons, List.length_map, PlaneTree.length_vertices]
      have htail := ih (n + 1)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htail
  have hpre : ((ts.take a).mapIdx f).flatten.length = PlaneForest.size (ts.take a) := by
    rw [List.length_flatten]
    simpa [f, PlaneForest.size] using congrArg List.sum (hmap (ts.take a) 0)
  have hdrop : (PlaneTree.node ts).vertices.drop (childStart ts a) =
      ((ts.drop a).mapIdx (fun i t => f (i + a) t)).flatten := by
    simp only [PlaneTree.vertices_node]
    rw [show childStart ts a = 1 + ((ts.take a).mapIdx f).flatten.length by
      simp [childStart, hpre, f, PlaneForest.size]]
    rw [show 1 + ((ts.take a).mapIdx f).flatten.length =
      ((ts.take a).mapIdx f).flatten.length + 1 by omega]
    rw [List.drop_succ_cons, hsplit, List.flatten_append]
    simp
  obtain ⟨t, tail, htail⟩ := List.exists_cons_of_ne_nil (l := ts.drop a) (by
    simp only [ne_eq, List.drop_eq_nil_iff]
    omega)
  have htv : t.vertices[0]? = some [] := by
    cases t; simp [PlaneTree.vertices]
  have hzero : ((ts.drop a).mapIdx (fun i t => f (i + a) t)).flatten[0]? = some [a] := by
    rw [htail]
    simp only [List.mapIdx_cons, List.flatten_cons, f, Nat.zero_add]
    rw [List.getElem?_append_left (by simpa using t.size_pos)]
    rw [List.getElem?_map, htv]
    simp
  have hd := congrArg (fun l => l[0]?) hdrop
  rw [List.getElem?_drop] at hd
  simpa using hd.trans hzero

private theorem getElem?_vertices_fringe_add {t s : PlaneTree} {u : List ℕ} {i k : ℕ}
    {v : List ℕ} (hi : t.vertices[i]? = some u) (hs : t.fringe? u = some s)
    (hv : s.vertices[k]? = some v) : t.vertices[i + k]? = some (u ++ v) := by
  obtain ⟨rest, hrest⟩ := vertices_fringe_prefix hi hs
  have hk : k < s.vertices.length := (List.getElem?_eq_some_iff.mp hv).1
  have heq : (s.vertices.map (fun v => u ++ v))[k]? = some (u ++ v) := by
    simp [hv]
  have heqdrop : (t.vertices.drop i)[k]? = some (u ++ v) := by
    rw [← hrest, List.getElem?_append_left (by simpa using hk)]
    exact heq
  simpa only [List.getElem?_drop] using heqdrop


private theorem childStart_succ (ts : List PlaneTree) (a : ℕ) (ha : a < ts.length) :
    childStart ts (a + 1) = childStart ts a + ts[a].size := by
  induction ts generalizing a with
  | nil => simp at ha
  | cons t ts ih =>
    cases a with
    | zero => simp [childStart, PlaneForest.size]
    | succ a =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at ha
      simp only [List.take_succ_cons, childStart, PlaneForest.size, List.map_cons,
        List.sum_cons, List.getElem_cons_succ]
      have h := ih a ha
      simp only [childStart, PlaneForest.size] at h
      omega

private theorem childStart_length (ts : List PlaneTree) :
    childStart ts ts.length = (PlaneTree.node ts).size := by
  simp [childStart, PlaneForest.size, PlaneTree.size_node]

private theorem getElem_vertices_at_child {τ : PlaneTree} (w : Fin τ.size)
    {ts : List PlaneTree} (hs : τ.fringe? (τ.dfsEquiv w).1 = some (PlaneTree.node ts))
    {a : ℕ} (ha : a < ts.length) :
    τ.vertices[w.1 + childStart ts a]? = some ((τ.dfsEquiv w).1 ++ [a]) := by
  exact getElem?_vertices_fringe_add (getElem?_vertices_dfsEquiv τ w) hs
    (vertices_node_childStart ha)

private theorem fringe_end_le_succ_of_not_prefix {τ : PlaneTree} (i j : Fin τ.size)
    (hjsucc : j.1 = i.1 + 1) {s : PlaneTree} {k : ℕ} {u : List ℕ}
    (hq : τ.vertices[k]? = some u) (hs : τ.fringe? u = some s)
    (hpre : u <+: (τ.dfsEquiv i).1) (hnot : ¬ u <+: (τ.dfsEquiv j).1) :
    k + s.size ≤ j.1 := by
  have hi := (isPrefix_iff_dfs_in_fringe hq (getElem?_vertices_dfsEquiv τ i) hs).mp hpre
  by_contra h
  apply hnot
  apply (isPrefix_iff_dfs_in_fringe hq (getElem?_vertices_dfsEquiv τ j) hs).mpr
  omega

private theorem dfs_succ_eq_nextSibling (τ : PlaneTree) (i j : Fin τ.size)
    (hjsucc : j.1 = i.1 + 1) (w : Fin τ.size) {ts : List PlaneTree}
    (hs : τ.fringe? (τ.dfsEquiv w).1 = some (PlaneTree.node ts))
    {a : ℕ} {tail : List ℕ} (ha : a + 1 < ts.length)
    (hui : (τ.dfsEquiv i).1 = (τ.dfsEquiv w).1 ++ a :: tail)
    (hnot : ¬ (τ.dfsEquiv w).1 ++ [a] <+: (τ.dfsEquiv j).1) :
    (τ.dfsEquiv j).1 = (τ.dfsEquiv w).1 ++ [a + 1] := by
  have ha0 : a < ts.length := by omega
  let k := w.1 + childStart ts a
  let u := (τ.dfsEquiv w).1 ++ [a]
  have hq : τ.vertices[k]? = some u := getElem_vertices_at_child w hs ha0
  have hfringe : τ.fringe? u = some ts[a] := by
    simp only [u, fringe?_append, hs, Option.bind_some]
    simp [ha0]
  have hpre : u <+: (τ.dfsEquiv i).1 := by
    rw [hui]
    simpa only [u, List.append_assoc, List.singleton_append] using
      List.prefix_append ((τ.dfsEquiv w).1 ++ [a]) tail
  have hi := (isPrefix_iff_dfs_in_fringe hq (getElem?_vertices_dfsEquiv τ i) hfringe).mp hpre
  have hend := fringe_end_le_succ_of_not_prefix i j hjsucc hq hfringe hpre hnot
  have hnext : τ.vertices[w.1 + childStart ts (a + 1)]? =
      some ((τ.dfsEquiv w).1 ++ [a + 1]) := getElem_vertices_at_child w hs ha
  rw [childStart_succ ts a ha0] at hnext
  have hjlookup := getElem?_vertices_dfsEquiv τ j
  have hjeq : j.1 = k + ts[a].size := by
    dsimp only [k]
    rw [Nat.add_assoc]
    omega
  rw [hjeq] at hjlookup
  apply Option.some.inj
  exact hjlookup.symm.trans (by simpa only [k, Nat.add_assoc] using hnext)

private theorem dfs_succ_eq_firstChild (τ : PlaneTree) (i j : Fin τ.size)
    (hjsucc : j.1 = i.1 + 1) {t : PlaneTree} {ts : List PlaneTree}
    (hs : τ.fringe? (τ.dfsEquiv i).1 = some (PlaneTree.node (t :: ts))) :
    (τ.dfsEquiv j).1 = (τ.dfsEquiv i).1 ++ [0] := by
  have hchild := getElem_vertices_at_child i hs (a := 0) (by simp)
  simp only [childStart, List.take_zero, PlaneForest.size, List.map_nil, List.sum_nil,
    Nat.add_zero] at hchild
  have hjlookup := getElem?_vertices_dfsEquiv τ j
  rw [hjsucc] at hjlookup
  exact Option.some.inj (hjlookup.symm.trans hchild)

private theorem lastChild_of_succ (τ : PlaneTree) (i j w : Fin τ.size)
    (hjsucc : j.1 = i.1 + 1) {a : ℕ} {tail : List ℕ}
    (hui : (τ.dfsEquiv i).1 = (τ.dfsEquiv w).1 ++ a :: tail)
    (hnot : ¬ (τ.dfsEquiv w).1 <+: (τ.dfsEquiv j).1) :
    a + 1 = childCount τ (τ.dfsEquiv w).1 := by
  obtain ⟨root, hs⟩ := (τ.dfsEquiv w).2
  cases root with
  | node ts =>
    by_contra h
    have ha : a + 1 < ts.length := by
      by_contra ha
      apply h
      simp only [childCount, hs, Option.map_some, Option.getD_some, PlaneTree.rootDegree_node]
      have ha0 : a < ts.length := by
        have hv : τ.IsVertex ((τ.dfsEquiv w).1 ++ [a]) := by
          apply IsVertex.prefix (t := τ) (u := (τ.dfsEquiv w).1 ++ [a]) (v := tail)
          simpa only [List.append_assoc, List.singleton_append, hui] using (τ.dfsEquiv i).2
        simpa [childCount, hs] using (isVertex_append_singleton_iff hs a).mp hv
      omega
    have hqa : ¬ (τ.dfsEquiv w).1 ++ [a] <+: (τ.dfsEquiv j).1 := by
      intro hp
      exact hnot ((List.prefix_append _ [a]).trans hp)
    have hnext := dfs_succ_eq_nextSibling τ i j hjsucc w hs ha hui hqa
    apply hnot
    rw [hnext]
    exact List.prefix_append _ _

private theorem dfs_succ_lca_middle (τ : PlaneTree) (i j m : Fin τ.size)
    (hjsucc : j.1 = i.1 + 1)
    (hm : (τ.dfsEquiv m).1 = lca (τ.dfsEquiv i).1 (τ.dfsEquiv j).1) (hmi : m ≠ i) :
    ∃ a s, (τ.dfsEquiv i).1 = (τ.dfsEquiv m).1 ++ a :: s ∧
      (τ.dfsEquiv j).1 = (τ.dfsEquiv m).1 ++ [a + 1] := by
  have hmipre : (τ.dfsEquiv m).1 <+: (τ.dfsEquiv i).1 := by
    rw [hm]
    exact lca_prefix_left _ _
  have hmjpre : (τ.dfsEquiv m).1 <+: (τ.dfsEquiv j).1 := by
    rw [hm]
    exact lca_prefix_right _ _
  have hmj : m ≠ j := by
    intro heq
    subst j
    obtain ⟨root, hs0⟩ := (τ.dfsEquiv m).2
    have hstart := (isPrefix_iff_dfs_in_fringe (getElem?_vertices_dfsEquiv τ m)
      (getElem?_vertices_dfsEquiv τ i) hs0).mp hmipre
    omega
  obtain ⟨tail, htail⟩ := hmipre
  cases tail with
  | nil =>
    exfalso
    apply hmi
    apply τ.dfsEquiv.injective
    exact Subtype.ext (by simpa using htail)
  | cons a s =>
    obtain ⟨tailj, htailj⟩ := hmjpre
    cases tailj with
    | nil =>
      exfalso
      apply hmj
      apply τ.dfsEquiv.injective
      exact Subtype.ext (by simpa using htailj)
    | cons b t =>
      have hui : (τ.dfsEquiv i).1 = (τ.dfsEquiv m).1 ++ a :: s := htail.symm
      have huj : (τ.dfsEquiv j).1 = (τ.dfsEquiv m).1 ++ b :: t := htailj.symm
      obtain ⟨root, hs⟩ := (τ.dfsEquiv m).2
      cases root with
      | node ts =>
        have ha0 : a < ts.length := by
          have hv : τ.IsVertex ((τ.dfsEquiv m).1 ++ [a]) := by
            apply IsVertex.prefix (t := τ) (u := (τ.dfsEquiv m).1 ++ [a]) (v := s)
            simpa only [List.append_assoc, List.singleton_append, hui] using (τ.dfsEquiv i).2
          simpa [childCount, hs] using (isVertex_append_singleton_iff hs a).mp hv
        have hab : a ≠ b := by
          intro heq
          subst b
          have hp : (τ.dfsEquiv m).1 ++ [a] <+:
              lca (τ.dfsEquiv i).1 (τ.dfsEquiv j).1 := by
            apply (prefix_lca_iff _ _ _).mpr
            constructor
            · rw [hui]
              simpa only [List.append_assoc, List.singleton_append] using
                List.prefix_append ((τ.dfsEquiv m).1 ++ [a]) s
            · rw [huj]
              simpa only [List.append_assoc, List.singleton_append] using
                List.prefix_append ((τ.dfsEquiv m).1 ++ [a]) t
          rw [← hm] at hp
          have hlen := hp.length_le
          simp at hlen
        have hqa : ¬ (τ.dfsEquiv m).1 ++ [a] <+: (τ.dfsEquiv j).1 := by
          intro hp
          have hp' : (τ.dfsEquiv m).1 ++ [a] <+: (τ.dfsEquiv m).1 ++ b :: t := by
            rw [← huj]
            exact hp
          have hshort : (τ.dfsEquiv m).1 ++ [a] <+: (τ.dfsEquiv m).1 ++ [b] := by
            apply (List.isPrefix_append_of_length (by simp)).mp
            simpa only [List.append_assoc, List.singleton_append] using hp'
          have heq := hshort.eq_of_length (by simp)
          have hentry := congrArg (fun x => x[(τ.dfsEquiv m).1.length]?) heq
          simp at hentry
          exact hab hentry
        have hanext : a + 1 < ts.length := by
          by_contra hn
          have hall : a + 1 = ts.length := by omega
          let k := m.1 + childStart ts a
          let u := (τ.dfsEquiv m).1 ++ [a]
          have hq : τ.vertices[k]? = some u := getElem_vertices_at_child m hs ha0
          have hfringe : τ.fringe? u = some ts[a] := by
            simp only [u, fringe?_append, hs, Option.bind_some]
            simp [ha0]
          have hpre : u <+: (τ.dfsEquiv i).1 := by
            rw [hui]
            simpa only [u, List.append_assoc, List.singleton_append] using
              List.prefix_append ((τ.dfsEquiv m).1 ++ [a]) s
          have hend := fringe_end_le_succ_of_not_prefix i j hjsucc hq hfringe hpre hqa
          have hcalc : k + ts[a].size = m.1 + (PlaneTree.node ts).size := by
            dsimp only [k]
            rw [Nat.add_assoc, ← childStart_succ ts a ha0, hall, childStart_length]
          rw [hcalc] at hend
          have hmjp : (τ.dfsEquiv m).1 <+: (τ.dfsEquiv j).1 := by
            rw [hm]
            exact lca_prefix_right _ _
          have hmjint := (isPrefix_iff_dfs_in_fringe (getElem?_vertices_dfsEquiv τ m)
            (getElem?_vertices_dfsEquiv τ j) hs).mp hmjp
          omega
        refine ⟨a, s, hui, ?_⟩
        exact dfs_succ_eq_nextSibling τ i j hjsucc m hs hanext hui hqa

private theorem loopPrime_first_adj_aux (τ : PlaneTree) {w : List ℕ}
    (h : τ.IsVertex (w ++ [0])) :
    (loopPrimeGraph τ).Adj ⟨⟨w, h.prefix⟩⟩ ⟨⟨w ++ [0], h⟩⟩ := by
  rw [loopPrimeGraph, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl (Or.inr (Or.inl rfl))⟩
  intro heq
  have heq' := congrArg (fun z : LoopPrimePoint τ => z.val.1) heq
  have hlen := congrArg List.length heq'
  simp at hlen

private theorem loopPrime_last_adj_aux (τ : PlaneTree) {w : List ℕ} {a : ℕ}
    (h : τ.IsVertex (w ++ [a])) (ha : a + 1 = childCount τ w) :
    (loopPrimeGraph τ).Adj ⟨⟨w, h.prefix⟩⟩ ⟨⟨w ++ [a], h⟩⟩ := by
  rw [loopPrimeGraph, SimpleGraph.fromRel_adj]
  have hk : 0 < childCount τ w := by rw [← ha]; exact Nat.zero_lt_succ a
  have hca : a = childCount τ w - 1 := by omega
  refine ⟨?_, Or.inl (Or.inr (Or.inr ⟨hk, by rw [← hca]⟩))⟩
  intro heq
  have heq' := congrArg (fun z : LoopPrimePoint τ => z.val.1) heq
  have hlen := congrArg List.length heq'
  simp at hlen

private theorem loopPrime_sibling_adj_aux (τ : PlaneTree) {w : List ℕ} {a : ℕ}
    (h0 : τ.IsVertex (w ++ [a])) (h1 : τ.IsVertex (w ++ [a + 1])) :
    (loopPrimeGraph τ).Adj ⟨⟨w ++ [a], h0⟩⟩ ⟨⟨w ++ [a + 1], h1⟩⟩ := by
  rw [loopPrimeGraph, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl (Or.inl ⟨w, a, rfl, rfl⟩)⟩
  intro heq
  have heq' := congrArg (fun z : LoopPrimePoint τ => z.val.1) heq
  simp at heq'

private theorem prefix_dropLast_of_lt_addr {u v : List ℕ} (h : u <+: v)
    (hlen : u.length < v.length) : u <+: v.dropLast := by
  have hv : v ≠ [] := by intro hv; simp [hv] at hlen
  rw [← List.dropLast_append_getLast hv] at h
  exact (List.isPrefix_append_of_length (by simp; omega)).mp h

private theorem dist_lastChain_le (τ : PlaneTree) (m u : List ℕ) (hu : τ.IsVertex u)
    (hm : τ.IsVertex m) (hmu : m <+: u)
    (hlast : ∀ w a s, u = w ++ a :: s → m <+: w → w ≠ u →
      a + 1 = childCount τ w) :
    (loopPrimeGraph τ).dist ⟨⟨u, hu⟩⟩ ⟨⟨m, hm⟩⟩ ≤ u.length - m.length := by
  induction u using List.reverseRecOn generalizing m with
  | nil =>
    have hm' : m = [] := List.prefix_nil.mp hmu
    subst m
    simp
  | append_singleton v a ih =>
    by_cases hmeq : m = v ++ [a]
    · subst m
      simp
    · have hlen : m.length < (v ++ [a]).length := by
        have hle := hmu.length_le
        have hne : m.length ≠ (v ++ [a]).length := by
          intro heq
          exact hmeq (hmu.eq_of_length heq)
        omega
      have hmw : m <+: v := by
        simpa using prefix_dropLast_of_lt_addr hmu hlen
      have hv : τ.IsVertex v := by
        apply IsVertex.prefix (t := τ) (u := v) (v := [a])
        simpa using hu
      have hrec := ih m hv hm hmw (fun w b s hdecomp hmw' _ => by
        apply hlast w b (s ++ [a])
        · calc
            v ++ [a] = (w ++ b :: s) ++ [a] := congrArg (· ++ [a]) hdecomp
            _ = w ++ b :: (s ++ [a]) := by simp only [List.append_assoc, List.cons_append]
        · exact hmw'
        · intro heq
          have hpre : w <+: v := by
            rw [hdecomp]
            exact List.prefix_append _ _
          have hwl := hpre.length_le
          rw [heq] at hwl
          simp at hwl)
      have hlast' : a + 1 = childCount τ v := by
        apply hlast v a [] rfl hmw
        simp
      have hadj : (loopPrimeGraph τ).Adj ⟨⟨v ++ [a], hu⟩⟩ ⟨⟨v, hv⟩⟩ :=
        (loopPrime_last_adj_aux τ hu hlast').symm
      have htri := (loopPrimeGraph_connected τ).dist_triangle
        (u := ⟨⟨v ++ [a], hu⟩⟩) (v := ⟨⟨v, hv⟩⟩) (w := ⟨⟨m, hm⟩⟩)
      have hdist : (loopPrimeGraph τ).dist ⟨⟨v ++ [a], hu⟩⟩ ⟨⟨v, hv⟩⟩ = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.mpr hadj
      rw [hdist] at htri
      have hmle := hmw.length_le
      simp only [List.length_append, List.length_singleton]
      omega

private theorem height_eq_dfs_length (τ : PlaneTree) (i : Fin τ.size) :
    τ.height i = (τ.dfsEquiv i).1.length := rfl

/-- Step bound: `d′(u_i, u_{i+1}) ≤ |u_i| - |u_{i+1}| + 2` (attained at a first-child step). -/
theorem dist_loopPrime_succ_le (τ : PlaneTree) (i : Fin τ.size) (hi : i.1 + 1 < τ.size) :
    ((loopPrimeGraph τ).dist ⟨τ.dfsEquiv i⟩ ⟨τ.dfsEquiv ⟨i.1 + 1, hi⟩⟩ : ℤ) ≤
      (τ.height i : ℤ) - τ.height ⟨i.1 + 1, hi⟩ + 2 := by
  let j : Fin τ.size := ⟨i.1 + 1, hi⟩
  let m : Fin τ.size := τ.dfsEquiv.symm
    ⟨lca (τ.dfsEquiv i).1 (τ.dfsEquiv j).1,
      isVertex_lca (τ.dfsEquiv i).2 (τ.dfsEquiv j).2⟩
  have hjsucc : j.1 = i.1 + 1 := rfl
  have hm : (τ.dfsEquiv m).1 = lca (τ.dfsEquiv i).1 (τ.dfsEquiv j).1 :=
    congrArg Subtype.val (τ.dfsEquiv.apply_symm_apply _)
  change ((loopPrimeGraph τ).dist ⟨τ.dfsEquiv i⟩ ⟨τ.dfsEquiv j⟩ : ℤ) ≤
    (τ.height i : ℤ) - τ.height j + 2
  by_cases hmi : m = i
  · rw [hmi] at hm
    have hprefix : (τ.dfsEquiv i).1 <+: (τ.dfsEquiv j).1 :=
      (lca_eq_left_iff _ _).mp hm.symm
    obtain ⟨root, hs⟩ := (τ.dfsEquiv i).2
    cases root with
    | node ts =>
      cases ts with
      | nil =>
        have htime := (isPrefix_iff_dfs_in_fringe (getElem?_vertices_dfsEquiv τ i)
          (getElem?_vertices_dfsEquiv τ j) hs).mp hprefix
        simp only [PlaneTree.size_node, List.map_nil, List.sum_nil, Nat.add_zero] at htime
        omega
      | cons t ts =>
        have huj := dfs_succ_eq_firstChild τ i j hjsucc hs
        have hchild : τ.IsVertex ((τ.dfsEquiv i).1 ++ [0]) := by
          rw [← huj]
          exact (τ.dfsEquiv j).2
        have hadj := loopPrime_first_adj_aux τ hchild
        have hpoint : (⟨⟨(τ.dfsEquiv i).1 ++ [0], hchild⟩⟩ : LoopPrimePoint τ) =
            ⟨τ.dfsEquiv j⟩ := by
          apply LoopPrimePoint.ext
          exact Subtype.ext huj.symm
        rw [hpoint] at hadj
        have hdist : (loopPrimeGraph τ).dist ⟨τ.dfsEquiv i⟩ ⟨τ.dfsEquiv j⟩ = 1 :=
          SimpleGraph.dist_eq_one_iff_adj.mpr (by
            convert hadj using 1
            apply LoopPrimePoint.ext
            rfl)
        rw [height_eq_dfs_length, height_eq_dfs_length, hdist, huj]
        simp
  · obtain ⟨a, s, hui, huj⟩ := dfs_succ_lca_middle τ i j m hjsucc hm hmi
    let q := (τ.dfsEquiv m).1 ++ [a]
    have hqpre : q <+: (τ.dfsEquiv i).1 := by
      rw [hui]
      simpa only [q, List.append_assoc, List.singleton_append] using
        List.prefix_append ((τ.dfsEquiv m).1 ++ [a]) s
    have hq : τ.IsVertex q := by
      obtain ⟨t, ht⟩ := hqpre
      have hivert := (τ.dfsEquiv i).2
      rw [← ht] at hivert
      exact hivert.prefix
    have hclimb : (loopPrimeGraph τ).dist ⟨τ.dfsEquiv i⟩ ⟨⟨q, hq⟩⟩ ≤
        (τ.dfsEquiv i).1.length - q.length := by
      apply dist_lastChain_le τ q (τ.dfsEquiv i).1 (τ.dfsEquiv i).2 hq hqpre
      intro w b t hdecomp hqw _
      have hw : τ.IsVertex w := by
        apply IsVertex.prefix (t := τ) (u := w) (v := b :: t)
        rw [← hdecomp]
        exact (τ.dfsEquiv i).2
      let l : Fin τ.size := τ.dfsEquiv.symm ⟨w, hw⟩
      have hlval : (τ.dfsEquiv l).1 = w := congrArg Subtype.val (τ.dfsEquiv.apply_symm_apply _)
      rw [← hlval]
      apply lastChild_of_succ τ i j l hjsucc
      · rw [hlval]
        exact hdecomp
      · intro hwj
        have hwca : w <+: (τ.dfsEquiv m).1 := by
          rw [hm]
          apply (prefix_lca_iff _ _ _).mpr
          constructor
          · rw [hdecomp]
            exact List.prefix_append _ _
          · simpa only [hlval] using hwj
        have hmq : (τ.dfsEquiv m).1 <+: q := List.prefix_append _ _
        have hmw : (τ.dfsEquiv m).1 <+: w := hmq.trans hqw
        have haddr : (τ.dfsEquiv m).1 = w :=
          hmw.eq_of_length (hmw.length_le.antisymm hwca.length_le)
        have hqu : q <+: (τ.dfsEquiv m).1 := by
          rw [haddr]
          exact hqw
        have hlen := hqu.length_le
        simp only [q, List.length_append, List.length_singleton] at hlen
        omega
    have hqnext : τ.IsVertex ((τ.dfsEquiv m).1 ++ [a + 1]) := by
      rw [← huj]
      exact (τ.dfsEquiv j).2
    have hadj : (loopPrimeGraph τ).Adj ⟨⟨q, hq⟩⟩ ⟨τ.dfsEquiv j⟩ := by
      have hsib := loopPrime_sibling_adj_aux τ hq hqnext
      have hpoint : (⟨⟨(τ.dfsEquiv m).1 ++ [a + 1], hqnext⟩⟩ : LoopPrimePoint τ) =
          ⟨τ.dfsEquiv j⟩ := by
        apply LoopPrimePoint.ext
        exact Subtype.ext huj.symm
      rw [hpoint] at hsib
      exact hsib
    have hdist : (loopPrimeGraph τ).dist ⟨⟨q, hq⟩⟩ ⟨τ.dfsEquiv j⟩ = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    have htri := (loopPrimeGraph_connected τ).dist_triangle
      (u := ⟨τ.dfsEquiv i⟩) (v := ⟨⟨q, hq⟩⟩) (w := ⟨τ.dfsEquiv j⟩)
    rw [hdist] at htri
    have hlen : q.length = (τ.dfsEquiv j).1.length := by
      simp only [q, huj, List.length_append, List.length_singleton]
    have hle : (τ.dfsEquiv j).1.length ≤ (τ.dfsEquiv i).1.length := by
      rw [← hlen]
      exact hqpre.length_le
    have hnat : (loopPrimeGraph τ).dist ⟨τ.dfsEquiv i⟩ ⟨τ.dfsEquiv j⟩ ≤
        (τ.dfsEquiv i).1.length - (τ.dfsEquiv j).1.length + 2 := by
      rw [← hlen]
      omega
    rw [height_eq_dfs_length, height_eq_dfs_length]
    calc
      ((loopPrimeGraph τ).dist ⟨τ.dfsEquiv i⟩ ⟨τ.dfsEquiv j⟩ : ℤ) ≤
          (((τ.dfsEquiv i).1.length - (τ.dfsEquiv j).1.length + 2 : ℕ) : ℤ) := by
        exact_mod_cast hnat
      _ = ((τ.dfsEquiv i).1.length : ℤ) - (τ.dfsEquiv j).1.length + 2 := by
        rw [Nat.cast_add, Nat.cast_sub hle]
        norm_num

private theorem cycleDist_zero_le (k x : ℕ) : cycleDist (k + 1) 0 x ≤ x := by
  simp only [cycleDist, Nat.dist_zero_left]
  exact min_le_left _ _

private theorem coord_nonneg_of_strict (τ : PlaneTree) (i j : Fin τ.size)
    (hij : (τ.dfsEquiv i).1 <+: (τ.dfsEquiv j).1) (hne : i ≠ j) :
    0 ≤ lukasiewiczCoord τ i j := by
  rw [lukasiewiczCoord_eq_ancestorCoord τ i j hij hne]
  positivity

private theorem sum_strict_between_eq (τ : PlaneTree) (i j : Fin τ.size)
    (hij : (τ.dfsEquiv i).1 <+: (τ.dfsEquiv j).1) :
    (∑ l : Fin τ.size with (τ.dfsEquiv i).1 <+: (τ.dfsEquiv l).1 ∧ l ≠ i ∧
        (τ.dfsEquiv l).1 <+: (τ.dfsEquiv j).1 ∧ l ≠ j, lukasiewiczCoord τ l j) =
      ((τ.height j : ℤ) - τ.height i + τ.lukasiewicz j - τ.lukasiewicz i) -
        lukasiewiczCoord τ i j := by
  by_cases hne : i = j
  · subst j
    have hz : (∑ l : Fin τ.size with (τ.dfsEquiv i).1 <+: (τ.dfsEquiv l).1 ∧ l ≠ i ∧
        (τ.dfsEquiv l).1 <+: (τ.dfsEquiv i).1 ∧ l ≠ i, lukasiewiczCoord τ l i) = 0 := by
      apply Finset.sum_eq_zero
      intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      exact (hl.2.1 (index_eq_of_prefix_of_prefix hl.2.2.1 hl.1)).elim
    rw [hz]
    simp [lukasiewiczCoord]
  let S := Finset.univ.filter (fun l : Fin τ.size =>
    (τ.dfsEquiv i).1 <+: (τ.dfsEquiv l).1 ∧ l ≠ i ∧
      (τ.dfsEquiv l).1 <+: (τ.dfsEquiv j).1 ∧ l ≠ j)
  let T := Finset.univ.filter (fun l : Fin τ.size =>
    (τ.dfsEquiv i).1 <+: (τ.dfsEquiv l).1 ∧
      (τ.dfsEquiv l).1 <+: (τ.dfsEquiv j).1 ∧ l ≠ j)
  have hiS : i ∉ S := by simp [S]
  have hT : T = insert i S := by
    ext l
    simp only [T, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨hil, hlj, hne⟩
      by_cases hli : l = i
      · exact Or.inl hli
      · exact Or.inr ⟨hil, hli, hlj, hne⟩
    · rintro (hli | ⟨hil, hli, hlj, hne'⟩)
      · subst l
        exact ⟨List.prefix_rfl, hij, hne⟩
      · exact ⟨hil, hlj, hne'⟩
  have hsum := sum_lukasiewiczCoord_of_prefix τ i j hij
  change (∑ l ∈ S, lukasiewiczCoord τ l j) = _
  change (∑ l ∈ T, lukasiewiczCoord τ l j) = _ at hsum
  rw [hT, Finset.sum_insert hiS] at hsum
  linarith

private theorem arm_cycleDist_sum_le (τ : PlaneTree) (i j : Fin τ.size)
    (hij : (τ.dfsEquiv i).1 <+: (τ.dfsEquiv j).1) :
    ((∑ l : Fin τ.size with (τ.dfsEquiv i).1 <+: (τ.dfsEquiv l).1 ∧ l ≠ i ∧
        (τ.dfsEquiv l).1 <+: (τ.dfsEquiv j).1 ∧ l ≠ j,
        cycleDist (childCount τ (τ.dfsEquiv l).1 + 1) 0
          (lukasiewiczCoord τ l j).toNat : ℕ) : ℤ) ≤
      ((τ.height j : ℤ) - τ.height i + τ.lukasiewicz j - τ.lukasiewicz i) -
        lukasiewiczCoord τ i j := by
  rw [← sum_strict_between_eq τ i j hij]
  rw [Nat.cast_sum]
  apply Finset.sum_le_sum
  intro l hl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
  have hc := cycleDist_zero_le (childCount τ (τ.dfsEquiv l).1) (lukasiewiczCoord τ l j).toNat
  have hcast : ((lukasiewiczCoord τ l j).toNat : ℤ) = lukasiewiczCoord τ l j :=
    Int.toNat_of_nonneg (coord_nonneg_of_strict τ l j hl.2.2.1 hl.2.2.2)
  calc
    (cycleDist (childCount τ (τ.dfsEquiv l).1 + 1) 0 (lukasiewiczCoord τ l j).toNat : ℤ) ≤
        ((lukasiewiczCoord τ l j).toNat : ℤ) := by exact_mod_cast hc
    _ = lukasiewiczCoord τ l j := hcast

/-- Upper bound along an ancestral line: for `u_i ≼ u_j`,
`d′(u_i, u_j) ≤ |u_j| - |u_i| + W_j - W_i`. -/
theorem dist_loopPrime_le_of_prefix (τ : PlaneTree) (i j : Fin τ.size)
    (hij : (τ.dfsEquiv i).1 <+: (τ.dfsEquiv j).1) :
    ((loopPrimeGraph τ).dist ⟨τ.dfsEquiv i⟩ ⟨τ.dfsEquiv j⟩ : ℤ) ≤
      (τ.height j : ℤ) - τ.height i + τ.lukasiewicz j - τ.lukasiewicz i := by
  rw [dist_loopPrime_eq_of_prefix τ i j hij]
  rw [← sum_lukasiewiczCoord_of_prefix τ i j hij]
  rw [Nat.cast_sum]
  apply Finset.sum_le_sum
  intro l hl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
  have hc := cycleDist_zero_le (childCount τ (τ.dfsEquiv l).1) (lukasiewiczCoord τ l j).toNat
  have hcast : ((lukasiewiczCoord τ l j).toNat : ℤ) = lukasiewiczCoord τ l j :=
    Int.toNat_of_nonneg (coord_nonneg_of_strict τ l j hl.2.1 hl.2.2)
  calc
    (cycleDist (childCount τ (τ.dfsEquiv l).1 + 1) 0 (lukasiewiczCoord τ l j).toNat : ℤ) ≤
        ((lukasiewiczCoord τ l j).toNat : ℤ) := by exact_mod_cast hc
    _ = lukasiewiczCoord τ l j := hcast

/-- Upper bound through the most recent common ancestor `u_m` (the discrete analogue of
[CurienKortchemski2014] (eq:ut)). -/
theorem dist_loopPrime_le_lca (τ : PlaneTree) (i j m : Fin τ.size)
    (hm : (τ.dfsEquiv m).1 = lca (τ.dfsEquiv i).1 (τ.dfsEquiv j).1) :
    ((loopPrimeGraph τ).dist ⟨τ.dfsEquiv i⟩ ⟨τ.dfsEquiv j⟩ : ℤ) ≤
      (cycleDist (childCount τ (τ.dfsEquiv m).1 + 1)
          (lukasiewiczCoord τ m i).toNat (lukasiewiczCoord τ m j).toNat : ℤ) +
        ((τ.height i : ℤ) + τ.lukasiewicz i - τ.height m - τ.lukasiewicz m -
          lukasiewiczCoord τ m i) +
        ((τ.height j : ℤ) + τ.lukasiewicz j - τ.height m - τ.lukasiewicz m -
          lukasiewiczCoord τ m j) := by
  have hmi : (τ.dfsEquiv m).1 <+: (τ.dfsEquiv i).1 := by rw [hm]; exact lca_prefix_left _ _
  have hmj : (τ.dfsEquiv m).1 <+: (τ.dfsEquiv j).1 := by rw [hm]; exact lca_prefix_right _ _
  rw [dist_loopPrime_eq_lca τ i j m hm]
  have hi := arm_cycleDist_sum_le τ m i hmi
  have hj := arm_cycleDist_sum_le τ m j hmj
  rw [Nat.cast_add, Nat.cast_add]
  calc
    (cycleDist (childCount τ (τ.dfsEquiv m).1 + 1)
          (lukasiewiczCoord τ m i).toNat (lukasiewiczCoord τ m j).toNat : ℤ) +
        ((∑ l : Fin τ.size with (τ.dfsEquiv m).1 <+: (τ.dfsEquiv l).1 ∧ l ≠ m ∧
            (τ.dfsEquiv l).1 <+: (τ.dfsEquiv i).1 ∧ l ≠ i,
          cycleDist (childCount τ (τ.dfsEquiv l).1 + 1) 0
            (lukasiewiczCoord τ l i).toNat : ℕ) : ℤ) +
        ((∑ l : Fin τ.size with (τ.dfsEquiv m).1 <+: (τ.dfsEquiv l).1 ∧ l ≠ m ∧
            (τ.dfsEquiv l).1 <+: (τ.dfsEquiv j).1 ∧ l ≠ j,
          cycleDist (childCount τ (τ.dfsEquiv l).1 + 1) 0
          (lukasiewiczCoord τ l j).toNat : ℕ) : ℤ) ≤
      (cycleDist (childCount τ (τ.dfsEquiv m).1 + 1)
          (lukasiewiczCoord τ m i).toNat (lukasiewiczCoord τ m j).toNat : ℤ) +
        (((τ.height i : ℤ) - τ.height m + τ.lukasiewicz i - τ.lukasiewicz m) -
          lukasiewiczCoord τ m i) +
        (((τ.height j : ℤ) - τ.height m + τ.lukasiewicz j - τ.lukasiewicz m) -
          lukasiewiczCoord τ m j) := add_le_add (add_le_add_right hi _) hj
    _ = _ := by ring

end BGW.Looptrees
