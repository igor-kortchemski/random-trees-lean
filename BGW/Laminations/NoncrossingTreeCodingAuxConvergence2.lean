/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Laminations.NoncrossingTreeCodingAux
import Mathlib.Order.Interval.Finset.Nat

/-!
# Walk windows for noncrossing-tree chord approximation

A finite walk barrier separates ancestor clocks into two bands. For a continuous
limit, low–high–low windows provide the barrier and select the ancestor interval.
-/

open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open BGW BGW.Skorokhod BGW.Combinatorics.NonCrossingTree

namespace BGW.Laminations

noncomputable section

private theorem dfsAddress_lookup {n : ℕ} (D : DecoratedPlaneTree n) (i : Fin n) :
    D.1.1.vertices[i.1]? = some (vertexAddress D i) := by
  have hi : i.1 < D.1.1.vertices.length := by
    simpa only [PlaneTree.length_vertices, D.1.2] using i.isLt
  rw [List.getElem?_eq_getElem hi, vertexAddress, List.getD_eq_getElem _ _ hi]

private theorem dfsAddress_injective {n : ℕ} (D : DecoratedPlaneTree n) :
    Function.Injective (vertexAddress D) := by
  intro i j hij
  apply Fin.ext
  exact (PlaneTree.nodup_vertices D.1.1).eq_of_getElem?_eq
    (List.getElem?_eq_some_iff.mp (dfsAddress_lookup D i)).1
    ((dfsAddress_lookup D i).trans ((congrArg some hij).trans (dfsAddress_lookup D j).symm))

private theorem dfsAddress_parent {n : ℕ} (D : DecoratedPlaneTree n)
    (i : {i : Fin n // i.1 ≠ 0}) :
    vertexAddress D (parentIndex D i) = (vertexAddress D i.1).dropLast := by
  have hi := (PlaneTree.mem_vertices_iff D.1.1 _).mp
    (List.mem_of_getElem? (dfsAddress_lookup D i.1))
  obtain ⟨suffix, hsuffix⟩ := List.dropLast_prefix (vertexAddress D i.1)
  have hparent : D.1.1.IsVertex (vertexAddress D i.1).dropLast := by
    apply PlaneTree.IsVertex.prefix (v := suffix)
    rwa [hsuffix]
  have hmem := (PlaneTree.mem_vertices_iff D.1.1 _).mpr hparent
  have hlookup := dfsAddress_lookup D (parentIndex D i)
  rw [parentIndex_val, List.getElem?_idxOf hmem] at hlookup
  exact (Option.some.inj hlookup).symm

private theorem dfsAddress_root {n : ℕ} (hn : 0 < n) (D : DecoratedPlaneTree n) :
    vertexAddress D (⟨0, hn⟩ : Fin n) = [] := by
  rcases D with ⟨⟨t, hn'⟩, labels⟩
  cases t with
  | node ts => simp [vertexAddress, PlaneTree.vertices_node]

/-- A predicate preserved across parent edges in an ancestor interval is constant on that
interval. -/
private theorem ancestor_predicate_iff {n : ℕ} (D : DecoratedPlaneTree n)
    (p x : Fin n) (P : Fin n → Prop)
    (hstep : ∀ j : {j : Fin n // j.1 ≠ 0},
      vertexAddress D p <+: vertexAddress D (parentIndex D j) →
      vertexAddress D j.1 <+: vertexAddress D x →
      (P (parentIndex D j) ↔ P j.1)) :
    ∀ i : Fin n, vertexAddress D p <+: vertexAddress D i →
      vertexAddress D i <+: vertexAddress D x → (P p ↔ P i) := by
  suffices h : ∀ m (i : Fin n), (vertexAddress D i).length = m →
      vertexAddress D p <+: vertexAddress D i →
      vertexAddress D i <+: vertexAddress D x → (P p ↔ P i) by
    exact fun i => h _ i rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro i hlen hpi hix
    by_cases hip : i = p
    · simp [hip]
    have hne : vertexAddress D p ≠ vertexAddress D i :=
      fun he => hip ((dfsAddress_injective D he).symm)
    obtain ⟨suffix, hsuffix⟩ := hpi
    cases suffix with
    | nil => exact (hne (by simpa using hsuffix)).elim
    | cons a suffix =>
      have hnonempty : vertexAddress D i ≠ [] := by
        rw [← hsuffix]
        simp
      have hi0 : i.1 ≠ 0 := by
        intro hi0
        exact hnonempty ((congrArg (vertexAddress D)
          (Fin.ext hi0 : i = ⟨0, Nat.zero_lt_of_lt i.isLt⟩)).trans
          (dfsAddress_root _ D))
      let j : {j : Fin n // j.1 ≠ 0} := ⟨i, hi0⟩
      have hj : vertexAddress D (parentIndex D j) =
          (vertexAddress D i).dropLast := dfsAddress_parent D j
      have hpj : vertexAddress D p <+: vertexAddress D (parentIndex D j) := by
        rw [hj, ← hsuffix, List.dropLast_append_cons]
        exact List.prefix_append _ _
      have hjx : vertexAddress D (parentIndex D j) <+: vertexAddress D x := by
        rw [hj]
        exact (List.dropLast_prefix _).trans hix
      have hjlen : (vertexAddress D (parentIndex D j)).length < m := by
        rw [hj, List.length_dropLast, ← hlen]
        have : 0 < (vertexAddress D i).length := List.length_pos_iff.mpr hnonempty
        omega
      exact (ih _ hjlen _ rfl hpj hjx).trans (hstep j hpj hix)

/-- The end of the left subtrees lies in the closed time window of the fringe. -/
private theorem cornerHit_le_fringeEnd {n : ℕ} (D : DecoratedPlaneTree n)
    (i : Fin n) {t : PlaneTree} (ht : D.1.1.fringe? (vertexAddress D i) = some t) :
    i.1 + 1 + leftSubtreeSize D i ≤ i.1 + t.size := by
  have hs : ((t.children.take (D.2.1 i)).map PlaneTree.size).sum ≤
      (t.children.map PlaneTree.size).sum := by
    conv_rhs => rw [← List.take_append_drop (D.2.1 i) t.children]
    simp only [List.map_append, List.sum_append]
    omega
  have htSize : t.size = 1 + (t.children.map PlaneTree.size).sum := by
    cases t
    simp
  simp only [leftSubtreeSize, ht, Option.getD_some]
  omega

/-- If a walk barrier separates the possible left-corner hits along the two ancestor chains,
some parent edge joins the two bands. The prefix-sum bound is needed only on these chains. -/
private theorem exists_edge_across_clock_gap {n : ℕ} (hn : 0 < n)
    (D : DecoratedPlaneTree n) (p x y : Fin n) {t : PlaneTree}
    (ht : D.1.1.fringe? (vertexAddress D p) = some t)
    (hpx : vertexAddress D p <+: vertexAddress D x)
    (hpy : vertexAddress D p <+: vertexAddress D y)
    (l r : ℕ) (hlr : l < r)
    (hx : x.1 + 1 + leftSubtreeSize D x ≤ l)
    (hy : r ≤ y.1 + 1 + leftSubtreeSize D y)
    (H : ℤ)
    (hbarrier : ∀ j, l < j → j < r → H < D.1.1.lukasiewicz j)
    (hpost : ∀ i : Fin n, vertexAddress D p <+: vertexAddress D i →
      (vertexAddress D i <+: vertexAddress D x ∨ vertexAddress D i <+: vertexAddress D y) →
      D.1.1.lukasiewicz (i.1 + 1) ≤ H) :
    ∃ a b : Fin n, s(a, b) ∈ (leftCornerInverse hn D).edges ∧
      p.1 - D.1.1.treeHeight ≤ a.1 ∧ a.1 ≤ l ∧
      r - 1 - D.1.1.treeHeight ≤ b.1 ∧ b.1 < p.1 + t.size := by
  let hit (i : Fin n) := i.1 + 1 + leftSubtreeSize D i
  let P (i : Fin n) := hit i ≤ l
  have hhit (i : Fin n) (hpi : vertexAddress D p <+: vertexAddress D i)
      (hi : vertexAddress D i <+: vertexAddress D x ∨ vertexAddress D i <+: vertexAddress D y) :
      hit i ≤ l ∨ r ≤ hit i := by
    by_contra! h
    have hw := hbarrier (hit i) h.1 h.2
    have hval : D.1.1.lukasiewicz (hit i) =
        D.1.1.lukasiewicz (i.1 + 1) - (D.2.1 i : ℤ) :=
      (isLeast_leftCornerHit D i).1.2
    have hle := hpost i hpi hi
    have hnonneg : 0 ≤ (D.2.1 i : ℤ) := Int.natCast_nonneg _
    omega
  have hbounds (i : Fin n) (hi : vertexAddress D p <+: vertexAddress D i) :
      p.1 - D.1.1.treeHeight ≤ (vertexClock hn D i).1 ∧
        (vertexClock hn D i).1 < p.1 + t.size := by
    have hpi := (PlaneTree.isPrefix_iff_dfs_in_fringe
      (dfsAddress_lookup D p) (dfsAddress_lookup D i) ht).mp hi
    obtain ⟨si, hsi⟩ := (PlaneTree.mem_vertices_iff D.1.1 _).mp
      (List.mem_of_getElem? (dfsAddress_lookup D i))
    have hcut : i.1 + si.size ≤ p.1 + t.size := by
      by_contra! h
      have hlo := PlaneTree.lukasiewicz_ge_at_fringe
        (dfsAddress_lookup D i) hsi (k := p.1 + t.size) (by omega) h
      have hroot := PlaneTree.lukasiewicz_fringe_end (dfsAddress_lookup D p) ht
      have hbase := PlaneTree.lukasiewicz_ge_at_fringe
        (dfsAddress_lookup D p) ht hpi.1 hpi.2
      omega
    have hc := vertexClock_mem_Icc_leftSubtreeSize hn D i
    have hend := cornerHit_le_fringeEnd D i hsi
    change _ ≤ (vertexClock hn D i).1 ∧ (vertexClock hn D i).1 ≤ _ at hc
    exact ⟨by omega, by omega⟩
  have hedge : ∃ j : {j : Fin n // j.1 ≠ 0},
      vertexAddress D p <+: vertexAddress D (parentIndex D j) ∧
      (vertexAddress D j.1 <+: vertexAddress D x ∨ vertexAddress D j.1 <+: vertexAddress D y) ∧
      ¬ (P (parentIndex D j) ↔ P j.1) := by
    by_contra! hall
    have hp : P p :=
      (ancestor_predicate_iff D p x P (fun j hp hx => hall j hp (Or.inl hx)) x
        hpx (List.prefix_refl _)).mpr hx
    exact (show ¬ P y by dsimp [P, hit]; omega)
      ((ancestor_predicate_iff D p y P (fun j hp hy => hall j hp (Or.inr hy)) y
        hpy (List.prefix_refl _)).mp hp)
  obtain ⟨j, hpj, hjxy, hdiff⟩ := hedge
  have hedge : s(vertexClock hn D j.1, vertexClock hn D (parentIndex D j)) ∈
      (leftCornerInverse hn D).edges :=
    Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  have hpar : vertexAddress D (parentIndex D j) <+: vertexAddress D j.1 := by
    rw [dfsAddress_parent D j]
    exact List.dropLast_prefix _
  have hchild := hpj.trans hpar
  have hparxy := hjxy.elim (fun h => Or.inl (hpar.trans h)) (fun h => Or.inr (hpar.trans h))
  have hcb := hbounds j.1 hchild
  have hpb := hbounds (parentIndex D j) hpj
  have hclock (i : Fin n) :
      hit i - 1 - D.1.1.treeHeight ≤ (vertexClock hn D i).1 ∧
        (vertexClock hn D i).1 < hit i := by
    have h := vertexClock_mem_Icc_leftSubtreeSize hn D i
    change _ ≤ (vertexClock hn D i).1 ∧ (vertexClock hn D i).1 ≤ _ at h
    dsimp only [hit]
    omega
  by_cases hc : P j.1
  · have hp : ¬ P (parentIndex D j) := fun h => hdiff (iff_of_true h hc)
    have hr := (hhit (parentIndex D j) hpj hparxy).resolve_left hp
    exact ⟨_, _, hedge, hcb.1, by
      have := (hclock j.1).2
      exact Nat.le_of_lt (this.trans_le hc), (Nat.sub_le_sub_right
        (Nat.sub_le_sub_right hr 1) _).trans (hclock _).1, hpb.2⟩
  · have hp : P (parentIndex D j) := by
      by_contra h
      exact hdiff (iff_of_false h hc)
    have hr := (hhit j.1 hchild hjxy).resolve_left hc
    rw [Sym2.eq_swap] at hedge
    exact ⟨_, _, hedge, hpb.1, by
      have := (hclock (parentIndex D j)).2
      exact Nat.le_of_lt (this.trans_le hp), (Nat.sub_le_sub_right
        (Nat.sub_le_sub_right hr 1) _).trans (hclock _).1, hcb.2⟩

/-- A strict new record after a vertex's jump, above its pre-jump level, is a child
of that vertex. Any intermediate ancestor would contradict the strict record. -/
private theorem parentIndex_eq_of_strict_record {n : ℕ} (D : DecoratedPlaneTree n)
    (p j : Fin n) (hpj : p.1 < j.1)
    (hbase : D.1.1.lukasiewicz p.1 ≤ D.1.1.lukasiewicz j.1)
    (hrecord : ∀ k, p.1 < k → k < j.1 → D.1.1.lukasiewicz j.1 < D.1.1.lukasiewicz k) :
    parentIndex D ⟨j, by omega⟩ = p := by
  have hpref := (PlaneTree.isPrefix_iff_lukasiewicz_recordMin
    (dfsAddress_lookup D p) (dfsAddress_lookup D j) hpj.le).mpr (by
      intro k hpk hkj
      by_cases h₁ : k = p.1
      · rw [h₁]
      · by_cases h₂ : k = j.1
        · simpa only [h₂] using hbase
        · exact hbase.trans (hrecord k (by omega) (by omega)).le)
  let j' : {i : Fin n // i.1 ≠ 0} := ⟨j, by omega⟩
  let r := parentIndex D j'
  have hr : vertexAddress D r = (vertexAddress D j).dropLast := dfsAddress_parent D j'
  have hprefix : vertexAddress D r <+: vertexAddress D j := by
    rw [hr]
    exact List.dropLast_prefix _
  obtain ⟨tr, htr⟩ := (PlaneTree.mem_vertices_iff D.1.1 _).mp
    (List.mem_of_getElem? (dfsAddress_lookup D r))
  have hidx := (PlaneTree.isPrefix_iff_dfs_in_fringe
    (dfsAddress_lookup D r) (dfsAddress_lookup D j) htr).mp hprefix
  have hrj : r.1 < j.1 := by
    refine lt_of_le_of_ne hidx.1 fun heq => ?_
    have haddr : vertexAddress D r = vertexAddress D j := congrArg _ (Fin.ext heq)
    have hlen := congrArg List.length (haddr.symm.trans hr)
    rw [List.length_dropLast] at hlen
    have hne : vertexAddress D j ≠ [] := by
      intro h
      have hj0 := dfsAddress_injective D (h.trans (dfsAddress_root
        (Nat.zero_lt_of_lt j.isLt) D).symm)
      have hzero : j.1 = 0 := congrArg Fin.val hj0
      omega
    have := List.length_pos_iff.mpr hne
    omega
  obtain ⟨l, hl⟩ := hpref
  have hpr : vertexAddress D p <+: vertexAddress D r := by
    cases l with
    | nil =>
      have he : p = j := dfsAddress_injective D (by simpa using hl)
      exact (hpj.ne (congrArg Fin.val he)).elim
    | cons x l =>
      rw [hr, ← hl, List.dropLast_append_cons]
      exact List.prefix_append _ _
  obtain ⟨tp, htp⟩ := (PlaneTree.mem_vertices_iff D.1.1 _).mp
    (List.mem_of_getElem? (dfsAddress_lookup D p))
  have hle := ((PlaneTree.isPrefix_iff_dfs_in_fringe
    (dfsAddress_lookup D p) (dfsAddress_lookup D r) htp).mp hpr).1
  have hWr := PlaneTree.lukasiewicz_ge_at_fringe (dfsAddress_lookup D r) htr hidx.1 hidx.2
  by_contra hne
  exact not_lt_of_ge hWr (hrecord r.1 (lt_of_le_of_ne hle
    (fun h => hne (Fin.ext h.symm))) hrj)

/-- At the first drop to a level strictly below the immediate post-jump value, the
walk starts a child fringe. A subsequent drop below that level bounds the fringe size. -/
private theorem exists_child_fringe_of_walk_drop {n : ℕ} (D : DecoratedPlaneTree n)
    (p : Fin n) {a b c : ℕ} {H : ℤ}
    (ha : p.1 < a) (hab : a < b) (hbc : b < c) (hc : c ≤ n)
    (hpre : D.1.1.lukasiewicz p.1 ≤ H)
    (hhigh : ∀ i, p.1 < i → i ≤ a → H < D.1.1.lukasiewicz i)
    (hb : D.1.1.lukasiewicz b ≤ H) (hdrop : D.1.1.lukasiewicz c < H) :
    ∃ j : {i : Fin n // i.1 ≠ 0}, a < j.1.1 ∧ j.1.1 ≤ b ∧
      parentIndex D j = p ∧ j.1.1 + descendantCount D j.1 < c := by
  classical
  let W := D.1.1.lukasiewicz
  have hex : ∃ i, p.1 < i ∧ W i ≤ H := ⟨b, ha.trans hab, hb⟩
  let i := Nat.find hex
  have hi := Nat.find_spec hex
  have hia : a < i := by
    by_contra! h
    exact (not_lt_of_ge hi.2) (hhigh i hi.1 h)
  have hib : i ≤ b := Nat.find_min' hex ⟨ha.trans hab, hb⟩
  have hin : i < n := by omega
  let j : Fin n := ⟨i, hin⟩
  have hj0 : j.1 ≠ 0 := by dsimp [j]; omega
  have hprev : H < W (i - 1) := by
    by_contra! h
    exact Nat.find_min hex (show i - 1 < i by omega) ⟨by omega, h⟩
  have hi' : i - 1 < D.1.1.increments.length := by
    rw [PlaneTree.length_increments, D.1.2]
    omega
  have hstep : W i = W (i - 1) + D.1.1.increments[i - 1] := by
    have hx := List.sum_take_succ D.1.1.increments (i - 1) hi'
    rw [show i - 1 + 1 = i by omega] at hx
    exact hx
  have hw := PlaneTree.neg_one_le_increment D.1.1 (List.getElem_mem hi')
  have hiH : W i ≤ H := hi.2
  have hlevel : W i = H := by omega
  have hchain : parentIndex D ⟨j, hj0⟩ = p := by
    apply parentIndex_eq_of_strict_record D p j (by simpa only [j] using hi.1)
    · change W p.1 ≤ W i
      rwa [hlevel]
    · intro k hpk hkj
      change W i < W k
      rw [hlevel]
      by_contra! h
      exact Nat.find_min hex hkj ⟨hpk, h⟩
  obtain ⟨t, ht⟩ := (PlaneTree.mem_vertices_iff D.1.1 _).mp
    (List.mem_of_getElem? (dfsAddress_lookup D j))
  have hend : j.1 + t.size ≤ c := by
    by_contra! h
    have hstay := PlaneTree.lukasiewicz_ge_at_fringe (dfsAddress_lookup D j) ht
      (k := c) (by dsimp [j]; omega) h
    change W i ≤ W c at hstay
    rw [hlevel] at hstay
    exact (not_lt_of_ge hstay) hdrop
  have hsize := PlaneTree.size_pos t
  have hdesc : descendantCount D j = t.size - 1 := by simp only [descendantCount, ht,
    Option.getD_some]
  refine ⟨⟨j, hj0⟩, hia, hib, hchain, ?_⟩
  change j.1 + descendantCount D j < c
  rw [hdesc]
  omega

/-- A DFS window longer than the tree height contains a complete fringe. -/
private theorem exists_fringe_inside_window {n : ℕ} (D : DecoratedPlaneTree n)
    {a e : ℕ} (he : e < n) (hheight : D.1.1.treeHeight < e - a) :
    ∃ i : Fin n, a ≤ i.1 ∧ ∃ t, D.1.1.fringe? (vertexAddress D i) = some t ∧
      i.1 + t.size ≤ e := by
  classical
  by_contra! h
  have he' : e < D.1.1.size := by simpa only [D.1.2] using he
  let j : Fin D.1.1.size := ⟨e, he'⟩
  let W := D.1.1.lukasiewicz
  let S := (Finset.range e).filter (fun i => ∀ k, i ≤ k → k ≤ e → W i ≤ W k)
  have hsub : Finset.Ico a e ⊆ S := by
    intro i hi
    obtain ⟨hai, hie⟩ := Finset.mem_Ico.mp hi
    let v : Fin n := ⟨i, hie.trans he⟩
    obtain ⟨t, ht⟩ := (PlaneTree.mem_vertices_iff D.1.1 _).mp
      (List.mem_of_getElem? (dfsAddress_lookup D v))
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hie, ?_⟩
    exact (PlaneTree.lukasiewicz_recordMin_iff_before_fringe_end
      (dfsAddress_lookup D v) ht hie.le).mpr (h v hai t ht)
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Ico] at hc
  have hh : S.card = D.1.1.height j :=
    (PlaneTree.height_eq_card_recordMin D.1.1 j).symm
  rw [hh] at hc
  have hj : D.1.1.height j ≤ D.1.1.treeHeight :=
    Finset.le_sup (f := D.1.1.height) (Finset.mem_univ j)
  exact (not_lt_of_ge (hc.trans hj)) hheight

/-- A low level immediately before a walk window selects a common ancestor. A higher
barrier in the middle then forces a parent edge between the endpoint bands. -/
private theorem exists_edge_of_walk_window {n : ℕ} (hn : 0 < n)
    (D : DecoratedPlaneTree n) {a₀ a e l r y d : ℕ}
    (ha : a₀ < a) (hel : e ≤ l) (hlr : l < r) (hry : r ≤ y + 1)
    (hey : e < y) (hyd : y < d) (hd : d ≤ n)
    (hheight : D.1.1.treeHeight < e - a)
    (M H : ℤ)
    (hbefore : D.1.1.lukasiewicz a₀ < M)
    (hwindow : ∀ i, a ≤ i → i ≤ y → M ≤ D.1.1.lukasiewicz i)
    (hafter : ∀ i, a₀ ≤ i → i < a → M ≤ D.1.1.lukasiewicz (i + 1) →
      D.1.1.lukasiewicz d < D.1.1.lukasiewicz i)
    (hbarrier : ∀ i, l < i → i < r → H < D.1.1.lukasiewicz i)
    (hpost : ∀ i, a₀ ≤ i → i ≤ y →
      (D.1.1.lukasiewicz i ≤ D.1.1.lukasiewicz y ∨
        ∃ z, a ≤ z ∧ z < e ∧ D.1.1.lukasiewicz i ≤ D.1.1.lukasiewicz z) →
      D.1.1.lukasiewicz (i + 1) ≤ H) :
    ∃ u v : Fin n, s(u, v) ∈ (leftCornerInverse hn D).edges ∧
      a₀ - D.1.1.treeHeight ≤ u.1 ∧ u.1 ≤ l ∧
      r - 1 - D.1.1.treeHeight ≤ v.1 ∧ v.1 < d := by
  classical
  let W := D.1.1.lukasiewicz
  let S := (Finset.Ico a₀ a).filter (fun i => W i < M)
  have hS : S.Nonempty := ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, ha⟩,
    hbefore⟩⟩
  let p₀ := S.max' hS
  obtain ⟨hpInt, hpW⟩ := Finset.mem_filter.mp (Finset.max'_mem S hS)
  obtain ⟨hap, hpa⟩ := Finset.mem_Ico.mp hpInt
  change a₀ ≤ p₀ at hap
  change p₀ < a at hpa
  have hae : a < e := by omega
  have hmin : ∀ i, p₀ < i → i ≤ y → M ≤ W i := by
    intro i hpi hiy
    by_cases hia : a ≤ i
    · exact hwindow _ hia hiy
    · by_contra! hiW
      have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
        ⟨hap.trans hpi.le, lt_of_not_ge hia⟩, hiW⟩
      exact (not_le_of_gt hpi) (Finset.le_max' S i hiS)
  obtain ⟨x, hax, tx, htx, hxe⟩ :=
    exists_fringe_inside_window D (he := show e < n by omega) hheight
  have hxlt : x.1 < e := by have := PlaneTree.size_pos tx; omega
  let p : Fin n := ⟨p₀, by omega⟩
  let yf : Fin n := ⟨y, by omega⟩
  have hprefix (i : Fin n) (hai : a ≤ i.1) (hiy : i.1 ≤ y) :
      vertexAddress D p <+: vertexAddress D i := by
    apply (PlaneTree.isPrefix_iff_lukasiewicz_recordMin
      (dfsAddress_lookup D p) (dfsAddress_lookup D i) (by dsimp [p]; omega)).mpr
    intro k hpk hki
    change W p₀ ≤ W k
    by_cases h : k = p₀
    · rw [h]
    · exact hpW.le.trans (hmin k (by change p₀ ≤ k at hpk; omega) (hki.trans hiy))
  obtain ⟨t, ht⟩ := (PlaneTree.mem_vertices_iff D.1.1 _).mp
    (List.mem_of_getElem? (dfsAddress_lookup D p))
  have hend : p.1 + t.size ≤ d := by
    by_contra! h
    have hge := PlaneTree.lukasiewicz_ge_at_fringe
      (dfsAddress_lookup D p) ht (k := d) (by dsimp [p]; omega) h
    exact (not_lt_of_ge hge) (hafter p₀ hap hpa
      (hmin (p₀ + 1) (Nat.lt_succ_self _) (by omega)))
  have hhitₓ := (cornerHit_le_fringeEnd D x htx).trans (hxe.trans hel)
  have hhitᵧ : r ≤ yf.1 + 1 + leftSubtreeSize D yf := by dsimp [yf]; omega
  have hpy := hprefix yf (by dsimp [yf]; omega) le_rfl
  have hpx := hprefix x hax (hxlt.trans hey).le
  have hpost' (i : Fin n) (hpi : vertexAddress D p <+: vertexAddress D i)
      (hi : vertexAddress D i <+: vertexAddress D x ∨
        vertexAddress D i <+: vertexAddress D yf) : W (i.1 + 1) ≤ H := by
    have hroot := (PlaneTree.isPrefix_iff_dfs_in_fringe
      (dfsAddress_lookup D p) (dfsAddress_lookup D i) ht).mp hpi
    have hlow : a₀ ≤ i.1 := hap.trans hroot.1
    obtain ⟨ti, hti⟩ := (PlaneTree.mem_vertices_iff D.1.1 _).mp
      (List.mem_of_getElem? (dfsAddress_lookup D i))
    have record (z : Fin n) (hiz : vertexAddress D i <+: vertexAddress D z) :
        i.1 ≤ z.1 ∧ W i.1 ≤ W z.1 := by
      obtain ⟨hle, hlt⟩ := (PlaneTree.isPrefix_iff_dfs_in_fringe
        (dfsAddress_lookup D i) (dfsAddress_lookup D z) hti).mp hiz
      exact ⟨hle, PlaneTree.lukasiewicz_ge_at_fringe (dfsAddress_lookup D i) hti hle hlt⟩
    rcases hi with hix | hiy
    · obtain ⟨hle, hW⟩ := record x hix
      exact hpost _ hlow (hle.trans (hxlt.trans hey).le) (Or.inr ⟨_, hax, hxlt, hW⟩)
    · obtain ⟨hle, hW⟩ := record yf hiy
      exact hpost _ hlow hle (Or.inl hW)
  obtain ⟨u, v, huv, hu, hul, hrv, hv⟩ :=
    exists_edge_across_clock_gap hn D p x yf ht hpx hpy l r hlr hhitₓ hhitᵧ H hbarrier hpost'
  exact ⟨u, v, huv, (Nat.sub_le_sub_right hap _).trans hu, hul, hrv, hv.trans_le hend⟩

/-- Compact low–high–low windows can be refined at an intermediate level. The left
refinement has positive width, to accommodate a complete discrete fringe. -/
private theorem exists_buffered_continuous_windows (f : C(unitInterval, ℝ))
    {a b c d : unitInterval} (hab : a < b) (hbc : b ≤ c) (hcd : c < d)
    {m H : ℝ} (hmH : m < H)
    (ha : f a < m) (hd : f d < m) (hmid : ∀ u ∈ Icc b c, H < f u) :
    ∃ x e y : unitInterval, a < x ∧ x < e ∧ e < b ∧ c < y ∧ y < d ∧
      (∀ u ∈ Icc x y, m ≤ f u) ∧ (∀ u ∈ Icc x e, f u < H) ∧ f y = m := by
  have hb : m < f b := hmH.trans (hmid b ⟨le_rfl, hbc⟩)
  have hc : m < f c := hmH.trans (hmid c ⟨hbc, le_rfl⟩)
  let E := f ⁻¹' ({m} : Set ℝ)
  have hclosed : IsClosed E := isClosed_singleton.preimage f.continuous
  have hleft : (Icc a b ∩ E).Nonempty := by
    obtain ⟨t, ht, hf⟩ := intermediate_value_Icc hab.le f.continuous.continuousOn
      ⟨ha.le, hb.le⟩
    exact ⟨t, ht, hf⟩
  have hright : (Icc c d ∩ E).Nonempty := by
    obtain ⟨t, ht, hf⟩ := intermediate_value_Icc' hcd.le f.continuous.continuousOn
      ⟨hd.le, hc.le⟩
    exact ⟨t, ht, hf⟩
  obtain ⟨x, hx, hxmax⟩ := (isClosed_Icc.inter hclosed).isCompact.exists_isGreatest hleft
  obtain ⟨y, hy, hymin⟩ := (isClosed_Icc.inter hclosed).isCompact.exists_isLeast hright
  have hfx : f x = m := hx.2
  have hfy : f y = m := hy.2
  have hax : a < x := lt_of_le_of_ne hx.1.1 (fun h => ha.ne (congrArg f h |>.trans hfx))
  have hxb : x < b := lt_of_le_of_ne hx.1.2 (fun h => hb.ne ((congrArg f h).symm.trans hfx).symm)
  have hcy : c < y := lt_of_le_of_ne hy.1.1 (fun h => hc.ne (congrArg f h |>.trans hfy).symm)
  have hyd : y < d := lt_of_le_of_ne hy.1.2 (fun h => hd.ne ((congrArg f h).symm.trans hfy))
  have hlow (u : unitInterval) (hu : u ∈ Icc x y) : m ≤ f u := by
    by_contra! hlu
    by_cases hub : u ≤ b
    · obtain ⟨v, hv, hfv⟩ := intermediate_value_Icc hub f.continuous.continuousOn
        ⟨hlu.le, hb.le⟩
      have hvx : v ≤ x := hxmax ⟨⟨hax.le.trans (hu.1.trans hv.1), hv.2⟩, hfv⟩
      have hux : u = x := le_antisymm (hv.1.trans hvx) hu.1
      exact hlu.ne ((congrArg f hux).trans hfx)
    · by_cases huc : u ≤ c
      · exact lt_asymm (hmH.trans (hmid u ⟨le_of_not_ge hub, huc⟩)) hlu
      · obtain ⟨v, hv, hfv⟩ :=
          intermediate_value_Icc' (le_of_not_ge huc) f.continuous.continuousOn ⟨hlu.le, hc.le⟩
        have hyv : y ≤ v := hymin ⟨⟨hv.1, hv.2.trans (hu.2.trans hyd.le)⟩, hfv⟩
        have huy : u = y := le_antisymm hu.2 (hyv.trans hv.2)
        exact hlu.ne ((congrArg f huy).trans hfy)
  have hnhds : {u | f u < H} ∈ 𝓝 x :=
    f.continuous.continuousAt.preimage_mem_nhds (Iio_mem_nhds (hfx.symm ▸ hmH))
  obtain ⟨e', he', hinside⟩ := exists_Ico_subset_of_mem_nhds hnhds ⟨b, hxb⟩
  obtain ⟨e, hxe, he⟩ := exists_between (lt_min he' hxb)
  refine ⟨x, e, y, hax, hxe, he.trans_le (min_le_right _ _), hcy, hyd, hlow, ?_, hfy⟩
  intro u hu
  exact hinside ⟨hu.1, hu.2.trans_lt (he.trans_le (min_le_left _ _))⟩

private def treeGridIndex (n : ℕ) (u : unitInterval) : ℕ :=
  ⌊(n : ℝ) * (u : ℝ)⌋₊

private theorem treeGridIndex_mono (n : ℕ) : Monotone (treeGridIndex n) :=
  fun _ _ h => Nat.floor_mono (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))

private theorem treeGridIndex_le (n : ℕ) (u : unitInterval) : treeGridIndex n u ≤ n :=
  Nat.floor_le_of_le (by simpa using mul_le_mul_of_nonneg_left u.2.2 (Nat.cast_nonneg n))

private theorem treeGridIndex_div_bounds {n : ℕ} (hn : 0 < n) (u : unitInterval) :
    (treeGridIndex n u : ℝ) / n ≤ u ∧
      (u : ℝ) < (treeGridIndex n u : ℝ) / n + 1 / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · exact (div_le_iff₀ hnR).mpr (by
      rw [mul_comm]
      exact Nat.floor_le (mul_nonneg hnR.le u.2.1))
  · rw [← add_div]
    apply (lt_div_iff₀ hnR).mpr
    rw [mul_comm]
    exact Nat.lt_floor_add_one _

private theorem exists_time_of_treeGridIndex {n : ℕ} (hn : 0 < n)
    {u v : unitInterval} (huv : u ≤ v) {i : ℕ}
    (hu : treeGridIndex n u ≤ i) (hv : i ≤ treeGridIndex n v) :
    ∃ z ∈ Icc u v, treeGridIndex n z = i := by
  by_cases hi : i = treeGridIndex n u
  · exact ⟨u, ⟨le_rfl, huv⟩, hi.symm⟩
  have hin := hv.trans (treeGridIndex_le n v)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨prefixTime n i, ⟨?_, ?_⟩, floor_prefixTime_of_le hn hin⟩
  · change (u : ℝ) ≤ (prefixTime n i : ℝ)
    rw [coe_prefixTime_of_le hn hin]
    apply (le_div_iff₀ hnR).mpr
    rw [mul_comm]
    exact (Nat.lt_of_floor_lt (lt_of_le_of_ne hu (Ne.symm hi))).le
  · change (prefixTime n i : ℝ) ≤ (v : ℝ)
    rw [coe_prefixTime_of_le hn hin]
    apply (div_le_iff₀ hnR).mpr
    rw [mul_comm]
    exact (Nat.le_floor_iff (mul_nonneg hnR.le v.2.1)).mp hv

/-- A continuous low–high–low window produces a chord of the embedded tree. The two buffers
choose the ends of the ancestor chains, and the mesh estimate transfers the integer bounds
on the clocks to the unit interval. -/
private theorem approximates_continuous_walk_window (f : C(unitInterval, ℝ))
    {q : ℕ → ℕ} (hq : ∀ k, 0 < q k) (hqtop : Tendsto q atTop atTop)
    (θ : (k : ℕ) → NoncrossingTree (q k)) (B : ℕ → ℝ) (hB : ∀ k, 0 < B k)
    (hheight : Tendsto (fun k => ((shape (hq k) (θ k)).treeHeight : ℝ) / q k) atTop (𝓝 0))
    (hwalk : Tendsto (fun k => stepPath (shape (hq k) (θ k)).increments (B k)) atTop
      (𝓝 (ofContinuous (T := 1) f)))
    {s t a b c d : unitInterval} {L ε : ℝ} (hε : 0 < ε)
    (hab : a < b) (hbc : b ≤ c) (hcd : c < d)
    (hs : ∀ u ∈ Icc a b, dist s u < ε / 2) (ht : ∀ u ∈ Icc c d, dist t u < ε / 2)
    (ha : f a < L) (hd : f d < L) (hmid : ∀ u ∈ Icc b c, L < f u) :
    ∀ᶠ k in atTop, ∃ z ∈ noncrossingTreeChordRelation (θ k), dist (s, t) z < ε := by
  obtain ⟨v, hv, hvmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hbc) f.continuous.continuousOn
  let δ := min ((L - max (f a) (f d)) / 8) ((f v - L) / 10)
  have hδ : 0 < δ := lt_min (div_pos (sub_pos.mpr (max_lt ha hd)) (by norm_num))
    (div_pos (sub_pos.mpr (hmid v hv)) (by norm_num))
  have hδlow : δ ≤ (L - max (f a) (f d)) / 8 := min_le_left _ _
  have hδhigh : δ ≤ (f v - L) / 10 := min_le_right _ _
  obtain ⟨x, e, y, hax, hxe, heb, hcy, hyd, hlow, hleft, hfy⟩ :=
    exists_buffered_continuous_windows f hab hbc hcd
      (m := L + 2 * δ) (H := L + 3 * δ) (by linarith)
      (by linarith) (by linarith) (fun u hu => by
        have hvu : f v ≤ f u := hvmin hu
        linarith only [hδhigh, hδ, hvu])
  have he_y : e < y := (heb.trans_le hbc).trans hcy
  let w := fun k => stepPath (shape (hq k) (θ k)).increments (B k)
  have hclose : ∀ᶠ k in atTop, ∀ u : unitInterval, |w k u - f u| < δ := by
    filter_upwards [(tendsto_iSup_dist_of_tendsto_ofContinuous hwalk).eventually
      (Iio_mem_nhds hδ)] with k hk u
    rw [← Real.dist_eq]
    exact (le_ciSup (by
      simpa [w, ofContinuous] using
        bddAbove_comp_dist (T := 1) zero_le_one (w k) (ofContinuous (T := 1) f)
          (OrderIso.refl _)) u).trans_lt hk
  obtain ⟨η, hη, hηf⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) δ hδ
  have hqR : Tendsto (fun k => (q k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hqtop
  have hmesh : Tendsto (fun k => (1 : ℝ) / q k) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hqR
  let ρ := min (ε / 4) (min (((e : ℝ) - x) / 2)
    (min ((x : ℝ) - a) (min ((y : ℝ) - e) (min ((d : ℝ) - y) η))))
  have hρ : 0 < ρ := lt_min (by positivity) (lt_min
    (half_pos (sub_pos.mpr (show (x : ℝ) < e from hxe)))
    (lt_min (sub_pos.mpr (show (a : ℝ) < x from hax))
      (lt_min (sub_pos.mpr (show (e : ℝ) < y from he_y))
        (lt_min (sub_pos.mpr (show (y : ℝ) < d from hyd)) hη))))
  filter_upwards [hclose, hmesh.eventually (Iio_mem_nhds hρ),
    hheight.eventually (Iio_mem_nhds hρ)] with k hk hmeshk hh
  let n := q k
  let D := noncrossingTreeEquiv_decoratedPlaneTree (hq k) (θ k)
  let F := treeGridIndex n
  let W := D.1.1.lukasiewicz
  let R (i : ℕ) : ℝ := (W i : ℝ) / B k
  have hn : 0 < n := hq k
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hF := treeGridIndex_div_bounds hn
  have hmesh' : (1 : ℝ) / n < ρ := hmeshk
  have hheight' : (D.1.1.treeHeight : ℝ) / n < ρ := hh
  have hForder {u v : unitInterval} (h : (1 : ℝ) / n < (v : ℝ) - u) : F u < F v := by
    have hr : (F u : ℝ) / n < (F v : ℝ) / n := by
      linarith [(hF u).1, (hF v).2]
    exact_mod_cast (div_lt_div_iff_of_pos_right hnR).mp hr
  have hlen : D.1.1.increments.length = n := D.1.1.length_increments.trans D.1.2
  have hR (u : unitInterval) : |R (F u) - f u| < δ := by
    have h := hk u
    change |((D.1.1.increments.take
      ⌊(D.1.1.increments.length : ℝ) * (u : ℝ)⌋₊).sum : ℝ) / B k - f u| < δ at h
    rw [hlen] at h
    exact h
  have hjump (i : ℕ) (hi : i < n) : R (i + 1) - R i < 3 * δ := by
    let v₁ := prefixTime n i
    let v₂ := prefixTime n (i + 1)
    have hh₁ : w k v₁ = R i :=
      stepPath_prefixTime_of_le hn hi.le D.1.1.increments (B k) hlen
    have hh₂ : w k v₂ = R (i + 1) :=
      stepPath_prefixTime_of_le hn hi D.1.1.increments (B k) hlen
    have hdist : dist v₂ v₁ = 1 / (n : ℝ) := by
      rw [Subtype.dist_eq, Real.dist_eq, coe_prefixTime_of_le hn hi,
        coe_prefixTime_of_le hn hi.le, ← sub_div, Nat.cast_succ]
      have hs : (i : ℝ) + 1 - i = 1 := by ring
      rw [hs, abs_of_nonneg (by positivity)]
    have herr := hηf (show dist v₂ v₁ < η by
      rw [hdist]
      exact hmesh'.trans_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))))
    rw [Real.dist_eq] at herr
    have h₁ := abs_lt.mp (hk v₁)
    have h₂ := abs_lt.mp (hk v₂)
    rw [hh₁] at h₁
    rw [hh₂] at h₂
    linarith [(abs_lt.mp herr).2]
  have hρa : ρ ≤ (x : ℝ) - a :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρy : ρ ≤ (y : ℝ) - e :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  have hρd : ρ ≤ (d : ℝ) - y :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hA : F a < F x := hForder (hmesh'.trans_le hρa)
  have hEY : F e < F y := hForder (hmesh'.trans_le hρy)
  have hYD : F y < F d := hForder (hmesh'.trans_le hρd)
  have hH : D.1.1.treeHeight < F e - F x := by
    have hρe : ρ ≤ ((e : ℝ) - x) / 2 :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hval : (D.1.1.treeHeight : ℝ) / n + (F x : ℝ) / n < (F e : ℝ) / n := by
      linarith [(hF x).1, (hF e).2]
    rw [← add_div] at hval
    have hsize := (div_lt_div_iff_of_pos_right hnR).mp hval
    have hNat : D.1.1.treeHeight + F x < F e := by exact_mod_cast hsize
    omega
  let m : ℤ := ⌈L * B k⌉
  let H : ℤ := ⌊(L + 7 * δ) * B k⌋
  have hM (i : ℕ) : m ≤ W i ↔ L ≤ R i := by
    exact Int.ceil_le.trans (le_div_iff₀ (hB k)).symm
  have hbefore : W (F a) < m := Int.lt_ceil.mpr <| (div_lt_iff₀ (hB k)).mp (by
    have hRa : R (F a) < L := by
      linarith [(abs_lt.mp (hR a)).2, le_max_left (f a) (f d)]
    exact hRa)
  have hwindow (i : ℕ) (hi : F x ≤ i) (hiy : i ≤ F y) : m ≤ W i := by
    obtain ⟨u, hu, hEq⟩ := exists_time_of_treeGridIndex hn
      ((hxe.trans he_y).le) hi hiy
    rw [← hEq, hM]
    linarith [(abs_lt.mp (hR u)).1, hlow u hu]
  have hafter (i : ℕ) (_hia : F a ≤ i) (hix : i < F x) (hi : m ≤ W (i + 1)) :
      W (F d) < W i := by
    rw [hM] at hi
    have hd' : R (F d) < R i := by
      linarith [(abs_lt.mp (hR d)).2, le_max_right (f a) (f d),
        hjump i (hix.trans_le (treeGridIndex_le n x))]
    exact_mod_cast (div_lt_div_iff_of_pos_right (hB k)).mp hd'
  have hbarrier (i : ℕ) (hi : F b < i) (hi' : i < F c + 1) : H < W i := by
    have hic : i ≤ F c := Nat.lt_succ_iff.mp hi'
    obtain ⟨u, hu, hEq⟩ := exists_time_of_treeGridIndex hn hbc hi.le hic
    change F u = i at hEq
    have hw : L + 7 * δ < R i := by
      rw [← hEq]
      have hvu : f v ≤ f u := hvmin hu
      linarith only [(abs_lt.mp (hR u)).1, hvu, hδhigh, hδ]
    exact_mod_cast (Int.floor_le _).trans_lt ((lt_div_iff₀ (hB k)).mp hw)
  have hpost (i : ℕ) (_hia : F a ≤ i) (hiy : i ≤ F y)
      (hi : W i ≤ W (F y) ∨ ∃ j, F x ≤ j ∧ j < F e ∧ W i ≤ W j) :
      W (i + 1) ≤ H := by
    have hRlow : R i < L + 4 * δ := by
      rcases hi with hy | ⟨j, hj, hj', hij⟩
      · have hr : R i ≤ R (F y) :=
          (div_le_div_iff_of_pos_right (hB k)).2 (by exact_mod_cast hy)
        linarith [(abs_lt.mp (hR y)).2, hfy]
      · obtain ⟨u, hu, hEq⟩ := exists_time_of_treeGridIndex hn hxe.le hj hj'.le
        change F u = j at hEq
        have hr : R i ≤ R (F u) := by
          rw [hEq]
          exact (div_le_div_iff_of_pos_right (hB k)).2 (by exact_mod_cast hij)
        linarith [(abs_lt.mp (hR u)).2, hleft u hu]
    have hiy' := hYD.trans_le (treeGridIndex_le n d)
    apply Int.le_floor.mpr
    apply (div_le_iff₀ (hB k)).mp
    have hRpost : R (i + 1) ≤ L + 7 * δ := by
      linarith [hjump i (hiy.trans_lt hiy')]
    exact hRpost
  obtain ⟨u, v, huv, hu₁, hu₂, hv₁, hv₂⟩ :=
    exists_edge_of_walk_window hn D hA (treeGridIndex_mono n heb.le)
      ((treeGridIndex_mono n hbc).trans_lt (Nat.lt_succ_self _))
      (Nat.succ_le_succ (treeGridIndex_mono n hcy.le)) hEY hYD
      (treeGridIndex_le n d) hH m H hbefore hwindow hafter hbarrier hpost
  have huv' : s(u, v) ∈ (θ k).edges := by
    simpa only [D, leftCornerInverse_noncrossingTreeEquiv] using huv
  refine ⟨(clockTime u, clockTime v), ⟨u, v, huv', rfl⟩, ?_⟩
  have lower {z : unitInterval} {i : Fin n} (hi : F z - D.1.1.treeHeight ≤ i.1) :
      (z : ℝ) < (i.1 : ℝ) / n + 2 * ρ := by
    have hNat : F z ≤ i.1 + D.1.1.treeHeight := by omega
    have hle := (div_le_div_iff_of_pos_right hnR).2
      (show (F z : ℝ) ≤ (i.1 : ℝ) + D.1.1.treeHeight by exact_mod_cast hNat)
    rw [add_div] at hle
    linarith [(hF z).2]
  have upper {z : unitInterval} {i : Fin n} (hi : i.1 ≤ F z) : (i.1 : ℝ) / n ≤ z :=
    ((div_le_div_iff_of_pos_right hnR).2 (by exact_mod_cast hi)).trans (hF z).1
  have hρeps : ρ ≤ ε / 4 := min_le_left _ _
  have hv₁' : F c - D.1.1.treeHeight ≤ v.1 := by
    change F c + 1 - 1 - D.1.1.treeHeight ≤ v.1 at hv₁
    omega
  rw [Prod.dist_eq]
  apply max_lt
  · have ha' := hs a ⟨le_rfl, hab.le⟩
    have hb' := hs b ⟨hab.le, le_rfl⟩
    rw [Subtype.dist_eq, Real.dist_eq] at ha' hb' ⊢
    rw [coe_clockTime]
    exact abs_lt.mpr ⟨by linarith [upper hu₂, (abs_lt.mp hb').1],
      by linarith [lower hu₁, (abs_lt.mp ha').2]⟩
  · have hc' := ht c ⟨le_rfl, hcd.le⟩
    have hd' := ht d ⟨hcd.le, le_rfl⟩
    rw [Subtype.dist_eq, Real.dist_eq] at hc' hd' ⊢
    rw [coe_clockTime]
    exact abs_lt.mpr ⟨by linarith [upper hv₂.le, (abs_lt.mp hd').1],
      by linarith [lower hv₁', (abs_lt.mp hc').2]⟩

end

end BGW.Laminations
