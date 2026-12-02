/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Looptrees.Discrete
public import BGW.Tree.Height
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold
import BGW.Tree.Forest
import BGW.Tree.BranchingOff
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Lean.Elab.Tactic.Omega

/-!
# Ancestral coordinates and the Łukasiewicz path

This module identifies the ancestral cycle coordinates with running minima of the finite
Łukasiewicz path, and proves the two signed sum identities used for coded distances.
-/

@[expose] public section

open BGW.PlaneTree

namespace BGW.Looptrees

/-- The ancestral coordinate of `u` on the cycle of its strict ancestor `w`: `k(w) - a` when `u`
lies in the subtree of the child `w ++ [a]` (the reflection `k(w) + 1 - cyclePosition w u`);
`0` unless `w` is a strict prefix of `u`. -/
def ancestorCoord (τ : PlaneTree) (w u : List ℕ) : ℕ :=
  if w <+: u ∧ w ≠ u then childCount τ w + 1 - cyclePosition w u else 0

/-- The coordinate `x_i^j = min_{i < r ≤ j} W_r - W_i + 1` of the Łukasiewicz path from
[CurienKortchemski2014], l. 1052,
for `i < j`; `0` when `¬ i < j`. It is meaningful when `u_i` is a strict ancestor of `u_j` (then
it is between `1` and `k(u_i)`), and may be negative otherwise. -/
def lukasiewiczCoord (τ : PlaneTree) (i j : ℕ) : ℤ :=
  if h : i < j then (Finset.Ioc i j).inf' (Finset.nonempty_Ioc.2 h) τ.lukasiewicz -
    τ.lukasiewicz i + 1 else 0

/-- The ancestral coordinate at the child `w ++ [a]` is `k(w) - a`, and `a < k(w)`. -/
theorem ancestorCoord_append_cons (τ : PlaneTree) (w s : List ℕ) (a : ℕ)
    (h : τ.IsVertex (w ++ a :: s)) :
    a < childCount τ w ∧ ancestorCoord τ w (w ++ a :: s) = childCount τ w - a := by
  have hw : τ.IsVertex (w ++ [a]) := by
    apply IsVertex.prefix (t := τ) (u := w ++ [a]) (v := s)
    simpa only [List.append_assoc, List.singleton_append] using h
  have hwv : τ.IsVertex w := IsVertex.prefix (t := τ) (u := w) (v := a :: s) h
  obtain ⟨t, ht⟩ := hwv
  have ha : a < childCount τ w := by
    simpa [childCount, ht] using (isVertex_append_singleton_iff ht a).mp hw
  refine ⟨ha, ?_⟩
  have hprefix : w <+: w ++ a :: s := List.prefix_append _ _
  have hne : w ≠ w ++ a :: s := by simp
  rw [ancestorCoord]
  split
  · have hcycle : cyclePosition w (w ++ a :: s) = a + 1 := by
      simp [cyclePosition]
    rw [hcycle]
    omega
  · next hcond => exact (hcond ⟨hprefix, hne⟩).elim

/-- For a vertex `u` and a strict ancestor `w`, `1 ≤ x ≤ k(w)`. -/
theorem ancestorCoord_mem_Icc (τ : PlaneTree) {w u : List ℕ} (hu : τ.IsVertex u)
    (hwu : w <+: u) (hne : w ≠ u) : ancestorCoord τ w u ∈ Set.Icc 1 (childCount τ w) := by
  obtain ⟨v, rfl⟩ := hwu
  cases v with
  | nil => simp at hne
  | cons a s =>
    obtain ⟨ha, hcoord⟩ := ancestorCoord_append_cons τ w s a hu
    rw [hcoord]
    exact ⟨by omega, Nat.sub_le _ _⟩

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

private theorem getElem?_vertices_fringe_add {t s : PlaneTree} {u : List ℕ} {i k : ℕ} {v : List ℕ}
    (hi : t.vertices[i]? = some u) (hs : t.fringe? u = some s)
    (hv : s.vertices[k]? = some v) : t.vertices[i + k]? = some (u ++ v) := by
  obtain ⟨rest, hrest⟩ := vertices_fringe_prefix hi hs
  have hk : k < s.vertices.length := (List.getElem?_eq_some_iff.mp hv).1
  have heq : (s.vertices.map (fun v => u ++ v))[k]? = some (u ++ v) := by
    simp [hv]
  have heqdrop : (t.vertices.drop i)[k]? = some (u ++ v) := by
    rw [← hrest, List.getElem?_append_left (by simpa using hk)]
    exact heq
  simpa only [List.getElem?_drop] using heqdrop

private theorem lukasiewicz_fringe_add {t s : PlaneTree} {u : List ℕ} {i k : ℕ}
    (hi : t.vertices[i]? = some u) (hs : t.fringe? u = some s) (hk : k ≤ s.size) :
    t.lukasiewicz (i + k) = t.lukasiewicz i + (s.increments.take k).sum := by
  obtain ⟨rest, hrest⟩ := increments_fringe_prefix hi hs
  unfold PlaneTree.lukasiewicz
  rw [List.take_add, ← hrest, List.take_append_of_le_length (by simpa using hk)]
  simp [List.sum_append]

private theorem lukasiewicz_childStart {t : PlaneTree} {ts : List PlaneTree} {u : List ℕ} {i a : ℕ}
    (hi : t.vertices[i]? = some u) (hs : t.fringe? u = some (PlaneTree.node ts))
    (ha : a < ts.length) :
    t.lukasiewicz (i + childStart ts a) =
      t.lukasiewicz i + (ts.length : ℤ) - 1 - a := by
  have hsize : childStart ts a ≤ (PlaneTree.node ts).size := by
    simp only [childStart, PlaneTree.size_node, PlaneForest.size, List.map_take]
    apply Nat.add_le_add_left
    calc
      ((ts.map PlaneTree.size).take a).sum ≤
          ((ts.map PlaneTree.size).take a).sum + ((ts.map PlaneTree.size).drop a).sum :=
        Nat.le_add_right _ _
      _ = (ts.map PlaneTree.size).sum := by rw [← List.sum_append, List.take_append_drop]
  rw [lukasiewicz_fringe_add hi hs hsize]
  have htake : (PlaneTree.node ts).increments.take (childStart ts a) =
      ((ts.length : ℤ) - 1) :: PlaneForest.increments (ts.take a) := by
    rw [show childStart ts a = PlaneForest.size (ts.take a) + 1 by
      simp [childStart, Nat.add_comm]]
    rw [PlaneTree.increments_node, List.take_succ_cons]
    change ((ts.length : ℤ) - 1) ::
      (PlaneForest.increments ts).take (PlaneForest.size (ts.take a)) = _
    rw [PlaneForest.take_increments_size_take]
  rw [htake, List.sum_cons, PlaneForest.sum_increments, List.length_take_of_le ha.le]
  omega

private theorem inf_Ioc_lukasiewicz_childStart {t : PlaneTree} {ts : List PlaneTree}
    {u v : List ℕ} {i j a : ℕ}
    (hi : t.vertices[i]? = some u) (hj : t.vertices[j]? = some v)
    (hs : t.fringe? u = some (PlaneTree.node ts)) (ha : a < ts.length)
    (hij : i < j) (hchild : u ++ [a] <+: v) :
    (Finset.Ioc i j).inf' (Finset.nonempty_Ioc.2 hij) t.lukasiewicz =
      t.lukasiewicz (i + childStart ts a) := by
  let q := i + childStart ts a
  have hq : t.vertices[q]? = some (u ++ [a]) :=
    getElem?_vertices_fringe_add hi hs (vertices_node_childStart ha)
  obtain ⟨c, hc⟩ : t.IsVertex (u ++ [a]) :=
    (mem_vertices_iff t _).mp (List.mem_of_getElem? hq)
  have hc' : t.fringe? (u ++ [a]) = some c := hc
  have hqb := (isPrefix_iff_dfs_in_fringe hq hj hc').mp hchild
  have hqmem : q ∈ Finset.Ioc i j := by
    apply Finset.mem_Ioc.mpr
    refine ⟨?_, hqb.1⟩
    dsimp [q, childStart]
    omega
  apply le_antisymm
  · exact Finset.inf'_le t.lukasiewicz hqmem
  · apply Finset.le_inf'
    intro r hr
    rw [Finset.mem_Ioc] at hr
    by_cases hrq : r < q
    · have hparent := (isPrefix_iff_dfs_in_fringe hi hj hs).mp
        ((List.prefix_append u [a]).trans hchild)
      have hrk : r - i < childStart ts a := by dsimp [q] at hrq; omega
      have hkr : r - i ≤ (PlaneTree.node ts).size := by omega
      rw [show r = i + (r - i) by omega, lukasiewicz_fringe_add hi hs hkr,
        lukasiewicz_childStart hi hs ha]
      have hlocal : r - i - 1 < PlaneForest.size (ts.take a) := by
        dsimp [childStart] at hrk
        omega
      have hnonempty : 0 < r - i := by omega
      have hpos := PlaneForest.sum_take_increments_gt_before_size_take ts ha.le hlocal
      rw [show r - i = (r - i - 1) + 1 by omega, PlaneTree.increments_node,
        List.take_succ_cons, List.sum_cons]
      unfold PlaneForest.increments at hpos
      omega
    · have hrlt : r < t.vertices.length := by
        have hjlt := (List.getElem?_eq_some_iff.mp hj).1
        omega
      have hrvertex : t.vertices[r]? = some (t.vertices[r]'(hrlt)) :=
        List.getElem?_eq_getElem hrlt
      have hrb : q ≤ r ∧ r < q + c.size := by omega
      have haddress : u ++ [a] <+: (t.vertices[r]'(hrlt)) :=
        (isPrefix_iff_dfs_in_fringe hq hrvertex hc').mpr hrb
      exact lukasiewicz_ge_at_fringe hq hc' hrb.1 hrb.2

/-- For present vertices `u_i ≺ u_j`, the walk coordinate is the ancestral coordinate. -/
theorem lukasiewiczCoord_eq_ancestorCoord (τ : PlaneTree) (i j : Fin τ.size)
    (hij : (τ.dfsEquiv i).1 <+: (τ.dfsEquiv j).1) (hne : i ≠ j) :
    lukasiewiczCoord τ i j = (ancestorCoord τ (τ.dfsEquiv i).1 (τ.dfsEquiv j).1 : ℤ) := by
  obtain ⟨tail, htail⟩ := hij
  cases tail with
  | nil =>
    exfalso
    apply hne
    apply τ.dfsEquiv.injective
    exact Subtype.ext (by simpa using htail)
  | cons a s =>
    have hv : τ.IsVertex ((τ.dfsEquiv i).1 ++ a :: s) := by
      rw [htail]
      exact (τ.dfsEquiv j).2
    obtain ⟨ha, hcoord⟩ := ancestorCoord_append_cons τ (τ.dfsEquiv i).1 s a hv
    obtain ⟨root, hs⟩ := (τ.dfsEquiv i).2
    cases root with
    | node ts =>
      have ha' : a < ts.length := by simpa [childCount, hs] using ha
      have hwpref : (τ.dfsEquiv i).1 <+: (τ.dfsEquiv j).1 := by
        rw [← htail]
        exact List.prefix_append _ _
      have hlt : i.1 < j.1 := by
        have hle := (isPrefix_iff_dfs_in_fringe (getElem?_vertices_dfsEquiv τ i)
          (getElem?_vertices_dfsEquiv τ j) hs).mp hwpref |>.1
        have hneval : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
        omega
      have hchild : (τ.dfsEquiv i).1 ++ [a] <+: (τ.dfsEquiv j).1 := by
        rw [← htail]
        simpa only [List.append_assoc, List.singleton_append] using
          List.prefix_append ((τ.dfsEquiv i).1 ++ [a]) s
      have hinf := inf_Ioc_lukasiewicz_childStart (t := τ) (ts := ts)
        (getElem?_vertices_dfsEquiv τ i) (getElem?_vertices_dfsEquiv τ j) hs ha' hlt hchild
      have hwalk := lukasiewicz_childStart (t := τ) (ts := ts)
        (getElem?_vertices_dfsEquiv τ i) hs ha'
      rw [lukasiewiczCoord]
      simp only [hlt, dite_true]
      rw [hinf, hwalk]
      rw [show (τ.dfsEquiv j).1 = (τ.dfsEquiv i).1 ++ a :: s from htail.symm, hcoord]
      simp only [childCount, hs, Option.map_some, Option.getD_some]
      rw [PlaneTree.rootDegree_node]
      change _ = ((ts.length - a : ℕ) : ℤ)
      rw [Nat.cast_sub ha'.le]
      omega


private def addrEntry (u : List ℕ) (l : ℕ) : ℕ := (u[l]?.getD 0)

private theorem lukasiewicz_eq_sum_addrEntry (t : PlaneTree) {u : List ℕ} {j : ℕ}
    (hj : t.vertices[j]? = some u) :
    t.lukasiewicz j = ∑ l ∈ Finset.range u.length,
      ((childCount t (u.take l) : ℤ) - 1 - addrEntry u l) := by
  have hjlt : j < t.size := by
    rw [← length_vertices]
    exact (List.getElem?_eq_some_iff.mp hj).1
  have hright := lukasiewicz_eq_rightBranching t ⟨j, hjlt⟩
  have hget := List.getElem?_eq_getElem
    (l := t.vertices) (i := j) (by simpa only [length_vertices] using hjlt)
  rw [hj] at hget
  have hu : t.vertices[j]'(by simpa only [length_vertices] using hjlt) = u :=
    (Option.some.inj hget).symm
  rw [hu] at hright
  rw [hright]
  simp only [PlaneTree.rightBranchingOff, childCount, PlaneTree.degreeAt, addrEntry,
    List.getD_eq_getElem?_getD]
  generalize u.length = n
  induction n with
  | zero =>
    simp only [List.range_zero, List.map_nil, List.sum_nil, Finset.range_zero,
      Finset.sum_empty]
  | succ n ih =>
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, Finset.sum_range_succ, ih, add_zero]

open scoped Classical in
/-- [CurienKortchemski2014] eq. (use), l. 1108: `Σ_{u_i ≺ u_j} x_i^j = |u_j| + W_j`. -/
theorem sum_lukasiewiczCoord (τ : PlaneTree) (j : Fin τ.size) :
    ∑ i : Fin τ.size with (τ.dfsEquiv i).1 <+: (τ.dfsEquiv j).1 ∧ i ≠ j,
        lukasiewiczCoord τ i j =
      (τ.height j : ℤ) + τ.lukasiewicz j := by
  let u := (τ.dfsEquiv j).1
  let S := Finset.univ.filter (fun i : Fin τ.size =>
    (τ.dfsEquiv i).1 <+: (τ.dfsEquiv j).1 ∧ i ≠ j)
  have huval : u = (τ.dfsEquiv j).1 := rfl
  have huvert : τ.IsVertex u := (τ.dfsEquiv j).2
  have hu : τ.vertices[j.1]? = some u := getElem?_vertices_dfsEquiv τ j
  have hsum : ∑ i ∈ S, lukasiewiczCoord τ i j = ∑ l ∈ Finset.range u.length,
      ((childCount τ (u.take l) : ℤ) - addrEntry u l) := by
    apply Finset.sum_bij (fun i hi => (τ.dfsEquiv i).1.length)
    · intro i hi
      rw [Finset.mem_filter] at hi
      apply Finset.mem_range.mpr
      have hlen := hi.2.1.length_le
      have hneaddr : (τ.dfsEquiv i).1 ≠ (τ.dfsEquiv j).1 := by
        intro heq
        apply hi.2.2
        exact τ.dfsEquiv.injective (Subtype.ext heq)
      have hnlt : (τ.dfsEquiv i).1.length ≠ (τ.dfsEquiv j).1.length := by
        intro heq
        apply hneaddr
        exact hi.2.1.eq_of_length heq
      simpa only [u] using show (τ.dfsEquiv i).1.length < (τ.dfsEquiv j).1.length by omega
    · intro i hi k hk heq
      rw [Finset.mem_filter] at hi hk
      apply τ.dfsEquiv.injective
      apply Subtype.ext
      calc
        (τ.dfsEquiv i).1 = ((τ.dfsEquiv j).1).take (τ.dfsEquiv i).1.length :=
          List.prefix_iff_eq_take.mp hi.2.1
        _ = ((τ.dfsEquiv j).1).take (τ.dfsEquiv k).1.length := by rw [heq]
        _ = (τ.dfsEquiv k).1 := (List.prefix_iff_eq_take.mp hk.2.1).symm
    · intro l hl
      rw [Finset.mem_range] at hl
      have hpre : τ.IsVertex (u.take l) := by
        apply IsVertex.prefix (t := τ) (u := u.take l) (v := u.drop l)
        simpa only [List.take_append_drop, huval] using huvert
      let i : Fin τ.size := τ.dfsEquiv.symm ⟨u.take l, hpre⟩
      have hiv : (τ.dfsEquiv i).1 = u.take l := by
        exact congrArg Subtype.val (τ.dfsEquiv.apply_symm_apply ⟨u.take l, hpre⟩)
      have hipref : (τ.dfsEquiv i).1 <+: (τ.dfsEquiv j).1 := by
        rw [hiv, huval]
        exact List.take_prefix _ _
      have hine : i ≠ j := by
        intro heq
        have hlen : l = u.length := by
          calc
            l = (u.take l).length := (List.length_take_of_le hl.le).symm
            _ = (τ.dfsEquiv i).1.length := (congrArg List.length hiv).symm
            _ = (τ.dfsEquiv j).1.length := congrArg (fun x => (τ.dfsEquiv x).1.length) heq
            _ = u.length := rfl
        exact hl.ne hlen
      refine ⟨i, ?_, ?_⟩
      · rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, ⟨hipref, hine⟩⟩
      · rw [hiv, List.length_take_of_le hl.le]
    · intro i hi
      rw [Finset.mem_filter] at hi
      let l := (τ.dfsEquiv i).1.length
      have hl : l < u.length := by
        have hlen := hi.2.1.length_le
        have hneaddr : (τ.dfsEquiv i).1 ≠ (τ.dfsEquiv j).1 := by
          intro heq
          apply hi.2.2
          exact τ.dfsEquiv.injective (Subtype.ext heq)
        have hnlt : (τ.dfsEquiv i).1.length ≠ (τ.dfsEquiv j).1.length := by
          intro heq
          apply hneaddr
          exact hi.2.1.eq_of_length heq
        simpa only [u, l] using show (τ.dfsEquiv i).1.length < (τ.dfsEquiv j).1.length by omega
      have haddr : (τ.dfsEquiv i).1 = u.take l := by
        simpa only [u, l] using List.prefix_iff_eq_take.mp hi.2.1
      rw [lukasiewiczCoord_eq_ancestorCoord τ i j hi.2.1 hi.2.2, haddr,
        List.length_take_of_le hl.le]
      have hdecomp : u.take l ++ addrEntry u l :: u.drop (l + 1) = u := by
        unfold addrEntry
        rw [List.getElem?_eq_getElem hl, Option.getD_some]
        calc
          u.take l ++ u[l] :: u.drop (l + 1) = u.take (l + 1) ++ u.drop (l + 1) := by
            rw [← List.singleton_append, ← List.append_assoc]
            exact congrArg (fun x => x ++ u.drop (l + 1))
              (List.take_succ_eq_append_getElem hl).symm
          _ = u := List.take_append_drop (l + 1) u
      have huv : τ.IsVertex (u.take l ++ addrEntry u l :: u.drop (l + 1)) := by
        rw [hdecomp]
        exact huvert
      obtain ⟨ha, hcoord⟩ := ancestorCoord_append_cons τ (u.take l) (u.drop (l + 1))
        (addrEntry u l) huv
      have hcoord' : ancestorCoord τ (u.take l) ((τ.dfsEquiv j).1) =
          childCount τ (u.take l) - addrEntry u l := by
        rw [show (τ.dfsEquiv j).1 = u from rfl]
        calc
          ancestorCoord τ (u.take l) u =
              ancestorCoord τ (u.take l)
                (u.take l ++ addrEntry u l :: u.drop (l + 1)) := by rw [hdecomp]
          _ = childCount τ (u.take l) - addrEntry u l := hcoord
      rw [hcoord', Nat.cast_sub ha.le]
  have hlength : τ.height j = u.length := rfl
  rw [show (∑ i : Fin τ.size with (τ.dfsEquiv i).1 <+: (τ.dfsEquiv j).1 ∧ i ≠ j,
      lukasiewiczCoord τ i j) = ∑ i ∈ S, lukasiewiczCoord τ i j from rfl, hsum, hlength,
    lukasiewicz_eq_sum_addrEntry τ hu]
  calc
    (∑ l ∈ Finset.range u.length, ((childCount τ (u.take l) : ℤ) - addrEntry u l)) =
        ∑ l ∈ Finset.range u.length,
          (((childCount τ (u.take l) : ℤ) - 1 - addrEntry u l) + 1) := by
      apply Finset.sum_congr rfl
      intro l hl
      ring
    _ = (∑ l ∈ Finset.range u.length,
          ((childCount τ (u.take l) : ℤ) - 1 - addrEntry u l)) +
        ∑ _l ∈ Finset.range u.length, (1 : ℤ) := Finset.sum_add_distrib
    _ = (u.length : ℤ) + ∑ l ∈ Finset.range u.length,
          ((childCount τ (u.take l) : ℤ) - 1 - addrEntry u l) := by
      simp
      ring



private theorem ancestorCoord_extension (τ : PlaneTree) (w v u : List ℕ)
    (hv : τ.IsVertex v) (hwv : w <+: v) (hne : w ≠ v) (hu : τ.IsVertex u) (hvu : v <+: u) :
    ancestorCoord τ w v = ancestorCoord τ w u := by
  obtain ⟨r, rfl⟩ := hvu
  obtain ⟨tail, htail⟩ := hwv
  cases tail with
  | nil => exact (hne (by simpa using htail)).elim
  | cons a s =>
    rw [← htail] at hv hu ⊢
    obtain ⟨_, hcoordv⟩ := ancestorCoord_append_cons τ w s a hv
    have hu : τ.IsVertex (w ++ a :: (s ++ r)) := by
      simpa only [List.append_assoc, List.cons_append] using hu
    obtain ⟨_, hcoordu⟩ := ancestorCoord_append_cons τ w (s ++ r) a hu
    rw [hcoordv]
    simpa only [List.append_assoc, List.cons_append] using hcoordu.symm


private theorem isPrefix_of_prefix_of_length_le {a b u : List ℕ}
    (ha : a <+: u) (hb : b <+: u) (hab : a.length ≤ b.length) : a <+: b := by
  rw [List.prefix_iff_eq_take] at ha hb ⊢
  calc
    a = u.take a.length := ha
    _ = (u.take b.length).take a.length := by rw [List.take_take, Nat.min_eq_left hab]
    _ = b.take a.length := by rw [← hb]

open scoped Classical in
/-- For `u_i ≼ u_j`: `Σ_{u_i ≼ u_l ≺ u_j} x_l^j = |u_j| - |u_i| + W_j - W_i`. -/
theorem sum_lukasiewiczCoord_of_prefix (τ : PlaneTree) (i j : Fin τ.size)
    (hij : (τ.dfsEquiv i).1 <+: (τ.dfsEquiv j).1) :
    ∑ l : Fin τ.size with (τ.dfsEquiv i).1 <+: (τ.dfsEquiv l).1 ∧
        (τ.dfsEquiv l).1 <+: (τ.dfsEquiv j).1 ∧ l ≠ j,
        lukasiewiczCoord τ l j =
      (τ.height j : ℤ) - τ.height i + τ.lukasiewicz j - τ.lukasiewicz i := by
  let A := Finset.univ.filter (fun l : Fin τ.size =>
    (τ.dfsEquiv l).1 <+: (τ.dfsEquiv j).1 ∧ l ≠ j)
  let B := Finset.univ.filter (fun l : Fin τ.size =>
    (τ.dfsEquiv l).1 <+: (τ.dfsEquiv i).1 ∧ l ≠ i)
  let C := Finset.univ.filter (fun l : Fin τ.size =>
    (τ.dfsEquiv i).1 <+: (τ.dfsEquiv l).1 ∧
      (τ.dfsEquiv l).1 <+: (τ.dfsEquiv j).1 ∧ l ≠ j)
  have hdisj : Disjoint B C := by
    rw [Finset.disjoint_left]
    intro l hlB hlC
    rw [Finset.mem_filter] at hlB hlC
    apply hlB.2.2
    apply τ.dfsEquiv.injective
    exact Subtype.ext (hlB.2.1.eq_of_length
      (hlB.2.1.length_le.antisymm hlC.2.1.length_le))
  have hunion : B ∪ C = A := by
    ext l
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, A, B, C]
    constructor
    · rintro (⟨hpre, hne⟩ | ⟨hip, hjp, hne⟩)
      · refine ⟨hpre.trans hij, ?_⟩
        intro heq
        subst l
        apply hne
        apply τ.dfsEquiv.injective
        apply Subtype.ext
        exact hpre.eq_of_length (hpre.length_le.antisymm hij.length_le)
      · exact ⟨hjp, hne⟩
    · intro hl
      by_cases hlen : (τ.dfsEquiv l).1.length < (τ.dfsEquiv i).1.length
      · left
        have hpre := isPrefix_of_prefix_of_length_le hl.1 hij hlen.le
        refine ⟨hpre, ?_⟩
        intro heq
        have haddreq := congrArg (fun k => (τ.dfsEquiv k).1) heq
        have hleneq := congrArg List.length haddreq
        omega
      · right
        exact ⟨isPrefix_of_prefix_of_length_le hij hl.1 (by omega), hl.1, hl.2⟩
  have hB : (∑ l ∈ B, lukasiewiczCoord τ l j) = ∑ l ∈ B, lukasiewiczCoord τ l i := by
    apply Finset.sum_congr rfl
    intro l hl
    rw [Finset.mem_filter] at hl
    have hlj : l ≠ j := by
      intro heq
      subst l
      apply hl.2.2
      apply τ.dfsEquiv.injective
      apply Subtype.ext
      exact (hij.eq_of_length (hij.length_le.antisymm hl.2.1.length_le)).symm
    rw [lukasiewiczCoord_eq_ancestorCoord τ l j (hl.2.1.trans hij) hlj,
      lukasiewiczCoord_eq_ancestorCoord τ l i hl.2.1 hl.2.2]
    congr 1
    symm
    apply ancestorCoord_extension τ (τ.dfsEquiv l).1 (τ.dfsEquiv i).1
      (τ.dfsEquiv j).1 (τ.dfsEquiv i).2 hl.2.1
    · intro heq
      apply hl.2.2
      exact τ.dfsEquiv.injective (Subtype.ext heq)
    · exact (τ.dfsEquiv j).2
    · exact hij
  have hsum := Finset.sum_union hdisj (f := fun l : Fin τ.size => lukasiewiczCoord τ l j)
  rw [hunion] at hsum
  calc
    (∑ l : Fin τ.size with (τ.dfsEquiv i).1 <+: (τ.dfsEquiv l).1 ∧
        (τ.dfsEquiv l).1 <+: (τ.dfsEquiv j).1 ∧ l ≠ j,
        lukasiewiczCoord τ l j) = ∑ l ∈ C, lukasiewiczCoord τ l j := rfl
    _ = (∑ l ∈ B, lukasiewiczCoord τ l j) + (∑ l ∈ C, lukasiewiczCoord τ l j) -
        ∑ l ∈ B, lukasiewiczCoord τ l j := by ring
    _ = (∑ l ∈ A, lukasiewiczCoord τ l j) - ∑ l ∈ B, lukasiewiczCoord τ l j := by rw [hsum]
    _ = ((τ.height j : ℤ) + τ.lukasiewicz j) - ((τ.height i : ℤ) + τ.lukasiewicz i) := by
      rw [show (∑ l ∈ A, lukasiewiczCoord τ l j) =
          ∑ l : Fin τ.size with (τ.dfsEquiv l).1 <+: (τ.dfsEquiv j).1 ∧ l ≠ j,
          lukasiewiczCoord τ l j from rfl,
        hB,
        show (∑ l ∈ B, lukasiewiczCoord τ l i) =
          ∑ l : Fin τ.size with (τ.dfsEquiv l).1 <+: (τ.dfsEquiv i).1 ∧ l ≠ i,
          lukasiewiczCoord τ l i from rfl,
        sum_lukasiewiczCoord, sum_lukasiewiczCoord]
    _ = (τ.height j : ℤ) - τ.height i + τ.lukasiewicz j - τ.lukasiewicz i := by ring


end BGW.Looptrees
