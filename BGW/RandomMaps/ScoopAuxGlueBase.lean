/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomMaps.ScoopAuxSplit
import Mathlib.Data.List.GetD
import all BGW.RandomMaps.ScoopAuxSplitBase
import all BGW.RandomMaps.ScoopAuxSplitOrbits

/-!
# Gluing the scoop decomposition

The face permutation joins each filling traversal to the next tree contour corner, and the
glued edge count is the finite sum of the filling edge counts. The public interface is
re-exported by `BGW.RandomMaps.Scoop`.
-/

public section

noncomputable section

open BGW.PlaneTree BGW.Looptrees

namespace BGW.RandomMaps

/-- There is no boundary map without edges: the root dart would lie in `Fin 0`. -/
theorem isEmpty_boundaryMap_zero : IsEmpty (BoundaryMap 0) := by
  refine ⟨fun M => ?_⟩
  obtain ⟨R, rfl⟩ := BoundaryMap.ofRaw_surjective M
  exact Fin.elim0 (by simpa using R.rootDart)

namespace ScoopData

variable (D : ScoopData)

/-- The total filling edge count, hence the number of edges of the glued map. This quantity is
positive for `ScoopData`. -/
def glueEdges : ℕ := ∑ᶠ b : BlackVertex D.1.1, (D.2 b).1.1

/-- A raw representative of each filling. -/
private def fillingRep (b : BlackVertex D.1.1) : RawBoundaryMap (D.2 b).1.1 :=
  Function.surjInv BoundaryMap.ofRaw_surjective (D.2 b).1.2

private theorem isVertex_zero : D.1.1.IsVertex [0] :=
  BGW.Looptrees.isVertex_zero_of_size_ne_one (by have h := D.1.2; omega)

/-- The first child of the root, a black vertex. -/
private def firstBlack : BlackVertex D.1.1 := ⟨⟨[0], D.isVertex_zero⟩, ⟨0, rfl⟩⟩

/-- The black address visited at contour step `i` (contour position `2 i + 1`). -/
private def stepAddress (i : ℕ) : List ℕ := (PlaneTree.vertexContour D.1.1).getD (2 * i + 1) []

/-- The number of earlier contour visits of the black vertex at step `i`. -/
private def stepVisit (i : ℕ) : ℕ :=
  ((PlaneTree.vertexContour D.1.1).take (2 * i + 1)).count (D.stepAddress i)

open scoped Classical in
/-- The black vertex visited at contour step `i`. -/
private def stepBlack (i : ℕ) : BlackVertex D.1.1 :=
  if h : D.1.1.IsVertex (D.stepAddress i) ∧ Odd (D.stepAddress i).length then
    ⟨⟨D.stepAddress i, h.1⟩, h.2⟩
  else D.firstBlack

open scoped Classical in
/-- The contour step of the `j`th visit of `b`. -/
private def visitStep (b : BlackVertex D.1.1) (j : ℕ) : ℕ :=
  ((List.range (D.1.1.size - 1)).find? fun i =>
    decide (D.stepAddress i = b.1.1 ∧ D.stepVisit i = j)).getD 0

open scoped Classical in
/-- The position of an external dart in the external walk of a filling representative. -/
private def walkIndex {k : ℕ} (S : RawBoundaryMap k) (x : Fin (2 * k)) : ℕ :=
  ((List.range (2 * k)).find? fun j => decide ((S.externalWalk j).1 = x)).getD 0

private theorem getElem_eq_of_list_eq {α : Type*} {l l' : List α} {n : ℕ}
    (h : l = l') (hl : n < l.length) (hl' : n < l'.length) :
    l[n]'hl = l'[n]'hl' := by
  subst l'
  rfl

private theorem count_map_cons_self (l : List (List ℕ)) (i : ℕ) (u : List ℕ) :
    (l.map (List.cons i)).count (i :: u) = l.count u :=
  List.count_map_of_injective l (List.cons i) (fun _ _ h => (List.cons.inj h).2) u

private theorem count_map_cons_ne (l : List (List ℕ)) {i j : ℕ} (h : i ≠ j) (u : List ℕ) :
    (l.map (List.cons i)).count (j :: u) = 0 := by
  apply List.count_eq_zero_of_not_mem
  intro hm
  obtain ⟨v, -, hv⟩ := List.mem_map.mp hm
  exact h (List.cons.inj hv).1

private theorem count_contourBlocks_nil (ts : List PlaneTree) (f : ℕ → ℕ) :
    ((ts.mapIdx fun i t => t.vertexContour.map (List.cons (f i)) ++ [[]]).flatten).count [] =
      ts.length := by
  induction ts generalizing f with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.mapIdx_cons, List.flatten_cons, List.count_append]
    have hmap : (t.vertexContour.map (List.cons (f 0))).count [] = 0 := by
      apply List.count_eq_zero_of_not_mem
      intro hm
      obtain ⟨v, -, hv⟩ := List.mem_map.mp hm
      simp at hv
    rw [hmap, ih]
    simp [Nat.add_comm]

private theorem count_contourBlocks_cons_ne (ts : List PlaneTree) (f : ℕ → ℕ)
    (i : ℕ) (u : List ℕ) (h : ∀ j, f j ≠ i) :
    ((ts.mapIdx fun j t => t.vertexContour.map (List.cons (f j)) ++ [[]]).flatten).count
      (i :: u) = 0 := by
  induction ts generalizing f with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.mapIdx_cons, List.flatten_cons, List.count_append,
      count_map_cons_ne _ (h 0)]
    have hsingle : ([[]] : List (List ℕ)).count (i :: u) = 0 := by simp
    simp only [hsingle, Nat.zero_add, Nat.add_zero]
    exact ih (fun j => f (j + 1)) (fun j => h (j + 1))

private theorem count_contourBlocks_cons_le (ts : List PlaneTree) (a i : ℕ)
    (ha : a ≤ i) (u : List ℕ) :
    ((ts.mapIdx fun j t => t.vertexContour.map (List.cons (j + a)) ++ [[]]).flatten).count
      (i :: u) = (ts[i - a]?.map fun s => s.vertexContour.count u).getD 0 := by
  induction ts generalizing a i with
  | nil => simp
  | cons t ts ih =>
    by_cases hai : a = i
    · subst i
      have hhead : (t.vertexContour.map (List.cons (0 + a))).count (a :: u) =
          t.vertexContour.count u := by
        rw [Nat.zero_add]
        exact count_map_cons_self t.vertexContour a u
      have htail : ((ts.mapIdx fun j t =>
          t.vertexContour.map (List.cons (j + 1 + a)) ++ [[]]).flatten).count (a :: u) = 0 := by
        apply count_contourBlocks_cons_ne
        intro j
        omega
      simp only [List.mapIdx_cons, List.flatten_cons, List.count_append, hhead,
        Nat.sub_self, List.getElem?_cons_zero, Option.map_some, Option.getD_some]
      simp [htail]
    · have hlt : a < i := by omega
      have hhead : (t.vertexContour.map (List.cons (0 + a))).count (i :: u) = 0 := by
        simpa using count_map_cons_ne t.vertexContour (by omega) u
      rw [Nat.zero_add] at hhead
      have hs := ih (a + 1) i (by omega)
      rw [show i - (a + 1) = i - a - 1 by omega] at hs
      cases hia : i - a with
      | zero => omega
      | succ n =>
        have hsingle : ([[]] : List (List ℕ)).count (i :: u) = 0 := by simp
        simp only [List.mapIdx_cons, List.flatten_cons, List.count_append, hhead,
          List.getElem?_cons_succ, hsingle, Nat.zero_add, Nat.add_zero]
        simpa only [Nat.add_comm 1 a, Nat.add_assoc, hia, Nat.add_sub_cancel] using hs

private theorem even_getElem_add_index_add_head {a : ℕ} {l : List ℕ}
    (hchain : (a :: l).IsChain (fun x y : ℕ => x + 1 = y ∨ y + 1 = x))
    (n : ℕ) (hn : n < (a :: l).length) : Even ((a :: l)[n] + n + a) := by
  induction l generalizing a n with
  | nil =>
    have hn0 : n = 0 := by simpa using hn
    subst n
    exact ⟨a, by simp⟩
  | cons b l ih =>
    have hchain' := List.isChain_cons_cons.mp hchain
    cases n with
    | zero => exact ⟨a, by simp⟩
    | succ n =>
      have hIb := ih hchain'.2 n (by simpa using hn)
      simp only [List.getElem_cons_succ]
      rcases hchain'.1 with hab | hab
      · convert hIb using 1
        omega
      · obtain ⟨c, hc⟩ := hIb
        exact ⟨c + 1, by omega⟩

private theorem even_getElem_add_contour_index (t : PlaneTree) (n : ℕ)
    (hn : n < t.contour.length) : Even (t.contour[n] + n) := by
  have hshape : t.contour = 0 :: t.contour.tail :=
    (List.cons_head?_tail (l := t.contour) (a := 0) (by simp)).symm
  have hp := even_getElem_add_index_add_head (a := 0) (l := t.contour.tail)
    (by rw [← hshape]; exact t.isChain_contour) n (by rw [← hshape]; exact hn)
  have hn' : n < (0 :: t.contour.tail).length := by
    rw [← hshape]
    exact hn
  have helem : t.contour[n]'hn = (0 :: t.contour.tail)[n]'hn' :=
    getElem_eq_of_list_eq hshape hn hn'
  rw [helem]
  simpa using hp

private theorem even_length_add_vertexContour_index (t : PlaneTree) (n : ℕ)
    (hn : n < t.vertexContour.length) : Even (t.vertexContour[n].length + n) := by
  have hp := even_getElem_add_contour_index t n (by simpa using hn)
  simpa only [← map_length_vertexContour, List.getElem_map] using hp

private theorem count_vertexContour (t : PlaneTree) (u : List ℕ) (hu : t.IsVertex u) :
    t.vertexContour.count u = childCount t u + 1 := by
  induction t generalizing u with
  | node ts ih =>
    cases u with
    | nil =>
      rw [vertexContour_node]
      simp only [List.count_cons_self]
      have hc := count_contourBlocks_nil ts id
      simp only [id_eq] at hc
      rw [hc]
      simp [childCount, PlaneTree.rootDegree]
    | cons i u =>
      obtain ⟨s, hs⟩ := hu
      rw [fringe?_node_cons] at hs
      cases hget : ts[i]? with
      | none => simp [hget] at hs
      | some q =>
        simp only [hget, Option.bind_some] at hs
        obtain ⟨hi, hq⟩ := List.getElem?_eq_some_iff.mp hget
        have hu : (ts[i]'hi).IsVertex u := hq ▸ ⟨s, hs⟩
        rw [vertexContour_node, List.count_cons_of_ne (by simp)]
        have hc := count_contourBlocks_cons_le ts 0 i (Nat.zero_le i) u
        simp only [Nat.add_zero, Nat.sub_zero, List.getElem?_eq_getElem hi,
          Option.map_some, Option.getD_some, hq] at hc
        rw [hc]
        have hcount := ih (ts[i]'hi) (List.getElem_mem hi) u hu
        rw [hq] at hcount
        rw [hcount]
        simp only [childCount, fringe?_node_cons, hget, Option.bind_some, hs,
          Option.map_some, Option.getD_some]

/-- Valid odd contour positions determine black vertices, without using the default in
`stepBlack`. -/
private theorem stepAddress_valid (i : ℕ) (hi : i < D.1.1.size - 1) :
    D.1.1.IsVertex (D.stepAddress i) ∧ Odd (D.stepAddress i).length := by
  have hlt : 2 * i + 1 < D.1.1.vertexContour.length := by
    rw [length_vertexContour]
    omega
  have hget : D.stepAddress i = D.1.1.vertexContour[2 * i + 1] := by
    exact List.getD_eq_getElem _ _ hlt
  constructor
  · rw [hget]
    exact (mem_vertexContour_iff _ _).mp (List.getElem_mem hlt)
  · rw [hget]
    obtain ⟨k, hk⟩ := even_length_add_vertexContour_index D.1.1 (2 * i + 1) hlt
    refine ⟨k - i - 1, by omega⟩

private theorem stepBlack_eq_stepAddress (i : ℕ) (hi : i < D.1.1.size - 1) :
    D.stepBlack i =
      ⟨⟨D.stepAddress i, (D.stepAddress_valid i hi).1⟩,
        (D.stepAddress_valid i hi).2⟩ := by
  apply Subtype.ext
  apply Subtype.ext
  simp [stepBlack, D.stepAddress_valid i hi]

/-- Every valid contour visit has a unique contour step. -/
private theorem existsUnique_contourStep (b : BlackVertex D.1.1) (j : ℕ)
    (hj : j < childCount D.1.1 b.1.1 + 1) :
    ∃! i, i < D.1.1.size - 1 ∧ D.stepAddress i = b.1.1 ∧ D.stepVisit i = j := by
  classical
  let l := D.1.1.vertexContour
  let n := l.idxOfNth b.1.1 j
  have hcount : l.count b.1.1 = childCount D.1.1 b.1.1 + 1 :=
    count_vertexContour D.1.1 b.1.1 b.1.2
  have hn : n < l.length := List.idxOfNth_lt_length_of_lt_count (by omega)
  have hget : l[n] = b.1.1 := List.getElem_idxOfNth_eq
  have hnpar : Odd n := by
    obtain ⟨k, hk⟩ := even_length_add_vertexContour_index D.1.1 n hn
    rw [hget] at hk
    obtain ⟨q, hq⟩ := b.2
    exact ⟨k - q - 1, by omega⟩
  obtain ⟨q, hq⟩ := hnpar
  have heq : 2 * q + 1 = n := by omega
  refine ⟨q, ⟨?_, ?_, ?_⟩, ?_⟩
  · have hl := length_vertexContour D.1.1
    change n < l.length at hn
    dsimp only [l] at hn hl
    omega
  · rw [stepAddress, heq, List.getD_eq_getElem _ _ hn]
    exact hget
  · rw [stepVisit, heq]
    have ha : D.stepAddress q = b.1.1 := by
      rw [stepAddress, heq, List.getD_eq_getElem _ _ hn]
      exact hget
    rw [ha, ← List.countBefore_eq_count_take]
    exact List.countBefore_idxOfNth_of_lt_count (xs := l) (x := b.1.1)
      (n := j) (by omega)
  · intro i hi
    have hlt : 2 * i + 1 < l.length := by
      have hs := hi.1
      dsimp only [l]
      rw [length_vertexContour]
      omega
    have hgeti : l[2 * i + 1] = b.1.1 := by
      rw [← List.getD_eq_getElem _ _ hlt]
      exact hi.2.1
    have hc : l.idxOfNth b.1.1 j = 2 * i + 1 := by
      rw [← hi.2.2, stepVisit, hi.2.1, ← List.countBefore_eq_count_take]
      rw [← hgeti]
      exact List.idxOfNth_countBefore_getElem
    change n = 2 * i + 1 at hc
    omega

private theorem visitStep_eq_of_valid (b : BlackVertex D.1.1) (j i : ℕ)
    (hi : i < D.1.1.size - 1) (hb : D.stepAddress i = b.1.1)
    (hj : D.stepVisit i = j) : D.visitStep b j = i := by
  classical
  obtain ⟨k, hki, hPk, hfind, -⟩ := firstRangeData id
    (fun i => D.stepAddress i = b.1.1 ∧ D.stepVisit i = j) hi ⟨hb, hj⟩
  have hjl : j < childCount D.1.1 b.1.1 + 1 := by
    rw [← count_vertexContour D.1.1 b.1.1 b.1.2, ← hj]
    have hlt : 2 * i + 1 < D.1.1.vertexContour.length := by
      rw [length_vertexContour]
      omega
    have haddr := hb
    rw [stepAddress, List.getD_eq_getElem _ _ hlt] at haddr
    rw [← haddr]
    rw [stepVisit]
    have hget : D.stepAddress i = D.1.1.vertexContour[2 * i + 1] :=
      List.getD_eq_getElem _ _ hlt
    rw [hget]
    exact List.count_getElem_take_lt_count
  obtain ⟨w, hw, huniq⟩ := D.existsUnique_contourStep b j hjl
  have hkeq : k = i := (huniq k ⟨hki.trans_lt hi, hPk⟩).trans
    (huniq i ⟨hi, hb, hj⟩).symm
  rw [visitStep]
  simpa only [id_eq] using hfind.trans hkeq

private theorem visitStep_valid (b : BlackVertex D.1.1) (j : ℕ)
    (hj : j < childCount D.1.1 b.1.1 + 1) :
    D.visitStep b j < D.1.1.size - 1 ∧
      D.stepAddress (D.visitStep b j) = b.1.1 ∧
      D.stepVisit (D.visitStep b j) = j := by
  obtain ⟨i, hi, -⟩ := D.existsUnique_contourStep b j hj
  rw [D.visitStep_eq_of_valid b j i hi.1 hi.2.1 hi.2.2]
  exact hi

private theorem walkIndex_data {k : ℕ} (S : RawBoundaryMap k) (x : Fin (2 * k))
    (j : ℕ) (hj : j < S.perimeter)
    (hjx : (S.externalWalk j).1 = x) :
    ∃ i < S.perimeter, (S.externalWalk i).1 = x ∧
      ((List.range (2 * k)).find? fun i => decide ((S.externalWalk i).1 = x)).getD 0 = i := by
  obtain ⟨i, hi, hPi, hfind, hmin⟩ := firstRangeData
    (fun i => (S.externalWalk i).1) (fun y => y = x)
    (show j < 2 * k by
      apply hj.trans_le
      classical
      change Nat.card S.ExternalDart ≤ 2 * k
      let _ := Fintype.ofFinite S.ExternalDart
      simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using
        Fintype.card_subtype_le S.IsExternal) hjx
  exact ⟨i, hi.trans_lt hj, hPi, hfind⟩

/-- Every external dart occurs uniquely below the perimeter in its external walk. -/
private theorem existsUnique_walkIndex {k : ℕ} (S : RawBoundaryMap k) (x : Fin (2 * k))
    (hx : S.IsExternal x) :
    ∃! j, j < S.perimeter ∧ (S.externalWalk j).1 = x := by
  obtain ⟨E, hE⟩ := S.externalWalk_finData
  let i := E.symm ⟨x, hx⟩
  have hi : (S.externalWalk i).1 = x := by
    rw [← hE i]
    exact congrArg Subtype.val (E.apply_symm_apply ⟨x, hx⟩)
  refine ⟨(i : ℕ), ⟨i.isLt, hi⟩, ?_⟩
  intro j hj
  have hfin : (⟨j, hj.1⟩ : Fin S.perimeter) = i := E.injective (by
    calc
      E ⟨j, hj.1⟩ = S.externalWalk j := hE _
      _ = ⟨x, hx⟩ := Subtype.ext hj.2
      _ = E i := (E.apply_symm_apply ⟨x, hx⟩).symm)
  exact congrArg Fin.val hfin

private theorem walkIndex_spec {k : ℕ} (S : RawBoundaryMap k) (x : Fin (2 * k))
    (hx : S.IsExternal x) :
    walkIndex S x < S.perimeter ∧ (S.externalWalk (walkIndex S x)).1 = x := by
  obtain ⟨j, ⟨hj, hjx⟩, huniq⟩ := existsUnique_walkIndex S x hx
  obtain ⟨i, hi, hix, hfind⟩ := walkIndex_data S x j hj hjx
  simp only [walkIndex, hfind]
  exact ⟨hi, hix⟩

private theorem walkIndex_eq_of_valid {k : ℕ} (S : RawBoundaryMap k) (x : Fin (2 * k))
    (j : ℕ) (hj : j < S.perimeter) (hx : (S.externalWalk j).1 = x) : walkIndex S x = j := by
  have hext : S.IsExternal x := hx ▸ (S.externalWalk j).2
  obtain ⟨i, hi, hix, hfind⟩ := walkIndex_data S x j hj hx
  obtain ⟨w, hw, huniq⟩ := existsUnique_walkIndex S x hext
  have hji : i = j := (huniq i ⟨hi, hix⟩).trans (huniq j ⟨hj, hx⟩).symm
  simpa only [walkIndex, hfind] using hji

/-- The external face has at most one dart for each ambient dart. -/
private theorem perimeter_le_twice_edges {k : ℕ} (S : RawBoundaryMap k) :
    S.perimeter ≤ 2 * k := by
  classical
  change Nat.card S.ExternalDart ≤ 2 * k
  let _ := Fintype.ofFinite S.ExternalDart
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using
    Fintype.card_subtype_le S.IsExternal

private theorem contour_prev_succ (n i : ℕ) (hn : 0 < n) (hi : i < n) :
    ((i + 1) % n + (n - 1)) % n = i := by
  by_cases hlt : i + 1 < n
  · rw [Nat.mod_eq_of_lt hlt]
    have heq : i + 1 + (n - 1) = i + n := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have heq : i + 1 = n := by omega
    rw [heq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem contour_succ_prev (n i : ℕ) (hn : 0 < n) (hi : i < n) :
    (((i + (n - 1)) % n) + 1) % n = i := by
  cases i with
  | zero =>
    simp only [Nat.zero_add]
    have hmod : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have heq : n - 1 + 1 = n := by omega
    rw [heq, Nat.mod_self]
  | succ i =>
    have heq : i + 1 + (n - 1) = i + n := by omega
    rw [heq, Nat.add_mod_right]
    have hinner : i % n = i := Nat.mod_eq_of_lt (by omega)
    rw [hinner, Nat.mod_eq_of_lt hi]

private theorem fillingRep_perimeter (b : BlackVertex D.1.1) :
    (D.fillingRep b).perimeter = childCount D.1.1 b.1.1 + 1 := by
  have hraw : BoundaryMap.ofRaw (D.fillingRep b) = (D.2 b).1.2 :=
    Function.surjInv_eq BoundaryMap.ofRaw_surjective (D.2 b).1.2
  calc
    _ = (BoundaryMap.ofRaw (D.fillingRep b)).perimeter :=
      (BoundaryMap.perimeter_ofRaw _).symm
    _ = (D.2 b).1.2.perimeter := congrArg BoundaryMap.perimeter hraw
    _ = _ := (D.2 b).2.2

private theorem stepVisit_lt_perimeter (i : ℕ) (hi : i < D.1.1.size - 1) :
    D.stepVisit i < (D.fillingRep (D.stepBlack i)).perimeter := by
  rw [D.fillingRep_perimeter, D.stepBlack_eq_stepAddress i hi]
  rw [← count_vertexContour D.1.1 (D.stepAddress i) (D.stepAddress_valid i hi).1]
  rw [stepVisit]
  have hlt : 2 * i + 1 < D.1.1.vertexContour.length := by
    rw [length_vertexContour]
    omega
  have hget : D.stepAddress i = D.1.1.vertexContour[2 * i + 1] :=
    List.getD_eq_getElem _ _ hlt
  simpa only [stepVisit, stepAddress, List.getD_eq_getElem _ _ hlt] using
    (List.count_getElem_take_lt_count (xs := D.1.1.vertexContour) (i := 2 * i + 1))

/-- The glued dart type. -/
private abbrev GlueDart := Σ b : BlackVertex D.1.1, Fin (2 * (D.2 b).1.1)

open scoped Classical in
/-- Glued face map, moving external darts by the contour step map `s`. -/
private def glueFaceAux (s : ℕ → ℕ)
    (f : ∀ b : BlackVertex D.1.1, Equiv.Perm (Fin (2 * (D.2 b).1.1))) :
    D.GlueDart → D.GlueDart := fun x =>
  if (D.fillingRep x.1).IsExternal x.2 then
    let i := s (D.visitStep x.1 (walkIndex (D.fillingRep x.1) x.2))
    ⟨D.stepBlack i, ((D.fillingRep (D.stepBlack i)).externalWalk (D.stepVisit i)).1⟩
  else ⟨x.1, f x.1 x.2⟩

private def glueFaceFun : D.GlueDart → D.GlueDart :=
  D.glueFaceAux (fun i => (i + 1) % (D.1.1.size - 1))
    fun b => (D.fillingRep b).rotation.facePerm

private def glueFaceInvFun : D.GlueDart → D.GlueDart :=
  D.glueFaceAux (fun i => (i + (D.1.1.size - 2)) % (D.1.1.size - 1))
    fun b => (D.fillingRep b).rotation.facePerm.symm

private theorem glueFaceAux_externalWalk (s : ℕ → ℕ)
    (f : ∀ b : BlackVertex D.1.1, Equiv.Perm (Fin (2 * (D.2 b).1.1)))
    (b : BlackVertex D.1.1) (j : ℕ) (hj : j < childCount D.1.1 b.1.1 + 1) :
    D.glueFaceAux s f ⟨b, ((D.fillingRep b).externalWalk j).1⟩ =
      ⟨D.stepBlack (s (D.visitStep b j)),
        ((D.fillingRep (D.stepBlack (s (D.visitStep b j)))).externalWalk
          (D.stepVisit (s (D.visitStep b j)))).1⟩ := by
  have hj' : j < (D.fillingRep b).perimeter := by
    rw [D.fillingRep_perimeter]
    exact hj
  simp only [glueFaceAux, ((D.fillingRep b).externalWalk j).2, ↓reduceIte]
  rw [walkIndex_eq_of_valid _ _ j hj' rfl]

private theorem glueFace_leftInverse : Function.LeftInverse D.glueFaceInvFun D.glueFaceFun := by
  rintro ⟨b, x⟩
  by_cases hx : (D.fillingRep b).IsExternal x
  · let j := walkIndex (D.fillingRep b) x
    have hj : j < (D.fillingRep b).perimeter := (walkIndex_spec (D.fillingRep b) x hx).1
    have hjx : ((D.fillingRep b).externalWalk j).1 = x :=
      (walkIndex_spec (D.fillingRep b) x hx).2
    have hjt : j < childCount D.1.1 b.1.1 + 1 := by
      rw [← D.fillingRep_perimeter]
      exact hj
    obtain ⟨hi, hbi, hjv⟩ := D.visitStep_valid b j hjt
    let n := D.1.1.size - 1
    have hn : 0 < n := by have h := D.1.2; dsimp [n]; omega
    let i' := (D.visitStep b j + 1) % n
    have hi' : i' < n := Nat.mod_lt _ hn
    let b' := D.stepBlack i'
    let j' := D.stepVisit i'
    have hj' : j' < (D.fillingRep b').perimeter := D.stepVisit_lt_perimeter i' hi'
    have hv : D.visitStep b' j' = i' := D.visitStep_eq_of_valid b' j' i' hi'
      (congrArg (fun v : BlackVertex D.1.1 => v.1.1)
        (D.stepBlack_eq_stepAddress i' hi').symm) rfl
    have hfor : D.glueFaceFun ⟨b, ((D.fillingRep b).externalWalk j).1⟩ =
        ⟨b', ((D.fillingRep b').externalWalk j').1⟩ :=
      D.glueFaceAux_externalWalk _ _ b j hjt
    have hforx : D.glueFaceFun ⟨b, x⟩ = ⟨b', ((D.fillingRep b').externalWalk j').1⟩ := by
      change D.glueFaceAux (fun i => (i + 1) % (D.1.1.size - 1))
        (fun b => (D.fillingRep b).rotation.facePerm) ⟨b, x⟩ = _
      exact (congrArg (D.glueFaceAux (fun i => (i + 1) % (D.1.1.size - 1))
        (fun b => (D.fillingRep b).rotation.facePerm)) (by
          exact congrArg (fun z => (⟨b, z⟩ : D.GlueDart)) hjx.symm)).trans hfor
    unfold glueFaceInvFun
    rw [hforx]
    simp only [glueFaceAux, ((D.fillingRep b').externalWalk j').2, ↓reduceIte]
    rw [walkIndex_eq_of_valid _ _ j' hj' rfl, hv]
    have hmod : (i' + (D.1.1.size - 2)) % (D.1.1.size - 1) = D.visitStep b j :=
      contour_prev_succ n (D.visitStep b j) hn hi
    rw [hmod]
    have hb : D.stepBlack (D.visitStep b j) = b := by
      rw [D.stepBlack_eq_stepAddress _ hi]
      apply Subtype.ext
      apply Subtype.ext
      exact hbi
    rw [hb, hjv]
    exact congrArg (fun z => (⟨b, z⟩ : D.GlueDart)) hjx
  · have hfx : ¬ (D.fillingRep b).IsExternal ((D.fillingRep b).rotation.facePerm x) := by
      rw [(D.fillingRep b).isExternal_facePerm_iff]
      exact hx
    unfold glueFaceFun
    rw [glueFaceAux, ite_eq_right hx]
    unfold glueFaceInvFun
    rw [glueFaceAux, ite_eq_right hfx, Equiv.symm_apply_apply]

private theorem glueFace_rightInverse :
    Function.RightInverse D.glueFaceInvFun D.glueFaceFun := by
  rintro ⟨b, x⟩
  by_cases hx : (D.fillingRep b).IsExternal x
  · let j := walkIndex (D.fillingRep b) x
    have hj : j < (D.fillingRep b).perimeter := (walkIndex_spec (D.fillingRep b) x hx).1
    have hjx : ((D.fillingRep b).externalWalk j).1 = x :=
      (walkIndex_spec (D.fillingRep b) x hx).2
    have hjt : j < childCount D.1.1 b.1.1 + 1 := by
      rw [← D.fillingRep_perimeter]
      exact hj
    obtain ⟨hi, hbi, hjv⟩ := D.visitStep_valid b j hjt
    let n := D.1.1.size - 1
    have hn : 0 < n := by have h := D.1.2; dsimp [n]; omega
    let i' := (D.visitStep b j + (D.1.1.size - 2)) % n
    have hi' : i' < n := Nat.mod_lt _ hn
    let b' := D.stepBlack i'
    let j' := D.stepVisit i'
    have hj' : j' < (D.fillingRep b').perimeter := D.stepVisit_lt_perimeter i' hi'
    have hv : D.visitStep b' j' = i' := D.visitStep_eq_of_valid b' j' i' hi'
      (congrArg (fun v : BlackVertex D.1.1 => v.1.1)
        (D.stepBlack_eq_stepAddress i' hi').symm) rfl
    have hfor : D.glueFaceInvFun ⟨b, ((D.fillingRep b).externalWalk j).1⟩ =
        ⟨b', ((D.fillingRep b').externalWalk j').1⟩ :=
      D.glueFaceAux_externalWalk _ _ b j hjt
    have hforx : D.glueFaceInvFun ⟨b, x⟩ = ⟨b', ((D.fillingRep b').externalWalk j').1⟩ := by
      change D.glueFaceAux (fun i => (i + (D.1.1.size - 2)) % (D.1.1.size - 1))
        (fun b => (D.fillingRep b).rotation.facePerm.symm) ⟨b, x⟩ = _
      exact (congrArg (D.glueFaceAux (fun i => (i + (D.1.1.size - 2)) %
        (D.1.1.size - 1)) (fun b => (D.fillingRep b).rotation.facePerm.symm)) (by
          exact congrArg (fun z => (⟨b, z⟩ : D.GlueDart)) hjx.symm)).trans hfor
    unfold glueFaceFun
    rw [hforx]
    simp only [glueFaceAux, ((D.fillingRep b').externalWalk j').2, ↓reduceIte]
    rw [walkIndex_eq_of_valid _ _ j' hj' rfl, hv]
    have hmod : (i' + 1) % n = D.visitStep b j :=
      contour_succ_prev n (D.visitStep b j) hn hi
    rw [hmod]
    have hb : D.stepBlack (D.visitStep b j) = b := by
      rw [D.stepBlack_eq_stepAddress _ hi]
      apply Subtype.ext
      apply Subtype.ext
      exact hbi
    rw [hb, hjv]
    exact congrArg (fun z => (⟨b, z⟩ : D.GlueDart)) hjx
  · have hfx : ¬ (D.fillingRep b).IsExternal ((D.fillingRep b).rotation.facePerm.symm x) := by
      rw [← (D.fillingRep b).isExternal_facePerm_iff]
      simpa only [Equiv.apply_symm_apply] using hx
    unfold glueFaceInvFun
    rw [glueFaceAux, ite_eq_right hx]
    unfold glueFaceFun
    rw [glueFaceAux, ite_eq_right hfx, Equiv.apply_symm_apply]

private def glueFacePerm : Equiv.Perm D.GlueDart where
  toFun := D.glueFaceFun
  invFun := D.glueFaceInvFun
  left_inv := D.glueFace_leftInverse
  right_inv := D.glueFace_rightInverse

end ScoopData

end BGW.RandomMaps

end
