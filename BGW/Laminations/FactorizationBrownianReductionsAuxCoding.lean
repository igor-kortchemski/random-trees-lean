/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.NonCrossing.LongCycleFactorization
public import BGW.Multitype.TwoType.ExceptionalRootTransferPathAux

import all BGW.Multitype.TwoType.ExceptionalRootTransferPathAux
import all BGW.Multitype.TwoType.ExceptionalRootTransferRerootPathAux

/-!
# Elementary list recursions for the [FerayKortchemski2018] coding words

Reconstructs the public fringe presentation of black and hidden degree words without exposing
private implementation lemmas.
-/

@[expose] public section

open BGW BGW.Combinatorics
open scoped BigOperators

namespace BGW.Laminations.LongCycleFactorization.AuxCoding

open BGW.Multitype.TwoType

/-- Mapping a filtered vertex list through shifted child addresses commutes with flattening. -/
private theorem map_even_blocks {M : Type*} (ts : List PlaneTree)
    (G : List ℕ → M) (F : ℕ → List ℕ → M) (r : ℕ) (hr : r < 2) (f : ℕ → ℕ)
    (hGF : ∀ i u, G (f i :: u) = F i u) :
    (((ts.mapIdx fun i t => t.vertices.map (List.cons (f i))).flatten).filter
      fun u => u.length % 2 = r).map G =
      (ts.mapIdx fun i s => (s.vertices.filter fun u =>
        u.length % 2 = (r + 1) % 2).map (F i)).flatten := by
  induction ts generalizing r F f with
  | nil => rfl
  | cons s ts ih =>
      simp only [List.mapIdx_cons, List.flatten_cons, List.filter_append, List.map_append]
      rw [ih (fun i => F (i + 1)) r hr (fun i => f (i + 1))
        (fun i u => hGF (i + 1) u)]
      congr 1
      have hp : (s.vertices.filter fun u => (f 0 :: u).length % 2 = r) =
          s.vertices.filter fun u => u.length % 2 = (r + 1) % 2 := by
        apply List.filter_congr
        intro u hu
        simp only [List.length_cons, decide_eq_decide]
        omega
      simp only [List.filter_map, Function.comp_def, hp, List.map_map]
      apply List.map_congr_left
      intro u hu
      exact hGF 0 u

/-- Root degree at an address, with zero at an invalid address. -/
def fringeRootDegree (t : PlaneTree) (u : List ℕ) : ℕ :=
  (t.fringe? u).elim 0 PlaneTree.rootDegree

/-- A shifted address has the same fringe root degree in its parent tree as in its child. -/
theorem fringeRootDegree_cons (ts : List PlaneTree) (i : ℕ) (u : List ℕ) :
    fringeRootDegree (.node ts) (i :: u) = fringeRootDegree (ts.getD i .leaf) u := by
  simp only [fringeRootDegree, PlaneTree.fringe?_node_cons, List.getD_eq_getElem?_getD]
  cases h : ts[i]? with
  | some s => simp
  | none => cases u <;> simp [PlaneTree.leaf]

/-- Transporting fringe root degrees through shifted address blocks needs no index arithmetic. -/
private theorem mapIdx_fringe_blocks (ts : List PlaneTree) (r : ℕ) :
    (ts.mapIdx fun i s => (s.vertices.filter fun u => u.length % 2 = (r + 1) % 2).map
      (fun u => fringeRootDegree (ts.getD i .leaf) u)).flatten =
      (ts.map fun s => (s.vertices.filter fun u => u.length % 2 = (r + 1) % 2).map
        (fun u => fringeRootDegree s u)).flatten := by
  induction ts with
  | nil => rfl
  | cons s ts ih =>
      simp only [List.mapIdx_cons, List.flatten_cons, List.map_cons]
      congr 1

/-- Even-indexed fringe root degrees split into the root degree and odd child lists. -/
private theorem evenFringeRoots_node (ts : List PlaneTree) :
    (evenDepthAddresses (.node ts)).map (fringeRootDegree (.node ts)) =
      ts.length :: (ts.map fun s =>
        (s.vertices.filter fun u => u.length % 2 = 1).map (fringeRootDegree s)).flatten := by
  simp only [evenDepthAddresses, PlaneTree.vertices_node, List.filter_cons,
    List.length_nil, Nat.zero_mod, decide_true, ite_true, List.map_cons]
  have hb := map_even_blocks ts (fringeRootDegree (.node ts))
    (fun i u => fringeRootDegree (ts.getD i .leaf) u) 0 (by decide) id
    (fun i u => fringeRootDegree_cons ts i u)
  simp only [id_eq, Nat.zero_add, Nat.one_mod] at hb
  rw [mapIdx_fringe_blocks ts 0] at hb
  rw [hb]
  congr 1
  simp [fringeRootDegree]

/-- Odd-indexed fringe root degrees are the flattening of the children's even lists. -/
private theorem oddFringeRoots_node (ts : List PlaneTree) :
    ((PlaneTree.node ts).vertices.filter fun u => u.length % 2 = 1).map
        (fringeRootDegree (.node ts)) =
      (ts.map fun s => (evenDepthAddresses s).map (fringeRootDegree s)).flatten := by
  simp only [PlaneTree.vertices_node, List.filter_cons, List.length_nil,
    Nat.zero_mod, decide_eq_true_eq]
  rw [ite_eq_right (by decide)]
  have hb := map_even_blocks ts (fringeRootDegree (.node ts))
    (fun i u => fringeRootDegree (ts.getD i .leaf) u) 1 (by decide) id
    (fun i u => fringeRootDegree_cons ts i u)
  simp only [id_eq] at hb
  rw [mapIdx_fringe_blocks ts 1] at hb
  rw [hb]
  norm_num only [Nat.add_mod, Nat.one_mod, Nat.mod_self, Nat.zero_add]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro s hs
  rfl

/-- The fringe-root words at the two parities are exactly `parityDegrees`. -/
theorem fringeRoots_eq_parityDegrees (t : PlaneTree) :
    (evenDepthAddresses t).map (fringeRootDegree t) = (parityDegrees t).1 ∧
      (t.vertices.filter fun u => u.length % 2 = 1).map (fringeRootDegree t) =
        (parityDegrees t).2 := by
  induction t with
  | node ts ih =>
      simp only [parityDegrees_node]
      constructor
      · rw [evenFringeRoots_node]
        congr 1
        apply congrArg List.flatten
        apply List.map_congr_left
        intro s hs
        exact (ih s hs).2
      · rw [oddFringeRoots_node]
        apply congrArg List.flatten
        apply List.map_congr_left
        intro s hs
        exact (ih s hs).1

/-- The public clock word agrees with the first parity-degree word. The private proof-only
imports expose `childDegreeAt` and `blackIncrements_reduceEvenDepth` from
`RerootPathAux`; no new public interface of either module is used. -/
theorem childDegrees_cast_eq_parityDegrees (t : PlaneTree) :
    (evenDepthAddresses t).map (fun u => (childDegreeAt t u : ℤ)) =
      (parityDegrees t).1.map (fun a : ℕ => (a : ℤ)) := by
  have hpoint (u : List ℕ) : childDegreeAt t u = fringeRootDegree t u := by
    simp only [childDegreeAt, fringeRootDegree]
    cases t.fringe? u <;> rfl
  rw [← (fringeRoots_eq_parityDegrees t).1]
  simp only [List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro u hu
  exact congrArg (fun a : ℕ => (a : ℤ)) (hpoint u)

/-- The reduced black word is the Łukasiewicz word of the reduced tree. -/
theorem isTreeExcursion_blackIncrements_aux (t : PlaneTree) :
    IsTreeExcursion (blackIncrements t) := by
  rw [blackIncrements_reduceEvenDepth]
  exact PlaneTree.isTreeExcursion_increments _

/-- Every address in `evenDepthAddresses` has a fringe subtree. -/
theorem isSome_fringe_evenDepthAddresses (t : PlaneTree) :
    ∀ u ∈ evenDepthAddresses t, (t.fringe? u).isSome := by
  intro u hu
  have hv : u ∈ t.vertices := (List.mem_filter.mp hu).1
  exact Option.isSome_iff_exists.mpr ((PlaneTree.mem_vertices_iff t u).mp hv)

/-- A nonroot even-depth vertex occurs in the retained black-corner list. -/
theorem mem_contourBlackCorners_of_evenDepth {t : PlaneTree} {v : List ℕ}
    (hv : v ∈ evenDepthAddresses t) (hv0 : v ≠ []) :
    v ∈ BGW.Combinatorics.NonCrossing.contourBlackCorners t := by
  have hv' := List.mem_filter.mp hv
  have hvc : v ∈ t.vertexContour :=
    (PlaneTree.mem_vertexContour_iff t v).mpr ((PlaneTree.mem_vertices_iff t v).mp hv'.1)
  apply List.mem_filter.mpr
  refine ⟨?_, hv'.2⟩
  cases hc : t.vertexContour with
  | nil => simp [hc] at hvc
  | cons a l =>
      have ha : a = [] := by simpa [hc] using PlaneTree.head?_vertexContour t
      rw [List.tail_cons]
      rw [hc, List.mem_cons] at hvc
      rcases hvc with h | h
      · exact (hv0 (h.trans ha)).elim
      · exact h

/-- The first occurrence index of a value is below every index carrying that value. -/
theorem idxOf_le_of_getElem {A : Type*} [BEq A] [LawfulBEq A] (l : List A) {a : A}
    {k : ℕ} (hk : k < l.length) (hget : l[k] = a) : l.idxOf a ≤ k := by
  induction l generalizing k with
  | nil => simp at hk
  | cons b l ih =>
      cases k with
      | zero =>
          have hb : b = a := by simpa using hget
          simp [hb]
      | succ k =>
          simp only [List.getElem_cons_succ] at hget
          by_cases hb : b = a
          · simp [hb]
          · have hba : (b == a) = false := by simpa using hb
            simp only [List.idxOf_cons, hba, Bool.false_eq_true, ↓reduceIte]
            exact Nat.succ_le_succ (ih (by simpa using hk) hget)

/-- Every occurrence is bounded by the final occurrence in reversed-index convention. -/
theorem getElem_le_last_occurrence {A : Type*} [BEq A] [LawfulBEq A] (l : List A) {a : A}
    {k : ℕ} (hk : k < l.length) (hget : l[k] = a) :
    k ≤ l.length - 1 - l.reverse.idxOf a := by
  let j := l.length - 1 - k
  have hjlt : j < l.reverse.length := by
    simp only [List.length_reverse]
    dsimp [j]
    omega
  have hjsum : j + k + 1 = l.length := by
    dsimp [j]
    omega
  have hrevget : l.reverse[j]? = l[k]? := List.getElem?_reverse' hjsum
  have hkopt : l[k]? = some a := by rw [List.getElem?_eq_getElem hk, hget]
  have hj : l.reverse[j] = a :=
    Option.some.inj ((List.getElem?_eq_getElem hjlt).symm.trans (hrevget.trans hkopt))
  have hle := idxOf_le_of_getElem l.reverse hjlt hj
  dsimp [j] at hle
  omega

/-- Integer prefix sums of a cast natural word are casts of its natural prefix sums. -/
theorem intSum_map_natCast_take (l : List ℕ) (k : ℕ) :
    ((l.map fun a : ℕ => (a : ℤ)).take k).sum = (((l.take k).sum : ℕ) : ℤ) := by
  induction l generalizing k with
  | nil => simp
  | cons a l ih =>
      cases k with
      | zero => simp
      | succ k =>
          simp only [List.map_cons, List.take_succ_cons, List.sum_cons]
          rw [ih]
          norm_cast

end BGW.Laminations.LongCycleFactorization.AuxCoding
