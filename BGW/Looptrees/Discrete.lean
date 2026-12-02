/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Graph.Distance
public import BGW.Tree.VertexFinite
public import BGW.Tree.Geometry
public import BGW.Tree.DFS
public import BGW.Tree.Vertices
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Fintype.Card
import Mathlib.Topology.Compactness.Compact
import Lean.Elab.Tactic.Omega

/-!
# Finite discrete looptrees

The two finite looptree conventions as simple graphs, their connectedness and their graph
metrics, following Curien–Kortchemski, *Random stable looptrees*.
-/

@[expose] public section

open BGW.PlaneTree

namespace BGW.Looptrees

/-- The number of children `k(u)` of the vertex at address `u` (`k_u(τ)` in [CurienKortchemski2014],
l. 970), and `0`
at an address that is not a vertex. -/
def childCount (τ : PlaneTree) (u : List ℕ) : ℕ :=
  ((τ.fringe? u).map PlaneTree.rootDegree).getD 0

/-- On depth-first indices the number of children is the outdegree. -/
theorem childCount_dfsEquiv (τ : PlaneTree) (i : Fin τ.size) :
    childCount τ (τ.dfsEquiv i).1 = τ.degrees[i.1]'(by simpa only [length_degrees] using i.2) := by
  have h := congrArg (fun l : List (Option ℕ) => l[i.1]?)
    (map_fringe?_vertices_rootDegree τ)
  simp only [List.getElem?_map, List.getElem?_eq_getElem,
    length_vertices, length_degrees, i.2, Option.map_some] at h
  rw [childCount, dfsEquiv_apply_val, Option.some.inj h, Option.getD_some]

/-- A tree with more than one vertex has a first child of the root. -/
theorem isVertex_zero_of_size_ne_one {τ : PlaneTree} (h : τ.size ≠ 1) : τ.IsVertex [0] := by
  cases τ with
  | node ts =>
    cases ts with
    | nil => simp at h
    | cons t ts => simp [PlaneTree.IsVertex]

/-- The position `r` on the cycle of `w` in `Loop′`: `w` itself at `r = 0`, its `r`-th child
(address `w ++ [r - 1]`) at `r ≥ 1`. -/
def cycleVertex (w : List ℕ) (r : ℕ) : List ℕ :=
  if r = 0 then w else w ++ [r - 1]

/-- The position on the cycle of `w` through which the address `u` is attached: `r + 1` when `u`
lies in the subtree of the child `w ++ [r]`, and `0` when `u = w` or `u` is not below `w`. -/
def cyclePosition (w u : List ℕ) : ℕ :=
  if w <+: u then (u[w.length]?.map (· + 1)).getD 0 else 0

/-- The points of `Loop′(τ)`: the vertices of `τ` ([CurienKortchemski2014] l. 1035). A fresh
structure, so that the
tree metric of `PlaneTree.Vertex` does not apply. -/
@[ext] structure LoopPrimePoint (τ : PlaneTree) where
  /-- The underlying vertex. -/
  val : τ.Vertex

/-- The points of `Loop(τ)`: the edges of `τ`, each named by its lower endpoint, a non-root
vertex ([CurienKortchemski2014] l. 237); for the one-vertex tree, the root alone (one point by
convention). -/
@[ext] structure LoopPoint (τ : PlaneTree) where
  /-- The lower endpoint of the edge (the root only for the one-vertex tree). -/
  val : τ.Vertex
  /-- The vertex is not the root, unless the tree has one vertex. -/
  ok : val.1 ≠ [] ∨ τ.size = 1

/-- `LoopPrimePoint τ` is a copy of the vertex type. -/
def LoopPrimePoint.equivVertex (τ : PlaneTree) : LoopPrimePoint τ ≃ τ.Vertex where
  toFun x := x.val
  invFun v := ⟨v⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `LoopPoint τ` is a copy of a subtype of the vertex type. -/
def LoopPoint.equivSubtype (τ : PlaneTree) :
    LoopPoint τ ≃ {v : τ.Vertex // v.1 ≠ [] ∨ τ.size = 1} where
  toFun x := ⟨x.val, x.ok⟩
  invFun v := ⟨v.1, v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem cycleGraph_adj_of_succ {n : ℕ} (a b : Fin n)
    (hab : (a : ℕ) + 1 = (b : ℕ)) : (SimpleGraph.cycleGraph n).Adj a b := by
  cases n with
  | zero => exact b.elim0
  | succ n =>
    cases n with
    | zero => omega
    | succ n =>
      rw [SimpleGraph.cycleGraph_adj]
      right
      apply Fin.ext
      have hle : a ≤ b := by omega
      rw [Fin.coe_sub_iff_le.mpr hle]
      simp only [Fin.val_one]
      omega

private theorem cycleGraph_adj_of_wrap {n : ℕ} (a b : Fin n)
    (ha : (a : ℕ) = 0) (hb : (b : ℕ) = n - 1) (hn : 2 ≤ n) :
    (SimpleGraph.cycleGraph n).Adj a b := by
  cases n with
  | zero => exact b.elim0
  | succ n =>
    cases n with
    | zero => omega
    | succ n =>
      rw [SimpleGraph.cycleGraph_adj]
      left
      apply Fin.ext
      have hab : a < b := by omega
      rw [Fin.coe_sub_iff_lt.mpr hab]
      simp only [Fin.val_one]
      omega

private theorem cycleGraph_adj_cases {k : ℕ} {a b : Fin (k + 1)}
    (h : (SimpleGraph.cycleGraph (k + 1)).Adj a b) :
    (a = 0 ∧ (b : ℕ) = 1) ∨ (b = 0 ∧ (a : ℕ) = 1) ∨
      (a = 0 ∧ (b : ℕ) = k) ∨ (b = 0 ∧ (a : ℕ) = k) ∨
      ((a : ℕ) + 1 = (b : ℕ)) ∨ ((b : ℕ) + 1 = (a : ℕ)) := by
  match k with
  | 0 => exact (SimpleGraph.cycleGraph_one_adj h).elim
  | k + 1 =>
    rw [SimpleGraph.cycleGraph_adj] at h
    rcases h with h | h
    · by_cases hab : b ≤ a
      · have heq : (a : ℕ) - (b : ℕ) = 1 := by
          have := congrArg Fin.val h
          simpa [Fin.coe_sub_iff_le.mpr hab] using this
        right; right; right; right; right
        omega
      · have hba : a < b := by omega
        have heq : k + 1 + 1 + (a : ℕ) - (b : ℕ) = 1 := by
          have := congrArg Fin.val h
          simpa [Fin.coe_sub_iff_lt.mpr hba] using this
        by_cases ha0 : a = 0
        · right; right; left
          constructor
          · exact ha0
          · simp only [ha0, Fin.val_zero] at heq
            omega
        · right; right; right; right; left
          have ha : 0 < (a : ℕ) := by
            by_contra h
            apply ha0
            apply Fin.ext
            simpa using h
          omega
    · by_cases hba : a ≤ b
      · have heq : (b : ℕ) - (a : ℕ) = 1 := by
          have := congrArg Fin.val h
          simpa [Fin.coe_sub_iff_le.mpr hba] using this
        right; right; right; right; left
        omega
      · have hab : b < a := by omega
        have heq : k + 1 + 1 + (b : ℕ) - (a : ℕ) = 1 := by
          have := congrArg Fin.val h
          simpa [Fin.coe_sub_iff_lt.mpr hab] using this
        by_cases hb0 : b = 0
        · right; right; right; left
          constructor
          · exact hb0
          · simp only [hb0, Fin.val_zero] at heq
            omega
        · right; right; right; right; right
          have hb : 0 < (b : ℕ) := by
            by_contra h
            apply hb0
            apply Fin.ext
            simpa using h
          omega

private theorem cycleVertex_injective {w : List ℕ} {n : ℕ} {a b : Fin n}
    (h : cycleVertex w a = cycleVertex w b) : a = b := by
  by_cases ha : (a : ℕ) = 0
  · by_cases hb : (b : ℕ) = 0
    · apply Fin.ext
      omega
    · simp only [cycleVertex, ha, hb, ↓reduceIte] at h
      have := congrArg List.length h
      simp only [List.length_append, List.length_singleton] at this
      omega
  · by_cases hb : (b : ℕ) = 0
    · simp only [cycleVertex, ha, hb, ↓reduceIte] at h
      have := congrArg List.length h
      simp only [List.length_append, List.length_singleton] at this
      omega
    · simp only [cycleVertex, ha, hb, ↓reduceIte] at h
      have heq : (a : ℕ) - 1 = (b : ℕ) - 1 :=
        List.singleton_inj.mp (List.append_cancel_left h)
      apply Fin.ext
      omega

private theorem cycleGraph_adj_cases' {n : ℕ} {a b : Fin n}
    (h : (SimpleGraph.cycleGraph n).Adj a b) :
    ((a : ℕ) = 0 ∧ (b : ℕ) = 1) ∨ ((b : ℕ) = 0 ∧ (a : ℕ) = 1) ∨
      ((a : ℕ) = 0 ∧ (b : ℕ) = n - 1) ∨ ((b : ℕ) = 0 ∧ (a : ℕ) = n - 1) ∨
      ((a : ℕ) + 1 = (b : ℕ)) ∨ ((b : ℕ) + 1 = (a : ℕ)) := by
  cases n with
  | zero => exact a.elim0
  | succ k =>
    simpa only [Fin.ext_iff, Fin.val_zero, Nat.add_sub_cancel] using cycleGraph_adj_cases h

private theorem index_lt_childCount {τ : PlaneTree} {p : List ℕ} {a : ℕ}
    (h : τ.IsVertex (p ++ [a])) : a < childCount τ p := by
  obtain ⟨s, hs⟩ := h.prefix
  have ha := (isVertex_append_singleton_iff hs a).mp h
  simpa [childCount, hs] using ha

private theorem cycleMap_sibling (τ : PlaneTree) (p : List ℕ) (a : ℕ)
    (ha : a + 1 < childCount τ p) :
    ∃ s t : Fin (childCount τ p + 1),
      (SimpleGraph.cycleGraph (childCount τ p + 1)).Adj s t ∧
        p ++ [a] = cycleVertex p s ∧ p ++ [a + 1] = cycleVertex p t := by
  refine ⟨⟨a + 1, by omega⟩, ⟨a + 2, by omega⟩,
    cycleGraph_adj_of_succ _ _ (by simp), ?_, ?_⟩ <;>
    simp [cycleVertex]

private theorem cycleMap_first (τ : PlaneTree) (x : List ℕ)
    (hk : 0 < childCount τ x) :
    ∃ s t : Fin (childCount τ x + 1),
      (SimpleGraph.cycleGraph (childCount τ x + 1)).Adj s t ∧
        x = cycleVertex x s ∧ x ++ [0] = cycleVertex x t := by
  refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩,
    cycleGraph_adj_of_succ _ _ rfl, ?_, ?_⟩ <;>
    simp [cycleVertex]

private theorem cycleMap_last (τ : PlaneTree) (x : List ℕ)
    (hk : 0 < childCount τ x) :
    ∃ s t : Fin (childCount τ x + 1),
      (SimpleGraph.cycleGraph (childCount τ x + 1)).Adj s t ∧
        x = cycleVertex x s ∧ x ++ [childCount τ x - 1] = cycleVertex x t := by
  refine ⟨⟨0, by omega⟩, ⟨childCount τ x, by omega⟩,
    cycleGraph_adj_of_wrap _ _ (by simp) (by simp) (by omega), ?_, ?_⟩ <;>
    simp [cycleVertex, Nat.ne_of_gt hk]

private def cycleRel (τ : PlaneTree) (_w x y : List ℕ) : Prop :=
  (∃ p a, x = p ++ [a] ∧ y = p ++ [a + 1]) ∨
    y = x ++ [0] ∨
    (0 < childCount τ x ∧ y = x ++ [childCount τ x - 1])

private theorem cycleRel_of_cycleAdj (τ : PlaneTree) (w : List ℕ)
    {a b : Fin (childCount τ w + 1)}
    (h : (SimpleGraph.cycleGraph (childCount τ w + 1)).Adj a b) :
    cycleRel τ w (cycleVertex w a) (cycleVertex w b) ∨
      cycleRel τ w (cycleVertex w b) (cycleVertex w a) := by
  rcases cycleGraph_adj_cases h with hfirst | hfirst_rev | hlast | hlast_rev | hsucc | hsucc_rev
  · left
    obtain ⟨rfl, hb⟩ := hfirst
    have hk : 0 < childCount τ w := by have := b.isLt; omega
    have hn : 1 < childCount τ w + 1 := by omega
    have hb' : b = 1 := Fin.ext (by simpa [Nat.mod_eq_of_lt hn] using hb)
    subst b
    exact Or.inr (Or.inl (by simp [cycleVertex, Nat.mod_eq_of_lt hn]))
  · right
    obtain ⟨rfl, ha⟩ := hfirst_rev
    have hk : 0 < childCount τ w := by have := a.isLt; omega
    have hn : 1 < childCount τ w + 1 := by omega
    have ha' : a = 1 := Fin.ext (by simpa [Nat.mod_eq_of_lt hn] using ha)
    subst a
    exact Or.inr (Or.inl (by simp [cycleVertex, Nat.mod_eq_of_lt hn]))
  · left
    obtain ⟨rfl, hb⟩ := hlast
    have hk : 0 < childCount τ w := by
      by_contra hk
      have hk0 : childCount τ w = 0 := Nat.eq_zero_of_not_pos hk
      apply h.ne
      apply Fin.ext
      simp [hb, hk0]
    have hb' : b = ⟨childCount τ w, by omega⟩ := Fin.ext hb
    rw [hb']
    exact Or.inr (Or.inr ⟨hk, by simp [cycleVertex, Nat.ne_of_gt hk]⟩)
  · right
    obtain ⟨rfl, ha⟩ := hlast_rev
    have hk : 0 < childCount τ w := by
      by_contra hk
      have hk0 : childCount τ w = 0 := Nat.eq_zero_of_not_pos hk
      apply h.ne
      apply Fin.ext
      simp [ha, hk0]
    have ha' : a = ⟨childCount τ w, by omega⟩ := Fin.ext ha
    rw [ha']
    exact Or.inr (Or.inr ⟨hk, by simp [cycleVertex, Nat.ne_of_gt hk]⟩)
  · by_cases ha0 : (a : ℕ) = 0
    · left
      have hk : 0 < childCount τ w := by have := b.isLt; omega
      have hn : 1 < childCount τ w + 1 := by omega
      have ha' : a = 0 := Fin.ext ha0
      have hb' : b = 1 := Fin.ext (by simpa [Nat.mod_eq_of_lt hn] using by omega)
      subst a
      subst b
      exact Or.inr (Or.inl (by simp [cycleVertex, Nat.mod_eq_of_lt hn]))
    · left
      refine Or.inl ⟨w, (a : ℕ) - 1, ?_, ?_⟩
      · simp only [cycleVertex, ha0, ↓reduceIte]
      · have hb0 : (b : ℕ) ≠ 0 := by omega
        simp only [cycleVertex, hb0, ↓reduceIte]
        congr 2
        omega
  · by_cases hb0 : (b : ℕ) = 0
    · right
      have hk : 0 < childCount τ w := by have := a.isLt; omega
      have hn : 1 < childCount τ w + 1 := by omega
      have hb' : b = 0 := Fin.ext hb0
      have ha' : a = 1 := Fin.ext (by simpa [Nat.mod_eq_of_lt hn] using by omega)
      subst a
      subst b
      exact Or.inr (Or.inl (by simp [cycleVertex, Nat.mod_eq_of_lt hn]))
    · right
      refine Or.inl ⟨w, (b : ℕ) - 1, ?_, ?_⟩
      · simp only [cycleVertex, hb0, ↓reduceIte]
      · have ha0 : (a : ℕ) ≠ 0 := by omega
        simp only [cycleVertex, ha0, ↓reduceIte]
        congr 2
        omega

/-- `Loop′(τ)` is finite. -/
noncomputable instance LoopPrimePoint.instFintype (τ : PlaneTree) : Fintype (LoopPrimePoint τ) :=
  Fintype.ofEquiv τ.Vertex (LoopPrimePoint.equivVertex τ).symm

/-- `Loop(τ)` is finite. -/
noncomputable instance LoopPoint.instFintype (τ : PlaneTree) : Fintype (LoopPoint τ) :=
  Fintype.ofEquiv _ (LoopPoint.equivSubtype τ).symm

/-- `Loop′(τ)` contains the root. -/
instance LoopPrimePoint.instNonempty (τ : PlaneTree) : Nonempty (LoopPrimePoint τ) :=
  ⟨⟨⟨[], τ, rfl⟩⟩⟩

/-- `Loop(τ)` contains the first edge, or the root of the one-vertex tree. -/
instance LoopPoint.instNonempty (τ : PlaneTree) : Nonempty (LoopPoint τ) :=
  if h : τ.size = 1 then ⟨⟨⟨[], τ, rfl⟩, Or.inr h⟩⟩
  else ⟨⟨⟨[0], isVertex_zero_of_size_ne_one h⟩, Or.inl (List.cons_ne_nil 0 [])⟩⟩


/-- The graph `Loop′(τ)` ([CurienKortchemski2014] l. 1035, with "first/last sibling of `v`" read as
"first/last child
of `u`"): `x ~ y` when they are consecutive siblings, or `y` is the first child of `x`, or `y` is
the last child of `x`. -/
def loopPrimeGraph (τ : PlaneTree) : SimpleGraph (LoopPrimePoint τ) :=
  SimpleGraph.fromRel fun x y =>
    (∃ p a, x.val.1 = p ++ [a] ∧ y.val.1 = p ++ [a + 1]) ∨
      y.val.1 = x.val.1 ++ [0] ∨
      (0 < childCount τ x.val.1 ∧ y.val.1 = x.val.1 ++ [childCount τ x.val.1 - 1])

/-- The graph `Loop(τ)` on edges ([CurienKortchemski2014] l. 237): `e_x ~ e_y` when `x, y` are
consecutive siblings;
or `x` is not the root and `y` is its first or last child (the cycle of a non-root vertex runs
through its parent edge); or `x, y` are the first and last children of the root (the closing edge
of the root cycle). -/
def loopGraph (τ : PlaneTree) : SimpleGraph (LoopPoint τ) :=
  SimpleGraph.fromRel fun x y =>
    (∃ p a, x.val.1 = p ++ [a] ∧ y.val.1 = p ++ [a + 1]) ∨
      (x.val.1 ≠ [] ∧ (y.val.1 = x.val.1 ++ [0] ∨
        (0 < childCount τ x.val.1 ∧ y.val.1 = x.val.1 ++ [childCount τ x.val.1 - 1]))) ∨
      (0 < childCount τ [] ∧ x.val.1 = [0] ∧ y.val.1 = [childCount τ [] - 1])

/-- `Loop′(τ)` is the union of the cycles `w, w ++ [0], …, w ++ [k(w) - 1]` of length
`k(w) + 1`, one for each vertex `w`. -/
theorem loopPrimeGraph_adj_iff (τ : PlaneTree) (x y : LoopPrimePoint τ) :
    (loopPrimeGraph τ).Adj x y ↔
      ∃ w : τ.Vertex, ∃ a b : Fin (childCount τ w.1 + 1),
        (SimpleGraph.cycleGraph (childCount τ w.1 + 1)).Adj a b ∧
          x.val.1 = cycleVertex w.1 a ∧ y.val.1 = cycleVertex w.1 b := by
  have direct : ∀ {x y : LoopPrimePoint τ},
      ((∃ p a, x.val.1 = p ++ [a] ∧ y.val.1 = p ++ [a + 1]) ∨
      y.val.1 = x.val.1 ++ [0] ∨
      (0 < childCount τ x.val.1 ∧ y.val.1 = x.val.1 ++ [childCount τ x.val.1 - 1])) →
      ∃ w : τ.Vertex, ∃ a b : Fin (childCount τ w.1 + 1),
        (SimpleGraph.cycleGraph (childCount τ w.1 + 1)).Adj a b ∧
          x.val.1 = cycleVertex w.1 a ∧ y.val.1 = cycleVertex w.1 b := by
    intro x y h
    rcases h with ⟨p, a, hx, hy⟩ | hfirst | ⟨hk, hlast⟩
    · have hp : τ.IsVertex p := by
        have hv := x.val.property
        rw [hx] at hv
        exact hv.prefix
      have ha : a + 1 < childCount τ p := index_lt_childCount (hy ▸ y.val.property)
      obtain ⟨s, t, hst, hxs, hyt⟩ := cycleMap_sibling τ p a ha
      exact ⟨⟨p, hp⟩, s, t, hst, hx.trans hxs, hy.trans hyt⟩
    · have hk : 0 < childCount τ x.val.1 := index_lt_childCount (hfirst ▸ y.val.property)
      obtain ⟨s, t, hst, hxs, hyt⟩ := cycleMap_first τ x.val.1 hk
      exact ⟨x.val, s, t, hst, hxs, hfirst.trans hyt⟩
    · obtain ⟨s, t, hst, hxs, hyt⟩ := cycleMap_last τ x.val.1 hk
      exact ⟨x.val, s, t, hst, hxs, hlast.trans hyt⟩
  rw [loopPrimeGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, h | h⟩
    · exact direct h
    · obtain ⟨w, a, b, hab, hx, hy⟩ := direct h
      exact ⟨w, b, a, hab.symm, hy, hx⟩
  · rintro ⟨w, a, b, hab, hx, hy⟩
    have hne : x ≠ y := fun h => hab.ne (cycleVertex_injective (by rw [← hx, ← hy, h]))
    refine ⟨hne, ?_⟩
    have hrel := cycleRel_of_cycleAdj τ w.1 hab
    rw [← hx, ← hy] at hrel
    exact hrel

private def rootRel (τ : PlaneTree) (x y : List ℕ) : Prop :=
  (∃ p a, x = p ++ [a] ∧ y = p ++ [a + 1]) ∨
    (0 < childCount τ [] ∧ x = [0] ∧ y = [childCount τ [] - 1])

private theorem rootRel_of_cycleAdj (τ : PlaneTree) {a b : Fin (childCount τ [])}
    (h : (SimpleGraph.cycleGraph (childCount τ [])).Adj a b) :
    rootRel τ [(a : ℕ)] [(b : ℕ)] ∨ rootRel τ [(b : ℕ)] [(a : ℕ)] := by
  rcases cycleGraph_adj_cases' h with hf | hfr | hl | hlr | hs | hsr
  · left
    exact Or.inl ⟨[], (a : ℕ), by simp, by simp [hf.1, hf.2]⟩
  · right
    exact Or.inl ⟨[], (b : ℕ), by simp, by simp [hfr.1, hfr.2]⟩
  · left
    exact Or.inr ⟨by have := b.isLt; omega, by simp [hl.1], by simp [hl.2]⟩
  · right
    exact Or.inr ⟨by have := a.isLt; omega, by simp [hlr.1], by simp [hlr.2]⟩
  · left
    exact Or.inl ⟨[], (a : ℕ), by simp, by simp [hs]⟩
  · right
    exact Or.inl ⟨[], (b : ℕ), by simp, by simp [hsr]⟩

/-- `Loop(τ)` is the union of the cycles `e_w, e_{w ++ [0]}, …, e_{w ++ [k(w) - 1]}` of length
`k(w) + 1` for each non-root vertex `w`, and of the root cycle `e_[0], …, e_[k(ρ) - 1]` of length
`k(ρ)`. -/
theorem loopGraph_adj_iff (τ : PlaneTree) (x y : LoopPoint τ) :
    (loopGraph τ).Adj x y ↔
      (∃ w : τ.Vertex, w.1 ≠ [] ∧ ∃ a b : Fin (childCount τ w.1 + 1),
        (SimpleGraph.cycleGraph (childCount τ w.1 + 1)).Adj a b ∧
          x.val.1 = cycleVertex w.1 a ∧ y.val.1 = cycleVertex w.1 b) ∨
      ∃ a b : Fin (childCount τ []), (SimpleGraph.cycleGraph (childCount τ [])).Adj a b ∧
        x.val.1 = [(a : ℕ)] ∧ y.val.1 = [(b : ℕ)] := by
  have direct : ∀ {x y : LoopPoint τ}, x ≠ y →
      ((∃ p a, x.val.1 = p ++ [a] ∧ y.val.1 = p ++ [a + 1]) ∨
      (x.val.1 ≠ [] ∧ (y.val.1 = x.val.1 ++ [0] ∨
        (0 < childCount τ x.val.1 ∧ y.val.1 = x.val.1 ++ [childCount τ x.val.1 - 1]))) ∨
      (0 < childCount τ [] ∧ x.val.1 = [0] ∧ y.val.1 = [childCount τ [] - 1])) →
      ((∃ w : τ.Vertex, w.1 ≠ [] ∧ ∃ a b : Fin (childCount τ w.1 + 1),
        (SimpleGraph.cycleGraph (childCount τ w.1 + 1)).Adj a b ∧
          x.val.1 = cycleVertex w.1 a ∧ y.val.1 = cycleVertex w.1 b) ∨
      ∃ a b : Fin (childCount τ []), (SimpleGraph.cycleGraph (childCount τ [])).Adj a b ∧
        x.val.1 = [(a : ℕ)] ∧ y.val.1 = [(b : ℕ)]) := by
    intro x y hne h
    rcases h with ⟨p, a, hx, hy⟩ | ⟨hxne, hfirst | ⟨hk, hlast⟩⟩ | ⟨hk, hx, hy⟩
    · have hp : τ.IsVertex p := by
        have hv := x.val.property
        rw [hx] at hv
        exact hv.prefix
      have ha : a + 1 < childCount τ p := index_lt_childCount (hy ▸ y.val.property)
      by_cases hp0 : p = []
      · subst p
        refine Or.inr ⟨⟨a, by omega⟩, ⟨a + 1, ha⟩,
          cycleGraph_adj_of_succ _ _ rfl, ?_, ?_⟩
        · simpa using hx
        · simpa using hy
      · obtain ⟨s, t, hst, hxs, hyt⟩ := cycleMap_sibling τ p a ha
        exact Or.inl ⟨⟨p, hp⟩, hp0, s, t, hst, hx.trans hxs, hy.trans hyt⟩
    · have hk : 0 < childCount τ x.val.1 := index_lt_childCount (hfirst ▸ y.val.property)
      obtain ⟨s, t, hst, hxs, hyt⟩ := cycleMap_first τ x.val.1 hk
      exact Or.inl ⟨x.val, hxne, s, t, hst, hxs, hfirst.trans hyt⟩
    · obtain ⟨s, t, hst, hxs, hyt⟩ := cycleMap_last τ x.val.1 hk
      exact Or.inl ⟨x.val, hxne, s, t, hst, hxs, hlast.trans hyt⟩
    · have hk1 : childCount τ [] ≠ 1 := by
        intro hk1
        apply hne
        apply LoopPoint.ext
        apply Subtype.ext
        simp [hx, hy, hk1]
      refine Or.inr ⟨⟨0, by omega⟩, ⟨childCount τ [] - 1, by omega⟩,
        cycleGraph_adj_of_wrap _ _ rfl rfl (by omega), hx, hy⟩
  rw [loopGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, h | h⟩
    · exact direct hne h
    · rcases direct (x := y) (y := x) hne.symm h with
        ⟨w, hw, a, b, hab, hx, hy⟩ | ⟨a, b, hab, hx, hy⟩
      · exact Or.inl ⟨w, hw, b, a, hab.symm, hy, hx⟩
      · exact Or.inr ⟨b, a, hab.symm, hy, hx⟩
  · rintro (⟨w, hw, a, b, hab, hx, hy⟩ | ⟨a, b, hab, hx, hy⟩)
    · have hne : x ≠ y := fun h => hab.ne (cycleVertex_injective (by rw [← hx, ← hy, h]))
      have hxne : x.val.1 ≠ [] := by
        rw [hx, cycleVertex]
        split_ifs <;> simp [*]
      have hyne : y.val.1 ≠ [] := by
        rw [hy, cycleVertex]
        split_ifs <;> simp [*]
      have convert : ∀ {u v : List ℕ}, u ≠ [] → cycleRel τ w.1 u v →
          ((∃ p a, u = p ++ [a] ∧ v = p ++ [a + 1]) ∨
          (u ≠ [] ∧ (v = u ++ [0] ∨
            (0 < childCount τ u ∧ v = u ++ [childCount τ u - 1]))) ∨
          (0 < childCount τ [] ∧ u = [0] ∧ v = [childCount τ [] - 1])) := by
        intro u v hu huv
        rcases huv with hsib | hfirst | hlast
        · exact Or.inl hsib
        · exact Or.inr (Or.inl ⟨hu, Or.inl hfirst⟩)
        · exact Or.inr (Or.inl ⟨hu, Or.inr hlast⟩)
      have hrel := cycleRel_of_cycleAdj τ w.1 hab
      rw [← hx, ← hy] at hrel
      exact ⟨hne, hrel.imp (convert hxne) (convert hyne)⟩
    · have hne : x ≠ y := by
        intro hxy
        apply hab.ne
        apply Fin.ext
        apply List.singleton_inj.mp
        rw [← hx, ← hy, hxy]
      refine ⟨hne, ?_⟩
      have hrel := rootRel_of_cycleAdj τ hab
      rw [← hx, ← hy] at hrel
      have convert : ∀ {u v : List ℕ}, rootRel τ u v →
          ((∃ p a, u = p ++ [a] ∧ v = p ++ [a + 1]) ∨
          (u ≠ [] ∧ (v = u ++ [0] ∨
            (0 < childCount τ u ∧ v = u ++ [childCount τ u - 1]))) ∨
          (0 < childCount τ [] ∧ u = [0] ∧ v = [childCount τ [] - 1])) := by
        intro u v huv
        rcases huv with hsib | hclose
        · exact Or.inl hsib
        · exact Or.inr (Or.inr hclose)
      exact hrel.imp convert convert

private theorem loopPrime_sibling_adj (τ : PlaneTree) {w : List ℕ} {a : ℕ}
    (h0 : τ.IsVertex (w ++ [a])) (h1 : τ.IsVertex (w ++ [a + 1])) :
    (loopPrimeGraph τ).Adj ⟨⟨w ++ [a], h0⟩⟩ ⟨⟨w ++ [a + 1], h1⟩⟩ := by
  apply (loopPrimeGraph_adj_iff τ _ _).2
  obtain ⟨s, t, hst, hxs, hyt⟩ := cycleMap_sibling τ w a (index_lt_childCount h1)
  exact ⟨⟨w, h0.prefix⟩, s, t, hst, hxs, hyt⟩

private theorem loopPrime_first_adj (τ : PlaneTree) {w : List ℕ}
    (h : τ.IsVertex (w ++ [0])) :
    (loopPrimeGraph τ).Adj ⟨⟨w, h.prefix⟩⟩ ⟨⟨w ++ [0], h⟩⟩ := by
  apply (loopPrimeGraph_adj_iff τ _ _).2
  obtain ⟨s, t, hst, hxs, hyt⟩ := cycleMap_first τ w (index_lt_childCount h)
  exact ⟨⟨w, h.prefix⟩, s, t, hst, hxs, hyt⟩

private theorem loop_sibling_adj (τ : PlaneTree) {w : List ℕ} {a : ℕ}
    (h0 : τ.IsVertex (w ++ [a])) (h1 : τ.IsVertex (w ++ [a + 1])) :
    (loopGraph τ).Adj ⟨⟨w ++ [a], h0⟩, Or.inl (by simp)⟩
      ⟨⟨w ++ [a + 1], h1⟩, Or.inl (by simp)⟩ := by
  apply (loopGraph_adj_iff τ _ _).2
  by_cases hw : w = []
  · subst w
    exact Or.inr ⟨⟨a, by have := index_lt_childCount h1; omega⟩,
      ⟨a + 1, index_lt_childCount h1⟩, cycleGraph_adj_of_succ _ _ rfl, by simp, by simp⟩
  · obtain ⟨s, t, hst, hxs, hyt⟩ := cycleMap_sibling τ w a (index_lt_childCount h1)
    exact Or.inl ⟨⟨w, h0.prefix⟩, hw, s, t, hst, hxs, hyt⟩

private theorem loop_first_adj (τ : PlaneTree) {w : List ℕ} (hw : w ≠ [])
    (h : τ.IsVertex (w ++ [0])) :
    (loopGraph τ).Adj ⟨⟨w, h.prefix⟩, Or.inl hw⟩
      ⟨⟨w ++ [0], h⟩, Or.inl (by simp)⟩ := by
  apply (loopGraph_adj_iff τ _ _).2
  obtain ⟨s, t, hst, hxs, hyt⟩ := cycleMap_first τ w (index_lt_childCount h)
  exact Or.inl ⟨⟨w, h.prefix⟩, hw, s, t, hst, hxs, hyt⟩

private theorem previous_isVertex {τ : PlaneTree} {w : List ℕ} {a : ℕ}
    (h : τ.IsVertex (w ++ [a + 1])) : τ.IsVertex (w ++ [a]) := by
  obtain ⟨s, hs⟩ := h.prefix
  have ha := (isVertex_append_singleton_iff hs (a + 1)).mp h
  exact (isVertex_append_singleton_iff hs a).mpr (by omega)

private theorem loopPrime_reach_append (τ : PlaneTree) {w : List ℕ} {a : ℕ}
    (h : τ.IsVertex (w ++ [a])) :
    (loopPrimeGraph τ).Reachable ⟨⟨w ++ [a], h⟩⟩ ⟨⟨w, h.prefix⟩⟩ := by
  induction a generalizing w with
  | zero => exact (loopPrime_first_adj τ h).symm.reachable
  | succ a ih =>
    have hp := previous_isVertex h
    have hs := loopPrime_sibling_adj τ hp h
    exact hs.symm.reachable.trans (ih hp)

private theorem loop_reach_append (τ : PlaneTree) {w : List ℕ} (hw : w ≠ []) {a : ℕ}
    (h : τ.IsVertex (w ++ [a])) :
    (loopGraph τ).Reachable ⟨⟨w ++ [a], h⟩, Or.inl (by simp)⟩
      ⟨⟨w, h.prefix⟩, Or.inl hw⟩ := by
  induction a generalizing w with
  | zero => exact (loop_first_adj τ hw h).symm.reachable
  | succ a ih =>
    have hp := previous_isVertex h
    have hs := loop_sibling_adj τ hp h
    exact hs.symm.reachable.trans (ih hw hp)

private theorem loop_reach_root_child (τ : PlaneTree) {a : ℕ} (h : τ.IsVertex [a]) :
    (loopGraph τ).Reachable ⟨⟨[a], h⟩, Or.inl (List.cons_ne_nil a [])⟩
      ⟨⟨[0], (isVertex_singleton_iff τ 0).mpr (by
        have ha := (isVertex_singleton_iff τ a).mp h
        omega)⟩,
        Or.inl (List.cons_ne_nil 0 [])⟩ := by
  induction a with
  | zero => exact SimpleGraph.Reachable.rfl
  | succ a ih =>
    have hp := previous_isVertex (w := []) h
    have hs := loop_sibling_adj τ (w := []) hp h
    exact hs.symm.reachable.trans (ih hp)

/-- `Loop′(τ)` is connected. -/
theorem loopPrimeGraph_connected (τ : PlaneTree) : (loopPrimeGraph τ).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  let r : LoopPrimePoint τ := ⟨⟨[], isVertex_nil τ⟩⟩
  refine ⟨r, fun x => ?_⟩
  have H : ∀ n : ℕ, ∀ (u : List ℕ) (hu : τ.IsVertex u), u.length = n →
      (loopPrimeGraph τ).Reachable r ⟨⟨u, hu⟩⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro u hu hlen
      induction u using List.reverseRecOn with
      | nil => exact SimpleGraph.Reachable.rfl
      | append_singleton w a =>
        have hw := hu.prefix
        have hl : w.length < n := by
          simp only [List.length_append, List.length_singleton] at hlen
          omega
        exact (ih w.length hl w hw rfl).trans (loopPrime_reach_append τ hu).symm
  exact H x.val.1.length x.val.1 x.val.property rfl

/-- `Loop(τ)` is connected. -/
theorem loopGraph_connected (τ : PlaneTree) : (loopGraph τ).Connected := by
  by_cases hs : τ.size = 1
  · have : Subsingleton τ.Vertex := Fintype.card_le_one_iff_subsingleton.mp (by
      rw [BGW.ContinuumTrees.FiniteTree.card_vertex, hs])
    have : Subsingleton (LoopPoint τ) :=
      ⟨fun x y => LoopPoint.ext (Subsingleton.elim _ _)⟩
    exact SimpleGraph.Connected.of_subsingleton
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    let r : LoopPoint τ :=
      ⟨⟨[0], isVertex_zero_of_size_ne_one hs⟩, Or.inl (List.cons_ne_nil 0 [])⟩
    refine ⟨r, fun x => ?_⟩
    have H : ∀ n : ℕ, ∀ (u : List ℕ) (hu : τ.IsVertex u) (hu0 : u ≠ []), u.length = n →
        (loopGraph τ).Reachable r ⟨⟨u, hu⟩, Or.inl hu0⟩ := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro u hu hu0 hlen
        induction u using List.reverseRecOn with
        | nil => exact (hu0 rfl).elim
        | append_singleton w a =>
          have hw := hu.prefix
          have hl : w.length < n := by
            simp only [List.length_append, List.length_singleton] at hlen
            omega
          by_cases hw0 : w = []
          · subst w
            exact (loop_reach_root_child τ hu).symm
          · exact (ih w.length hl w hw hw0 rfl).trans (loop_reach_append τ hw0 hu).symm
    have hx0 : x.val.1 ≠ [] := x.ok.resolve_right hs
    exact H x.val.1.length x.val.1 x.val.property hx0 rfl

/-- `Loop′(τ)` with its graph metric. -/
noncomputable instance LoopPrimePoint.instMetricSpace (τ : PlaneTree) :
    MetricSpace (LoopPrimePoint τ) :=
  (loopPrimeGraph_connected τ).metricSpace

/-- `Loop(τ)` with its graph metric. -/
noncomputable instance LoopPoint.instMetricSpace (τ : PlaneTree) : MetricSpace (LoopPoint τ) :=
  (loopGraph_connected τ).metricSpace

/-- `Loop′(τ)` is compact (it is finite). -/
instance LoopPrimePoint.instCompactSpace (τ : PlaneTree) : CompactSpace (LoopPrimePoint τ) :=
  Finite.compactSpace

/-- `Loop(τ)` is compact (it is finite). -/
instance LoopPoint.instCompactSpace (τ : PlaneTree) : CompactSpace (LoopPoint τ) :=
  Finite.compactSpace

/-- The metric of `Loop′(τ)` is the real cast of its graph distance. -/
theorem dist_loopPrime_eq (τ : PlaneTree) (x y : LoopPrimePoint τ) :
    dist x y = ((loopPrimeGraph τ).dist x y : ℝ) :=
  rfl

/-- The metric of `Loop(τ)` is the real cast of its graph distance. -/
theorem dist_loop_eq (τ : PlaneTree) (x y : LoopPoint τ) :
    dist x y = ((loopGraph τ).dist x y : ℝ) :=
  rfl

/-- `Loop′(τ)` has `|τ|` points. -/
theorem card_loopPrimePoint (τ : PlaneTree) : Fintype.card (LoopPrimePoint τ) = τ.size := by
  rw [Fintype.card_congr (LoopPrimePoint.equivVertex τ),
    BGW.ContinuumTrees.FiniteTree.card_vertex]

/-- `Loop(τ)` has `|τ| - 1` points, and one point for the one-vertex tree. -/
theorem card_loopPoint (τ : PlaneTree) : Fintype.card (LoopPoint τ) = max 1 (τ.size - 1) := by
  classical
  rw [Fintype.card_congr (LoopPoint.equivSubtype τ)]
  by_cases h : τ.size = 1
  · have : Subsingleton τ.Vertex := Fintype.card_le_one_iff_subsingleton.mp (by
      rw [BGW.ContinuumTrees.FiniteTree.card_vertex, h])
    have hc : Fintype.card {v : τ.Vertex // v.1 ≠ [] ∨ τ.size = 1} = 1 := by
      apply Fintype.card_eq_one_iff.mpr
      refine ⟨⟨⟨[], isVertex_nil τ⟩, Or.inr h⟩, fun v => ?_⟩
      exact Subtype.ext (Subsingleton.elim _ _)
    rw [hc]
    simp [h]
  · let e : {v : τ.Vertex // v.1 ≠ [] ∨ τ.size = 1} ≃ {v : τ.Vertex // ¬v.1 = []} :=
      Equiv.subtypeEquivRight (fun _ => by simp [h])
    rw [Fintype.card_congr e, Fintype.card_subtype_compl (fun v : τ.Vertex => v.1 = []),
      BGW.ContinuumTrees.FiniteTree.card_vertex]
    have hc : Fintype.card {v : τ.Vertex // v.1 = []} = 1 := by
      apply Fintype.card_eq_one_iff.mpr
      refine ⟨⟨⟨[], isVertex_nil τ⟩, rfl⟩, fun v => ?_⟩
      exact Subtype.ext (Subtype.ext v.property)
    rw [hc]
    have hs : 2 ≤ τ.size := by have := τ.size_pos; omega
    omega

end BGW.Looptrees
