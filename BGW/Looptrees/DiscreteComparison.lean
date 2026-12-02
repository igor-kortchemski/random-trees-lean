/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Looptrees.Discrete
public import BGW.Graph.Distance
public import BGW.MetricMeasure.RootedScalingBase
public import BGW.MetricMeasure.RootedCommonSource
public import BGW.MetricMeasure.GHPUnderlyingGH
public import BGW.ContinuumTrees.RealTree
public import Mathlib.Topology.MetricSpace.GromovHausdorff

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Comparison of the two finite looptree conventions

The quotient map from `Loop′(τ)` to `Loop(τ)` has distortion at most one. We also prove the
resulting scaled Gromov–Hausdorff bound, identify `Loop′(τ)` with `Loop` of the planted tree,
and construct approximate midpoints along shortest graph walks.
-/

@[expose] public section

open BGW.PlaneTree
open MeasureTheory Metric Set GromovHausdorff

namespace BGW.Looptrees

/-- `τ` planted under a new root with one child. -/
def plant (τ : PlaneTree) : PlaneTree := PlaneTree.node [τ]

/-- The comparison map `Loop′(τ) → Loop(τ)` (implicit in [CurienKortchemski2014] l. 1044): a
non-root vertex `v`
goes to its edge `e_v`, the root to the edge `e_[0]` of its first child (to itself for the
one-vertex tree). -/
def toLoop (τ : PlaneTree) (x : LoopPrimePoint τ) : LoopPoint τ :=
  if hx : x.val.1 = [] then
    if hs : τ.size = 1 then ⟨x.val, Or.inr hs⟩
    else ⟨⟨[0], isVertex_zero_of_size_ne_one hs⟩, Or.inl (List.cons_ne_nil 0 [])⟩
  else ⟨x.val, Or.inl hx⟩

/-- The planting map `Loop′(τ) → Loop(plant τ)`, `v ↦ e_{0 :: v}`. -/
def toPlant (τ : PlaneTree) (x : LoopPrimePoint τ) : LoopPoint (plant τ) :=
  ⟨⟨0 :: x.val.1, by
      obtain ⟨s, hs⟩ := x.val.2
      exact ⟨s, by simpa [plant] using hs⟩⟩,
    Or.inl (List.cons_ne_nil 0 _)⟩

/-- Every point of `Loop(τ)` comes from `Loop′(τ)`. -/
theorem toLoop_surjective (τ : PlaneTree) : Function.Surjective (toLoop τ) := by
  intro y
  by_cases hy : y.val.1 = []
  · by_cases hs : τ.size = 1
    · refine ⟨⟨y.val⟩, ?_⟩
      apply LoopPoint.ext
      simp [toLoop, hy, hs]
    · exact (y.ok.resolve_right hs hy).elim
  · refine ⟨⟨y.val⟩, ?_⟩
    apply LoopPoint.ext
    simp [toLoop, hy]

private def ofLoop (τ : PlaneTree) (x : LoopPoint τ) : LoopPrimePoint τ := ⟨x.val⟩

private theorem toLoop_ofLoop (τ : PlaneTree) (x : LoopPoint τ) :
    toLoop τ (ofLoop τ x) = x := by
  apply LoopPoint.ext
  by_cases hx : x.val.1 = []
  · have hs : τ.size = 1 := x.ok.resolve_left (not_not_intro hx)
    simp [toLoop, ofLoop, hx, hs]
  · simp [toLoop, ofLoop, hx]

private theorem toLoop_val_of_ne_root (τ : PlaneTree) {x : LoopPrimePoint τ}
    (hx : x.val.1 ≠ []) : (toLoop τ x).val = x.val := by
  simp [toLoop, hx]

private theorem toLoop_root_val (τ : PlaneTree) {x : LoopPrimePoint τ}
    (hx : x.val.1 = []) (hs : τ.size ≠ 1) : (toLoop τ x).val.1 = [0] := by
  simp [toLoop, hx, hs]

private theorem isVertex_of_lt_childCount {τ : PlaneTree} {u : List ℕ}
    (hu : τ.IsVertex u) {a : ℕ} (ha : a < childCount τ u) : τ.IsVertex (u ++ [a]) := by
  obtain ⟨s, hs⟩ := hu
  apply (isVertex_append_singleton_iff hs a).mpr
  simpa [childCount, hs] using ha

private theorem size_ne_one_of_childCount_pos {τ : PlaneTree} {u : List ℕ}
    (hu : τ.IsVertex u) (hk : 0 < childCount τ u) : τ.size ≠ 1 := by
  intro hs
  have hv : τ.IsVertex (u ++ [0]) := isVertex_of_lt_childCount hu hk
  have : Subsingleton τ.Vertex := Fintype.card_le_one_iff_subsingleton.mp (by
    rw [BGW.ContinuumTrees.FiniteTree.card_vertex, hs])
  have heq : (⟨u ++ [0], hv⟩ : τ.Vertex) = ⟨[], isVertex_nil τ⟩ := @Subsingleton.elim _ this _ _
  have := congrArg Subtype.val heq
  simp at this


private theorem lt_childCount_of_isVertex {τ : PlaneTree} {u : List ℕ} {a : ℕ}
    (h : τ.IsVertex (u ++ [a])) : a < childCount τ u := by
  have hu : τ.IsVertex u := h.prefix
  obtain ⟨s, hs⟩ := hu
  have ha := (isVertex_append_singleton_iff hs a).mp h
  simpa [childCount, hs] using ha

private def primeRel (τ : PlaneTree) (x y : LoopPrimePoint τ) : Prop :=
  (∃ p a, x.val.1 = p ++ [a] ∧ y.val.1 = p ++ [a + 1]) ∨
    y.val.1 = x.val.1 ++ [0] ∨
    (0 < childCount τ x.val.1 ∧ y.val.1 = x.val.1 ++ [childCount τ x.val.1 - 1])

private def loopRel (τ : PlaneTree) (x y : LoopPoint τ) : Prop :=
  (∃ p a, x.val.1 = p ++ [a] ∧ y.val.1 = p ++ [a + 1]) ∨
    (x.val.1 ≠ [] ∧ (y.val.1 = x.val.1 ++ [0] ∨
      (0 < childCount τ x.val.1 ∧ y.val.1 = x.val.1 ++ [childCount τ x.val.1 - 1]))) ∨
    (0 < childCount τ [] ∧ x.val.1 = [0] ∧ y.val.1 = [childCount τ [] - 1])

private theorem primeAdj_of_rel {τ : PlaneTree} {x y : LoopPrimePoint τ} (hne : x ≠ y)
    (h : primeRel τ x y ∨ primeRel τ y x) : (loopPrimeGraph τ).Adj x y := by
  rw [loopPrimeGraph, SimpleGraph.fromRel_adj]
  exact ⟨hne, h⟩

private theorem loopAdj_of_rel {τ : PlaneTree} {x y : LoopPoint τ} (hne : x ≠ y)
    (h : loopRel τ x y ∨ loopRel τ y x) : (loopGraph τ).Adj x y := by
  rw [loopGraph, SimpleGraph.fromRel_adj]
  exact ⟨hne, h⟩

private theorem graph_dist_map_le {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (hG' : G'.Connected) (f : V → W)
    (hf : ∀ {x y}, G.Adj x y → G'.dist (f x) (f y) ≤ 1)
    {x y : V} (p : G.Walk x y) : G'.dist (f x) (f y) ≤ p.length := by
  induction p with
  | nil => simp
  | @cons u v w h p ih =>
    rw [SimpleGraph.Walk.length_cons]
    have ht := hG'.dist_triangle (u := f u) (v := f v) (w := f w)
    have hh := hf h
    omega

private theorem dist_le_one_of_eq_or_adj {V : Type*} {G : SimpleGraph V} {x y : V}
    (h : x = y ∨ G.Adj x y) : G.dist x y ≤ 1 := by
  rcases h with rfl | h
  · simp
  · exact (SimpleGraph.dist_eq_one_iff_adj.mpr h).le

private theorem toLoop_ne_of_ne_root (τ : PlaneTree) {x y : LoopPrimePoint τ}
    (hx : x.val.1 ≠ []) (hy : y.val.1 ≠ []) (hxy : x ≠ y) : toLoop τ x ≠ toLoop τ y := by
  intro h
  apply hxy
  apply LoopPrimePoint.ext
  rw [← toLoop_val_of_ne_root τ hx, ← toLoop_val_of_ne_root τ hy, h]

private theorem toLoop_eq_or_adj_of_rel (τ : PlaneTree) {x y : LoopPrimePoint τ}
    (h : primeRel τ x y) :
    toLoop τ x = toLoop τ y ∨ (loopGraph τ).Adj (toLoop τ x) (toLoop τ y) := by
  rcases h with ⟨p, a, hx, hy⟩ | hfirst | ⟨hk, hlast⟩
  · have hx0 : x.val.1 ≠ [] := by simp [hx]
    have hy0 : y.val.1 ≠ [] := by simp [hy]
    have hne : x ≠ y := by
      intro h
      have hh := congrArg (fun z : LoopPrimePoint τ => z.val.1) h
      simp [hx, hy] at hh
    right
    apply loopAdj_of_rel (toLoop_ne_of_ne_root τ hx0 hy0 hne)
    left
    refine Or.inl ⟨p, a, ?_, ?_⟩
    · rw [toLoop_val_of_ne_root τ hx0]
      exact hx
    · rw [toLoop_val_of_ne_root τ hy0]
      exact hy
  · have hy0 : y.val.1 ≠ [] := by simp [hfirst]
    by_cases hx : x.val.1 = []
    · have hk : 0 < childCount τ [] := by
        have hv : τ.IsVertex ([] ++ [0]) := by simpa [hx, hfirst] using y.val.property
        exact lt_childCount_of_isVertex hv
      have hs := size_ne_one_of_childCount_pos (isVertex_nil τ) hk
      left
      apply LoopPoint.ext
      apply Subtype.ext
      rw [toLoop_root_val τ hx hs, toLoop_val_of_ne_root τ hy0]
      simp [hx, hfirst]
    · have hx0 := hx
      have hne : x ≠ y := by
        intro h
        have hh := congrArg (fun z : LoopPrimePoint τ => z.val.1) h
        simp [hfirst] at hh
      right
      apply loopAdj_of_rel (toLoop_ne_of_ne_root τ hx0 hy0 hne)
      left
      refine Or.inr (Or.inl ⟨?_, Or.inl ?_⟩)
      · rw [toLoop_val_of_ne_root τ hx0]
        exact hx
      · rw [toLoop_val_of_ne_root τ hx0, toLoop_val_of_ne_root τ hy0]
        exact hfirst
  · have hy0 : y.val.1 ≠ [] := by simp [hlast]
    by_cases hx : x.val.1 = []
    · have hk' : 0 < childCount τ [] := by simpa [hx] using hk
      have hlast' : y.val.1 = [childCount τ [] - 1] := by simp [hx] at hlast; exact hlast
      have hs := size_ne_one_of_childCount_pos (isVertex_nil τ) hk'
      by_cases hk1 : childCount τ [] = 1
      · left
        apply LoopPoint.ext
        apply Subtype.ext
        rw [toLoop_root_val τ hx hs, toLoop_val_of_ne_root τ hy0]
        simp [hlast', hk1]
      · right
        apply loopAdj_of_rel (by
          intro heq
          have hh := congrArg (fun z : LoopPoint τ => z.val.1) heq
          rw [toLoop_root_val τ hx hs, toLoop_val_of_ne_root τ hy0, hlast'] at hh
          simp at hh
          omega)
        left
        refine Or.inr (Or.inr ⟨hk', ?_, ?_⟩)
        · rw [toLoop_root_val τ hx hs]
        · rw [toLoop_val_of_ne_root τ hy0]
          exact hlast'
    · have hne : x ≠ y := by
        intro h
        have hh := congrArg (fun z : LoopPrimePoint τ => z.val.1) h
        simp [hlast] at hh
      right
      apply loopAdj_of_rel (toLoop_ne_of_ne_root τ hx hy0 hne)
      left
      refine Or.inr (Or.inl ⟨?_, Or.inr ⟨?_, ?_⟩⟩)
      · rw [toLoop_val_of_ne_root τ hx]
        exact hx
      · rw [toLoop_val_of_ne_root τ hx]
        exact hk
      · rw [toLoop_val_of_ne_root τ hx, toLoop_val_of_ne_root τ hy0]
        exact hlast

private theorem toLoop_eq_or_adj (τ : PlaneTree) {x y : LoopPrimePoint τ}
    (h : (loopPrimeGraph τ).Adj x y) :
    toLoop τ x = toLoop τ y ∨ (loopGraph τ).Adj (toLoop τ x) (toLoop τ y) := by
  rw [loopPrimeGraph, SimpleGraph.fromRel_adj] at h
  rcases h with ⟨_, h | h⟩
  · exact toLoop_eq_or_adj_of_rel τ h
  · rcases toLoop_eq_or_adj_of_rel τ h with heq | hadj
    · exact Or.inl heq.symm
    · exact Or.inr hadj.symm

private theorem dist_toLoop_le (τ : PlaneTree) (x y : LoopPrimePoint τ) :
    (loopGraph τ).dist (toLoop τ x) (toLoop τ y) ≤ (loopPrimeGraph τ).dist x y := by
  obtain ⟨p, hp⟩ := (loopPrimeGraph_connected τ).exists_walk_length_eq_dist x y
  have h := graph_dist_map_le (loopGraph_connected τ) (toLoop τ)
    (fun h => dist_le_one_of_eq_or_adj (toLoop_eq_or_adj τ h)) p
  rwa [hp] at h

private def rootPrime (τ : PlaneTree) : LoopPrimePoint τ := ⟨⟨[], isVertex_nil τ⟩⟩

private def rootFirst (τ : PlaneTree) (hk : 0 < childCount τ []) : LoopPoint τ :=
  ⟨⟨[0], isVertex_of_lt_childCount (isVertex_nil τ) hk⟩, Or.inl (List.cons_ne_nil 0 [])⟩

private def rootLast (τ : PlaneTree) (hk : 0 < childCount τ []) : LoopPoint τ :=
  ⟨⟨[childCount τ [] - 1], isVertex_of_lt_childCount (isVertex_nil τ) (by omega)⟩,
    Or.inl (List.cons_ne_nil _ _)⟩

private noncomputable def exceptionalEdge (τ : PlaneTree) : Sym2 (LoopPoint τ) :=
  if hk : 2 < childCount τ [] then
    s(rootFirst τ (by omega), rootLast τ (by omega))
  else
    let x := Classical.choice (LoopPoint.instNonempty τ)
    s(x, x)

private noncomputable def exceptionalCost (τ : PlaneTree) (x y : LoopPoint τ) : ℕ := by
  classical
  exact if s(x, y) = exceptionalEdge τ then 2 else 1

private noncomputable def exceptionalCount (τ : PlaneTree) (l : List (Sym2 (LoopPoint τ))) : ℕ := by
  classical
  exact l.count (exceptionalEdge τ)

private theorem rootFirst_ne_rootLast (τ : PlaneTree) (hk : 0 < childCount τ [])
    (hk2 : 2 < childCount τ []) : rootFirst τ hk ≠ rootLast τ hk := by
  intro h
  have hh := congrArg (fun z : LoopPoint τ => z.val.1) h
  simp [rootFirst, rootLast] at hh
  omega

private theorem ofLoop_injective (τ : PlaneTree) : Function.Injective (ofLoop τ) := by
  intro x y h
  apply LoopPoint.ext
  exact congrArg LoopPrimePoint.val h

private theorem ofLoop_step_of_rel (τ : PlaneTree) {x y : LoopPoint τ} (hne : x ≠ y)
    (h : loopRel τ x y) :
    (loopPrimeGraph τ).dist (ofLoop τ x) (ofLoop τ y) ≤
      exceptionalCost τ x y := by
  classical
  unfold exceptionalCost
  have good (hr : primeRel τ (ofLoop τ x) (ofLoop τ y)) :
      (loopPrimeGraph τ).dist (ofLoop τ x) (ofLoop τ y) ≤
        exceptionalCost τ x y := by
    have hadj : (loopPrimeGraph τ).Adj (ofLoop τ x) (ofLoop τ y) :=
      primeAdj_of_rel (fun he => hne (ofLoop_injective τ he)) (Or.inl hr)
    have hd := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    unfold exceptionalCost
    split_ifs <;> omega
  rcases h with ⟨p, a, hx, hy⟩ | ⟨hx0, hfirst | ⟨hk, hlast⟩⟩ | ⟨hk, hx, hy⟩
  · exact good (Or.inl ⟨p, a, hx, hy⟩)
  · exact good (Or.inr (Or.inl hfirst))
  · exact good (Or.inr (Or.inr ⟨hk, hlast⟩))
  · by_cases hk2 : 2 < childCount τ []
    · have he : s(x, y) = exceptionalEdge τ := by
        rw [exceptionalEdge, dite_eq_left hk2]
        apply Sym2.eq_iff.mpr
        left
        constructor <;> apply LoopPoint.ext <;> apply Subtype.ext
        · simpa [rootFirst] using hx
        · simpa [rootLast] using hy
      rw [ite_eq_left he]
      have hxne : ofLoop τ x ≠ rootPrime τ := by
        intro heq
        have hh := congrArg (fun z : LoopPrimePoint τ => z.val.1) heq
        simp [ofLoop, rootPrime, hx] at hh
      have hne' : rootPrime τ ≠ ofLoop τ y := by
        intro heq
        have hh := congrArg (fun z : LoopPrimePoint τ => z.val.1) heq
        simp [ofLoop, rootPrime, hy] at hh
      have h1 : (loopPrimeGraph τ).Adj (ofLoop τ x) (rootPrime τ) := by
        apply primeAdj_of_rel hxne
        right
        exact Or.inr (Or.inl (by simp [ofLoop, rootPrime, hx]))
      have h2 : (loopPrimeGraph τ).Adj (rootPrime τ) (ofLoop τ y) := by
        apply primeAdj_of_rel hne'
        left
        exact Or.inr (Or.inr ⟨by simpa [rootPrime] using hk, by simp [ofLoop, rootPrime, hy]⟩)
      have hd := SimpleGraph.dist_le (h1.toWalk.append h2.toWalk)
      simpa using hd
    · have he : s(x, y) ≠ exceptionalEdge τ := by
        intro he
        rw [exceptionalEdge, dite_eq_right hk2] at he
        rcases Sym2.eq_iff.mp he with ⟨hxd, hyd⟩ | ⟨hxd, hyd⟩ <;>
          exact hne (hxd.trans hyd.symm)
      rw [ite_eq_right he]
      have hk1 : childCount τ [] ≠ 1 := by
        intro hk1
        apply hne
        apply LoopPoint.ext
        apply Subtype.ext
        simp [hx, hy, hk1]
      have hk2' : childCount τ [] = 2 := by omega
      apply dist_le_one_of_eq_or_adj
      right
      apply primeAdj_of_rel (fun heq => hne (ofLoop_injective τ heq))
      left
      refine Or.inl ⟨[], 0, ?_, ?_⟩ <;> simp [ofLoop, hx, hy, hk2']

private theorem ofLoop_step (τ : PlaneTree) {x y : LoopPoint τ}
    (h : (loopGraph τ).Adj x y) :
    (loopPrimeGraph τ).dist (ofLoop τ x) (ofLoop τ y) ≤
      exceptionalCost τ x y := by
  classical
  rw [loopGraph, SimpleGraph.fromRel_adj] at h
  rcases h with ⟨hne, h | h⟩
  · exact ofLoop_step_of_rel τ hne h
  · rw [SimpleGraph.dist_comm]
    unfold exceptionalCost
    rw [Sym2.eq_swap]
    exact ofLoop_step_of_rel τ hne.symm h

private theorem ofLoop_dist_le_length_add_count (τ : PlaneTree) {x y : LoopPoint τ}
    (p : (loopGraph τ).Walk x y) :
    (loopPrimeGraph τ).dist (ofLoop τ x) (ofLoop τ y) ≤
      p.length + exceptionalCount τ p.edges := by
  classical
  unfold exceptionalCount
  induction p with
  | nil => simp
  | @cons u v w h p ih =>
    rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.edges_cons, List.count_cons]
    have ht := (loopPrimeGraph_connected τ).dist_triangle
      (u := ofLoop τ u) (v := ofLoop τ v) (w := ofLoop τ w)
    have hh := ofLoop_step τ h
    by_cases he : s(u, v) = exceptionalEdge τ <;>
      simp [he, exceptionalCost] at * <;> omega

private theorem dist_ofLoop_le_add_one (τ : PlaneTree) (x y : LoopPoint τ) :
    (loopPrimeGraph τ).dist (ofLoop τ x) (ofLoop τ y) ≤ (loopGraph τ).dist x y + 1 := by
  classical
  obtain ⟨p, hp⟩ := (loopGraph_connected τ).exists_walk_length_eq_dist x y
  have hpath := p.isPath_of_length_eq_dist hp
  have hc : exceptionalCount τ p.edges ≤ 1 := by
    unfold exceptionalCount
    exact List.nodup_iff_count_le_one.mp hpath.edges_nodup _
  have h := ofLoop_dist_le_length_add_count τ p
  omega

private theorem ofLoop_toLoop_eq_of_ne_root (τ : PlaneTree) {x : LoopPrimePoint τ}
    (hx : x.val.1 ≠ []) : ofLoop τ (toLoop τ x) = x := by
  apply LoopPrimePoint.ext
  simp [ofLoop, toLoop, hx]

private theorem dist_ofLoop_toLoop_le_one (τ : PlaneTree) (x : LoopPrimePoint τ) :
    (loopPrimeGraph τ).dist x (ofLoop τ (toLoop τ x)) ≤ 1 := by
  apply dist_le_one_of_eq_or_adj
  by_cases hx : x.val.1 = []
  · by_cases hs : τ.size = 1
    · left
      apply LoopPrimePoint.ext
      simp [ofLoop, toLoop, hx, hs]
    · right
      apply primeAdj_of_rel
      · intro heq
        have hh := congrArg (fun z : LoopPrimePoint τ => z.val.1) heq
        simp [ofLoop, toLoop, hx, hs] at hh
      · left
        exact Or.inr (Or.inl (by simp [ofLoop, toLoop, hx, hs]))
  · exact Or.inl (ofLoop_toLoop_eq_of_ne_root τ hx).symm

private theorem alternate_preimage (τ : PlaneTree) {x : LoopPrimePoint τ}
    (hx : x ≠ ofLoop τ (toLoop τ x)) :
    ∃ hk : 0 < childCount τ [], x = rootPrime τ ∧ toLoop τ x = rootFirst τ hk := by
  have hx0 : x.val.1 = [] := by
    by_contra hne
    exact hx (ofLoop_toLoop_eq_of_ne_root τ hne).symm
  have hs : τ.size ≠ 1 := by
    intro hs
    apply hx
    apply LoopPrimePoint.ext
    simp [ofLoop, toLoop, hx0, hs]
  have hv : τ.IsVertex ([] ++ [0]) := by
    simpa using isVertex_zero_of_size_ne_one hs
  have hk : 0 < childCount τ [] := lt_childCount_of_isVertex hv
  refine ⟨hk, ?_, ?_⟩
  · apply LoopPrimePoint.ext
    apply Subtype.ext
    simpa [rootPrime] using hx0
  · apply LoopPoint.ext
    apply Subtype.ext
    rw [toLoop_root_val τ hx0 hs]
    rfl

private theorem dist_right_ofLoop_le_add_one (τ : PlaneTree) (x : LoopPrimePoint τ)
    (v : LoopPoint τ) :
    (loopPrimeGraph τ).dist x (ofLoop τ v) ≤ (loopGraph τ).dist (toLoop τ x) v + 1 := by
  classical
  obtain ⟨p, hp⟩ := (loopGraph_connected τ).exists_walk_length_eq_dist (toLoop τ x) v
  have hpath := p.isPath_of_length_eq_dist hp
  by_cases hx : x = ofLoop τ (toLoop τ x)
  · have hc : exceptionalCount τ p.edges ≤ 1 := by
      unfold exceptionalCount
      exact List.nodup_iff_count_le_one.mp hpath.edges_nodup _
    have h := ofLoop_dist_le_length_add_count τ p
    calc
      (loopPrimeGraph τ).dist x (ofLoop τ v) =
          (loopPrimeGraph τ).dist (ofLoop τ (toLoop τ x)) (ofLoop τ v) :=
        congrArg (fun z => (loopPrimeGraph τ).dist z (ofLoop τ v)) hx
      _ ≤ (loopGraph τ).dist (toLoop τ x) v + 1 := by omega
  · obtain ⟨hk, hxroot, hxfirst⟩ := alternate_preimage τ hx
    cases p with
    | nil =>
        simpa using dist_ofLoop_toLoop_le_one τ x
    | @cons u w v huv p =>
        have hnot : toLoop τ x ∉ p.support :=
          (SimpleGraph.Walk.cons_isPath_iff _ _).mp hpath |>.2
        have hcount : exceptionalCount τ p.edges = 0 := by
          unfold exceptionalCount
          apply List.count_eq_zero.mpr
          intro he
          have hedge := p.edges_subset_edgeSet he
          have hndiag := (loopGraph τ).not_isDiag_of_mem_edgeSet hedge
          by_cases hk2 : 2 < childCount τ []
          · apply hnot
            apply SimpleGraph.Walk.mem_support_of_mem_edges he
            rw [exceptionalEdge, dite_eq_left hk2]
            simp [hxfirst]
          · apply hndiag
            simp [exceptionalEdge, hk2, Sym2.mk_isDiag_iff]
        have htail := ofLoop_dist_le_length_add_count τ p
        rw [hcount, add_zero] at htail
        have htri := (loopPrimeGraph_connected τ).dist_triangle
          (u := x) (v := ofLoop τ w) (w := ofLoop τ v)
        by_cases he : s(toLoop τ x, w) = exceptionalEdge τ
        · have hndiag : ¬(exceptionalEdge τ).IsDiag := by
            rw [← he]
            exact (loopGraph τ).not_isDiag_of_mem_edgeSet huv
          have hk2 : 2 < childCount τ [] := by
            by_contra hk2
            apply hndiag
            simp [exceptionalEdge, hk2, Sym2.mk_isDiag_iff]
          have hw : w = rootLast τ (by omega) := by
            rw [exceptionalEdge, dite_eq_left hk2, hxfirst, Sym2.eq_iff] at he
            rcases he with ⟨_, hw⟩ | ⟨hfirst, _⟩
            · exact hw
            · exact (rootFirst_ne_rootLast τ hk hk2 hfirst).elim
          have hstep : (loopPrimeGraph τ).dist x (ofLoop τ w) = 1 := by
            apply SimpleGraph.dist_eq_one_iff_adj.mpr
            rw [hxroot, hw]
            apply primeAdj_of_rel
            · intro heq
              have hh := congrArg (fun z : LoopPrimePoint τ => z.val.1) heq
              simp [rootPrime, ofLoop, rootLast] at hh
            · left
              exact Or.inr (Or.inr ⟨by simpa [rootPrime] using hk,
                by simp [rootPrime, ofLoop, rootLast]⟩)
          rw [← hp, SimpleGraph.Walk.length_cons]
          omega
        · have hstep := ofLoop_step τ huv
          simp [exceptionalCost, he] at hstep
          have hend := dist_ofLoop_toLoop_le_one τ x
          have htri' := (loopPrimeGraph_connected τ).dist_triangle
            (u := x) (v := ofLoop τ (toLoop τ x)) (w := ofLoop τ w)
          rw [← hp, SimpleGraph.Walk.length_cons]
          omega

private theorem dist_le_toLoop_add_one (τ : PlaneTree) (x y : LoopPrimePoint τ) :
    (loopPrimeGraph τ).dist x y ≤ (loopGraph τ).dist (toLoop τ x) (toLoop τ y) + 1 := by
  by_cases hxy : x = y
  · subst y
    simp
  by_cases hy : y = ofLoop τ (toLoop τ y)
  · calc
      (loopPrimeGraph τ).dist x y = (loopPrimeGraph τ).dist x (ofLoop τ (toLoop τ y)) :=
        congrArg (fun z => (loopPrimeGraph τ).dist x z) hy
      _ ≤ (loopGraph τ).dist (toLoop τ x) (toLoop τ y) + 1 :=
        dist_right_ofLoop_le_add_one τ x (toLoop τ y)
  · have hx : x = ofLoop τ (toLoop τ x) := by
      by_contra hx
      obtain ⟨_, hxroot, _⟩ := alternate_preimage τ hx
      obtain ⟨_, hyroot, _⟩ := alternate_preimage τ hy
      exact hxy (hxroot.trans hyroot.symm)
    calc
      (loopPrimeGraph τ).dist x y = (loopPrimeGraph τ).dist y x := SimpleGraph.dist_comm
      _ = (loopPrimeGraph τ).dist y (ofLoop τ (toLoop τ x)) :=
        congrArg (fun z => (loopPrimeGraph τ).dist y z) hx
      _ ≤ (loopGraph τ).dist (toLoop τ y) (toLoop τ x) + 1 :=
        dist_right_ofLoop_le_add_one τ y (toLoop τ x)
      _ = (loopGraph τ).dist (toLoop τ x) (toLoop τ y) + 1 := by
        rw [SimpleGraph.dist_comm]

/-- `toLoop` does not increase distances, and decreases them by at most `1`. -/
theorem toLoop_distortion_le_one (τ : PlaneTree) (x y : LoopPrimePoint τ) :
    0 ≤ dist x y - dist (toLoop τ x) (toLoop τ y) ∧
      dist x y - dist (toLoop τ x) (toLoop τ y) ≤ 1 := by
  have hlower := dist_toLoop_le τ x y
  have hupper := dist_le_toLoop_add_one τ x y
  have hreal : dist (toLoop τ x) (toLoop τ y) ≤ dist x y := by
    rw [dist_loopPrime_eq, dist_loop_eq]
    exact_mod_cast hlower
  have hreal' : dist x y ≤ dist (toLoop τ x) (toLoop τ y) + 1 := by
    rw [dist_loopPrime_eq, dist_loop_eq]
    exact_mod_cast hupper
  exact ⟨sub_nonneg.mpr hreal, by linarith⟩

/-- After scaling distances by `c`, `Loop′(τ)` and `Loop(τ)` are at Gromov–Hausdorff distance at
most `c` ([CurienKortchemski2014] l. 1044 states `≤ 2` before scaling; the sharper `c / 2` is not
claimed). -/
theorem ghDist_loopPrime_loop_le (τ : PlaneTree) (c : Set.Ioi (0 : ℝ)) :
    GromovHausdorff.ghDist (BGW.MetricMeasure.ScaledMetric c (LoopPrimePoint τ))
      (BGW.MetricMeasure.ScaledMetric c (LoopPoint τ)) ≤ c := by
  let : MeasurableSpace (LoopPrimePoint τ) := borel _
  let : MeasurableSpace (LoopPoint τ) := borel _
  let : BorelSpace (LoopPrimePoint τ) := ⟨rfl⟩
  let : BorelSpace (LoopPoint τ) := ⟨rfl⟩
  let μ : Measure (LoopPrimePoint τ) := Measure.dirac (rootPrime τ)
  let p : LoopPrimePoint τ → BGW.MetricMeasure.ScaledMetric c (LoopPrimePoint τ) :=
    BGW.MetricMeasure.ScaledMetric.toScaled c
  let q : LoopPrimePoint τ → BGW.MetricMeasure.ScaledMetric c (LoopPoint τ) :=
    fun x => BGW.MetricMeasure.ScaledMetric.toScaled c (toLoop τ x)
  have hp : Measurable p := measurable_of_finite _
  have hq : Measurable q := measurable_of_finite _
  have hps : Function.Surjective p := fun x =>
    ⟨BGW.MetricMeasure.ScaledMetric.ofScaled c x, rfl⟩
  have hqs : Function.Surjective q := by
    intro y
    obtain ⟨x, hx⟩ := toLoop_surjective τ (BGW.MetricMeasure.ScaledMetric.ofScaled c y)
    exact ⟨x, by simp [q, hx]⟩
  have hdis : ∀ s t, |dist (p s) (p t) - dist (q s) (q t)| ≤ 2 * ((c : ℝ) / 2) := by
    intro s t
    change |dist (BGW.MetricMeasure.ScaledMetric.toScaled c s)
      (BGW.MetricMeasure.ScaledMetric.toScaled c t) -
      dist (BGW.MetricMeasure.ScaledMetric.toScaled c (toLoop τ s))
      (BGW.MetricMeasure.ScaledMetric.toScaled c (toLoop τ t))| ≤ 2 * ((c : ℝ) / 2)
    simp only [BGW.MetricMeasure.ScaledMetric.dist_toScaled]
    rw [← mul_sub, abs_mul, abs_of_pos c.property]
    have h := toLoop_distortion_le_one τ s t
    have ha : |dist s t - dist (toLoop τ s) (toLoop τ t)| ≤ 1 :=
      abs_le.mpr ⟨by linarith [h.2], by linarith [h.1]⟩
    calc
      (c : ℝ) * |dist s t - dist (toLoop τ s) (toLoop τ t)| ≤ (c : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left ha c.property.le
      _ = 2 * ((c : ℝ) / 2) := by ring
  calc
    GromovHausdorff.ghDist (BGW.MetricMeasure.ScaledMetric c (LoopPrimePoint τ))
        (BGW.MetricMeasure.ScaledMetric c (LoopPoint τ)) ≤
      BGW.MetricMeasure.ghpDistance (μ.map p) (μ.map q) :=
      BGW.MetricMeasure.ghDist_le_ghpDistance _ _
    _ ≤ 2 * ((c : ℝ) / 2) := BGW.MetricMeasure.ghpDistance_map_le_of_distortion
      μ p q hp hq hps hqs (half_pos c.property) hdis
    _ = c := by ring

private theorem plant_size_ne_one (τ : PlaneTree) : (plant τ).size ≠ 1 := by
  simp only [plant, PlaneTree.size_node, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero]
  have := PlaneTree.size_pos τ
  omega

private theorem loopPlant_address (τ : PlaneTree) (x : LoopPoint (plant τ)) :
    ∃ u : List ℕ, x.val.1 = 0 :: u ∧ τ.IsVertex u := by
  have hx0 : x.val.1 ≠ [] := x.ok.resolve_right (plant_size_ne_one τ)
  cases h : x.val.1 with
  | nil => exact (hx0 h).elim
  | cons a u =>
    have hxv := x.val.property
    rw [h] at hxv
    cases a with
    | zero =>
        refine ⟨u, rfl, ?_⟩
        simpa [plant, PlaneTree.IsVertex] using hxv
    | succ a => simp [plant, PlaneTree.IsVertex] at hxv

private def ofPlant (τ : PlaneTree) (x : LoopPoint (plant τ)) : LoopPrimePoint τ :=
  ⟨x.val.1.tail, by
    obtain ⟨u, hu, hv⟩ := loopPlant_address τ x
    rw [hu]
    exact hv⟩

private theorem ofPlant_toPlant (τ : PlaneTree) (x : LoopPrimePoint τ) :
    ofPlant τ (toPlant τ x) = x := by
  apply LoopPrimePoint.ext
  apply Subtype.ext
  rfl

private theorem toPlant_ofPlant (τ : PlaneTree) (x : LoopPoint (plant τ)) :
    toPlant τ (ofPlant τ x) = x := by
  obtain ⟨u, hu, _⟩ := loopPlant_address τ x
  apply LoopPoint.ext
  apply Subtype.ext
  change 0 :: x.val.1.tail = x.val.1
  simp [hu]

/-- The planting map is a bijection. -/
theorem toPlant_bijective (τ : PlaneTree) : Function.Bijective (toPlant τ) := by
  constructor
  · intro x y h
    have hh := congrArg (ofPlant τ) h
    simpa only [ofPlant_toPlant] using hh
  · intro y
    exact ⟨ofPlant τ y, toPlant_ofPlant τ y⟩

private theorem childCount_plant_cons (τ : PlaneTree) (u : List ℕ) :
    childCount (plant τ) (0 :: u) = childCount τ u := by
  simp [childCount, plant, PlaneTree.fringe?]

private theorem childCount_plant_root (τ : PlaneTree) : childCount (plant τ) [] = 1 := by
  simp [childCount, plant]

private theorem toPlant_injective (τ : PlaneTree) : Function.Injective (toPlant τ) :=
  (toPlant_bijective τ).1

private theorem toPlant_loopRel_of_primeRel (τ : PlaneTree) {x y : LoopPrimePoint τ}
    (h : primeRel τ x y) : loopRel (plant τ) (toPlant τ x) (toPlant τ y) := by
  rcases h with ⟨p, a, hx, hy⟩ | hfirst | ⟨hk, hlast⟩
  · refine Or.inl ⟨0 :: p, a, ?_, ?_⟩
    · change 0 :: x.val.1 = (0 :: p) ++ [a]
      rw [hx]
      rfl
    · change 0 :: y.val.1 = (0 :: p) ++ [a + 1]
      rw [hy]
      rfl
  · refine Or.inr (Or.inl ⟨List.cons_ne_nil _ _, Or.inl ?_⟩)
    change 0 :: y.val.1 = (0 :: x.val.1) ++ [0]
    rw [hfirst]
    rfl
  · refine Or.inr (Or.inl ⟨List.cons_ne_nil _ _, Or.inr ⟨?_, ?_⟩⟩)
    · change 0 < childCount (plant τ) (0 :: x.val.1)
      rwa [childCount_plant_cons]
    · change 0 :: y.val.1 = (0 :: x.val.1) ++ [childCount (plant τ) (0 :: x.val.1) - 1]
      rw [childCount_plant_cons, hlast]
      rfl

private theorem primeRel_of_toPlant_loopRel (τ : PlaneTree) {x y : LoopPrimePoint τ}
    (hne : toPlant τ x ≠ toPlant τ y)
    (h : loopRel (plant τ) (toPlant τ x) (toPlant τ y)) : primeRel τ x y := by
  rcases h with ⟨p, a, hx, hy⟩ | ⟨_, hfirst | ⟨hk, hlast⟩⟩ | ⟨_, hx, hy⟩
  · change 0 :: x.val.1 = p ++ [a] at hx
    change 0 :: y.val.1 = p ++ [a + 1] at hy
    cases p with
    | nil => simp at hx hy
    | cons q p =>
        simp only [List.cons_append, List.cons.injEq] at hx hy
        exact Or.inl ⟨p, a, hx.2, hy.2⟩
  · refine Or.inr (Or.inl ?_)
    change 0 :: y.val.1 = (0 :: x.val.1) ++ [0] at hfirst
    simpa using hfirst
  · change 0 < childCount (plant τ) (0 :: x.val.1) at hk
    change 0 :: y.val.1 = (0 :: x.val.1) ++
      [childCount (plant τ) (0 :: x.val.1) - 1] at hlast
    rw [childCount_plant_cons] at hk hlast
    refine Or.inr (Or.inr ⟨hk, ?_⟩)
    change 0 :: y.val.1 = (0 :: x.val.1) ++ [childCount τ x.val.1 - 1] at hlast
    simpa using hlast
  · exfalso
    apply hne
    apply LoopPoint.ext
    apply Subtype.ext
    rw [hx, hy, childCount_plant_root]

private theorem toPlant_adj_iff (τ : PlaneTree) (x y : LoopPrimePoint τ) :
    (loopGraph (plant τ)).Adj (toPlant τ x) (toPlant τ y) ↔ (loopPrimeGraph τ).Adj x y := by
  constructor
  · intro h
    rw [loopGraph, SimpleGraph.fromRel_adj] at h
    rcases h with ⟨hne, h | h⟩
    · apply primeAdj_of_rel (fun he => hne (congrArg (toPlant τ) he))
      exact Or.inl (primeRel_of_toPlant_loopRel τ hne h)
    · apply primeAdj_of_rel (fun he => hne (congrArg (toPlant τ) he))
      exact Or.inr (primeRel_of_toPlant_loopRel τ hne.symm h)
  · intro h
    rw [loopPrimeGraph, SimpleGraph.fromRel_adj] at h
    rcases h with ⟨hne, h | h⟩
    · apply loopAdj_of_rel (fun he => hne (toPlant_injective τ he))
      exact Or.inl (toPlant_loopRel_of_primeRel τ h)
    · apply loopAdj_of_rel (fun he => hne (toPlant_injective τ he))
      exact Or.inr (toPlant_loopRel_of_primeRel τ h)

private theorem dist_toPlant_nat (τ : PlaneTree) (x y : LoopPrimePoint τ) :
    (loopGraph (plant τ)).dist (toPlant τ x) (toPlant τ y) = (loopPrimeGraph τ).dist x y := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := (loopPrimeGraph_connected τ).exists_walk_length_eq_dist x y
    have h := graph_dist_map_le (loopGraph_connected (plant τ)) (toPlant τ)
      (fun h => (SimpleGraph.dist_eq_one_iff_adj.mpr ((toPlant_adj_iff τ _ _).mpr h)).le) p
    rwa [hp] at h
  · obtain ⟨p, hp⟩ := (loopGraph_connected (plant τ)).exists_walk_length_eq_dist
      (toPlant τ x) (toPlant τ y)
    have h := graph_dist_map_le (loopPrimeGraph_connected τ) (ofPlant τ)
      (fun {a b} hab => by
        have hh : (loopGraph (plant τ)).Adj (toPlant τ (ofPlant τ a))
            (toPlant τ (ofPlant τ b)) := by simpa only [toPlant_ofPlant] using hab
        have hs := (toPlant_adj_iff τ _ _).mp hh
        exact (SimpleGraph.dist_eq_one_iff_adj.mpr hs).le) p
    rwa [hp] at h

/-- Planting: `Loop′(τ)` is isometric to `Loop(plant τ)` through `toPlant`. -/
theorem dist_loopPrime_plant (τ : PlaneTree) (x y : LoopPrimePoint τ) :
    dist (toPlant τ x) (toPlant τ y) = dist x y := by
  have h := dist_toPlant_nat τ x y
  rw [dist_loop_eq, dist_loopPrime_eq]
  exact_mod_cast h

private theorem approxMidpoints_scaled_of_graph {X : Type*} [MetricSpace X]
    {G : SimpleGraph X} (hG : G.Connected)
    (hdist : ∀ x y, dist x y = (G.dist x y : ℝ)) (c : Set.Ioi (0 : ℝ)) :
    BGW.ContinuumTrees.RealTree.ApproxMidpoints ((c : ℝ) / 2)
      (BGW.MetricMeasure.ScaledMetric c X) := by
  intro x y
  let x₀ : X := BGW.MetricMeasure.ScaledMetric.ofScaled c x
  let y₀ : X := BGW.MetricMeasure.ScaledMetric.ofScaled c y
  let D : ℕ := G.dist x₀ y₀
  obtain ⟨z, hxz, hzy⟩ := (hG x₀ y₀).exists_dist_eq_of_le
    (m := D / 2) (Nat.div_le_self _ _)
  have bound (a : ℕ) (ha : 2 * a ≤ D + 1) (ha' : D ≤ 2 * a + 1) :
      |(c : ℝ) * (a : ℝ) - (c : ℝ) * (D : ℝ) / 2| ≤ (c : ℝ) / 2 := by
    have har : 2 * (a : ℝ) ≤ (D : ℝ) + 1 := by exact_mod_cast ha
    have har' : (D : ℝ) ≤ 2 * (a : ℝ) + 1 := by exact_mod_cast ha'
    have hc := c.property
    have h1 := mul_le_mul_of_nonneg_left har hc.le
    have h2 := mul_le_mul_of_nonneg_left har' hc.le
    rw [abs_le]
    constructor <;> nlinarith
  refine ⟨BGW.MetricMeasure.ScaledMetric.toScaled c z, ?_, ?_⟩
  · rw [← BGW.MetricMeasure.ScaledMetric.toScaled_ofScaled c x,
      ← BGW.MetricMeasure.ScaledMetric.toScaled_ofScaled c y]
    simp only [BGW.MetricMeasure.ScaledMetric.dist_toScaled]
    simpa only [x₀, y₀, D, hdist, hxz] using bound (D / 2) (by omega) (by omega)
  · rw [← BGW.MetricMeasure.ScaledMetric.toScaled_ofScaled c x,
      ← BGW.MetricMeasure.ScaledMetric.toScaled_ofScaled c y]
    simp only [BGW.MetricMeasure.ScaledMetric.dist_toScaled]
    simpa only [x₀, y₀, D, hdist, hzy] using bound (D - D / 2) (by omega) (by omega)

/-- After scaling by `c`, `Loop′(τ)` has `c / 2`-approximate midpoints. -/
theorem approxMidpoints_loopPrime (τ : PlaneTree) (c : Set.Ioi (0 : ℝ)) :
    BGW.ContinuumTrees.RealTree.ApproxMidpoints ((c : ℝ) / 2)
      (BGW.MetricMeasure.ScaledMetric c (LoopPrimePoint τ)) := by
  exact approxMidpoints_scaled_of_graph (loopPrimeGraph_connected τ) (dist_loopPrime_eq τ) c

/-- After scaling by `c`, `Loop(τ)` has `c / 2`-approximate midpoints. -/
theorem approxMidpoints_loop (τ : PlaneTree) (c : Set.Ioi (0 : ℝ)) :
    BGW.ContinuumTrees.RealTree.ApproxMidpoints ((c : ℝ) / 2)
      (BGW.MetricMeasure.ScaledMetric c (LoopPoint τ)) := by
  exact approxMidpoints_scaled_of_graph (loopGraph_connected τ) (dist_loop_eq τ) c

end BGW.Looptrees
