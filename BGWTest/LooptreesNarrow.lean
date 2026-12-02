/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Looptrees

import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-!
# Narrow consumer examples: finite discrete looptrees

These examples import only the optional layer `BGW.Looptrees` from BGW. They are the test
examples of slice A (singleton, path, cherry, star and five-vertex trees, and the three-point path
obtained by planting), followed by uses of the coded distance bound, of the Gromov–Hausdorff
comparison of the two conventions (the bound `≤ 2` of [CurienKortchemski2014] at scale one)
and of approximate midpoints.
-/

@[expose] public section

open BGW.PlaneTree

namespace BGW.Looptrees.Examples

open BGW.Looptrees

/-- A point of `Loop′(τ)` from an address that is a vertex. -/
abbrev pt (τ : PlaneTree) (u : List ℕ) (h : τ.IsVertex u) : LoopPrimePoint τ := ⟨⟨u, h⟩⟩

/-- A point of `Loop(τ)` from a non-root address that is a vertex. -/
abbrev ept (τ : PlaneTree) (u : List ℕ) (h : τ.IsVertex u) (hu : u ≠ []) : LoopPoint τ :=
  ⟨⟨u, h⟩, Or.inl hu⟩

/-- The path with two vertices. -/
abbrev path2 : PlaneTree := PlaneTree.node [PlaneTree.leaf]

/-- The binary root with two leaves. -/
abbrev cherry : PlaneTree := PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf]

/-- The star with three leaves. -/
abbrev star3 : PlaneTree := PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf, PlaneTree.leaf]

/-- The tree `ρ → a, b; a → c, d` (addresses `[], [0], [0, 0], [0, 1], [1]`). -/
abbrev five : PlaneTree :=
  PlaneTree.node [PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf], PlaneTree.leaf]

private theorem prime_dist_one {τ : PlaneTree} {x y : LoopPrimePoint τ}
    (h : (loopPrimeGraph τ).Adj x y) : dist x y = 1 := by
  rw [dist_loopPrime_eq, SimpleGraph.dist_eq_one_iff_adj.mpr h]
  norm_num

private theorem loop_dist_one {τ : PlaneTree} {x y : LoopPoint τ}
    (h : (loopGraph τ).Adj x y) : dist x y = 1 := by
  rw [dist_loop_eq, SimpleGraph.dist_eq_one_iff_adj.mpr h]
  norm_num

private theorem prime_dist_two {τ : PlaneTree} {x y z : LoopPrimePoint τ}
    (hxy : (loopPrimeGraph τ).Adj x y) (hyz : (loopPrimeGraph τ).Adj y z)
    (hxz : x ≠ z) (hnadj : ¬(loopPrimeGraph τ).Adj x z) : dist x z = 2 := by
  have hlo : 1 < (loopPrimeGraph τ).dist x z :=
    (loopPrimeGraph_connected τ).one_lt_dist_of_ne_of_not_adj hxz hnadj
  have hhi : (loopPrimeGraph τ).dist x z ≤ 2 := by
    calc
      (loopPrimeGraph τ).dist x z ≤ (loopPrimeGraph τ).dist x y +
          (loopPrimeGraph τ).dist y z := (loopPrimeGraph_connected τ).dist_triangle
      _ = 2 := by
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr hxy,
          SimpleGraph.dist_eq_one_iff_adj.mpr hyz]
  have h : (loopPrimeGraph τ).dist x z = 2 := by omega
  rw [dist_loopPrime_eq, h]
  norm_num

private theorem loop_dist_two {τ : PlaneTree} {x y z : LoopPoint τ}
    (hxy : (loopGraph τ).Adj x y) (hyz : (loopGraph τ).Adj y z)
    (hxz : x ≠ z) (hnadj : ¬(loopGraph τ).Adj x z) : dist x z = 2 := by
  have hlo : 1 < (loopGraph τ).dist x z :=
    (loopGraph_connected τ).one_lt_dist_of_ne_of_not_adj hxz hnadj
  have hhi : (loopGraph τ).dist x z ≤ 2 := by
    calc
      (loopGraph τ).dist x z ≤ (loopGraph τ).dist x y +
          (loopGraph τ).dist y z := (loopGraph_connected τ).dist_triangle
      _ = 2 := by
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr hxy,
          SimpleGraph.dist_eq_one_iff_adj.mpr hyz]
  have h : (loopGraph τ).dist x z = 2 := by omega
  rw [dist_loop_eq, h]
  norm_num

-- (a) The one-vertex tree: both spaces are one point.
example : Fintype.card (LoopPrimePoint PlaneTree.leaf) = 1 ∧
    Fintype.card (LoopPoint PlaneTree.leaf) = 1 := by
  norm_num [card_loopPrimePoint, card_loopPoint, PlaneTree.size, PlaneForest.size, PlaneTree.leaf]

-- (b) Two vertices: `Loop′` is two points at distance `1`, `Loop` one point.
example : Fintype.card (LoopPrimePoint path2) = 2 ∧ Fintype.card (LoopPoint path2) = 1 ∧
    dist (pt path2 [] ⟨_, rfl⟩) (pt path2 [0] ⟨_, rfl⟩) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [card_loopPrimePoint, PlaneTree.size, PlaneForest.size, PlaneTree.leaf]
  · norm_num [card_loopPoint, PlaneTree.size, PlaneForest.size, PlaneTree.leaf]
  · apply prime_dist_one
    rw [loopPrimeGraph, SimpleGraph.fromRel_adj]
    refine ⟨?_, Or.inl (Or.inr (Or.inl rfl))⟩
    intro h
    have ha := congrArg (fun x : LoopPrimePoint path2 => x.val.1) h
    simp at ha

-- (c, d) Binary root with two leaves: `Loop′` is a triangle; `Loop` is two points at distance
-- `1` (the closing edge of the root cycle coincides with the sibling edge).
example : dist (pt cherry [] ⟨_, rfl⟩) (pt cherry [0] ⟨_, rfl⟩) = 1 ∧
    dist (pt cherry [] ⟨_, rfl⟩) (pt cherry [1] ⟨_, rfl⟩) = 1 ∧
    dist (pt cherry [0] ⟨_, rfl⟩) (pt cherry [1] ⟨_, rfl⟩) = 1 ∧
    Fintype.card (LoopPoint cherry) = 2 ∧
    dist (ept cherry [0] ⟨_, rfl⟩ (List.cons_ne_nil _ _))
      (ept cherry [1] ⟨_, rfl⟩ (List.cons_ne_nil _ _)) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply prime_dist_one
    rw [loopPrimeGraph, SimpleGraph.fromRel_adj]
    refine ⟨?_, Or.inl (Or.inr (Or.inl rfl))⟩
    intro h
    have ha := congrArg (fun x : LoopPrimePoint cherry => x.val.1) h
    simp at ha
  · apply prime_dist_one
    rw [loopPrimeGraph, SimpleGraph.fromRel_adj]
    refine ⟨?_, Or.inl (Or.inr (Or.inr ⟨by decide, rfl⟩))⟩
    intro h
    have ha := congrArg (fun x : LoopPrimePoint cherry => x.val.1) h
    simp at ha
  · apply prime_dist_one
    rw [loopPrimeGraph, SimpleGraph.fromRel_adj]
    refine ⟨?_, Or.inl (Or.inl ⟨[], 0, rfl, rfl⟩)⟩
    intro h
    have ha := congrArg (fun x : LoopPrimePoint cherry => x.val.1) h
    simp at ha
  · norm_num [card_loopPoint, PlaneTree.size, PlaneForest.size, PlaneTree.leaf]
  · apply loop_dist_one
    rw [loopGraph, SimpleGraph.fromRel_adj]
    refine ⟨?_, Or.inl (Or.inl ⟨[], 0, rfl, rfl⟩)⟩
    intro h
    have ha := congrArg (fun x : LoopPoint cherry => x.val.1) h
    simp at ha

-- Star with three leaves: `Loop′` is a 4-cycle, `Loop` a triangle.
example : dist (pt star3 [] ⟨_, rfl⟩) (pt star3 [1] ⟨_, rfl⟩) = 2 ∧
    dist (pt star3 [0] ⟨_, rfl⟩) (pt star3 [2] ⟨_, rfl⟩) = 2 ∧
    dist (ept star3 [0] ⟨_, rfl⟩ (List.cons_ne_nil _ _))
      (ept star3 [2] ⟨_, rfl⟩ (List.cons_ne_nil _ _)) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · apply prime_dist_two (y := pt star3 [0] ⟨_, rfl⟩)
    · rw [loopPrimeGraph, SimpleGraph.fromRel_adj]
      refine ⟨?_, Or.inl (Or.inr (Or.inl rfl))⟩
      intro h
      have ha := congrArg (fun x : LoopPrimePoint star3 => x.val.1) h
      simp at ha
    · rw [loopPrimeGraph, SimpleGraph.fromRel_adj]
      refine ⟨?_, Or.inl (Or.inl ⟨[], 0, rfl, rfl⟩)⟩
      intro h
      have ha := congrArg (fun x : LoopPrimePoint star3 => x.val.1) h
      simp at ha
    · intro h
      have ha := congrArg (fun x : LoopPrimePoint star3 => x.val.1) h
      simp at ha
    · rw [loopPrimeGraph, SimpleGraph.fromRel_adj]
      rintro ⟨_, h | h⟩
      · rcases h with ⟨p, a, hx, hy⟩ | hf | ⟨hk, hl⟩
        · cases p <;> simp_all
        · simp at hf
        · simp [childCount, PlaneTree.leaf] at hl
      · rcases h with ⟨p, a, hx, hy⟩ | hf | ⟨hk, hl⟩
        · cases p <;> simp_all
        · simp at hf
        · simp [childCount, PlaneTree.leaf] at hl
  · apply prime_dist_two (y := pt star3 [1] ⟨_, rfl⟩)
    · rw [loopPrimeGraph, SimpleGraph.fromRel_adj]
      refine ⟨?_, Or.inl (Or.inl ⟨[], 0, rfl, rfl⟩)⟩
      intro h
      have ha := congrArg (fun x : LoopPrimePoint star3 => x.val.1) h
      simp at ha
    · rw [loopPrimeGraph, SimpleGraph.fromRel_adj]
      refine ⟨?_, Or.inl (Or.inl ⟨[], 1, rfl, rfl⟩)⟩
      intro h
      have ha := congrArg (fun x : LoopPrimePoint star3 => x.val.1) h
      simp at ha
    · intro h
      have ha := congrArg (fun x : LoopPrimePoint star3 => x.val.1) h
      simp at ha
    · rw [loopPrimeGraph, SimpleGraph.fromRel_adj]
      rintro ⟨_, h | h⟩ <;>
        rcases h with ⟨p, a, hx, hy⟩ | hf | ⟨hk, hl⟩
      · cases p <;> simp_all
      · simp at hf
      · simp at hl
      · cases p <;> simp_all
      · simp at hf
      · simp at hl
  · apply loop_dist_one
    rw [loopGraph, SimpleGraph.fromRel_adj]
    refine ⟨?_, Or.inl (Or.inr (Or.inr ⟨by decide, rfl, by decide⟩))⟩
    intro h
    have ha := congrArg (fun x : LoopPoint star3 => x.val.1) h
    simp at ha

-- Five vertices: `d′(c, b) = 2`, `d′(c, d) = 1`, `d′(ρ, d) = 2`; in `Loop`, `d(e_c, e_b) = 2`.
example : dist (pt five [0, 0] ⟨_, rfl⟩) (pt five [1] ⟨_, rfl⟩) = 2 ∧
    dist (pt five [0, 0] ⟨_, rfl⟩) (pt five [0, 1] ⟨_, rfl⟩) = 1 ∧
    dist (pt five [] ⟨_, rfl⟩) (pt five [0, 1] ⟨_, rfl⟩) = 2 ∧
    dist (ept five [0, 0] ⟨_, rfl⟩ (List.cons_ne_nil _ _))
      (ept five [1] ⟨_, rfl⟩ (List.cons_ne_nil _ _)) = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply prime_dist_two (y := pt five [0] ⟨_, rfl⟩)
    · rw [loopPrimeGraph, SimpleGraph.fromRel_adj]
      refine ⟨?_, Or.inr (Or.inr (Or.inl rfl))⟩
      intro h
      have ha := congrArg (fun x : LoopPrimePoint five => x.val.1) h
      simp at ha
    · rw [loopPrimeGraph, SimpleGraph.fromRel_adj]
      refine ⟨?_, Or.inl (Or.inl ⟨[], 0, rfl, rfl⟩)⟩
      intro h
      have ha := congrArg (fun x : LoopPrimePoint five => x.val.1) h
      simp at ha
    · intro h
      have ha := congrArg (fun x : LoopPrimePoint five => x.val.1) h
      simp at ha
    · rw [loopPrimeGraph, SimpleGraph.fromRel_adj]
      rintro ⟨_, h | h⟩ <;>
        rcases h with ⟨p, a, hx, hy⟩ | hf | ⟨hk, hl⟩
      · have hlen := congrArg List.length hx
        have hlen' := congrArg List.length hy
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen hlen'
        omega
      · simp at hf
      · simp at hl
      · have hlen := congrArg List.length hx
        have hlen' := congrArg List.length hy
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen hlen'
        omega
      · simp at hf
      · simp at hl
  · apply prime_dist_one
    rw [loopPrimeGraph, SimpleGraph.fromRel_adj]
    refine ⟨?_, Or.inl (Or.inl ⟨[0], 0, rfl, rfl⟩)⟩
    intro h
    have ha := congrArg (fun x : LoopPrimePoint five => x.val.1) h
    simp at ha
  · apply prime_dist_two (y := pt five [0] ⟨_, rfl⟩)
    · rw [loopPrimeGraph, SimpleGraph.fromRel_adj]
      refine ⟨?_, Or.inl (Or.inr (Or.inl rfl))⟩
      intro h
      have ha := congrArg (fun x : LoopPrimePoint five => x.val.1) h
      simp at ha
    · rw [loopPrimeGraph, SimpleGraph.fromRel_adj]
      refine ⟨?_, Or.inl (Or.inr (Or.inr ⟨by decide, rfl⟩))⟩
      intro h
      have ha := congrArg (fun x : LoopPrimePoint five => x.val.1) h
      simp at ha
    · intro h
      have ha := congrArg (fun x : LoopPrimePoint five => x.val.1) h
      simp at ha
    · rw [loopPrimeGraph, SimpleGraph.fromRel_adj]
      rintro ⟨_, h | h⟩ <;>
        rcases h with ⟨p, a, hx, hy⟩ | hf | ⟨hk, hl⟩
      · cases p <;> simp_all
      · simp at hf
      · simp [childCount, PlaneTree.leaf] at hl
      · cases p <;> simp_all
      · simp at hf
      · simp [childCount, PlaneTree.leaf] at hl
  · apply loop_dist_two (y := ept five [0] ⟨_, rfl⟩ (List.cons_ne_nil _ _))
    · rw [loopGraph, SimpleGraph.fromRel_adj]
      refine ⟨?_, Or.inr (Or.inr (Or.inl ⟨by decide, Or.inl rfl⟩))⟩
      intro h
      have ha := congrArg (fun x : LoopPoint five => x.val.1) h
      simp at ha
    · rw [loopGraph, SimpleGraph.fromRel_adj]
      refine ⟨?_, Or.inl (Or.inl ⟨[], 0, rfl, rfl⟩)⟩
      intro h
      have ha := congrArg (fun x : LoopPoint five => x.val.1) h
      simp at ha
    · intro h
      have ha := congrArg (fun x : LoopPoint five => x.val.1) h
      simp at ha
    · rw [loopGraph, SimpleGraph.fromRel_adj]
      rintro ⟨_, h | h⟩ <;>
        rcases h with ⟨p, a, hx, hy⟩ | ⟨hxne, hf | ⟨hk, hl⟩⟩ | ⟨hk, hx, hy⟩
      · have hlen := congrArg List.length hx
        have hlen' := congrArg List.length hy
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen hlen'
        omega
      · simp at hf
      · simp at hl
      · simp at hx hy
      · have hlen := congrArg List.length hx
        have hlen' := congrArg List.length hy
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen hlen'
        omega
      · simp at hf
      · simp at hl
      · simp at hx hy

-- Planting the 3-vertex path (4 vertices, 3 edges): `Loop` is the path of three points.
example : Fintype.card (LoopPoint (plant (PlaneTree.node [path2]))) = 3 ∧
    dist (ept (plant (PlaneTree.node [path2])) [0] ⟨_, rfl⟩ (List.cons_ne_nil _ _))
      (ept (plant (PlaneTree.node [path2])) [0, 0] ⟨_, rfl⟩ (List.cons_ne_nil _ _)) = 1 ∧
    dist (ept (plant (PlaneTree.node [path2])) [0] ⟨_, rfl⟩ (List.cons_ne_nil _ _))
      (ept (plant (PlaneTree.node [path2])) [0, 0, 0] ⟨_, rfl⟩ (List.cons_ne_nil _ _)) = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [card_loopPoint, plant, path2]
  · have h := dist_loopPrime_plant (PlaneTree.node [path2])
      (pt (PlaneTree.node [path2]) [] ⟨_, rfl⟩)
      (pt (PlaneTree.node [path2]) [0] ⟨_, rfl⟩)
    change dist (ept (plant (PlaneTree.node [path2])) [0] ⟨_, rfl⟩ (List.cons_ne_nil _ _))
        (ept (plant (PlaneTree.node [path2])) [0, 0] ⟨_, rfl⟩ (List.cons_ne_nil _ _)) =
      dist (pt (PlaneTree.node [path2]) [] ⟨_, rfl⟩)
        (pt (PlaneTree.node [path2]) [0] ⟨_, rfl⟩) at h
    rw [h]
    apply prime_dist_one
    rw [loopPrimeGraph, SimpleGraph.fromRel_adj]
    refine ⟨?_, Or.inl (Or.inr (Or.inl rfl))⟩
    intro heq
    have ha := congrArg (fun x : LoopPrimePoint (PlaneTree.node [path2]) => x.val.1) heq
    simp at ha
  · have h := dist_loopPrime_plant (PlaneTree.node [path2])
      (pt (PlaneTree.node [path2]) [] ⟨_, rfl⟩)
      (pt (PlaneTree.node [path2]) [0, 0] ⟨_, rfl⟩)
    change dist (ept (plant (PlaneTree.node [path2])) [0] ⟨_, rfl⟩ (List.cons_ne_nil _ _))
        (ept (plant (PlaneTree.node [path2])) [0, 0, 0] ⟨_, rfl⟩ (List.cons_ne_nil _ _)) =
      dist (pt (PlaneTree.node [path2]) [] ⟨_, rfl⟩)
        (pt (PlaneTree.node [path2]) [0, 0] ⟨_, rfl⟩) at h
    rw [h]
    apply prime_dist_two (y := pt (PlaneTree.node [path2]) [0] ⟨_, rfl⟩)
    · rw [loopPrimeGraph, SimpleGraph.fromRel_adj]
      refine ⟨?_, Or.inl (Or.inr (Or.inl rfl))⟩
      intro heq
      have ha := congrArg (fun x : LoopPrimePoint (PlaneTree.node [path2]) => x.val.1) heq
      simp at ha
    · rw [loopPrimeGraph, SimpleGraph.fromRel_adj]
      refine ⟨?_, Or.inl (Or.inr (Or.inl rfl))⟩
      intro heq
      have ha := congrArg (fun x : LoopPrimePoint (PlaneTree.node [path2]) => x.val.1) heq
      simp at ha
    · intro heq
      have ha := congrArg (fun x : LoopPrimePoint (PlaneTree.node [path2]) => x.val.1) heq
      simp at ha
    · rw [loopPrimeGraph, SimpleGraph.fromRel_adj]
      rintro ⟨_, h | h⟩ <;>
        rcases h with ⟨p, a, hx, hy⟩ | hf | ⟨hk, hl⟩
      · cases p <;> simp_all
      · simp at hf
      · simp [childCount] at hl
      · cases p <;> simp_all
      · simp at hf
      · simp [childCount] at hl

end BGW.Looptrees.Examples

namespace BGW.Looptrees.Examples

open BGW.Looptrees

/-- The coded upper bound along an ancestral line, read off the Łukasiewicz path and the heights. -/
example (τ : PlaneTree) (i j : Fin τ.size) (h : (τ.dfsEquiv i).1 <+: (τ.dfsEquiv j).1) :
    ((loopPrimeGraph τ).dist ⟨τ.dfsEquiv i⟩ ⟨τ.dfsEquiv j⟩ : ℤ) ≤
      (τ.height j : ℤ) - τ.height i + τ.lukasiewicz j - τ.lukasiewicz i :=
  dist_loopPrime_le_of_prefix τ i j h

/-- [CurienKortchemski2014], l. 1044, at scale one: `Loop′(τ)` and `Loop(τ)` are at
Gromov–Hausdorff distance at most `2`. -/
example (τ : PlaneTree) :
    GromovHausdorff.ghDist
        (BGW.MetricMeasure.ScaledMetric ⟨1, Set.mem_Ioi.2 one_pos⟩ (LoopPrimePoint τ))
        (BGW.MetricMeasure.ScaledMetric ⟨1, Set.mem_Ioi.2 one_pos⟩ (LoopPoint τ)) ≤ 2 :=
  (ghDist_loopPrime_loop_le τ _).trans (by norm_num)

/-- After scaling by `c`, both conventions have `c / 2`-approximate midpoints. -/
example (τ : PlaneTree) (c : Set.Ioi (0 : ℝ)) :
    BGW.ContinuumTrees.RealTree.ApproxMidpoints ((c : ℝ) / 2)
        (BGW.MetricMeasure.ScaledMetric c (LoopPrimePoint τ)) ∧
      BGW.ContinuumTrees.RealTree.ApproxMidpoints ((c : ℝ) / 2)
        (BGW.MetricMeasure.ScaledMetric c (LoopPoint τ)) :=
  ⟨approxMidpoints_loopPrime τ c, approxMidpoints_loop τ c⟩

end BGW.Looptrees.Examples
