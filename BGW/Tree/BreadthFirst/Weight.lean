/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Tree.BreadthFirst.Decode
public import BGW.Tree.WalkWeight
public import Mathlib.Basic.ENNReal.Operations

/-!
# Degree-product weights in breadth-first order

Breadth-first traversal permutes the degree factors of a tree weight. There is one offspring-mass
factor per processed vertex, with no normalization or criticality assumption.

Provenance: statements and proofs adapted from the critical-trees project (arXiv:2311.06163) at
revision `96b7595`, `CriticalTrees/Tree/BreadthFirst.lean` and `BreadthFirstDecode.lean`, retargeted
to BGW's `PlaneTree`.
-/

@[expose] public section

namespace BGW.PlaneForest

open scoped ENNReal

/-- FIFO traversal preserves the product of offspring masses, with one factor per processed vertex
and no probability normalization or criticality assumption. -/
theorem prod_breadthFirstDegrees (p : ℕ → ℝ≥0∞) (ts : PlaneForest) :
    ((breadthFirstDegrees ts).map p).prod = (ts.map (PlaneTree.weight p)).prod := by
  induction ts using breadthFirst.induct with
  | case1 => simp [breadthFirstDegrees]
  | case2 t ts ih =>
    rw [queueStep_cons] at ih
    rw [breadthFirstDegrees_cons, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
      ih, List.map_append, List.prod_append]
    have ht : PlaneTree.weight p t =
        p t.rootDegree * (t.children.map (PlaneTree.weight p)).prod := by
      calc
        PlaneTree.weight p t = PlaneTree.weight p (PlaneTree.node t.children) := by
          rw [PlaneTree.node_children]
        _ = p t.children.length * (t.children.map (PlaneTree.weight p)).prod :=
          PlaneTree.weight_node _ _
        _ = p t.rootDegree * (t.children.map (PlaneTree.weight p)).prod := rfl
    rw [ht]
    ac_rfl

end BGW.PlaneForest

namespace BGW.PlaneTree

open scoped ENNReal

/-- The singleton-tree BFS degree product is exactly the existing tree weight. -/
theorem prod_breadthFirstDegrees (p : ℕ → ℝ≥0∞) (t : PlaneTree) :
    ((PlaneForest.breadthFirstDegrees [t]).map p).prod = weight p t := by
  simpa using PlaneForest.prod_breadthFirstDegrees p [t]

/-- The BFS increment word has the same genuine walk weight as the existing tree weight, with one
offspring-mass factor per processed vertex. -/
theorem walkWeight_breadthFirstIncrements (p : ℕ → ℝ≥0∞) (t : PlaneTree) :
    walkWeight p (PlaneForest.breadthFirstIncrements [t]) = weight p t := by
  have h : (fun a : ℤ => p (a + 1).toNat) ∘ (fun d : ℕ => (d : ℤ) - 1) = p := by
    funext d
    simp
  rw [walkWeight, PlaneForest.breadthFirstIncrements, List.map_map, h]
  exact prod_breadthFirstDegrees p t

end BGW.PlaneTree
