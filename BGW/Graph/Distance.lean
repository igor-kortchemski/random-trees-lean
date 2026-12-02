/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Distances in simple graphs

This module provides a metric-space structure for connected simple graphs, a Lipschitz bound
for real-valued functions on their vertices, and the existence of vertices at prescribed
intermediate distances along shortest walks.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- The path metric of a connected simple graph: the real cast of `SimpleGraph.dist`. -/
@[instance_reducible] noncomputable def Connected.metricSpace (hG : G.Connected) :
    MetricSpace V where
  dist u v := (G.dist u v : ℝ)
  dist_self u := by simp
  dist_comm u v := by rw [SimpleGraph.dist_comm]
  dist_triangle u v w := by exact_mod_cast hG.dist_triangle
  eq_of_dist_eq_zero {u v} h := hG.dist_eq_zero_iff.1 (by exact_mod_cast h)

/-- A function that changes by at most `1` along every edge changes by at most the graph
distance between reachable vertices. -/
protected theorem Reachable.abs_sub_le_dist {f : V → ℝ} (hf : ∀ x y, G.Adj x y → |f x - f y| ≤ 1)
    {u v : V} (huv : G.Reachable u v) : |f u - f v| ≤ G.dist u v := by
  obtain ⟨p, hp⟩ := huv.exists_walk_length_eq_dist
  rw [← hp]
  clear huv hp
  induction p with
  | nil => simp
  | @cons u v w h p ih =>
    rw [Walk.length_cons, Nat.cast_add, Nat.cast_one]
    calc
      |f u - f w| ≤ |f u - f v| + |f v - f w| := abs_sub_le _ _ _
      _ ≤ 1 + p.length := add_le_add (hf u v h) ih
      _ = p.length + 1 := add_comm _ _

/-- Between reachable vertices, every intermediate distance is attained by a vertex that splits
the distance. -/
protected theorem Reachable.exists_dist_eq_of_le {u v : V} (huv : G.Reachable u v) {m : ℕ}
    (hm : m ≤ G.dist u v) : ∃ z, G.dist u z = m ∧ G.dist z v = G.dist u v - m := by
  obtain ⟨p, hp⟩ := huv.exists_walk_length_eq_dist
  refine ⟨p.getVert m, ?_, ?_⟩
  · rw [← length_eq_dist_of_subwalk hp (Walk.isSubwalk_take p m)]
    simp [hp, Nat.min_eq_left hm]
  · rw [← length_eq_dist_of_subwalk hp (Walk.isSubwalk_drop p m)]
    simp [hp]

end SimpleGraph
