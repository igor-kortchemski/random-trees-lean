/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Tree.Geometry
public import BGW.Graph.Distance
import Mathlib.Data.List.Induction

/-!
# The parent-child graph metric on plane-tree addresses

The simple graph uses the vertex-address subtype. Every vertex is connected to the root by
repeatedly removing the last address entry, and a walk through the longest common prefix has exactly
the LCA distance as its length. Conversely, every graph edge has LCA distance one,
so no shorter walk is possible.
-/

@[expose] public section

namespace BGW.PlaneTree

/-- The parent-child simple graph on the vertex-address subtype of `t`. -/
def vertexGraph (t : PlaneTree) : SimpleGraph t.Vertex :=
  SimpleGraph.fromRel fun u v => ∃ i, v.val = u.val ++ [i]

/-- Graph adjacency is precisely the parent-child relation in either direction, with distinct
endpoints. -/
theorem vertexGraph_adj_iff (t : PlaneTree) (u v : t.Vertex) :
    (vertexGraph t).Adj u v ↔
      u ≠ v ∧ ((∃ i, v.val = u.val ++ [i]) ∨ ∃ i, u.val = v.val ++ [i]) := by
  exact SimpleGraph.fromRel_adj _ _ _

private def vertexRoot (t : PlaneTree) : t.Vertex := ⟨[], ⟨t, rfl⟩⟩

private theorem reachable_from_root (t : PlaneTree) (u : List ℕ) (hu : t.IsVertex u) :
    (vertexGraph t).Reachable (vertexRoot t) ⟨u, hu⟩ := by
  induction u using List.reverseRecOn with
  | nil => exact SimpleGraph.Reachable.rfl
  | append_singleton v i ih =>
    have hv : t.IsVertex v := by
      have h := isVertex_dropLast hu
      simpa using h
    have hadj : (vertexGraph t).Adj (⟨v, hv⟩ : t.Vertex) ⟨v ++ [i], hu⟩ := by
      apply (vertexGraph_adj_iff t _ _).mpr
      refine ⟨?_, Or.inl ⟨i, rfl⟩⟩
      intro h
      have hl := congrArg (fun w : t.Vertex => w.val.length) h
      simp at hl
    exact (ih hv).trans hadj.reachable

/-- The parent-child graph is connected through the root address. -/
theorem vertexGraph_connected (t : PlaneTree) : (vertexGraph t).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  exact ⟨vertexRoot t, fun u => reachable_from_root t u.val u.property⟩

private theorem graphDist_eq_one_of_adj {t : PlaneTree} {u v : t.Vertex}
    (h : (vertexGraph t).Adj u v) : graphDist u.val v.val = 1 := by
  rw [vertexGraph_adj_iff] at h
  rcases h.2 with ⟨i, hi⟩ | ⟨i, hi⟩
  · rw [hi, graphDist_append_singleton]
  · rw [hi, graphDist_comm, graphDist_append_singleton]

private theorem graphDist_le_walk_length {t : PlaneTree} {u v : t.Vertex}
    (p : (vertexGraph t).Walk u v) : graphDist u.val v.val ≤ p.length := by
  induction p with
  | nil => simp
  | @cons u w v h p ih =>
    rw [SimpleGraph.Walk.length_cons]
    calc
      graphDist u.val v.val ≤ graphDist u.val w.val + graphDist w.val v.val :=
        graphDist_triangle _ _ _
      _ = 1 + graphDist w.val v.val := by rw [graphDist_eq_one_of_adj h]
      _ ≤ 1 + p.length := Nat.add_le_add_left ih 1
      _ = p.length + 1 := Nat.add_comm _ _

private theorem exists_walk_append (t : PlaneTree) (w s : List ℕ)
    (hw : t.IsVertex w) (hu : t.IsVertex (w ++ s)) :
    ∃ p : (vertexGraph t).Walk ⟨w ++ s, hu⟩ ⟨w, hw⟩, p.length = s.length := by
  unfold Vertex at *
  induction s using List.reverseRecOn with
  | nil =>
    have heq : (⟨w ++ [], hu⟩ : t.Vertex) = ⟨w, hw⟩ :=
      Subtype.ext (List.append_nil w)
    rw [heq]
    exact ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.length_nil⟩
  | append_singleton s i ih =>
    have hv : t.IsVertex (w ++ s) := by
      have h := isVertex_dropLast hu
      simpa using h
    have hadj : (vertexGraph t).Adj
        (⟨w ++ (s ++ [i]), hu⟩ : t.Vertex) ⟨w ++ s, hv⟩ := by
      apply (vertexGraph_adj_iff t _ _).mpr
      refine ⟨?_, Or.inr ⟨i, by simp only [List.append_assoc]⟩⟩
      intro h
      have hl := congrArg (fun z : t.Vertex => z.val.length) h
      simp only [List.length_append, List.length_singleton] at hl
      omega
    obtain ⟨p, hp⟩ := ih hv
    refine ⟨SimpleGraph.Walk.cons hadj p, ?_⟩
    calc
      (SimpleGraph.Walk.cons hadj p).length = p.length + 1 :=
        SimpleGraph.Walk.length_cons hadj p
      _ = s.length + 1 := by rw [hp]
      _ = (s ++ [i]).length := by simp

private theorem exists_walk_lca {t : PlaneTree} (u v : List ℕ)
    (hu : t.IsVertex u) (hv : t.IsVertex v) :
    ∃ p : (vertexGraph t).Walk ⟨u, hu⟩ ⟨v, hv⟩, p.length = graphDist u v := by
  unfold Vertex at *
  generalize hwdef : lca u v = w
  have hwu : w <+: u := by rw [← hwdef]; exact lca_prefix_left u v
  have hwv : w <+: v := by rw [← hwdef]; exact lca_prefix_right u v
  have hw : t.IsVertex w := by rw [← hwdef]; exact isVertex_lca hu hv
  obtain ⟨a, ha⟩ := hwu
  obtain ⟨b, hb⟩ := hwv
  subst u
  subst v
  obtain ⟨pu, hpu⟩ := exists_walk_append t w a hw hu
  obtain ⟨pv, hpv⟩ := exists_walk_append t w b hw hv
  refine ⟨pu.append pv.reverse, ?_⟩
  calc
    (pu.append pv.reverse).length = pu.length + pv.reverse.length :=
      SimpleGraph.Walk.length_append _ _
    _ = pu.length + pv.length := congrArg (pu.length + ·) (SimpleGraph.Walk.length_reverse pv)
    _ = a.length + b.length := by rw [hpu, hpv]
    _ = graphDist (w ++ a) (w ++ b) := by
      rw [graphDist, hwdef]
      simp only [List.length_append]
      omega

/-- Natural graph distance on the parent-child graph is exactly the address/LCA distance. -/
theorem vertexGraph_dist (t : PlaneTree) (u v : t.Vertex) :
    (vertexGraph t).dist u v = graphDist u.val v.val := by
  rcases u with ⟨u, hu⟩
  rcases v with ⟨v, hv⟩
  apply le_antisymm
  · obtain ⟨p, hp⟩ := exists_walk_lca u v hu hv
    rw [← hp]
    exact SimpleGraph.dist_le p
  · obtain ⟨p, hp⟩ := (vertexGraph_connected t).exists_walk_length_eq_dist ⟨u, hu⟩ ⟨v, hv⟩
    rw [← hp]
    exact graphDist_le_walk_length p

/-- The real cast of graph distance is exactly the `Vertex` metric. -/
theorem vertexGraph_dist_cast (t : PlaneTree) (u v : t.Vertex) :
    ((vertexGraph t).dist u v : ℝ) = dist u v := by
  rw [vertexGraph_dist, dist_vertex_eq_graphDist]

end BGW.PlaneTree
