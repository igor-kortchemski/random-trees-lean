/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Graph.Distance
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! Shortest paths and nearest points for discrete tree gluing. -/

namespace BGW.ContinuumTrees.RealTree.DiscreteGluingAux

open SimpleGraph

variable {V W : Type*} {G : SimpleGraph V}

noncomputable def treePath (hG : G.IsTree) (u v : V) : G.Walk u v :=
  (hG.connected.exists_path_of_dist u v).choose

theorem treePath_isPath (hG : G.IsTree) (u v : V) : (treePath hG u v).IsPath :=
  (hG.connected.exists_path_of_dist u v).choose_spec.1

theorem treePath_length (hG : G.IsTree) (u v : V) : (treePath hG u v).length = G.dist u v :=
  (hG.connected.exists_path_of_dist u v).choose_spec.2

theorem treePath_eq (hG : G.IsTree) {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    treePath hG u v = p :=
  (hG.existsUnique_path u v).unique (treePath_isPath hG u v) hp

theorem dist_add_of_mem (hG : G.IsTree) {u v z : V}
    (hz : z ∈ (treePath hG u v).support) : G.dist u z + G.dist z v = G.dist u v := by
  classical
  let p := treePath hG u v
  have hl := length_eq_dist_of_subwalk (p₁ := p) (treePath_length hG u v)
    (p.isSubwalk_takeUntil hz)
  have hr := length_eq_dist_of_subwalk (p₁ := p) (treePath_length hG u v)
    (p.isSubwalk_dropUntil hz)
  rw [← hl, ← hr, ← Walk.length_append, p.take_spec, treePath_length]

theorem mem_walk_of_mem_treePath (hG : G.IsTree) {u v z : V}
    (hz : z ∈ (treePath hG u v).support) (p : G.Walk u v) : z ∈ p.support := by
  classical
  rw [treePath_eq hG p.bypass_isPath] at hz
  exact p.support_bypass_subset_support hz

theorem dist_add_of_mem_left (hG : G.IsTree) {a b v z : V}
    (hv : G.dist a v + G.dist v b = G.dist a b)
    (hz : z ∈ (treePath hG a v).support) : G.dist a z + G.dist z b = G.dist a b := by
  have hd := dist_add_of_mem hG hz
  have h₁ := hG.connected.dist_triangle (u := a) (v := z) (w := b)
  have h₂ := hG.connected.dist_triangle (u := z) (v := v) (w := b)
  omega

theorem dist_add_of_min (hG : G.IsTree) {S : Set V}
    (hS : ∀ a ∈ S, ∀ b ∈ S, ∀ z ∈ (treePath hG a b).support, z ∈ S)
    {u p w : V} (hp : p ∈ S) (hw : w ∈ S)
    (hmin : ∀ z ∈ S, G.dist p u ≤ G.dist z u) :
    G.dist u p + G.dist p w = G.dist u w := by
  let a := treePath hG u p
  let b := treePath hG p w
  have hb := treePath_isPath hG p w
  have htail : p ∉ b.support.tail := by
    have hn := hb.support_nodup
    change b.support.Nodup at hn
    rw [← b.cons_tail_support, List.nodup_cons] at hn
    exact hn.1
  have hdisj : a.support.Disjoint b.support.tail := by
    intro z hza hzb
    have hz : z ∈ S := hS p hp w hw z (List.mem_of_mem_tail hzb)
    have hdist := dist_add_of_mem hG hza
    have hle := hmin z hz
    rw [G.dist_comm (u := p), G.dist_comm (u := z)] at hle
    have hzp : z = p := hG.connected.dist_eq_zero_iff.mp (by omega)
    exact htail (hzp ▸ hzb)
  have hpath : (a.append b).IsPath :=
    (Walk.isPath_append a b).mpr ⟨treePath_isPath hG u p, hb.tail, hdisj⟩
  rw [← treePath_length hG u w, treePath_eq hG hpath, Walk.length_append,
    treePath_length, treePath_length]

theorem reachable_map_walk (f : V → W) {u v : V} (p : G.Walk u v) :
    (G.map f).Reachable (f u) (f v) := by
  induction p with
  | nil => exact Reachable.refl _
  | @cons a b c hab p ih =>
    by_cases he : f a = f b
    · exact he.symm ▸ ih
    · exact (map_adj_apply' hab he).reachable.trans ih

theorem dist_map_le (hG : G.Connected) (f : V → W) (hmap : (G.map f).Connected)
    (u v : V) : (G.map f).dist (f u) (f v) ≤ G.dist u v := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
  rw [← hp]
  clear hp
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
    have hab' : (G.map f).dist (f a) (f b) ≤ 1 := by
      by_cases he : f a = f b
      · simp [he]
      · exact (dist_eq_one_iff_adj.mpr (map_adj_apply' hab he)).le
    have htri := hmap.dist_triangle (u := f a) (v := f b) (w := f c)
    rw [Walk.length_cons]
    omega

end BGW.ContinuumTrees.RealTree.DiscreteGluingAux
