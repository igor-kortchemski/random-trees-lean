/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Looptrees.DominantCycle
import BGW.Probability.RandomWalk.NegativeDriftPathTV

/-!
# DFS estimates for removing a large-degree vertex
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace BGW.Looptrees.TailTreeMaximumGeometry

open BGW.Probability.RandomWalk

private theorem sum_map_range_tailTreeMaximum (f : ℕ → ℤ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

private theorem walkPath_eq_sum_take_tailTreeMaximum {ω : ℕ → ℤ} {t : PlaneTree}
    (h : (List.range t.size).map ω = t.increments) {k : ℕ} (hk : k ≤ t.size) :
    walkPath ω k = (t.increments.take k).sum := by
  rw [← h, ← List.map_take, List.take_range, min_eq_left hk]
  exact (sum_map_range_tailTreeMaximum ω k).symm

private theorem increment_at_vertex {t : PlaneTree} {ω : ℕ → ℤ} {i : ℕ} {u : List ℕ}
    (hcode : (List.range t.size).map ω = t.increments)
    (hi : t.vertices[i]? = some u) :
    ω i = (t.degreeAt u : ℤ) - 1 := by
  have hil : i < t.size := by simpa using (List.getElem?_eq_some_iff.mp hi).1
  have hstep := congrArg (fun l : List ℤ => l[i]?) hcode
  rw [PlaneTree.increments, ← t.map_degreeAt_vertices] at hstep
  have hu := (List.getElem?_eq_some_iff.mp hi).2
  simpa [List.getElem?_map, List.getElem?_range, hil, hu] using hstep

private theorem maximalVertices_of_strict_step {t : PlaneTree} {ω : ℕ → ℤ} {k : ℕ}
    (hcode : (List.range t.size).map ω = t.increments) (hk : k < t.size)
    (hmax : ∀ i < t.size, i ≠ k → ω i < ω k) :
    ∃ u : List ℕ, t.vertices[k]? = some u ∧
      t.maximalVertices = {u} ∧ t.maxDegreeVertex = u ∧ (t.maxDegree : ℤ) = ω k + 1 := by
  classical
  have hkl : k < t.vertices.length := by simpa using hk
  let u := t.vertices[k]
  have hu : t.vertices[k]? = some u := List.getElem?_eq_getElem hkl
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp
    ((t.mem_vertices_iff _).mpr t.maxDegreeVertex_isVertex)
  have hil : i < t.size := by simpa using (List.getElem?_eq_some_iff.mp hi).1
  have heq : i = k := by
    by_contra hik
    have hlt := hmax i hil hik
    rw [increment_at_vertex hcode hi, increment_at_vertex hcode hu,
      t.degreeAt_maxDegreeVertex] at hlt
    have hle := t.degreeAt_le_maxDegree
      ((t.mem_vertices_iff _).mp (List.mem_of_getElem? hu))
    omega
  subst i
  have hv : t.maxDegreeVertex = u := Option.some.inj (hi.symm.trans hu)
  refine ⟨u, hu, ?_, hv, ?_⟩
  · ext v
    constructor
    · intro hv'
      obtain ⟨hmem, hdeg⟩ := Finset.mem_filter.mp hv'
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (List.mem_toFinset.mp hmem)
      have hil : i < t.size := by simpa using (List.getElem?_eq_some_iff.mp hi).1
      have hik : i = k := by
        by_contra hne
        have hlt := hmax i hil hne
        rw [increment_at_vertex hcode hi, increment_at_vertex hcode hu,
          hdeg, ← hv, t.degreeAt_maxDegreeVertex] at hlt
        exact (lt_irrefl _ hlt)
      subst i
      exact Finset.mem_singleton.mpr (Option.some.inj (hi.symm.trans hu))
    · intro h
      rw [Finset.mem_singleton.mp h, ← hv]
      exact t.maxDegreeVertex_mem
  · rw [increment_at_vertex hcode hu, ← hv, t.degreeAt_maxDegreeVertex]
    omega

private theorem walkPath_fringe_end {t s : PlaneTree} {ω : ℕ → ℤ} {i : ℕ} {u : List ℕ}
    (hcode : (List.range t.size).map ω = t.increments)
    (hi : t.vertices[i]? = some u) (hs : t.fringe? u = some s) :
    walkPath ω (i + s.size) = walkPath ω i - 1 := by
  have h := t.fringe_end_le_size hi hs
  rw [walkPath_eq_sum_take_tailTreeMaximum hcode h,
    walkPath_eq_sum_take_tailTreeMaximum hcode (by omega : i ≤ t.size)]
  exact t.lukasiewicz_fringe_end hi hs

private theorem outside_add_fringe {t s : PlaneTree} (u : t.Vertex)
    (hs : t.fringe? u.1 = some s) : outsideComponentSize t u + s.size = t.size := by
  have h := PlaneTree.size_graft_add hs PlaneTree.leaf
  change (t.cut u.1).size + s.size = t.size + PlaneTree.leaf.size at h
  rw [PlaneTree.size_leaf, ← outsideComponentSize_add_one t u] at h
  omega

private theorem cast_largestDetachedSize_le {t : PlaneTree} (u : t.Vertex) {R : ℝ}
    (hout : (outsideComponentSize t u : ℝ) ≤ R)
    (hchild : ∀ i < childCount t u.1, (childComponentSize t u i : ℝ) ≤ R) :
    (largestDetachedSize t u : ℝ) ≤ R := by
  unfold largestDetachedSize
  rw [Nat.cast_max, max_le_iff]
  refine ⟨hout, ?_⟩
  by_cases hr : (Finset.range (childCount t u.1)).Nonempty
  · obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup _ hr (childComponentSize t u)
    calc
      _ = (childComponentSize t u i : ℝ) := congrArg (fun j : ℕ => (j : ℝ)) he
      _ ≤ R := hchild i (Finset.mem_range.mp hi)
  · simp only [Finset.not_nonempty_iff_eq_empty.mp hr, Finset.sup_empty, Nat.bot_eq_zero,
      Nat.cast_zero]
    exact (Nat.cast_nonneg _).trans hout

private theorem largestDetachedSize_of_suffix_bound {t : PlaneTree} {ω : ℕ → ℤ} {k : ℕ}
    (hcode : (List.range t.size).map ω = t.increments)
    (hu : t.vertices[k]? = some t.maxDegreeVertex) {γ E : ℝ} (hγ : 0 < γ)
    (herr : ∀ i j : ℕ, k < i → j ≤ t.size → i ≤ j →
      (walkPath ω j : ℝ) - (walkPath ω i : ℝ) + γ * ((j : ℝ) - i) ≤ E) :
    (largestDetachedSize t ⟨t.maxDegreeVertex, t.maxDegreeVertex_isVertex⟩ : ℝ) ≤
      max ((γ * k + (walkPath ω k : ℝ) + E) / γ) ((1 + E) / γ) := by
  let u : t.Vertex := ⟨t.maxDegreeVertex, t.maxDegreeVertex_isVertex⟩
  let s := t.maxDegreeFringe
  have hs : t.fringe? u.1 = some s := t.fringe_maxDegreeVertex
  have he := t.fringe_end_le_size hu hs
  have hsk := s.size_pos
  have hterm : walkPath ω t.size = -1 := by
    rw [walkPath_eq_sum_take_tailTreeMaximum hcode le_rfl]
    rw [← t.length_increments, List.take_length]
    exact t.sum_increments
  have heval := walkPath_fringe_end hcode hu hs
  apply cast_largestDetachedSize_le u
  · refine (le_div_iff₀ hγ).mpr ?_ |>.trans (le_max_left _ _)
    have hb := herr (k + s.size) t.size (by omega) le_rfl he
    have hv : (walkPath ω (k + s.size) : ℝ) = (walkPath ω k : ℝ) - 1 := by
      exact_mod_cast heval
    have ha : (outsideComponentSize t u : ℝ) + s.size = t.size := by
      exact_mod_cast outside_add_fringe u hs
    rw [hterm, hv, Nat.cast_add] at hb
    rw [← ha] at hb
    norm_num at hb
    nlinarith only [hb]
  · intro i _
    by_cases hnone : t.fringe? (u.1 ++ [i]) = none
    · simp only [childComponentSize, hnone, Option.map_none, Option.getD_none, Nat.cast_zero]
      have hb := herr (k + s.size) (k + s.size) (by omega) he le_rfl
      exact (div_nonneg (by linarith) hγ.le).trans (le_max_right _ _)
    · obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hnone
      have hcv : t.IsVertex (u.1 ++ [i]) := ⟨c, hc⟩
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp ((t.mem_vertices_iff _).mpr hcv)
      have hkj : k ≤ j := ((t.isPrefix_iff_dfs_in_fringe hu hj hs).mp ⟨[i], rfl⟩).1
      have hklt : k < j := by
        by_contra! hh
        have heq : j = k := by omega
        subst j
        have hu' : u.1 = u.1 ++ [i] := Option.some.inj (hu.symm.trans hj)
        have hl := congrArg List.length hu'
        simp at hl
      have hjend := t.fringe_end_le_size hj hc
      have hcval := walkPath_fringe_end hcode hj hc
      have hv : (walkPath ω (j + c.size) : ℝ) = (walkPath ω j : ℝ) - 1 := by
        exact_mod_cast hcval
      have hb := herr j (j + c.size) hklt hjend (Nat.le_add_right _ _)
      rw [hv, Nat.cast_add] at hb
      rw [childComponentSize_of_fringe u hc]
      refine ((le_div_iff₀ hγ).mpr ?_).trans (le_max_right _ _)
      linarith

end BGW.Looptrees.TailTreeMaximumGeometry
