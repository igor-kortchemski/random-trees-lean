/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Tree.BranchingOff
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Leaf counts and height at a graft

Deterministic identities for splitting a tree at a fixed generation.
-/

namespace BGW.Combinatorics.Dissection.MomentsAuxCut

open PlaneTree

private theorem count_modify {ts : List PlaneTree} {i : ℕ} {a : PlaneTree}
    (hi : ts[i]? = some a) (f : PlaneTree → PlaneTree) (k b c : ℕ)
    (h : (f a).degreeCount k + b = a.degreeCount k + c) :
    (((ts.modify i f).map degrees).flatten.count k) + b =
      ((ts.map degrees).flatten.count k) + c := by
  induction ts generalizing i with
  | nil => simp at hi
  | cons t ts ih =>
    cases i with
    | zero =>
      have ha : t = a := by simpa using hi
      subst a
      simpa [degreeCount, List.count_append, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
        using congrArg (fun n => n + (ts.map degrees).flatten.count k) h
    | succ i =>
      have he := ih (by simpa using hi)
      simpa [List.count_append, Nat.add_assoc] using
        congrArg (fun n => t.degreeCount k + n) he

private theorem degreeCount_graft_add {t r : PlaneTree} {u : List ℕ}
    (h : t.fringe? u = some r) (s : PlaneTree) (k : ℕ) :
    (t.graft u s).degreeCount k + r.degreeCount k = t.degreeCount k + s.degreeCount k := by
  induction u generalizing t with
  | nil =>
    have ht : t = r := by simpa using h
    simp [ht, Nat.add_comm]
  | cons i u ih =>
    cases hc : t.children[i]? with
    | none => simp [hc] at h
    | some a =>
      have ha : a.fringe? u = some r := by simpa [hc] using h
      have he := count_modify hc (fun a => a.graft u s) k
        (r.degreeCount k) (s.degreeCount k) (ih ha)
      conv_rhs => rw [← node_children t]
      simp only [graft_cons, degreeCount, degrees_node, List.length_modify, List.count_cons]
      unfold degreeCount at he
      omega

/-- Grafting at a leaf replaces its contribution of one to the leaf count. -/
theorem graft_leafCount_add_one {t : PlaneTree} {u : List ℕ}
    (h : t.IsLeaf u) (s : PlaneTree) :
    (t.graft u s).degreeCount 0 + 1 = t.degreeCount 0 + s.degreeCount 0 := by
  simpa [leaf, degreeCount] using degreeCount_graft_add h s 0

/-- A tree of height at least `a + b` has a fringe at depth `a` of height at least `b`. -/
theorem exists_high_fringe {t : PlaneTree} {a b : ℕ} (h : a + b ≤ t.treeHeight) :
    ∃ (u : List ℕ) (s : PlaneTree), u ∈ t.vertices ∧ u.length = a ∧
      t.fringe? u = some s ∧ b ≤ s.treeHeight := by
  classical
  have hroot : [] ∈ t.vertices := (mem_vertices_iff t []).mpr (isVertex_nil t)
  obtain ⟨w, hw, hlen⟩ := Finset.exists_mem_eq_sup t.vertices.toFinset
    ⟨[], List.mem_toFinset.mpr hroot⟩ List.length
  rw [treeHeight_eq_vertices_sup, hlen] at h
  have hw' := (mem_vertices_iff t w).mp (List.mem_toFinset.mp hw)
  let u := w.take a
  have hus : t.IsVertex u :=
    IsVertex.prefix (v := w.drop a) (by simpa only [u, List.take_append_drop] using hw')
  obtain ⟨s, hs⟩ := hus
  refine ⟨u, s, (mem_vertices_iff t u).mpr ⟨s, hs⟩,
    List.length_take_of_le (by omega), hs, ?_⟩
  obtain ⟨r, hr⟩ := hw'
  have hsr : s.IsVertex (w.drop a) := by
    refine ⟨r, ?_⟩
    rw [← List.take_append_drop a w, fringe?_append, show t.fringe? (w.take a) = some s from hs]
      at hr
    exact hr
  have hb := vertex_length_le_treeHeight hsr
  rw [List.length_drop] at hb
  omega

/-- A finite plane tree has at least one leaf. -/
theorem degreeCount_zero_pos (t : PlaneTree) : 0 < t.degreeCount 0 := by
  induction t with
  | node ts ih =>
    cases ts with
    | nil => simp [degreeCount]
    | cons s ss =>
      have hs := ih s (by simp)
      simp only [degreeCount, degrees_node, List.length_cons, List.count_cons,
        List.map_cons, List.flatten_cons, List.count_append] at hs ⊢
      omega

private theorem length_le_sum_map (l : List ℕ) (f : ℕ → ℕ)
    (hf : ∀ i ∈ l, 1 ≤ f i) : l.length ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have hi := hf i (by simp)
    have hl := ih (fun j hj => hf j (by simp [hj]))
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

/-- If each strict ancestor has non-unary degree, a path has at least one side branch per step. -/
theorem length_le_branchingOff {t : PlaneTree} {v : List ℕ} (hv : t.IsVertex v)
    (h : ∀ i < v.length, t.degreeAt (v.take i) ≠ 1) :
    v.length ≤ branchingOff t v := by
  unfold branchingOff
  have hsize := length_le_sum_map (List.range v.length)
    (fun i => t.degreeAt (v.take i) - 1) (by
      intro i hi
      have hi' := List.mem_range.mp hi
      have huv : t.IsVertex (v.take (i + 1)) :=
        IsVertex.prefix (v := v.drop (i + 1)) (by simpa only [List.take_append_drop] using hv)
      rw [List.take_succ_eq_append_getElem hi'] at huv
      obtain ⟨s, hs, hchild⟩ := (isVertex_append_iff _ _ _).mp huv
      have hdeg : 0 < t.degreeAt (v.take i) := by
        rw [degreeAt_of_fringe hs]
        exact Nat.zero_lt_of_lt ((isVertex_singleton_iff _ _).mp hchild)
      have hne := h i hi'
      omega)
  simpa only [List.length_range] using hsize

/-- A positive exponential decay dominates any fixed nonnegative power on the half-line. -/
theorem exists_rpow_mul_exp_le {m c : ℝ} (hm : 0 ≤ m) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 0 ≤ x → x ^ m * Real.exp (-c * x) ≤ K := by
  have hlim := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero m c hc
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds zero_lt_one))
  let K := max 1 ((max 1 X) ^ m)
  refine ⟨K, zero_lt_one.trans_le (le_max_left _ _), fun x hx => ?_⟩
  by_cases hXx : X ≤ x
  · exact (hX x hXx).le.trans (le_max_left _ _)
  · have he : Real.exp (-c * x) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hx)
    calc
      _ ≤ x ^ m := mul_le_of_le_one_right (Real.rpow_nonneg hx _) he
      _ ≤ (max 1 X) ^ m := Real.rpow_le_rpow hx
        ((le_of_not_ge hXx).trans (le_max_right _ _)) hm
      _ ≤ K := le_max_right _ _

end BGW.Combinatorics.Dissection.MomentsAuxCut
