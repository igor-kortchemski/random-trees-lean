/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.NongenericHeightAuxResidual
public import BGW.Tree.ContourBracket

/-! The fringe endpoint and the height of vertices outside that fringe. -/

@[expose] public section

namespace BGW.LocallyFinite.NongenericHeight

open BGW.PlaneTree BGW.Probability.WordStatistics

private lemma vertex_length_lt_size {t : PlaneTree} {v : List ℕ} (hv : t.IsVertex v) :
    v.length < t.size := by
  induction t generalizing v with
  | node cs ih =>
    cases v with
    | nil => simp
    | cons i v =>
      obtain ⟨s, hs, hv⟩ := (isVertex_append_iff (node cs) [i] v).mp (by simpa using hv)
      have hs' : cs[i]? = some s := by simpa [PlaneTree.fringe?] using hs
      have hmem : s ∈ cs := List.mem_of_getElem? hs'
      have hlt := ih s hmem hv
      have hsle : s.size ≤ (cs.map PlaneTree.size).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem hmem)
      rw [PlaneTree.size_node]
      simp only [List.length_cons]
      omega

lemma height_lt_size (t : PlaneTree) : t.treeHeight < t.size := by
  rw [treeHeight_eq_vertices_sup]
  exact (Finset.sup_lt_iff t.size_pos).2 fun v hv =>
    vertex_length_lt_size ((mem_vertices_iff t v).mp (List.mem_toFinset.mp hv))

private lemma vertex_graft_of_not_prefix (t : PlaneTree) (u v : List ℕ) (s : PlaneTree)
    (hv : t.IsVertex v) (hpre : ¬ u <+: v) : (t.graft u s).IsVertex v := by
  induction u generalizing t v with
  | nil => exact (hpre List.nil_prefix).elim
  | cons i u ih =>
    cases v with
    | nil => exact isVertex_nil _
    | cons j v =>
      obtain ⟨r, hr⟩ := hv
      rw [fringe?_cons] at hr
      rcases hc : t.children[j]? with _ | c
      · simp [hc] at hr
      have hrc : c.fringe? v = some r := by
        simpa only [hc, Option.bind_some] using hr
      have hcv : c.IsVertex v := ⟨r, hrc⟩
      by_cases he : i = j
      · subst j
        have ha : ¬ u <+: v := by
          rintro ⟨w, rfl⟩
          exact hpre ⟨w, rfl⟩
        obtain ⟨d, hd⟩ := ih c v hcv ha
        refine ⟨d, ?_⟩
        rw [graft_cons, fringe?_cons, children_node]
        rw [List.getElem?_modify_eq, hc]
        exact hd
      · refine ⟨r, ?_⟩
        rw [graft_cons, fringe?_cons, children_node]
        rw [List.getElem?_modify_ne _ _ he, hc]
        exact hrc

lemma height_le_outside_add_attached (t : PlaneTree) :
    t.treeHeight ≤ t.size - t.maxDegreeFringe.size + 1 + t.attachedForestHeight := by
  classical
  let u := t.maxDegreeVertex
  let s := t.maxDegreeFringe
  have hs : t.fringe? u = some s := t.fringe_maxDegreeVertex
  have hc : (t.cut u).size + s.size = t.size + 1 := by
    simpa [cut] using size_graft_add hs PlaneTree.leaf
  have hu : u.length < (t.cut u).size :=
    vertex_length_lt_size (isLeaf_cut (show t.IsVertex u from ⟨s, hs⟩)).isVertex
  have hsc : s.size ≤ t.size := by
    have hh := fringe_end_le_size t.maxDegreeVertex_eq_getElem?_firstMaxIndex hs
    omega
  have hub : u.length ≤ t.size - s.size := by omega
  rw [treeHeight_eq_vertices_sup]
  apply Finset.sup_le
  intro v hv
  change v.length ≤ t.size - s.size + 1 + t.attachedForestHeight
  have hvertex := (mem_vertices_iff t v).mp (List.mem_toFinset.mp hv)
  by_cases hpre : u <+: v
  · obtain ⟨w, rfl⟩ := hpre
    obtain ⟨r, hr⟩ := (isVertex_append_iff t u w).mp hvertex
    rw [hs] at hr
    obtain ⟨he, hw⟩ := hr
    cases Option.some.inj he
    cases w with
    | nil => simp only [List.append_nil]; omega
    | cons j w =>
      obtain ⟨r, hr, hw⟩ := (isVertex_append_iff s [j] w).mp (by simpa using hw)
      have hm : r ∈ t.attachedForest := by
        apply List.mem_of_getElem? (i := j)
        simpa [attachedForest, s, fringe?_cons] using hr
      have hwh := vertex_length_le_treeHeight hw
      have hmax : r.treeHeight ≤ t.attachedForestHeight :=
        Finset.le_sup (f := PlaneTree.treeHeight) (List.mem_toFinset.mpr hm)
      simp only [List.length_append, List.length_cons]
      omega
  · have hvcut := vertex_graft_of_not_prefix t u v PlaneTree.leaf hvertex hpre
    have hlt : v.length < (t.cut u).size := vertex_length_lt_size hvcut
    omega

lemma reversed_residual_zero_of_fringe_endpoint (t : PlaneTree) :
    ((residualSteps t.degrees).reverse.take (t.size - t.maxDegreeFringe.size)).sum = 0 ∧
      t.size - t.maxDegreeFringe.size ≤ (residualSteps t.degrees).length := by
  obtain ⟨pre, post, hpre, hw, _⟩ := deleteMaxCounts_first (ds := t.degrees) (by
    cases t with | node ts => simp [PlaneTree.degrees_node])
  have hi : firstMaxIndex t.degrees = pre.length := by
    have he := congrArg (List.idxOf (listMaxDegree t.degrees)) hw
    simpa [firstMaxIndex, List.idxOf_append_of_notMem hpre] using he
  let step := fun d : ℕ => (d : ℤ) - 1
  let s := t.maxDegreeFringe
  let a := listMaxDegree t.degrees
  have hw' : t.increments = pre.map step ++ step a :: post.map step := by
    rw [PlaneTree.increments, hw, List.map_append, List.map_cons]
  obtain ⟨rest, hrest⟩ := t.increments_fringe_prefix
    t.maxDegreeVertex_eq_getElem?_firstMaxIndex t.fringe_maxDegreeVertex
  rw [hi, hw', ← List.length_map (f := step), List.drop_left] at hrest
  cases hchildren : s with
  | node ts =>
    have hdegree : step a = (ts.length : ℤ) - 1 := by
      have hroot := t.rootDegree_maxDegreeFringe
      change s.rootDegree = a at hroot
      rw [hchildren] at hroot
      simp [step, ← hroot]
    have hblock : post.map step = PlaneForest.increments ts ++ rest := by
      rw [show t.maxDegreeFringe = s from rfl, hchildren, increments_node,
        List.cons_append, List.cons.injEq] at hrest
      exact hrest.2.symm
    have hsum : (rest ++ pre.map step).sum = 0 := by
      have ht := t.sum_increments
      rw [hw', List.sum_append, List.sum_cons, hdegree, hblock, List.sum_append,
        PlaneForest.sum_increments] at ht
      simp only [List.sum_append]
      omega
    have hlength : (rest ++ pre.map step).length = t.size - t.maxDegreeFringe.size := by
      have ht := t.length_increments
      rw [hw', hblock] at ht
      have hf : (PlaneForest.increments ts).length + 1 = t.maxDegreeFringe.size := by
        rw [show t.maxDegreeFringe = s from rfl, hchildren, PlaneForest.length_increments,
          PlaneTree.size_node, PlaneForest.size, Nat.add_comm]
      simp only [List.length_append, List.length_cons] at *
      omega
    have hdecomp : residualSteps t.degrees = PlaneForest.increments ts ++
        (rest ++ pre.map step) := by
      rw [residualSteps, NongenericAttachedIndependence.alignedCounts_append_max hw hpre, List.map_append]
      rw [show (post.map fun d : ℕ => (d : ℤ) - 1) = post.map step from rfl, hblock,
        List.append_assoc]
    have hrev : (rest ++ pre.map step).reverse.length = (rest ++ pre.map step).length :=
      List.length_reverse
    constructor
    · rw [← hlength, hdecomp, List.reverse_append, ← hrev, List.take_append_length,
        List.sum_reverse, hsum]
    · rw [← hlength, hdecomp]
      simpa only [List.length_append] using Nat.le_add_left (rest ++ pre.map step).length _

end BGW.LocallyFinite.NongenericHeight
