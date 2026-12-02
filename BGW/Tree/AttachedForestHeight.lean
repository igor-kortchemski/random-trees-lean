/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Tree.Width
public import BGW.Tree.Vertices
public import BGW.Tree.Fringe
public import BGW.Tree.DegreeStatistics
public import BGW.Tree.Height

public import Mathlib.Data.List.Lex
public import Mathlib.Data.Finset.Max

/-!
# Heights of the forest attached at the first maximum-degree vertex

The selected vertex is the lexicographically first vertex attaining the maximum outdegree. Its
children form the attached forest. The full tree height dominates every attached component height,
and dominates the selected depth plus the attachment edge and the forest height when that forest is
nonempty.

Provenance for M declarations: project `arXiv-2503.07530v2`, read-only revision
`a406f0387164ec7ce22108a97aa634c129b6b8c8` (abbreviated `a406f03`),
`SubcriticalCauchy/MaxDegree.lean` and `SubcriticalCauchy/AttachedForestHeight.lean`.
Donor `height t` is identified with `t.treeHeight` by `treeHeight_eq_vertices_sup`.
-/

@[expose] public section

namespace BGW.PlaneTree

open BGW.Probability.WordStatistics

noncomputable section

/-- Classical decidable equality on plane trees, local to this file, for the finset operations
below. -/
local instance : DecidableEq PlaneTree := Classical.typeDecidableEq _

/-- Outdegree at a vertex address, totalized to zero at an absent address. -/
def degreeAt (t : PlaneTree) (u : List ℕ) : ℕ :=
  ((t.fringe? u).map rootDegree).getD 0

/-- Successful fringe lookup computes the outdegree at that address. -/
theorem degreeAt_of_fringe {t s : PlaneTree} {u : List ℕ}
    (h : t.fringe? u = some s) : degreeAt t u = s.rootDegree := by
  simp [degreeAt, h]

/-- The DFS degree word is obtained by evaluating `degreeAt` at every vertex occurrence. -/
theorem map_degreeAt_vertices (t : PlaneTree) :
    t.vertices.map (degreeAt t) = t.degrees := by
  have h := congrArg (List.map (fun o => o.getD 0)) (map_fringe?_vertices_rootDegree t)
  change t.vertices.map (fun u => ((t.fringe? u).map rootDegree).getD 0) = t.degrees
  simpa [List.map_map, Function.comp_def] using h

/-- The vertex maximum agrees with the maximum of the DFS degree word. -/
theorem maxDegree_eq_degrees_sup (t : PlaneTree) :
    maxDegree t = t.degrees.toFinset.sup id := by
  rfl

private theorem degrees_nonempty (t : PlaneTree) : t.degrees ≠ [] := by
  intro h
  have hlen := congrArg List.length h
  have hpos := size_pos t
  simp only [length_degrees, List.length_nil] at hlen
  omega

/-- Every actual vertex has outdegree at most the tree maximum. -/
theorem degreeAt_le_maxDegree {t : PlaneTree} {u : List ℕ}
    (hu : t.IsVertex u) : degreeAt t u ≤ maxDegree t := by
  rw [maxDegree_eq_degrees_sup]
  apply Finset.le_sup (f := id)
  apply List.mem_toFinset.mpr
  rw [← map_degreeAt_vertices]
  exact List.mem_map_of_mem ((mem_vertices_iff t u).mpr hu)

/-- The depth-first vertex enumeration is nonempty because it contains the root. -/
theorem vertices_nonempty (t : PlaneTree) : t.vertices.toFinset.Nonempty := by
  exact ⟨[], List.mem_toFinset.mpr ((mem_vertices_iff t []).mpr (isVertex_nil t))⟩

/-- The actual vertices attaining the maximum outdegree. -/
def maximalVertices (t : PlaneTree) : Finset (List ℕ) :=
  t.vertices.toFinset.filter (fun u => degreeAt t u = maxDegree t)

/-- Every finite plane tree has a maximum-degree vertex. -/
theorem maximalVertices_nonempty (t : PlaneTree) : (maximalVertices t).Nonempty := by
  have hmem : maxDegree t ∈ t.degrees := listMaxDegree_mem (degrees_nonempty t)
  rw [← map_degreeAt_vertices] at hmem
  obtain ⟨u, hu, hdeg⟩ := List.mem_map.mp hmem
  exact ⟨u, by simp [maximalVertices, hu, hdeg]⟩

/-- The lexicographically first maximum-degree vertex; prefix order is included. -/
def maxDegreeVertex (t : PlaneTree) : List ℕ :=
  (maximalVertices t).min' (maximalVertices_nonempty t)

/-- The selected vertex belongs to the set of maximum-degree vertices. -/
theorem maxDegreeVertex_mem (t : PlaneTree) :
    maxDegreeVertex t ∈ maximalVertices t := by
  exact Finset.min'_mem _ _

/-- The selected address is an actual vertex. -/
theorem maxDegreeVertex_isVertex (t : PlaneTree) :
    t.IsVertex (maxDegreeVertex t) := by
  have h := maxDegreeVertex_mem t
  simp only [maximalVertices, Finset.mem_filter, List.mem_toFinset] at h
  exact (mem_vertices_iff t _).mp h.1

/-- The selected vertex attains the maximum outdegree. -/
theorem degreeAt_maxDegreeVertex (t : PlaneTree) :
    degreeAt t (maxDegreeVertex t) = maxDegree t := by
  have h := maxDegreeVertex_mem t
  exact (Finset.mem_filter.mp h).2

/-- The selected vertex precedes every other maximum-degree vertex lexicographically. -/
theorem maxDegreeVertex_le {t : PlaneTree} {u : List ℕ}
    (hu : t.IsVertex u) (hdeg : degreeAt t u = maxDegree t) :
    maxDegreeVertex t ≤ u := by
  apply Finset.min'_le
  simp [maximalVertices, (mem_vertices_iff t u).mpr hu, hdeg]

/-- A maximum-degree vertex preceding all maximum-degree vertices is the selected one. -/
theorem maxDegreeVertex_unique {t : PlaneTree} {u : List ℕ}
    (hu : t.IsVertex u) (hdeg : degreeAt t u = maxDegree t)
    (hfirst : ∀ v, t.IsVertex v → degreeAt t v = maxDegree t → u ≤ v) :
    u = maxDegreeVertex t := by
  exact le_antisymm
    (hfirst _ (maxDegreeVertex_isVertex t) (degreeAt_maxDegreeVertex t))
    (maxDegreeVertex_le hu hdeg)

/-- The selected fringe subtree, obtained from successful fringe lookup. -/
def maxDegreeFringe (t : PlaneTree) : PlaneTree :=
  Classical.choose (maxDegreeVertex_isVertex t)

/-- Fringe lookup at the selected address returns the selected fringe. -/
theorem fringe_maxDegreeVertex (t : PlaneTree) :
    t.fringe? (maxDegreeVertex t) = some (maxDegreeFringe t) := by
  exact Classical.choose_spec (maxDegreeVertex_isVertex t)

/-- The selected fringe has the maximum outdegree at its root. -/
theorem rootDegree_maxDegreeFringe (t : PlaneTree) :
    (maxDegreeFringe t).rootDegree = maxDegree t := by
  rw [← degreeAt_of_fringe (fringe_maxDegreeVertex t)]
  exact degreeAt_maxDegreeVertex t

/-- The ordered subtrees rooted at children of the selected maximum-degree vertex. -/
def attachedForest (t : PlaneTree) : PlaneForest := (maxDegreeFringe t).children

/-- The number of attached components is the maximum degree. -/
theorem length_attachedForest (t : PlaneTree) :
    (attachedForest t).length = maxDegree t := by
  exact rootDegree_maxDegreeFringe t

/-- Source child slot `i`, with one-based indexing for `i ≥ 1`. Beware that truncated natural
subtraction makes `attachedChild t 0 = attachedChild t 1`. -/
def attachedChild (t : PlaneTree) (i : ℕ) : Option PlaneTree :=
  (attachedForest t)[i - 1]?

/-- A source child slot is the corresponding child of the selected fringe. -/
theorem fringe_maxDegreeVertex_child (t : PlaneTree) (i : ℕ) :
    t.fringe? (maxDegreeVertex t ++ [i - 1]) = attachedChild t i := by
  rw [fringe?_append, fringe_maxDegreeVertex]
  simp [attachedChild, attachedForest]

/-- For a positive source index, a child slot is absent exactly beyond the maximum degree. -/
theorem attachedChild_eq_none_iff (t : PlaneTree) {i : ℕ} (hi : 1 ≤ i) :
    attachedChild t i = none ↔ maxDegree t < i := by
  rw [attachedChild, List.getElem?_eq_none_iff, length_attachedForest]
  omega

/-- Source slots in `[j,k]`, retaining absent slots beyond the maximum degree. -/
def attachedForestSlice (t : PlaneTree) (j k : ℕ) : List (Option PlaneTree) :=
  List.ofFn (fun i : Fin (k + 1 - j) => attachedChild t (j + i.val))

/-- A source slice has exactly `k + 1 - j` slots. -/
@[simp] theorem length_attachedForestSlice (t : PlaneTree) (j k : ℕ) :
    (attachedForestSlice t j k).length = k + 1 - j := by
  simp [attachedForestSlice]

/-- Entry `i` of a source slice is child slot `j + i`. -/
theorem getElem_attachedForestSlice (t : PlaneTree) (j k i : ℕ)
    (hi : i < k + 1 - j) :
    (attachedForestSlice t j k)[i]'(by simpa only [length_attachedForestSlice] using hi) =
      attachedChild t (j + i) := by
  simp [attachedForestSlice]

/-- Every slot in a positive source interval bounded by the maximum degree is present. -/
theorem attachedForestSlice_slot_present (t : PlaneTree) {j k i : ℕ}
    (hj : 1 ≤ j) (hk : k ≤ maxDegree t) (hi : i < k + 1 - j) :
    (attachedForestSlice t j k)[i]'(by simpa only [length_attachedForestSlice] using hi) ≠
      none := by
  rw [getElem_attachedForestSlice t j k i hi, ne_eq, attachedChild_eq_none_iff t (by omega)]
  omega

private theorem pairwise_vertices (t : PlaneTree) : t.vertices.Pairwise (· < ·) := by
  induction t with
  | node ts ih =>
    rw [vertices_node, List.pairwise_cons]
    constructor
    · intro u hu
      obtain ⟨b, hb, hu⟩ := List.mem_flatten.mp hu
      obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hb
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      exact List.Lex.nil
    · rw [List.pairwise_flatten]
      constructor
      · intro b hb
        obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hb
        rw [List.pairwise_map]
        exact (ih _ (List.getElem_mem hi)).imp fun h => List.Lex.cons h
      · rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        simp only [List.length_mapIdx, List.getElem_mapIdx] at hi hj ⊢
        intro a ha b hb
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
        exact List.Lex.rel hij

private theorem vertex_le_vertex_of_index_le {t : PlaneTree} {i j : ℕ} {u v : List ℕ}
    (hi : t.vertices[i]? = some u) (hj : t.vertices[j]? = some v) (hij : i ≤ j) : u ≤ v := by
  rcases hij.eq_or_lt with rfl | hlt
  · exact le_of_eq (Option.some.inj (hi.symm.trans hj))
  · have hi' := (List.getElem?_eq_some_iff.mp hi).1
    have hj' := (List.getElem?_eq_some_iff.mp hj).1
    have h := List.pairwise_iff_getElem.mp (pairwise_vertices t) i j hi' hj' hlt
    have hu : t.vertices[i]'hi' = u := Option.some.inj
      ((List.getElem?_eq_getElem hi').symm.trans hi)
    have hv : t.vertices[j]'hj' = v := Option.some.inj
      ((List.getElem?_eq_getElem hj').symm.trans hj)
    simpa only [hu, hv] using h.le

private theorem idxOf_le_of_getElem?_eq {i : ℕ} {ds : List ℕ} {d : ℕ}
    (h : ds[i]? = some d) : ds.idxOf d ≤ i := by
  induction ds generalizing i with
  | nil => simp at h
  | cons a ds ih =>
    cases i with
    | zero =>
      have : a = d := Option.some.inj h
      subst d
      simp
    | succ i =>
      simp only [List.getElem?_cons_succ] at h
      by_cases ha : a = d
      · subst d
        simp
      · rw [List.idxOf_cons_ne _ ha]
        exact Nat.succ_le_succ (ih h)

/-- The selected maximum-degree address is the DFS vertex at the first occurrence of the maximum
in the degree word. -/
theorem maxDegreeVertex_eq_getElem?_idxOf (t : PlaneTree) :
    t.vertices[List.idxOf (maxDegree t) t.degrees]? = some (maxDegreeVertex t) := by
  have hmem : maxDegree t ∈ t.degrees := listMaxDegree_mem (degrees_nonempty t)
  have hklt : List.idxOf (maxDegree t) t.degrees < t.vertices.length := by
    rw [length_vertices, ← length_degrees]
    exact List.idxOf_lt_length_of_mem hmem
  let k := List.idxOf (maxDegree t) t.degrees
  let u := t.vertices[k]'hklt
  have hu : t.vertices[k]? = some u := List.getElem?_eq_getElem hklt
  have huvertex : t.IsVertex u := (mem_vertices_iff t u).mp (List.mem_of_getElem? hu)
  have hudeg : degreeAt t u = maxDegree t := by
    have h := congrArg (fun ds => ds[k]?) (map_degreeAt_vertices t)
    simp only [List.getElem?_map, hu, Option.map_some] at h
    rw [show t.degrees[k]? = some (maxDegree t) from List.getElem?_idxOf hmem] at h
    exact Option.some.inj h
  have hfirst : ∀ v, t.IsVertex v → degreeAt t v = maxDegree t → u ≤ v := by
    intro v hv hdeg
    obtain ⟨j, hj⟩ := List.getElem?_of_mem ((mem_vertices_iff t v).mpr hv)
    apply vertex_le_vertex_of_index_le hu hj
    apply idxOf_le_of_getElem?_eq
    have h := congrArg (fun ds => ds[j]?) (map_degreeAt_vertices t)
    simp only [List.getElem?_map, hj, Option.map_some, hdeg] at h
    exact h.symm
  exact hu.trans (congrArg some (maxDegreeVertex_unique huvertex hudeg hfirst))

/-- Every actual vertex address has length at most the edge-based tree height. -/
theorem vertex_length_le_treeHeight {t : PlaneTree} {u : List ℕ}
    (hu : t.IsVertex u) : u.length ≤ t.treeHeight := by
  rw [treeHeight_eq_vertices_sup]
  exact Finset.le_sup (f := List.length) (List.mem_toFinset.mpr
    ((mem_vertices_iff t u).mpr hu))

/-- A fringe subtree pays both its root depth and its own height. -/
theorem treeHeight_fringe_add_le {t s : PlaneTree} {u : List ℕ}
    (h : t.fringe? u = some s) : u.length + s.treeHeight ≤ t.treeHeight := by
  obtain ⟨v, hv, hheight⟩ := Finset.exists_mem_eq_sup s.vertices.toFinset
    (vertices_nonempty s) List.length
  have hvertex : s.IsVertex v := (mem_vertices_iff s v).mp (List.mem_toFinset.mp hv)
  have htv : t.IsVertex (u ++ v) := (isVertex_append_iff t u v).mpr ⟨s, h, hvertex⟩
  rw [treeHeight_eq_vertices_sup s, hheight]
  simpa only [List.length_append] using vertex_length_le_treeHeight htv

/-- Graph depth of the selected maximum-degree vertex. -/
def maxDegreeDepth (t : PlaneTree) : ℕ := (maxDegreeVertex t).length

/-- The selected maximum-degree vertex has depth at most the tree height. -/
theorem maxDegreeDepth_le_treeHeight (t : PlaneTree) :
    maxDegreeDepth t ≤ t.treeHeight := by
  exact vertex_length_le_treeHeight (maxDegreeVertex_isVertex t)

/-- A present attached child pays the selected depth, its attachment edge, and its own height. -/
theorem attachedChild_height_add_le {t s : PlaneTree} {i : ℕ}
    (h : attachedChild t i = some s) :
    maxDegreeDepth t + 1 + s.treeHeight ≤ t.treeHeight := by
  have hf : t.fringe? (maxDegreeVertex t ++ [i - 1]) = some s := by
    rw [fringe_maxDegreeVertex_child, h]
  simpa only [List.length_append, List.length_singleton, maxDegreeDepth] using
    treeHeight_fringe_add_le hf

/-- Every attached component pays the selected depth, its attachment edge, and its own height. -/
theorem attachedForest_mem_height_add_le {t s : PlaneTree}
    (hs : s ∈ attachedForest t) :
    maxDegreeDepth t + 1 + s.treeHeight ≤ t.treeHeight := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hs
  apply attachedChild_height_add_le (i := j + 1)
  simpa only [attachedChild, Nat.add_sub_cancel] using hj

/-- Maximum component height in the selected attached forest, with zero for an empty forest. -/
def attachedForestHeight (t : PlaneTree) : ℕ :=
  (attachedForest t).toFinset.sup treeHeight

/-- The finset supremum is the maximum of the mapped component heights, computed as a list fold. -/
theorem attachedForestHeight_eq_foldr_max (t : PlaneTree) :
    attachedForestHeight t = ((attachedForest t).map treeHeight).foldr max 0 := by
  unfold attachedForestHeight
  generalize attachedForest t = F
  induction F with
  | nil => rfl
  | cons s F ih =>
    simp only [List.toFinset_cons, Finset.sup_insert, List.map_cons, List.foldr_cons]
    rw [ih]

/-- The selected attached forest height is at most the full height, including the empty case. -/
theorem attachedForestHeight_le_treeHeight (t : PlaneTree) :
    attachedForestHeight t ≤ t.treeHeight := by
  unfold attachedForestHeight
  apply Finset.sup_le
  intro s hs
  have h := attachedForest_mem_height_add_le (List.mem_toFinset.mp hs)
  omega

/-- For a nonempty attached forest, full height dominates depth plus one attachment edge plus
attached height. -/
theorem depth_add_one_add_attachedForestHeight_le (t : PlaneTree)
    (hne : attachedForest t ≠ []) :
    maxDegreeDepth t + 1 + attachedForestHeight t ≤ t.treeHeight := by
  have hne' : (attachedForest t).toFinset.Nonempty := (List.toFinset_nonempty_iff _).mpr hne
  obtain ⟨s, hs, hheight⟩ :=
    Finset.exists_mem_eq_sup (attachedForest t).toFinset hne' treeHeight
  change maxDegreeDepth t + 1 + (attachedForest t).toFinset.sup treeHeight ≤ t.treeHeight
  rw [hheight]
  exact attachedForest_mem_height_add_le (List.mem_toFinset.mp hs)

/-- A positive lower bound on attached height supplies the nonempty hypothesis automatically. Here
`g` only bounds the hypothesis; the conclusion retains the full attached forest height. -/
theorem depth_add_one_add_attachedForestHeight_le_of_pos (t : PlaneTree) {g : ℕ}
    (hg : 0 < g) (hle : g ≤ attachedForestHeight t) :
    maxDegreeDepth t + 1 + attachedForestHeight t ≤ t.treeHeight := by
  apply depth_add_one_add_attachedForestHeight_le
  intro hnil
  have hz : attachedForestHeight t = 0 := by simp [attachedForestHeight, hnil]
  omega

end

end BGW.PlaneTree
