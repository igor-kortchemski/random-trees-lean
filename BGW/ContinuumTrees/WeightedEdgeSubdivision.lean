/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Tree.WeightedEdgeSubdivision
public import BGW.ContinuumTrees.ContourEmbedding
import BGW.ContinuumTrees.WeightedEdgeSubdivisionAux
import BGW.ContinuumTrees.WeightedEdgeSubdivisionAuxRefine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real trees coded by weighted finite-tree contours

Weighted depths are interpolated along the discrete contour traversal. The resulting coding
quotient embeds every original vertex, realizes incoming edges as geodesic segments, and agrees
with unit subdivision when all incoming lengths are positive integers.
-/

@[expose] public section

open Metric Set
open BGW.ContinuumTrees.WeightedEdgeSubdivisionAux
open scoped NNReal

namespace BGW

namespace PlaneTree

namespace WeightedEdgeLengths

variable {t : PlaneTree}

/-- The list of weighted depths at the discrete contour visits. This intermediate list is
private; interpolation and its evaluation law form the public interface.
Source: [CurienKortchemskiMarzouk2021], line 341. -/
private def contour (W : WeightedEdgeLengths t) : List ℝ :=
  t.vertexContour.map W.depth

/-- Piecewise-linear interpolation of the weighted contour, using the same hat functions and
singleton normalization as `PlaneTree.contourFunction`. Source: [CurienKortchemskiMarzouk2021], line
341. -/
@[no_expose] noncomputable def contourFunction (W : WeightedEdgeLengths t) :
    C(unitInterval, ℝ) where
  toFun s := ∑ i : Fin W.contour.length, W.contour[i.val] *
    max 0 (1 - |(((W.contour).length - 1 : ℕ) : ℝ) * (s : ℝ) - (i : ℝ)|)
  continuous_toFun := by fun_prop

/-- The compact real tree coded by the weighted contour. Source: [CurienKortchemskiMarzouk2021],
line 341. -/
abbrev realization (W : WeightedEdgeLengths t) : Type :=
  ContinuumTrees.Coding.Space W.contourFunction

/-- Embed an original vertex at its first contour-visit time. Source:
[CurienKortchemskiMarzouk2021], line 341. -/
noncomputable def vertexEmbedding (W : WeightedEdgeLengths t) (u : t.Vertex) :
    W.realization :=
  ContinuumTrees.Coding.projection W.contourFunction
    (ContinuumTrees.FiniteTree.vertexTime t u)

private theorem length_weightedContour {t : PlaneTree} (W : WeightedEdgeLengths t) :
    W.contour.length = t.contour.length := by
  simp [contour]

private theorem length_vertexContour_eq_contour (t : PlaneTree) :
    t.vertexContour.length = t.contour.length := by
  simp

private theorem getElem_weightedContour {t : PlaneTree} (W : WeightedEdgeLengths t)
    {k : ℕ} (hk : k < W.contour.length) :
    W.contour[k] = W.depth (t.vertexContour[k]'(by
      have hk' : k < t.contour.length := by rwa [← length_weightedContour W]
      rwa [length_vertexContour_eq_contour])) := by
  simp only [contour, List.getElem_map]

private theorem contourFunction_eq_gridInterp {t : PlaneTree} (W : WeightedEdgeLengths t) :
    W.contourFunction = gridInterp W.contour := rfl

private def weightedIndex {t : PlaneTree} (W : WeightedEdgeLengths t)
    (a : Fin t.contour.length) : Fin W.contour.length :=
  ⟨a.val, by simpa only [length_weightedContour] using a.isLt⟩

private theorem gridTime_weightedIndex {t : PlaneTree} (W : WeightedEdgeLengths t)
    (a : Fin t.contour.length) :
    gridTime W.contour (weightedIndex W a) = t.contourTime a := by
  apply Subtype.ext
  change (a.val : ℝ) / (max (W.contour.length - 1) 1 : ℕ) =
    (a.val : ℝ) / (max (t.contour.length - 1) 1 : ℕ)
  rw [length_weightedContour]

private theorem weightedContourFunction_gridTime {t : PlaneTree} (W : WeightedEdgeLengths t)
    (a : Fin t.contour.length) :
    W.contourFunction (t.contourTime a) = W.depth t.vertexContour[a.val] := by
  rw [contourFunction_eq_gridInterp, ← gridTime_weightedIndex, gridInterp_gridTime]
  simp [contour, weightedIndex]

private theorem depth_append {t : PlaneTree} (W : WeightedEdgeLengths t) (u v : List ℕ) :
    W.depth (u ++ v) = W.depth u +
      (v.inits.tail.map fun w => (W.length (u ++ w) : ℝ)).sum := by
  have htail (xs ys : List (List ℕ)) (hx : xs ≠ []) : (xs ++ ys).tail = xs.tail ++ ys := by
    cases xs <;> simp_all
  have hu : u.inits ≠ [] := by cases u <;> simp [List.inits]
  rw [depth, List.inits_append, htail _ _ hu]
  simp only [depth, List.map_append, List.sum_append, List.map_map, Function.comp_def]

private theorem depth_mono_of_prefix {t : PlaneTree} (W : WeightedEdgeLengths t)
    {u v : List ℕ} (huv : u <+: v) : W.depth u ≤ W.depth v := by
  obtain ⟨w, rfl⟩ := huv
  rw [depth_append]
  have hnonneg : 0 ≤ (w.inits.tail.map fun z => (W.length (u ++ z) : ℝ)).sum := by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx
    exact NNReal.coe_nonneg _
  linarith

private theorem depth_lt_of_prefix_ne {t : PlaneTree} (W : WeightedEdgeLengths t)
    {u v : List ℕ} (huv : u <+: v) (hne : u ≠ v) (hv : t.IsVertex v) :
    W.depth u < W.depth v := by
  obtain ⟨w, rfl⟩ := huv
  have hw : w ≠ [] := by
    intro hw
    subst w
    simp at hne
  have htail : w.inits.tail ≠ [] := by
    intro ht
    have hlen := congrArg List.length ht
    simp only [List.length_nil, List.length_tail, List.length_inits] at hlen
    have hwlen : 0 < w.length := List.length_pos_iff.mpr hw
    omega
  have hsum : 0 < (w.inits.tail.map fun z => (W.length (u ++ z) : ℝ)).sum := by
    apply List.sum_pos
    · intro x hx
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
      have hzw : z <+: w := (List.mem_inits z w).mp (List.mem_of_mem_tail hz)
      obtain ⟨q, hq⟩ := hzw
      have hz0 : u ++ z ≠ [] := by
        intro hznil
        have hz' : z = [] := by cases u <;> simp_all
        subst z
        have hhead : ([] : List ℕ) ∈ w.inits.tail := hz
        have hnot : ([] : List ℕ) ∉ w.inits.tail := by
          cases w with
          | nil => simp at hw
          | cons a w => simp [List.inits]
        exact hnot hhead
      have hpresent : t.IsVertex (u ++ z) := by
        apply IsVertex.prefix (v := q)
        simpa only [List.append_assoc, hq] using hv
      exact_mod_cast W.length_pos (u ++ z) hpresent hz0
    · cases hws : w.inits.tail <;> simp_all
  rw [depth_append]
  linarith

end WeightedEdgeLengths

namespace WeightedEdgeSubdivision

open WeightedEdgeLengths

variable {t : PlaneTree}

/-- The weighted contour takes the weighted depth at every original vertex's first visit. Source:
[CurienKortchemskiMarzouk2021], line 341, with path sums replacing unit depth. -/
@[simp] theorem weightedContourFunction_vertexTime (W : WeightedEdgeLengths t)
    (u : t.Vertex) :
    W.contourFunction (ContinuumTrees.FiniteTree.vertexTime t u) = W.depth u.val := by
  let a : Fin t.contour.length := ⟨2 * t.vertices.idxOf u.val - u.val.length,
    (List.getElem?_eq_some_iff.mp (getElem?_contour_first_visit
      (List.getElem?_idxOf ((mem_vertices_iff t u.val).mpr u.property)))).1⟩
  change W.contourFunction (t.contourTime a) = W.depth u.val
  rw [weightedContourFunction_gridTime]
  obtain ⟨hlt, haddr, _⟩ := List.idxOf?_eq_some_iff.mp
    (idxOf?_vertexContour_of_getElem?_vertices
      (List.getElem?_idxOf ((mem_vertices_iff t u.val).mpr u.property)))
  have hvisit : t.vertexContour[a.val]? = some u.val :=
    List.getElem?_eq_some_iff.mpr ⟨hlt, haddr⟩
  have halt : a.val < t.vertexContour.length := by simpa using a.isLt
  exact congrArg W.depth
    (Option.some.inj ((List.getElem?_eq_getElem halt).symm.trans hvisit))

/-- Distances between embedded original vertices are exactly weighted LCA path sums. Source:
[CurienKortchemskiMarzouk2021],
line 341; the two branches below the LCA give the sum of consecutive split-edge lengths. -/
theorem dist_vertexEmbedding (W : WeightedEdgeLengths t) (u v : t.Vertex) :
    dist (W.vertexEmbedding u) (W.vertexEmbedding v) = W.pathDist u.val v.val := by
  let hu : t.vertices[t.vertices.idxOf u.val]? = some u.val :=
    List.getElem?_idxOf ((mem_vertices_iff t u.val).mpr u.property)
  let hv : t.vertices[t.vertices.idxOf v.val]? = some v.val :=
    List.getElem?_idxOf ((mem_vertices_iff t v.val).mpr v.property)
  let a : Fin t.contour.length := ⟨2 * t.vertices.idxOf u.val - u.val.length,
    (List.getElem?_eq_some_iff.mp (getElem?_contour_first_visit hu)).1⟩
  let b : Fin t.contour.length := ⟨2 * t.vertices.idxOf v.val - v.val.length,
    (List.getElem?_eq_some_iff.mp (getElem?_contour_first_visit hv)).1⟩
  have ha : t.vertexContour[a.val]? = some u.val := by
    obtain ⟨hlt, haddr, _⟩ := List.idxOf?_eq_some_iff.mp
      (idxOf?_vertexContour_of_getElem?_vertices hu)
    exact List.getElem?_eq_some_iff.mpr ⟨hlt, haddr⟩
  have hb : t.vertexContour[b.val]? = some v.val := by
    obtain ⟨hlt, haddr, _⟩ := List.idxOf?_eq_some_iff.mp
      (idxOf?_vertexContour_of_getElem?_vertices hv)
    exact List.getElem?_eq_some_iff.mpr ⟨hlt, haddr⟩
  change ContinuumTrees.Coding.codingDist W.contourFunction (t.contourTime a) (t.contourTime b) =
    W.pathDist u.val v.val
  rw [contourFunction_eq_gridInterp, ← gridTime_weightedIndex W a,
    ← gridTime_weightedIndex W b]
  have hmin : ContinuumTrees.Coding.intervalMin (gridInterp W.contour)
      (gridTime W.contour (weightedIndex W a)) (gridTime W.contour (weightedIndex W b)) =
      W.depth (lca u.val v.val) := by
    apply intervalMin_gridTime_eq
    · intro k hklo hkhi
      have hk : k.val < t.vertexContour.length := by
        exact k.isLt.trans_eq
          ((length_weightedContour W).trans (length_vertexContour_eq_contour t).symm)
      have hkw : t.vertexContour[k.val]? = some t.vertexContour[k.val] :=
        List.getElem?_eq_getElem hk
      rw [getElem_weightedContour W k.isLt]
      exact depth_mono_of_prefix W
        (lca_prefix_vertexContour_between_visits ha hb hklo hkhi hkw)
    · obtain ⟨k, hklo, hkhi, hkw⟩ := lca_visit_between_first_visits hu hv
      have hkwlt : k < t.vertexContour.length := (List.getElem?_eq_some_iff.mp hkw).1
      have hk : k < W.contour.length := by
        rw [length_weightedContour, ← length_vertexContour_eq_contour]
        exact hkwlt
      refine ⟨⟨k, hk⟩, hklo, hkhi, ?_⟩
      rw [getElem_weightedContour W hk]
      apply congrArg W.depth
      exact Option.some.inj ((List.getElem?_eq_getElem hkwlt).symm.trans hkw)
  rw [ContinuumTrees.Coding.codingDist, hmin, gridInterp_gridTime, gridInterp_gridTime]
  have hau : W.contour[(weightedIndex W a).val] = W.depth u.val := by
    rw [getElem_weightedContour W (weightedIndex W a).isLt]
    apply congrArg W.depth
    have halt : a.val < t.vertexContour.length := by
      rw [length_vertexContour_eq_contour]
      exact a.isLt
    exact Option.some.inj ((List.getElem?_eq_getElem halt).symm.trans ha)
  have hbv : W.contour[(weightedIndex W b).val] = W.depth v.val := by
    rw [getElem_weightedContour W (weightedIndex W b).isLt]
    apply congrArg W.depth
    have halt : b.val < t.vertexContour.length := by
      rw [length_vertexContour_eq_contour]
      exact b.isLt
    exact Option.some.inj ((List.getElem?_eq_getElem halt).symm.trans hb)
  rw [WeightedEdgeLengths.pathDist]
  change W.contour[(weightedIndex W a).val] + W.contour[(weightedIndex W b).val] -
    2 * W.depth (lca u.val v.val) = _
  rw [hau, hbv]

private theorem dist_incomingEdge_aux (W : WeightedEdgeLengths t) (u v : t.Vertex)
    (i : ℕ) (hv : v.val = u.val ++ [i]) :
    dist (W.vertexEmbedding u) (W.vertexEmbedding v) = (W.length v.val : ℝ) := by
  rw [dist_vertexEmbedding, hv]
  have hlca : lca u.val (u.val ++ [i]) = u.val :=
    (lca_eq_left_iff _ _).mpr (List.prefix_append _ _)
  have hdepth : W.depth (u.val ++ [i]) = W.depth u.val + (W.length (u.val ++ [i]) : ℝ) := by
    simpa using depth_append W u.val [i]
  rw [WeightedEdgeLengths.pathDist, hlca, hdepth]
  ring

/-- Each incoming parent-child edge has an isometric parametrization by its assigned closed length
interval, from the embedded parent to the embedded child. Source: [CurienKortchemskiMarzouk2021],
line 341. -/
theorem exists_incomingEdge_isometry (W : WeightedEdgeLengths t) (u : t.Vertex)
    (i : ℕ) (hu : t.IsVertex (u.val ++ [i])) :
    ∃ γ : Set.Icc (0 : ℝ) (W.length (u.val ++ [i]) : ℝ) → W.realization,
      Isometry γ ∧
      γ ⟨0, by exact ⟨le_rfl, by positivity⟩⟩ = W.vertexEmbedding u ∧
      γ ⟨(W.length (u.val ++ [i]) : ℝ), by simp⟩ =
        W.vertexEmbedding ⟨u.val ++ [i], hu⟩ := by
  let v : t.Vertex := ⟨u.val ++ [i], hu⟩
  obtain ⟨γ, hγ⟩ := ((ContinuumTrees.Coding.isRealTree W.contourFunction)
    (W.vertexEmbedding u) (W.vertexEmbedding v)).1
  have hdist : dist (W.vertexEmbedding u) (W.vertexEmbedding v) =
      (W.length (u.val ++ [i]) : ℝ) := dist_incomingEdge_aux W u v i rfl
  unfold ContinuumTrees.RealTree.IsSegment at hγ
  rw [hdist] at hγ
  refine ⟨fun x => γ x.val, ?_, ?_, ?_⟩
  · apply Isometry.of_dist_eq
    intro a b
    change dist (γ a.val) (γ b.val) = |a.val - b.val|
    exact hγ.2.2 a.val a.property b.val b.property
  · exact hγ.1
  · exact hγ.2.1

private theorem contour_eq_depth_of_visit (W : WeightedEdgeLengths t) {k : ℕ}
    (hk : k < W.contour.length) {a : List ℕ} (ha : t.vertexContour[k]? = some a) :
    W.contour[k] = W.depth a := by
  rw [getElem_weightedContour W hk]
  apply congrArg W.depth
  have hk' : k < t.vertexContour.length := (List.getElem?_eq_some_iff.mp ha).1
  exact Option.some.inj ((List.getElem?_eq_getElem hk').symm.trans ha)

private theorem pathDist_self (W : WeightedEdgeLengths t) (u : List ℕ) :
    W.pathDist u u = 0 := by
  simp only [WeightedEdgeLengths.pathDist, lca_self]
  ring

/-- Coding distance at two arbitrary contour visits is their weighted path sum. -/
private theorem codingDist_visits (W : WeightedEdgeLengths t) (a b : Fin t.contour.length)
    {u v : List ℕ} (ha : t.vertexContour[a.val]? = some u)
    (hb : t.vertexContour[b.val]? = some v) :
    ContinuumTrees.Coding.codingDist W.contourFunction (t.contourTime a) (t.contourTime b) =
      W.pathDist u v := by
  rw [contourFunction_eq_gridInterp, ← gridTime_weightedIndex W a,
    ← gridTime_weightedIndex W b]
  have hmin : ContinuumTrees.Coding.intervalMin (gridInterp W.contour)
      (gridTime W.contour (weightedIndex W a)) (gridTime W.contour (weightedIndex W b)) =
      W.depth (lca u v) := by
    apply intervalMin_gridTime_eq
    · intro k hklo hkhi
      have hk : k.val < t.vertexContour.length := by
        exact k.isLt.trans_eq
          ((length_weightedContour W).trans (length_vertexContour_eq_contour t).symm)
      have hkw : t.vertexContour[k.val]? = some t.vertexContour[k.val] :=
        List.getElem?_eq_getElem hk
      rw [getElem_weightedContour W k.isLt]
      exact depth_mono_of_prefix W
        (lca_prefix_vertexContour_between_visits ha hb hklo hkhi hkw)
    · obtain ⟨k, hklo, hkhi, hkw⟩ := lca_visit_between_contour_visits ha hb
      have hkwlt : k < t.vertexContour.length := (List.getElem?_eq_some_iff.mp hkw).1
      have hk : k < W.contour.length := by
        rw [length_weightedContour, ← length_vertexContour_eq_contour]
        exact hkwlt
      exact ⟨⟨k, hk⟩, hklo, hkhi, contour_eq_depth_of_visit W hk hkw⟩
  rw [ContinuumTrees.Coding.codingDist, hmin, gridInterp_gridTime, gridInterp_gridTime,
    contour_eq_depth_of_visit W (weightedIndex W a).isLt ha,
    contour_eq_depth_of_visit W (weightedIndex W b).isLt hb, WeightedEdgeLengths.pathDist]

/-- Every contour visit time projects to the embedding of the visited vertex. -/
private theorem projection_contourTime_visit (W : WeightedEdgeLengths t)
    (c : Fin t.contour.length) {a : List ℕ} (ha : t.vertexContour[c.val]? = some a) :
    ContinuumTrees.Coding.projection W.contourFunction (t.contourTime c) =
      W.vertexEmbedding ⟨a, visit_isVertex ha⟩ := by
  have hu : t.vertices[t.vertices.idxOf a]? = some a :=
    List.getElem?_idxOf ((mem_vertices_iff t a).mpr (visit_isVertex ha))
  let b : Fin t.contour.length := ⟨2 * t.vertices.idxOf a - a.length,
    (List.getElem?_eq_some_iff.mp (getElem?_contour_first_visit hu)).1⟩
  have hb : t.vertexContour[b.val]? = some a := by
    obtain ⟨hlt, haddr, _⟩ := List.idxOf?_eq_some_iff.mp
      (idxOf?_vertexContour_of_getElem?_vertices hu)
    exact List.getElem?_eq_some_iff.mpr ⟨hlt, haddr⟩
  change _ = ContinuumTrees.Coding.projection W.contourFunction (t.contourTime b)
  rw [ContinuumTrees.Coding.projection_eq_iff, codingDist_visits W c b ha hb, pathDist_self]

/-- A reparametrized traversal of one contour segment is an isometric edge path. -/
private theorem isometry_segment (W : WeightedEdgeLengths t) (hN : 1 ≤ t.contour.length - 1)
    {k : ℕ} (hk : k + 1 ≤ t.contour.length - 1) {a b : List ℕ}
    (ha : t.vertexContour[k]? = some a) (hb : t.vertexContour[k + 1]? = some b)
    {L d : ℝ} (θ : ℝ → ℝ) (hθ : ∀ h ∈ Icc (0 : ℝ) L, θ h ∈ Icc (0 : ℝ) 1)
    (hval : ∀ h ∈ Icc (0 : ℝ) L, (1 - θ h) * W.depth a + θ h * W.depth b = d + h) :
    ∃ τ : Icc (0 : ℝ) L → unitInterval,
      (∀ h, ((t.contour.length - 1 : ℕ) : ℝ) * (τ h : ℝ) = k + θ h) ∧
      Isometry (fun h => ContinuumTrees.Coding.projection W.contourFunction (τ h)) := by
  have hNR : (0 : ℝ) < ((t.contour.length - 1 : ℕ) : ℝ) := by exact_mod_cast hN
  have hlenW := length_weightedContour W
  have hNW : ((W.contour.length - 1 : ℕ) : ℝ) = ((t.contour.length - 1 : ℕ) : ℝ) := by
    rw [hlenW]
  have hkW : k + 1 < W.contour.length := by rw [hlenW]; omega
  let τ : Icc (0 : ℝ) L → unitInterval := fun h =>
    ⟨((k : ℝ) + θ h) / (t.contour.length - 1 : ℕ), segment_time_mem hN hk (hθ h h.2)⟩
  have hτ : ∀ h, ((t.contour.length - 1 : ℕ) : ℝ) * (τ h : ℝ) = k + θ h := by
    intro h
    change _ * (((k : ℝ) + θ h) / _) = _
    exact mul_div_cancel₀ _ hNR.ne'
  have hτW : ∀ h, ((W.contour.length - 1 : ℕ) : ℝ) * (τ h : ℝ) = k + θ h := by
    intro h
    rw [hNW, hτ]
  have hfval : ∀ h, gridInterp W.contour (τ h) = d + h := by
    intro h
    have hθh := hθ h h.2
    have hseg := gridInterp_on_segment W.contour k (τ h) hkW
      (by rw [hτW]; linarith [hθh.1]) (by rw [hτW]; linarith [hθh.2])
    dsimp only at hseg
    rw [hseg, hτW, contour_eq_depth_of_visit W _ ha, contour_eq_depth_of_visit W _ hb,
      ← hval h h.2]
    ring
  refine ⟨τ, hτ, Isometry.of_dist_eq fun h h' => ?_⟩
  have hmem : ∀ h, (k : ℝ) ≤ ((W.contour.length - 1 : ℕ) : ℝ) * (τ h : ℝ) ∧
      ((W.contour.length - 1 : ℕ) : ℝ) * (τ h : ℝ) ≤ (k : ℝ) + 1 := by
    intro h
    rw [hτW]
    exact ⟨by linarith [(hθ h h.2).1], by linarith [(hθ h h.2).2]⟩
  rw [ContinuumTrees.Coding.dist_projection, contourFunction_eq_gridInterp,
    codingDist_gridInterp_of_segment W.contour k hkW _ _ (hmem h) (hmem h'), hfval, hfval,
    Subtype.dist_eq, Real.dist_eq]
  ring_nf

private theorem projection_eq_root_of_duration_zero (W : WeightedEdgeLengths t)
    (hN : t.contour.length - 1 = 0) (s : unitInterval) :
    ContinuumTrees.Coding.projection W.contourFunction s =
      W.vertexEmbedding (ContinuumTrees.FiniteTree.root t) := by
  have hN' : W.contour.length - 1 = 0 := by rw [length_weightedContour]; exact hN
  have hconst : ∀ r : unitInterval, W.contourFunction r = W.contourFunction 0 := by
    intro r
    rw [contourFunction_eq_gridInterp]
    simp only [gridInterp, ContinuousMap.coe_mk, hN', Nat.cast_zero, zero_mul]
  unfold WeightedEdgeLengths.vertexEmbedding
  rw [ContinuumTrees.FiniteTree.vertexTime_root, ContinuumTrees.Coding.projection_eq_iff]
  refine le_antisymm ?_ (ContinuumTrees.Coding.codingDist_nonneg _ _ _)
  have hm : W.contourFunction 0 ≤ ContinuumTrees.Coding.intervalMin W.contourFunction s 0 :=
    ContinuumTrees.Coding.le_intervalMin _ _ _ (fun r _ => (hconst r).ge)
  rw [ContinuumTrees.Coding.codingDist, hconst s]
  linarith

private theorem mem_edge_down (W : WeightedEdgeLengths t) (hN : 1 ≤ t.contour.length - 1)
    {k : ℕ} (hk : k + 1 ≤ t.contour.length - 1) (s : unitInterval)
    (hks : (k : ℝ) ≤ ((t.contour.length - 1 : ℕ) : ℝ) * (s : ℝ))
    (hsk : ((t.contour.length - 1 : ℕ) : ℝ) * (s : ℝ) ≤ k + 1)
    {a : List ℕ} {i : ℕ} (ha : t.vertexContour[k]? = some a)
    (hb : t.vertexContour[k + 1]? = some (a ++ [i])) :
    ∃ γ : Set.Icc (0 : ℝ) (W.length (a ++ [i]) : ℝ) → W.realization,
      Isometry γ ∧
      γ ⟨0, by exact ⟨le_rfl, by positivity⟩⟩ = W.vertexEmbedding ⟨a, visit_isVertex ha⟩ ∧
      γ ⟨(W.length (a ++ [i]) : ℝ), by simp⟩ =
        W.vertexEmbedding ⟨a ++ [i], visit_isVertex hb⟩ ∧
      ContinuumTrees.Coding.projection W.contourFunction s ∈ Set.range γ := by
  have hNR : (0 : ℝ) < ((t.contour.length - 1 : ℕ) : ℝ) := by exact_mod_cast hN
  have hL : (0 : ℝ) < W.length (a ++ [i]) := by
    exact_mod_cast W.length_pos _ (visit_isVertex hb) (by simp)
  have hL' : (W.length (a ++ [i]) : ℝ) ≠ 0 := hL.ne'
  have hdepth : W.depth (a ++ [i]) = W.depth a + (W.length (a ++ [i]) : ℝ) := by
    simpa using depth_append W a [i]
  obtain ⟨τ, hτ, hiso⟩ := isometry_segment W hN hk ha hb (d := W.depth a)
    (fun h => h / W.length (a ++ [i]))
    (fun h hh => ⟨div_nonneg hh.1 hL.le, (div_le_one hL).mpr hh.2⟩)
    (fun h _ => by rw [hdepth, mul_add, div_mul_cancel₀ _ hL']; ring)
  refine ⟨fun h => ContinuumTrees.Coding.projection W.contourFunction (τ h), hiso, ?_, ?_, ?_⟩
  · rw [← projection_contourTime_visit W ⟨k, by omega⟩ ha]
    dsimp only
    congr 1
    apply unitInterval_eq_of_mul hNR
    rw [hτ, duration_mul_contourTime]
    simp
  · rw [← projection_contourTime_visit W ⟨k + 1, by omega⟩ hb]
    dsimp only
    congr 1
    apply unitInterval_eq_of_mul hNR
    rw [hτ, duration_mul_contourTime]
    simp [hL']
  · refine ⟨⟨W.length (a ++ [i]) * (((t.contour.length - 1 : ℕ) : ℝ) * (s : ℝ) - k),
      mul_nonneg hL.le (by linarith), by nlinarith⟩, ?_⟩
    change ContinuumTrees.Coding.projection W.contourFunction (τ _) = _
    congr 1
    apply unitInterval_eq_of_mul hNR
    rw [hτ]
    dsimp only
    rw [mul_div_cancel_left₀ _ hL']
    ring

private theorem mem_edge_up (W : WeightedEdgeLengths t) (hN : 1 ≤ t.contour.length - 1)
    {k : ℕ} (hk : k + 1 ≤ t.contour.length - 1) (s : unitInterval)
    (hks : (k : ℝ) ≤ ((t.contour.length - 1 : ℕ) : ℝ) * (s : ℝ))
    (hsk : ((t.contour.length - 1 : ℕ) : ℝ) * (s : ℝ) ≤ k + 1)
    {b : List ℕ} {i : ℕ} (ha : t.vertexContour[k]? = some (b ++ [i]))
    (hb : t.vertexContour[k + 1]? = some b) :
    ∃ γ : Set.Icc (0 : ℝ) (W.length (b ++ [i]) : ℝ) → W.realization,
      Isometry γ ∧
      γ ⟨0, by exact ⟨le_rfl, by positivity⟩⟩ = W.vertexEmbedding ⟨b, visit_isVertex hb⟩ ∧
      γ ⟨(W.length (b ++ [i]) : ℝ), by simp⟩ =
        W.vertexEmbedding ⟨b ++ [i], visit_isVertex ha⟩ ∧
      ContinuumTrees.Coding.projection W.contourFunction s ∈ Set.range γ := by
  have hNR : (0 : ℝ) < ((t.contour.length - 1 : ℕ) : ℝ) := by exact_mod_cast hN
  have hL : (0 : ℝ) < W.length (b ++ [i]) := by
    exact_mod_cast W.length_pos _ (visit_isVertex ha) (by simp)
  have hL' : (W.length (b ++ [i]) : ℝ) ≠ 0 := hL.ne'
  have hdepth : W.depth (b ++ [i]) = W.depth b + (W.length (b ++ [i]) : ℝ) := by
    simpa using depth_append W b [i]
  obtain ⟨τ, hτ, hiso⟩ := isometry_segment W hN hk ha hb (d := W.depth b)
    (fun h => 1 - h / W.length (b ++ [i]))
    (fun h hh => ⟨by rw [sub_nonneg, div_le_one hL]; exact hh.2,
      by linarith [div_nonneg hh.1 hL.le]⟩)
    (fun h _ => by
      rw [hdepth, show 1 - (1 - h / (W.length (b ++ [i]) : ℝ)) = h / W.length (b ++ [i]) by
        ring, mul_add, div_mul_cancel₀ _ hL']
      ring)
  refine ⟨fun h => ContinuumTrees.Coding.projection W.contourFunction (τ h), hiso, ?_, ?_, ?_⟩
  · rw [← projection_contourTime_visit W ⟨k + 1, by omega⟩ hb]
    dsimp only
    congr 1
    apply unitInterval_eq_of_mul hNR
    rw [hτ, duration_mul_contourTime]
    simp
  · rw [← projection_contourTime_visit W ⟨k, by omega⟩ ha]
    dsimp only
    congr 1
    apply unitInterval_eq_of_mul hNR
    rw [hτ, duration_mul_contourTime]
    simp [hL']
  · refine ⟨⟨W.length (b ++ [i]) * (k + 1 - ((t.contour.length - 1 : ℕ) : ℝ) * (s : ℝ)),
      mul_nonneg hL.le (by linarith), by nlinarith⟩, ?_⟩
    change ContinuumTrees.Coding.projection W.contourFunction (τ _) = _
    congr 1
    apply unitInterval_eq_of_mul hNR
    rw [hτ]
    dsimp only
    rw [mul_div_cancel_left₀ _ hL']
    ring

/-- Every point of a weighted realization is the embedded root or lies on an isometrically
parametrized incoming edge. The first alternative also covers the singleton tree. -/
theorem eq_root_or_mem_incomingEdge_isometry (W : WeightedEdgeLengths t)
    (x : W.realization) :
    x = W.vertexEmbedding (ContinuumTrees.FiniteTree.root t) ∨
      ∃ (u : t.Vertex) (i : ℕ) (hu : t.IsVertex (u.val ++ [i]))
        (γ : Set.Icc (0 : ℝ) (W.length (u.val ++ [i]) : ℝ) → W.realization),
        Isometry γ ∧
        γ ⟨0, by exact ⟨le_rfl, by positivity⟩⟩ = W.vertexEmbedding u ∧
        γ ⟨(W.length (u.val ++ [i]) : ℝ), by simp⟩ =
          W.vertexEmbedding ⟨u.val ++ [i], hu⟩ ∧
        x ∈ Set.range γ := by
  obtain ⟨s, rfl⟩ := ContinuumTrees.Coding.projection_surjective W.contourFunction x
  by_cases hN : t.contour.length - 1 = 0
  · exact Or.inl (projection_eq_root_of_duration_zero W hN s)
  right
  have hN1 : 1 ≤ t.contour.length - 1 := Nat.one_le_iff_ne_zero.mpr hN
  obtain ⟨k, hk, hks, hsk⟩ := exists_nat_segment hN1 (mul_nonneg (Nat.cast_nonneg _) s.2.1)
    (mul_le_of_le_one_right (Nat.cast_nonneg _) s.2.2)
  have hk1 : k + 1 < t.vertexContour.length := by
    rw [length_vertexContour_eq_contour]
    omega
  obtain ⟨a, ha⟩ : ∃ a, t.vertexContour[k]? = some a :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨b, hb⟩ : ∃ b, t.vertexContour[k + 1]? = some b :=
    ⟨_, List.getElem?_eq_getElem hk1⟩
  have hadj := List.isChain_iff_getElem.mp (isChain_vertexContour t) k hk1
  have hak : t.vertexContour[k] = a :=
    Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans ha)
  have hbk : t.vertexContour[k + 1] = b :=
    Option.some.inj ((List.getElem?_eq_getElem hk1).symm.trans hb)
  rw [hak, hbk] at hadj
  rcases parent_child_of_graphDist_eq_one hadj with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact ⟨⟨a, visit_isVertex ha⟩, i, visit_isVertex hb,
      mem_edge_down W hN1 hk s hks hsk ha hb⟩
  · exact ⟨⟨b, visit_isVertex hb⟩, i, visit_isVertex ha,
      mem_edge_up W hN1 hk s hks hsk ha hb⟩

/-- The geodesic length of an incoming edge is its assigned positive length. Source:
[CurienKortchemskiMarzouk2021], line 341.
 -/
theorem dist_incomingEdge (W : WeightedEdgeLengths t) (u v : t.Vertex)
    (i : ℕ) (hv : v.val = u.val ++ [i]) :
    dist (W.vertexEmbedding u) (W.vertexEmbedding v) = (W.length v.val : ℝ) := by
  exact dist_incomingEdge_aux W u v i hv

/-- Distinct original vertices have distinct embedded points; the proof uses positivity of every
incoming length. Source: [CurienKortchemskiMarzouk2021], lines 339-341. -/
theorem vertexEmbedding_injective (W : WeightedEdgeLengths t) :
    Function.Injective W.vertexEmbedding := by
  intro u v huv
  apply Subtype.ext
  have hd : W.pathDist u.val v.val = 0 := by
    rw [← dist_vertexEmbedding, huv, dist_self]
  have hule : W.depth (lca u.val v.val) ≤ W.depth u.val :=
    depth_mono_of_prefix W (lca_prefix_left _ _)
  have hvle : W.depth (lca u.val v.val) ≤ W.depth v.val :=
    depth_mono_of_prefix W (lca_prefix_right _ _)
  rw [WeightedEdgeLengths.pathDist] at hd
  have hueq : W.depth (lca u.val v.val) = W.depth u.val := by linarith
  have hveq : W.depth (lca u.val v.val) = W.depth v.val := by linarith
  have hlu : lca u.val v.val = u.val := by
    by_contra hne
    have hlt := depth_lt_of_prefix_ne W (lca_prefix_left u.val v.val) hne u.property
    linarith
  have hrv : lca u.val v.val = v.val := by
    by_contra hne
    have hlt := depth_lt_of_prefix_ne W (lca_prefix_right u.val v.val) hne v.property
    linarith
  exact hlu.symm.trans hrv


private theorem depth_unit (t : PlaneTree) (u : List ℕ) :
    (WeightedEdgeLengths.unit t).depth u = (u.length : ℝ) := by
  have hsum (xs : List (List ℕ)) :
      (xs.map fun v => (((WeightedEdgeLengths.unit t).length v : ℝ≥0) : ℝ)).sum =
        (xs.length : ℝ) := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [WeightedEdgeLengths.unit, add_comm]
  rw [WeightedEdgeLengths.depth, hsum]
  simp

/-- At unit incoming lengths the weighted interpolated contour equals the unit-edge contour
function. Source: [CurienKortchemskiMarzouk2021], line 341 with $n_e=1$. -/
theorem weightedContourFunction_unit (t : PlaneTree) :
    (WeightedEdgeLengths.unit t).contourFunction = t.contourFunction := by
  have hlist : (WeightedEdgeLengths.unit t).contour =
      List.map (fun n : ℕ => (n : ℝ)) t.contour := by
    calc
      (WeightedEdgeLengths.unit t).contour = t.vertexContour.map fun u => (u.length : ℝ) := by
        simp only [WeightedEdgeLengths.contour]
        apply List.map_congr_left
        intro u hu
        exact depth_unit t u
      _ = List.map (fun n : ℕ => (n : ℝ)) (t.vertexContour.map List.length) := by
        simpa only [Function.comp_def] using
          (List.map_map (l := t.vertexContour) (f := List.length)
            (g := fun n : ℕ => (n : ℝ))).symm
      _ = List.map (fun n : ℕ => (n : ℝ)) t.contour := by rw [map_length_vertexContour]
  rw [WeightedEdgeLengths.contourFunction_eq_gridInterp, hlist]
  apply ContinuousMap.ext
  intro s
  simp only [gridInterp, PlaneTree.contourFunction, ContinuousMap.coe_mk, List.getElem_map]
  let e : Fin (List.map (fun n : ℕ => (n : ℝ)) t.contour).length ≃ Fin t.contour.length :=
    finCongr (List.length_map (fun n : ℕ => (n : ℝ)))
  apply Fintype.sum_equiv e
  intro i
  simp [e, List.length_map, Fin.cast]


/-- At unit incoming lengths, embedded original-vertex distance recovers `vertexGraph_dist`.
Source: [CurienKortchemskiMarzouk2021], line 341 with every split having one edge. -/
theorem dist_vertexEmbedding_unit (t : PlaneTree) (u v : t.Vertex) :
    dist ((WeightedEdgeLengths.unit t).vertexEmbedding u)
      ((WeightedEdgeLengths.unit t).vertexEmbedding v) = ((vertexGraph t).dist u v : ℝ) := by
  rw [dist_vertexEmbedding, weightedPathDist_unitEdgeLengths, vertexGraph_dist]

/-- The weighted realization of the singleton tree is a subsingleton. Source:
[CurienKortchemskiMarzouk2021], line 341 with
no edges to split. -/
theorem subsingleton_realization_leaf (W : WeightedEdgeLengths leaf) :
    Subsingleton W.realization := by
  have hlist : W.contour = [0] := by
    simp [WeightedEdgeLengths.contour, WeightedEdgeLengths.depth]
  constructor
  intro x y
  obtain ⟨s, rfl⟩ := ContinuumTrees.Coding.projection_surjective W.contourFunction x
  obtain ⟨r, rfl⟩ := ContinuumTrees.Coding.projection_surjective W.contourFunction y
  rw [← dist_eq_zero, ContinuumTrees.Coding.dist_projection,
    ContinuumTrees.Coding.codingDist]
  have hzero : W.contourFunction = 0 := by
    rw [WeightedEdgeLengths.contourFunction_eq_gridInterp, hlist]
    apply ContinuousMap.ext
    intro z
    simp [gridInterp]
  rw [hzero]
  simp [ContinuumTrees.Coding.intervalMin]

private theorem depth_eq_length_originalAddress (W : WeightedEdgeLengths t)
    (length : List ℕ → ℕ)
    (hlength : ∀ u : t.Vertex, u.val ≠ [] → W.length u.val = length u.val)
    {u : List ℕ} (hu : t.IsVertex u) :
    W.depth u = ((integralSubdivideOriginalAddress length u).length : ℝ) := by
  have hpre : ∀ v, v <+: u → t.IsVertex v := by
    rintro v ⟨w, rfl⟩
    exact hu.prefix
  have hlen : ∀ v, v <+: u → v ≠ [] → (W.length v : ℝ) = (length v : ℝ) := by
    intro v hv hv0
    exact_mod_cast hlength ⟨v, hpre v hv⟩ hv0
  have hpos : ∀ v, v <+: u → v ≠ [] → 0 < length v := by
    intro v hv hv0
    have h := W.length_pos v (hpre v hv) hv0
    rw [hlength ⟨v, hpre v hv⟩ hv0] at h
    exact_mod_cast h
  rw [length_integralSubdivideOriginalAddress length u hpos, WeightedEdgeLengths.depth,
    Nat.cast_list_sum, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro v hv
  exact hlen v ((List.mem_inits v u).mp (List.mem_of_mem_tail hv)) (mem_inits_tail_ne_nil hv)

/-- The singleton case of the subdivision time change: both contours vanish identically. -/
private theorem timeChange_integralSubdivide_of_duration_zero (W : WeightedEdgeLengths t)
    (length : List ℕ → ℕ) (hN : t.contour.length - 1 = 0) :
    (∀ s, (integralSubdivide length t).contourFunction s = W.contourFunction s) ∧
      ∀ u : t.Vertex, ∃ c : Fin (integralSubdivide length t).contour.length,
        ContinuumTrees.FiniteTree.vertexTime t u = (integralSubdivide length t).contourTime c ∧
        (integralSubdivide length t).vertexContour[c.val]? =
          some (integralSubdivideOriginalAddress length u.val) := by
  have hlen1 : t.vertexContour.length = 1 := by
    have := length_vertexContour_eq_contour t
    have := t.vertexContour.length_pos_iff.mpr (vertexContour_ne_nil t)
    omega
  have hvc1 : t.vertexContour = [[]] := by
    obtain ⟨ys, hys⟩ := List.head?_eq_some_iff.mp (head?_vertexContour t)
    rw [hys] at hlen1 ⊢
    simp only [List.length_cons, Nat.add_eq_right, List.length_eq_zero_iff] at hlen1
    rw [hlen1]
  have hvc' : (integralSubdivide length t).vertexContour = [[]] := by
    rw [vertexContour_integralSubdivide, hvc1]
    rfl
  have hcon' : (integralSubdivide length t).contour = [0] := by
    rw [← map_length_vertexContour, hvc']
    rfl
  have hconW : W.contour = [0] := by
    simp [WeightedEdgeLengths.contour, hvc1, WeightedEdgeLengths.depth]
  refine ⟨fun s => ?_, fun u => ?_⟩
  · rw [← gridInterp_cast_contour, contourFunction_eq_gridInterp, hcon', hconW]
    simp [gridInterp]
  · have hu0 : u.val = [] := by
      have := (mem_vertexContour_iff t u.val).mpr u.property
      rw [hvc1] at this
      simpa using this
    refine ⟨⟨0, by rw [hcon']; simp⟩, ?_, ?_⟩
    · have hroot : u = ContinuumTrees.FiniteTree.root t := Subtype.ext hu0
      rw [hroot, ContinuumTrees.FiniteTree.vertexTime_root]
      apply Subtype.ext
      simp [PlaneTree.contourTime]
    · rw [hvc', hu0]
      rfl

private theorem exists_timeChange_integralSubdivide (W : WeightedEdgeLengths t)
    (length : List ℕ → ℕ)
    (hlength : ∀ u : t.Vertex, u.val ≠ [] → W.length u.val = length u.val) :
    ∃ τ : unitInterval → unitInterval, Monotone τ ∧ Continuous τ ∧ Function.Surjective τ ∧
      (∀ s, (integralSubdivide length t).contourFunction (τ s) = W.contourFunction s) ∧
      ∀ u : t.Vertex, ∃ c : Fin (integralSubdivide length t).contour.length,
        τ (ContinuumTrees.FiniteTree.vertexTime t u) =
          (integralSubdivide length t).contourTime c ∧
        (integralSubdivide length t).vertexContour[c.val]? =
          some (integralSubdivideOriginalAddress length u.val) := by
  by_cases hN0 : t.contour.length - 1 = 0
  · obtain ⟨hfg, hvert⟩ := timeChange_integralSubdivide_of_duration_zero W length hN0
    exact ⟨id, monotone_id, continuous_id, Function.surjective_id, hfg, hvert⟩
  have hN1 : 1 ≤ t.contour.length - 1 := Nat.one_le_iff_ne_zero.mpr hN0
  set l := t.vertexContour.map (integralSubdivideOriginalAddress length) with hl
  have hvc : (integralSubdivide length t).vertexContour = prefixRefine l ++ [[]] :=
    vertexContour_integralSubdivide length t
  have hlenv := length_vertexContour_eq_contour t
  have hllen : l.length = t.contour.length := by rw [hl, List.length_map, hlenv]
  have hlast : l.getLast? = some [] := by
    rw [hl, List.getLast?_map, getLast?_vertexContour]
    rfl
  have hlD : ∀ j (hj : j < t.vertexContour.length),
      l.getD j [] = integralSubdivideOriginalAddress length t.vertexContour[j] := by
    intro j hj
    simp [hl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  have hlenA : ∀ j (hj : j < t.vertexContour.length),
      ((l.getD j []).length : ℝ) = W.depth t.vertexContour[j] := by
    intro j hj
    rw [hlD j hj, depth_eq_length_originalAddress W length hlength
      (visit_isVertex (List.getElem?_eq_getElem hj))]
  -- every segment of the refinement is nonempty
  have hpos : ∀ j, j + 1 < l.length →
      0 < (prefixSegment (l.getD j []) (l.getD (j + 1) [])).length := by
    intro j hj
    have hj1 : j + 1 < t.vertexContour.length := by omega
    have hadj := List.isChain_iff_getElem.mp (isChain_vertexContour t) j hj1
    have hda := hlenA j (by omega)
    have hdb := hlenA (j + 1) hj1
    rw [length_prefixSegment]
    rcases parent_child_of_graphDist_eq_one hadj with ⟨i, hb⟩ | ⟨i, ha⟩
    · have hv : t.IsVertex (t.vertexContour[j] ++ [i]) :=
        hb ▸ visit_isVertex (List.getElem?_eq_getElem hj1)
      have hL : (0 : ℝ) < W.length (t.vertexContour[j] ++ [i]) := by
        exact_mod_cast W.length_pos _ hv (by simp)
      have hdep : W.depth t.vertexContour[j + 1] = W.depth t.vertexContour[j] +
          W.length (t.vertexContour[j] ++ [i]) := by
        rw [hb]
        simpa using depth_append W t.vertexContour[j] [i]
      have hlt : (l.getD j []).length < (l.getD (j + 1) []).length := by
        have : ((l.getD j []).length : ℝ) < (l.getD (j + 1) []).length := by
          rw [hda, hdb, hdep]
          linarith
        exact_mod_cast this
      split_ifs <;> omega
    · have hv : t.IsVertex (t.vertexContour[j + 1] ++ [i]) :=
        ha ▸ visit_isVertex (List.getElem?_eq_getElem (show j < t.vertexContour.length by omega))
      have hL : (0 : ℝ) < W.length (t.vertexContour[j + 1] ++ [i]) := by
        exact_mod_cast W.length_pos _ hv (by simp)
      have hdep : W.depth t.vertexContour[j] = W.depth t.vertexContour[j + 1] +
          W.length (t.vertexContour[j + 1] ++ [i]) := by
        rw [ha]
        simpa using depth_append W t.vertexContour[j + 1] [i]
      have hlt : (l.getD (j + 1) []).length < (l.getD j []).length := by
        have : ((l.getD (j + 1) []).length : ℝ) < (l.getD j []).length := by
          rw [hda, hdb, hdep]
          linarith
        exact_mod_cast this
      split_ifs <;> omega
  -- the data of the piecewise-linear time change
  set N := t.contour.length - 1 with hN
  have hlN : l.length = N + 1 := by omega
  have hlenL : (integralSubdivide length t).contour.length =
      (∑ j ∈ Finset.range N, (prefixSegment (l.getD j []) (l.getD (j + 1) [])).length) + 1 := by
    rw [← map_length_vertexContour, List.length_map, hvc, List.length_append,
      length_prefixRefine l (by rintro h; simp [h] at hlN), hlN, Nat.add_sub_cancel]
    rfl
  set N' := ∑ j ∈ Finset.range N, (prefixSegment (l.getD j []) (l.getD (j + 1) [])).length
    with hN'
  have hN'pos : 0 < N' := by
    rw [hN']
    exact lt_of_lt_of_le (hpos 0 (by omega)) (Finset.single_le_sum
      (f := fun j => (prefixSegment (l.getD j []) (l.getD (j + 1) [])).length)
      (fun j _ => Nat.zero_le _) (Finset.mem_range.mpr (show 0 < N by omega)))
  have hN'R : (0 : ℝ) < N' := by exact_mod_cast hN'pos
  let n : ℕ → ℕ := fun j => (prefixSegment (l.getD j []) (l.getD (j + 1) [])).length
  have hst0 : stepTime N n 0 = 0 := by
    rw [stepTime_of_grid hN1 n (Nat.zero_le N) (by simp)]
    simp
  have hst1 : stepTime N n 1 = N' := by
    rw [stepTime_of_grid hN1 n le_rfl (by simp), hN', Nat.cast_sum]
  have hmem : ∀ s : unitInterval, stepTime N n s / N' ∈ Icc (0 : ℝ) 1 := by
    intro s
    have h0 := monotone_stepTime N n s.2.1
    have h1 := monotone_stepTime N n s.2.2
    rw [hst0] at h0
    rw [hst1] at h1
    exact ⟨div_nonneg h0 hN'R.le, (div_le_one hN'R).mpr h1⟩
  let τ : unitInterval → unitInterval := fun s => ⟨stepTime N n s / N', hmem s⟩
  have hτmul : ∀ s, ((N' : ℕ) : ℝ) * (τ s : ℝ) = stepTime N n s := fun s =>
    mul_div_cancel₀ _ hN'R.ne'
  have hcont : Continuous τ :=
    Continuous.subtype_mk (((continuous_stepTime N n).comp continuous_subtype_val).div_const _) _
  have hτ0 : τ 0 = 0 := Subtype.ext (by
    change stepTime N n ((0 : unitInterval) : ℝ) / N' = 0
    rw [Set.Icc.coe_zero, hst0, zero_div])
  have hτ1 : τ 1 = 1 := Subtype.ext (by
    change stepTime N n ((1 : unitInterval) : ℝ) / N' = 1
    rw [Set.Icc.coe_one, hst1, div_self hN'R.ne'])
  refine ⟨τ, fun s s' hss => ?_, hcont, fun r' => ?_, fun s => ?_, fun u => ?_⟩
  · change stepTime N n s / N' ≤ stepTime N n s' / N'
    exact div_le_div_of_nonneg_right (monotone_stepTime N n hss) hN'R.le
  · obtain ⟨r, _, hr⟩ := exists_preimage_of_continuous hcont 0 1 (r' := r') (by
      rw [hτ0, hτ1]
      exact Set.mem_uIcc.mpr (Or.inl ⟨unitInterval.nonneg r', unitInterval.le_one r'⟩))
    exact ⟨r, hr⟩
  · rw [← gridInterp_cast_contour, contourFunction_eq_gridInterp]
    refine gridInterp_stepTime W.contour _ (fun j => ((l.getD j []).length : ℝ)) N n hN1
      (by rw [length_weightedContour]; omega) (fun j hj => ?_) (fun j hj => hpos j (by omega))
      (by rw [List.length_map]; exact hlenL) (fun j hj m hm => ?_) s (τ s) (hτmul s)
    · have hjW : j < W.contour.length := by rw [length_weightedContour]; omega
      have hjv : j < t.vertexContour.length := by omega
      rw [List.getElem?_eq_getElem hjW, contour_eq_depth_of_visit W hjW
        (List.getElem?_eq_getElem hjv), ← hlenA j hjv]
    · have hj1 : j + 1 < l.length := by omega
      change ((integralSubdivide length t).contour.map fun k : ℕ => (k : ℝ))[segStart l j + m]? = _
      rw [← map_length_vertexContour, hvc, List.map_map]
      exact getElem?_map_length_prefixRefine l [] hlast hpos hj1 hm
  · let a := 2 * t.vertices.idxOf u.val - u.val.length
    have hua := vertexContour_vertexTimeIndex u
    have hat : a < t.contour.length := by
      rw [← hlenv]
      exact (List.getElem?_eq_some_iff.mp hua).1
    have hcl : segStart l a < (integralSubdivide length t).contour.length := by
      rw [hlenL]
      have := segStart_mono l (show a ≤ N by omega)
      change segStart l a < segStart l N + 1
      omega
    refine ⟨⟨segStart l a, hcl⟩, ?_, ?_⟩
    · have hmulu : ((t.contour.length - 1 : ℕ) : ℝ) *
          (ContinuumTrees.FiniteTree.vertexTime t u : ℝ) = a :=
        duration_mul_contourTime t ⟨a, hat⟩
      apply unitInterval_eq_of_mul hN'R
      rw [hτmul, stepTime_of_grid hN1 n (show a ≤ N by omega) hmulu]
      have hdur := duration_mul_contourTime (integralSubdivide length t) ⟨segStart l a, hcl⟩
      have hd1 : (integralSubdivide length t).contour.length - 1 = N' := by omega
      rw [hd1] at hdur
      rw [hdur]
      change ∑ j ∈ Finset.range a, (n j : ℝ) = ((segStart l a : ℕ) : ℝ)
      rw [segStart, Nat.cast_sum]
    · rw [hvc, getElem?_prefixRefine_append_segStart l [] hlast hpos (by omega),
        hlD a (by omega)]
      have hva : t.vertexContour[a]'(by omega) = u.val :=
        Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hua)
      rw [hva]

/-- A positive integral weighted realization is isometric to the unit-edge contour realization of
its chain subdivision. The isometry sends each original-vertex embedding to the recursively defined
original vertex of the subdivision. Source: [CurienKortchemskiMarzouk2021], line 341. -/
theorem realization_unitSubdivide_of_integral (W : WeightedEdgeLengths t)
    (length : List ℕ → ℕ)
    (hlength : ∀ u : t.Vertex, u.val ≠ [] → W.length u.val = length u.val) :
    ∃ (e : W.realization ≃ᵢ
        ContinuumTrees.Coding.Space (integralSubdivide length t).contourFunction)
      (φ : t.Vertex → (integralSubdivide length t).Vertex),
      (∀ u, (φ u).val = integralSubdivideOriginalAddress length u.val) ∧
      ∀ u, e (W.vertexEmbedding u) =
        ContinuumTrees.FiniteTree.vertexEmbedding _ (φ u) := by
  obtain ⟨τ, hmono, hcont, hsurj, hfg, hvert⟩ :=
    exists_timeChange_integralSubdivide W length hlength
  obtain ⟨e, he⟩ := exists_isometryEquiv_of_timeChange W.contourFunction _ hmono hcont hsurj hfg
  have hφ : ∀ u : t.Vertex,
      (integralSubdivide length t).IsVertex (integralSubdivideOriginalAddress length u.val) := by
    intro u
    obtain ⟨c, _, hc⟩ := hvert u
    exact visit_isVertex hc
  refine ⟨e, fun u => ⟨_, hφ u⟩, fun u => rfl, fun u => ?_⟩
  obtain ⟨c, hτc, hc⟩ := hvert u
  change e (ContinuumTrees.Coding.projection W.contourFunction
    (ContinuumTrees.FiniteTree.vertexTime t u)) = _
  rw [he, hτc]
  exact projection_contourTime_eq_vertexEmbedding _ c hc (hφ u)

end WeightedEdgeSubdivision

end PlaneTree


end BGW
