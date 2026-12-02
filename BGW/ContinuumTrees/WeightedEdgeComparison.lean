/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.WeightedEdgeSubdivision
public import BGW.MetricMeasure.Decoration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparisons of weighted contour realizations

Common vertex labels turn path-sum distortion and discretization meshes into GH bounds. Measurable
feet within the stated radius add a projected Lévy–Prokhorov discrepancy to the GHP bound.
-/

@[expose] public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace BGW

namespace ContinuumTrees.WeightedEdgeComparison

open PlaneTree WeightedEdgeSubdivision WeightedEdgeLengths

variable {t : PlaneTree}

private theorem distortion_embed_foot (W W' : WeightedEdgeLengths t)
    (footW : W.realization → t.Vertex) {δ r : ℝ}
    (hdis : ∀ u v : t.Vertex, |W.pathDist u.val v.val - W'.pathDist u.val v.val| ≤ 2 * δ)
    (hfootW : ∀ x, dist x (W.vertexEmbedding (footW x)) ≤ r) :
    ∀ x x' : W.realization,
      |dist x x' - dist (W'.vertexEmbedding (footW x)) (W'.vertexEmbedding (footW x'))| ≤
        2 * (r + δ) := by
  intro x x'
  have hbase : |dist (W.vertexEmbedding (footW x)) (W.vertexEmbedding (footW x')) -
      dist (W'.vertexEmbedding (footW x)) (W'.vertexEmbedding (footW x'))| ≤ 2 * δ := by
    simpa only [dist_vertexEmbedding] using hdis (footW x) (footW x')
  have hdecor : |dist x x' -
      dist (W.vertexEmbedding (footW x)) (W.vertexEmbedding (footW x'))| ≤ r + r := by
    have h := dist_dist_dist_le x x' (W.vertexEmbedding (footW x))
      (W.vertexEmbedding (footW x'))
    rw [Real.dist_eq] at h
    exact h.trans (add_le_add (hfootW x) (hfootW x'))
  calc
    _ ≤ |dist x x' - dist (W.vertexEmbedding (footW x)) (W.vertexEmbedding (footW x'))| +
        |dist (W.vertexEmbedding (footW x)) (W.vertexEmbedding (footW x')) -
          dist (W'.vertexEmbedding (footW x)) (W'.vertexEmbedding (footW x'))| :=
      abs_sub_le _ _ _
    _ ≤ (r + r) + 2 * δ := add_le_add hdecor hbase
    _ = 2 * (r + δ) := by ring

/-- A foot map from a mesh hypothesis, recovering every embedded vertex exactly. -/
private noncomputable def meshFoot (W : WeightedEdgeLengths t) {r : ℝ}
    (hmesh : ∀ x : W.realization, ∃ u : t.Vertex, dist x (W.vertexEmbedding u) ≤ r) :
    W.realization → t.Vertex := by
  classical
  exact fun x => if h : ∃ u, W.vertexEmbedding u = x then Classical.choose h
    else Classical.choose (hmesh x)

private theorem meshFoot_near (W : WeightedEdgeLengths t) {r : ℝ}
    (hmesh : ∀ x : W.realization, ∃ u : t.Vertex, dist x (W.vertexEmbedding u) ≤ r) :
    ∀ x, dist x (W.vertexEmbedding (meshFoot W hmesh x)) ≤ r := by
  have hr : 0 ≤ r := by
    obtain ⟨u, hu⟩ := hmesh (W.vertexEmbedding (ContinuumTrees.FiniteTree.root t))
    exact dist_nonneg.trans hu
  intro x
  unfold meshFoot
  split_ifs with hx
  · rw [Classical.choose_spec hx, dist_self]
    exact hr
  · exact Classical.choose_spec (hmesh x)

private theorem meshFoot_base (W : WeightedEdgeLengths t) {r : ℝ}
    (hmesh : ∀ x : W.realization, ∃ u : t.Vertex, dist x (W.vertexEmbedding u) ≤ r) :
    Function.LeftInverse (meshFoot W hmesh) W.vertexEmbedding := by
  intro u
  unfold meshFoot
  split_ifs with hu
  · exact vertexEmbedding_injective W (Classical.choose_spec hu)
  · exact absurd ⟨u, rfl⟩ hu

private theorem dense_embed_foot (W W' : WeightedEdgeLengths t)
    (footW : W.realization → t.Vertex) (footW' : W'.realization → t.Vertex) {r : ℝ}
    (hfootW_vertex : ∀ u, footW (W.vertexEmbedding u) = u)
    (hfootW' : ∀ y, dist y (W'.vertexEmbedding (footW' y)) ≤ r) :
    ∀ y : W'.realization, ∃ x : W.realization,
      dist y (W'.vertexEmbedding (footW x)) ≤ r := by
  intro y
  exact ⟨W.vertexEmbedding (footW' y), by rw [hfootW_vertex]; exact hfootW' y⟩

/-- Path-length distortion plus a discretization mesh bounds GH distance. The two weighted trees
have the same original vertices; `δ` bounds half the absolute path-sum distortion and every point of
both realizations is within `r` of an embedded original vertex. The decoration bound therefore
contributes both heights, `2 * r`.
Sources: [CurienKortchemskiMarzouk2021], line 341 and `BGW/MetricMeasure/Decoration.lean:100-111`.
-/
theorem ghDist_realization_le (W W' : WeightedEdgeLengths t) {δ r : ℝ}
    (hdis : ∀ u v : t.Vertex, |W.pathDist u.val v.val - W'.pathDist u.val v.val| ≤ 2 * δ)
    (hmeshW : ∀ x : W.realization, ∃ u : t.Vertex, dist x (W.vertexEmbedding u) ≤ r)
    (hmeshW' : ∀ x : W'.realization, ∃ u : t.Vertex, dist x (W'.vertexEmbedding u) ≤ r) :
    GromovHausdorff.ghDist W.realization W'.realization ≤ δ + 2 * r := by
  let footW := meshFoot W hmeshW
  have hfootW := meshFoot_near W hmeshW
  have hdis' := distortion_embed_foot W W' footW hdis hfootW
  have hdense := dense_embed_foot W W' footW (meshFoot W' hmeshW')
    (meshFoot_base W hmeshW) (meshFoot_near W' hmeshW')
  have h := GromovHausdorff.ghDist_le_of_approx_subsets
    (s := (Set.univ : Set W.realization)) (fun x => W'.vertexEmbedding (footW x))
    (ε₁ := 0) (ε₂ := 2 * (r + δ)) (ε₃ := r)
    (fun x => ⟨x, Set.mem_univ x, by simp⟩)
    (fun y => by
      obtain ⟨x, hx⟩ := hdense y
      exact ⟨⟨x, Set.mem_univ x⟩, hx⟩)
    (fun x x' => hdis' x.1 x'.1)
  convert h using 1
  ring

/-- One-line corollary of `ghDist_realization_le` at zero distortion: identical path sums and a
common mesh bound GH distance by twice that mesh. Source: [CurienKortchemskiMarzouk2021], line 341.
-/
theorem ghDist_realization_le_mesh (W W' : WeightedEdgeLengths t) {r : ℝ}
    (hpath : ∀ u v : t.Vertex, W.pathDist u.val v.val = W'.pathDist u.val v.val)
    (hmeshW : ∀ x : W.realization, ∃ u : t.Vertex, dist x (W.vertexEmbedding u) ≤ r)
    (hmeshW' : ∀ x : W'.realization, ∃ u : t.Vertex, dist x (W'.vertexEmbedding u) ≤ r) :
    GromovHausdorff.ghDist W.realization W'.realization ≤ 2 * r := by
  simpa using ghDist_realization_le W W' (δ := 0) (r := r) (by
    intro u v
    rw [hpath]
    simp) hmeshW hmeshW'

/-- For probabilities on two weighted realizations, GHP distance adds projected Lévy–Prokhorov
discrepancy to path-length distortion and discretization mesh. `hprob` compares the foot
pushforwards into `realization W'` through the embedded original vertices. The source retraction
supplies target density. `_hfootW'_vertex` prescribes the target retraction although it is not used
explicitly.
The bound is `2 * δ + 4 * r + p`. Source: [CurienKortchemskiMarzouk2021], line 341. -/
@[nolint unusedArguments]
theorem ghpDistance_le_of_projected_approx (W W' : WeightedEdgeLengths t)
    (μ : ProbabilityMeasure W.realization) (ν : ProbabilityMeasure W'.realization)
    (footW : W.realization → t.Vertex) (footW' : W'.realization → t.Vertex)
    {δ r p : ℝ}
    (hdis : ∀ u v : t.Vertex, |W.pathDist u.val v.val - W'.pathDist u.val v.val| ≤ 2 * δ)
    (hfootW : ∀ x, dist x (W.vertexEmbedding (footW x)) ≤ r)
    (hfootW' : ∀ y, dist y (W'.vertexEmbedding (footW' y)) ≤ r)
    (hfootW_vertex : ∀ u, footW (W.vertexEmbedding u) = u)
    (_hfootW'_vertex : ∀ u, footW' (W'.vertexEmbedding u) = u)
    (hmeasW : Measurable footW) (hmeasW' : Measurable footW')
    (hprob : levyProkhorovDist
      ((μ : Measure W.realization).map (W'.vertexEmbedding ∘ footW))
      ((ν : Measure W'.realization).map (W'.vertexEmbedding ∘ footW')) ≤ p) :
    MetricMeasure.ghpDistance (μ : Measure W.realization) (ν : Measure W'.realization) ≤
      2 * δ + 4 * r + p := by
  let root := ContinuumTrees.FiniteTree.root t
  have hr : 0 ≤ r := dist_nonneg.trans (hfootW (W.vertexEmbedding root))
  have hδ : 0 ≤ δ := by
    have h := hdis root root
    linarith [abs_nonneg (W.pathDist root.val root.val - W'.pathDist root.val root.val)]
  have hemb : Measurable W'.vertexEmbedding := measurable_of_countable _
  let f : W.realization → W'.realization := W'.vertexEmbedding ∘ footW
  have hf : Measurable f := hemb.comp hmeasW
  have hdis' := distortion_embed_foot W W' footW hdis hfootW
  have hdense : ∀ y : W'.realization, ∃ x, dist y (f x) ≤ r :=
    dense_embed_foot W W' footW footW' hfootW_vertex hfootW'
  have hnear : levyProkhorovDist
      ((ν : Measure W'.realization).map (W'.vertexEmbedding ∘ footW'))
      (ν : Measure W'.realization) ≤ r := by
    have h := MetricMeasure.levyProkhorovDist_map_le_of_dist_le (ν : Measure W'.realization)
      (hemb.comp hmeasW') measurable_id hr
      (fun y => by simpa only [Function.comp_apply, id_eq, dist_comm] using hfootW' y)
    rwa [Measure.map_id] at h
  have hprob' : levyProkhorovDist ((μ : Measure W.realization).map f)
      (ν : Measure W'.realization) ≤ p + r :=
    (levyProkhorovDist_triangle _ _ _).trans (add_le_add hprob hnear)
  apply le_of_forall_pos_le_add
  intro ε hε
  have hpos : 0 < r + δ + ε / 2 := by linarith
  have h := MetricMeasure.ghpDistance_le_of_approx (μ : Measure W.realization)
    (ν : Measure W'.realization) f hf hpos
    (fun x x' => (hdis' x x').trans (by linarith)) hdense hprob'
  linarith

end ContinuumTrees.WeightedEdgeComparison

end BGW
