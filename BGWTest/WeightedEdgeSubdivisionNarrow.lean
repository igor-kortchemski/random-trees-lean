/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.WeightedEdgeComparison

/-!
# Narrow checks for weighted edge subdivision

The singleton tree has trivial realizations, with zero GH and GHP errors between two assignments.
On the three-vertex path with incoming lengths `1` and `2`, the embedded distances are `1`, `2`
and `3`, the subdivision has four vertices, and it realizes the unit chain with the grandchild
marked at `[0, 0, 0]`. On the cherry the unit realization recovers the graph distance `2`. The
lengths `(1, 2)` and `(1, 3)` are compared with distortion `1 / 2`, a genuine mesh `2` and
projected discrepancy `1 / 2`, between a root Dirac mass and a half root, half endpoint mixture.
The lengths `(1, 2)` and `(1, 1 / 4)` are also compared using a parent Dirac mass and a half
parent, half grandchild mixture, with projected discrepancy `1 / 4`.
-/

@[expose] public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace BGW.WeightedEdgeSubdivisionNarrow

open PlaneTree PlaneTree.WeightedEdgeSubdivision ContinuumTrees.WeightedEdgeComparison

/-! ### The singleton tree -/

/-- The root of the singleton tree. -/
abbrev leafRoot : leaf.Vertex := ContinuumTrees.FiniteTree.root leaf

theorem leaf_vertex_eq (u : leaf.Vertex) : u = leafRoot := by
  apply Subtype.ext
  have h := (mem_vertices_iff leaf u.val).mpr u.property
  simpa [leafRoot, ContinuumTrees.FiniteTree.root] using h

theorem pathDist_leaf (W : WeightedEdgeLengths leaf) (u v : leaf.Vertex) :
    W.pathDist u.val v.val = 0 := by
  rw [leaf_vertex_eq u, leaf_vertex_eq v]
  simp [WeightedEdgeLengths.pathDist, WeightedEdgeLengths.depth, leafRoot,
    ContinuumTrees.FiniteTree.root]

/-- A second singleton assignment, with junk length `2` everywhere. -/
def leafTwo : WeightedEdgeLengths leaf where
  length _ := 2
  length_pos _ _ _ := by norm_num

/-- Every point of a singleton realization is at distance zero from the embedded root. -/
example (W : WeightedEdgeLengths leaf) (x : W.realization) :
    dist x (W.vertexEmbedding leafRoot) = 0 := by
  have := subsingleton_realization_leaf W
  simp [Subsingleton.elim x (W.vertexEmbedding leafRoot)]

/-- The two occurrences of the embedded root coincide. -/
example (W : WeightedEdgeLengths leaf) (u v : leaf.Vertex) :
    dist (W.vertexEmbedding u) (W.vertexEmbedding v) = 0 := by
  have := subsingleton_realization_leaf W
  simp [Subsingleton.elim (W.vertexEmbedding u) (W.vertexEmbedding v)]

theorem ghDist_leaf (W W' : WeightedEdgeLengths leaf) :
    GromovHausdorff.ghDist W.realization W'.realization = 0 := by
  have := subsingleton_realization_leaf W
  have := subsingleton_realization_leaf W'
  refine le_antisymm ?_ dist_nonneg
  have h := ghDist_realization_le_mesh W W' (r := 0)
    (fun u v => by rw [pathDist_leaf, pathDist_leaf])
    (fun x => ⟨leafRoot,
      by simp [Subsingleton.elim x (W.vertexEmbedding (leafRoot))]⟩)
    (fun x => ⟨leafRoot,
      by simp [Subsingleton.elim x (W'.vertexEmbedding (leafRoot))]⟩)
  simpa using h

/-- The zero-mesh GH comparison applies directly to two singleton realizations. -/
example (W W' : WeightedEdgeLengths leaf) :
    GromovHausdorff.ghDist W.realization W'.realization ≤ 0 := by
  have := subsingleton_realization_leaf W
  have := subsingleton_realization_leaf W'
  have h := ghDist_realization_le_mesh W W' (r := 0)
    (fun u v => by rw [pathDist_leaf, pathDist_leaf])
    (fun x => ⟨leafRoot,
      by simp [Subsingleton.elim x (W.vertexEmbedding (leafRoot))]⟩)
    (fun x => ⟨leafRoot,
      by simp [Subsingleton.elim x (W'.vertexEmbedding (leafRoot))]⟩)
  simpa using h

theorem ghpDistance_leaf (W W' : WeightedEdgeLengths leaf) (μ : ProbabilityMeasure W.realization)
    (ν : ProbabilityMeasure W'.realization) :
    MetricMeasure.ghpDistance (μ : Measure W.realization) (ν : Measure W'.realization) = 0 := by
  have := subsingleton_realization_leaf W
  have := subsingleton_realization_leaf W'
  have h := ghpDistance_le_of_projected_approx W W' μ ν (fun _ => leafRoot)
    (fun _ => leafRoot) (δ := 0) (r := 0) (p := 0)
    (fun u v => by rw [pathDist_leaf, pathDist_leaf]; simp)
    (fun x => by simp [Subsingleton.elim x (W.vertexEmbedding (leafRoot))])
    (fun y => by simp [Subsingleton.elim y (W'.vertexEmbedding (leafRoot))])
    (fun u => (leaf_vertex_eq u).symm) (fun u => (leaf_vertex_eq u).symm)
    measurable_const measurable_const
    (by simp [Function.comp_def, Measure.map_const, levyProkhorovDist_self])
  exact le_antisymm (by simpa using h) (MetricMeasure.ghpDistance_nonneg _ _)

/-- The unit and the constant-two singleton assignments are at zero GH and GHP distance. -/
example :
    GromovHausdorff.ghDist (WeightedEdgeLengths.unit leaf).realization leafTwo.realization = 0 ∧
      MetricMeasure.ghpDistance
        (Measure.dirac ((WeightedEdgeLengths.unit leaf).vertexEmbedding (leafRoot)))
        (Measure.dirac (leafTwo.vertexEmbedding (leafRoot))) = 0 :=
  ⟨ghDist_leaf _ _, ghpDistance_leaf _ _
    ⟨Measure.dirac ((WeightedEdgeLengths.unit leaf).vertexEmbedding (leafRoot)),
      inferInstance⟩
    ⟨Measure.dirac (leafTwo.vertexEmbedding (leafRoot)), inferInstance⟩⟩

/-! ### The three-vertex path -/

/-- The three-vertex path `node [node [leaf]]`. -/
abbrev path3 : PlaneTree := node [node [leaf]]

/-- Integral incoming length `1` at `[0]` and `k` at `[0, 0]`. -/
def pathLength (k : ℕ) (u : List ℕ) : ℕ := if u = [0, 0] then k else 1

theorem pathLength_pos {k : ℕ} (hk : 0 < k) (u : List ℕ) : 0 < pathLength k u := by
  unfold pathLength
  split_ifs <;> omega

/-- The weighted lengths `(1, k)` on the path. -/
def pathW (k : ℕ) (hk : 0 < k) : WeightedEdgeLengths path3 where
  length u := (pathLength k u : ℝ≥0)
  length_pos u _ _ := by exact_mod_cast pathLength_pos hk u

theorem isVertex_path3 {u : List ℕ} (h : u ∈ path3.vertices) : path3.IsVertex u :=
  (mem_vertices_iff path3 u).mp h

/-- The root of the path. -/
def v0 : path3.Vertex := ⟨[], isVertex_nil _⟩
/-- The middle vertex of the path. -/
def v1 : path3.Vertex := ⟨[0], isVertex_path3 (by simp)⟩
/-- The endpoint of the path. -/
def v2 : path3.Vertex := ⟨[0, 0], isVertex_path3 (by simp)⟩

@[simp] theorem depth_pathW_nil {k : ℕ} (hk : 0 < k) : (pathW k hk).depth [] = 0 := by
  simp [WeightedEdgeLengths.depth]

@[simp] theorem depth_pathW_zero {k : ℕ} (hk : 0 < k) : (pathW k hk).depth [0] = 1 := by
  simp [WeightedEdgeLengths.depth, pathW, pathLength]

@[simp] theorem depth_pathW_zero_zero {k : ℕ} (hk : 0 < k) :
    (pathW k hk).depth [0, 0] = 1 + k := by
  simp [WeightedEdgeLengths.depth, pathW, pathLength, List.inits]

example : dist ((pathW 2 two_pos).vertexEmbedding v0) ((pathW 2 two_pos).vertexEmbedding v1) =
    1 := by
  rw [dist_incomingEdge (pathW 2 two_pos) v0 v1 0 rfl]
  simp [pathW, pathLength, v1]

example : dist ((pathW 2 two_pos).vertexEmbedding v1) ((pathW 2 two_pos).vertexEmbedding v2) =
    2 := by
  rw [dist_incomingEdge (pathW 2 two_pos) v1 v2 0 rfl]
  simp [pathW, pathLength, v2]

example : dist ((pathW 2 two_pos).vertexEmbedding v0) ((pathW 2 two_pos).vertexEmbedding v2) =
    3 := by
  rw [dist_vertexEmbedding]
  norm_num [WeightedEdgeLengths.pathDist, v0, v2]

/-- The subdivision of the path with lengths `1` and `2` has four vertices. -/
example : (integralSubdivide (pathLength 2) path3).size = 4 := by
  rw [size_integralSubdivide _ _ (fun u _ _ => pathLength_pos two_pos u)]
  simp [pathLength]

/-- The grandchild is marked at the end of the two-edge chain. -/
example : integralSubdivideOriginalAddress (pathLength 2) [0, 0] = [0, 0, 0] := by
  decide

/-- The weighted path is isometric to the unit realization of its subdivision, with the
grandchild sent to the marked endpoint `[0, 0, 0]`. -/
example : ∃ (e : (pathW 2 two_pos).realization ≃ᵢ
      ContinuumTrees.Coding.Space (integralSubdivide (pathLength 2) path3).contourFunction)
    (φ : path3.Vertex → (integralSubdivide (pathLength 2) path3).Vertex),
    (φ v2).val = [0, 0, 0] ∧
      ∀ u, e ((pathW 2 two_pos).vertexEmbedding u) =
        ContinuumTrees.FiniteTree.vertexEmbedding _ (φ u) := by
  obtain ⟨e, φ, hφ, he⟩ :=
    realization_unitSubdivide_of_integral (pathW 2 two_pos) (pathLength 2) (fun _ _ => rfl)
  exact ⟨e, φ, by rw [hφ]; decide, he⟩

/-- At unit lengths the path recovers the graph distance between its endpoints. -/
example : dist ((WeightedEdgeLengths.unit path3).vertexEmbedding v0)
    ((WeightedEdgeLengths.unit path3).vertexEmbedding v2) = 2 := by
  rw [dist_vertexEmbedding_unit, vertexGraph_dist]
  have : graphDist v0.val v2.val = 2 := by decide
  simp [this]

/-! ### The cherry -/

/-- The cherry `node [leaf, leaf]`. -/
abbrev cherry : PlaneTree := node [leaf, leaf]

/-- The first leaf of the cherry. -/
def c0 : cherry.Vertex := ⟨[0], (mem_vertices_iff cherry [0]).mp (by simp)⟩
/-- The second leaf of the cherry. -/
def c1 : cherry.Vertex := ⟨[1], (mem_vertices_iff cherry [1]).mp (by simp)⟩

/-- At unit lengths the two leaves of the cherry are at distance `2`. -/
example : dist ((WeightedEdgeLengths.unit cherry).vertexEmbedding c0)
    ((WeightedEdgeLengths.unit cherry).vertexEmbedding c1) = 2 := by
  rw [dist_vertexEmbedding_unit, vertexGraph_dist]
  have : graphDist c0.val c1.val = 2 := by decide
  simp [this]

/-! ### Comparing the lengths `(1, 2)` and `(1, 3)` -/

theorem path3_vertex_cases (u : path3.Vertex) : u = v0 ∨ u = v1 ∨ u = v2 := by
  have h := (mem_vertices_iff path3 u.val).mpr u.property
  simp at h
  rcases h with h | h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Or.inl (Subtype.ext h))
  · exact Or.inr (Or.inr (Subtype.ext h))

theorem path3_edge (u : path3.Vertex) (i : ℕ) (hu : path3.IsVertex (u.val ++ [i])) :
    (u = v0 ∧ i = 0) ∨ (u = v1 ∧ i = 0) := by
  have h := (mem_vertices_iff path3 _).mpr hu
  rcases path3_vertex_cases u with rfl | rfl | rfl
  · exact Or.inl ⟨rfl, by simpa [v0] using h⟩
  · exact Or.inr ⟨rfl, by simpa [v1] using h⟩
  · simp [v2] at h

/-- The foot used for both weighted paths: the root and the middle vertex are fixed, points within
`2` of the endpoint go to the endpoint, and all other points go to the middle vertex. -/
noncomputable def pathFoot (W : WeightedEdgeLengths path3) (x : W.realization) :
    path3.Vertex := by
  classical
  exact if x = W.vertexEmbedding v0 then v0
    else if x = W.vertexEmbedding v1 then v1
    else if dist x (W.vertexEmbedding v2) ≤ 2 then v2 else v1

theorem measurable_pathFoot (W : WeightedEdgeLengths path3) : Measurable (pathFoot W) := by
  classical
  unfold pathFoot
  exact Measurable.ite (measurableSet_singleton _) measurable_const
    (Measurable.ite (measurableSet_singleton _) measurable_const
      (Measurable.ite
        (isClosed_le (continuous_id.dist continuous_const) continuous_const).measurableSet
        measurable_const measurable_const))

theorem pathFoot_vertex (W : WeightedEdgeLengths path3) (u : path3.Vertex) :
    pathFoot W (W.vertexEmbedding u) = u := by
  have hinj := vertexEmbedding_injective W
  have h10 : W.vertexEmbedding v1 ≠ W.vertexEmbedding v0 := fun h =>
    absurd (congrArg Subtype.val (hinj h)) (by decide)
  have h20 : W.vertexEmbedding v2 ≠ W.vertexEmbedding v0 := fun h =>
    absurd (congrArg Subtype.val (hinj h)) (by decide)
  have h21 : W.vertexEmbedding v2 ≠ W.vertexEmbedding v1 := fun h =>
    absurd (congrArg Subtype.val (hinj h)) (by decide)
  rcases path3_vertex_cases u with rfl | rfl | rfl <;> simp [pathFoot, h10, h20, h21]

theorem dist_edge_point {X : Type*} [PseudoMetricSpace X] {L : ℝ} (γ : Icc (0 : ℝ) L → X)
    (hγ : Isometry γ) (a b : Icc (0 : ℝ) L) : dist (γ a) (γ b) = |(a : ℝ) - b| := by
  rw [hγ.dist_eq, Subtype.dist_eq, Real.dist_eq]

/-- Every point of a weighted path with lengths at most `2` and `4` is within `2` of its foot. -/
theorem dist_pathFoot_le (W : WeightedEdgeLengths path3) (hL1 : (W.length [0] : ℝ) ≤ 2)
    (hL2 : (W.length [0, 0] : ℝ) ≤ 4) (x : W.realization) :
    dist x (W.vertexEmbedding (pathFoot W x)) ≤ 2 := by
  classical
  unfold pathFoot
  split_ifs with h0 h1 h2
  · rw [h0, dist_self]; norm_num
  · rw [h1, dist_self]; norm_num
  · exact h2
  · replace h2 := not_le.mp h2
    rcases eq_root_or_mem_incomingEdge_isometry W x with hx |
      ⟨u, i, hu, γ, hγ, hγ0, hγL, h, rfl⟩
    · exact absurd hx h0
    · rcases path3_edge u i hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hL : (W.length (v0.val ++ [0]) : ℝ) ≤ 2 := hL1
        have e : W.vertexEmbedding v1 =
            γ ⟨(W.length (v0.val ++ [0]) : ℝ), ⟨by positivity, le_rfl⟩⟩ := hγL.symm
        rw [e, dist_edge_point γ hγ, abs_le]
        constructor <;> linarith [h.2.1, h.2.2]
      · have hL : (W.length (v1.val ++ [0]) : ℝ) ≤ 4 := hL2
        have e1 : W.vertexEmbedding v1 = γ ⟨0, ⟨le_rfl, by positivity⟩⟩ := hγ0.symm
        have e2 : W.vertexEmbedding v2 =
            γ ⟨(W.length (v1.val ++ [0]) : ℝ), ⟨by positivity, le_rfl⟩⟩ := hγL.symm
        rw [e2, dist_edge_point γ hγ, abs_of_nonpos (by linarith [h.2.2])] at h2
        rw [e1, dist_edge_point γ hγ, abs_of_nonneg (by simpa using h.2.1)]
        simp only [sub_zero]
        linarith

theorem pathDist_pathW_sub_le (u v : path3.Vertex) :
    |(pathW 2 two_pos).pathDist u.val v.val - (pathW 3 three_pos).pathDist u.val v.val| ≤
      2 * (1 / 2) := by
  rcases path3_vertex_cases u with rfl | rfl | rfl <;>
    rcases path3_vertex_cases v with rfl | rfl | rfl <;>
    norm_num [WeightedEdgeLengths.pathDist, v0, v1, v2, lca]

/-- Direct GH comparison of the lengths `(1, 2)` and `(1, 3)` at `(δ, r) = (1/2, 2)`. -/
example : GromovHausdorff.ghDist (pathW 2 two_pos).realization (pathW 3 three_pos).realization ≤
    1 / 2 + 2 * 2 := by
  have hW1 : ((pathW 2 two_pos).length [0] : ℝ) ≤ 2 := by simp [pathW, pathLength]
  have hW2 : ((pathW 2 two_pos).length [0, 0] : ℝ) ≤ 4 := by norm_num [pathW, pathLength]
  have hW'1 : ((pathW 3 three_pos).length [0] : ℝ) ≤ 2 := by simp [pathW, pathLength]
  have hW'2 : ((pathW 3 three_pos).length [0, 0] : ℝ) ≤ 4 := by norm_num [pathW, pathLength]
  refine ghDist_realization_le (pathW 2 two_pos) (pathW 3 three_pos)
    pathDist_pathW_sub_le ?_ ?_
  · intro x
    exact ⟨pathFoot _ x, dist_pathFoot_le _ hW1 hW2 x⟩
  · intro x
    exact ⟨pathFoot _ x, dist_pathFoot_le _ hW'1 hW'2 x⟩

/-- The probability on the second path: half at the root, half at the endpoint. -/
noncomputable def halfRootEnd : ProbabilityMeasure (pathW 3 three_pos).realization :=
  ⟨(2⁻¹ : ℝ≥0∞) • Measure.dirac ((pathW 3 three_pos).vertexEmbedding v0) +
      (2⁻¹ : ℝ≥0∞) • Measure.dirac ((pathW 3 three_pos).vertexEmbedding v2),
    ⟨by simp [ENNReal.inv_two_add_inv_two]⟩⟩

theorem levyProkhorovDist_dirac_halfRootEnd :
    levyProkhorovDist (Measure.dirac ((pathW 3 three_pos).vertexEmbedding v0))
      (halfRootEnd : Measure (pathW 3 three_pos).realization) ≤ 1 / 2 := by
  apply levyProkhorovDist_le_of_forall_le _ _ (by norm_num)
  intro ε B hε hB
  rw [Measure.dirac_apply' _ hB]
  by_cases ha : (pathW 3 three_pos).vertexEmbedding v0 ∈ B
  · have hthick : (pathW 3 three_pos).vertexEmbedding v0 ∈ thickening ε B :=
      self_subset_thickening (by linarith) B ha
    have hhalf : (2⁻¹ : ℝ≥0∞) ≤ (halfRootEnd : Measure (pathW 3 three_pos).realization)
        (thickening ε B) := by
      change (2⁻¹ : ℝ≥0∞) ≤ ((2⁻¹ : ℝ≥0∞) •
        Measure.dirac ((pathW 3 three_pos).vertexEmbedding v0) + (2⁻¹ : ℝ≥0∞) •
          Measure.dirac ((pathW 3 three_pos).vertexEmbedding v2) :
            Measure (pathW 3 three_pos).realization) (thickening ε B)
      rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
        Measure.dirac_apply_of_mem hthick, smul_eq_mul, mul_one]
      exact le_self_add
    have hε' : (2⁻¹ : ℝ≥0∞) ≤ ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    simp only [Set.indicator_of_mem ha, Pi.one_apply]
    calc (1 : ℝ≥0∞) = 2⁻¹ + 2⁻¹ := ENNReal.inv_two_add_inv_two.symm
      _ ≤ _ := add_le_add hhalf hε'
  · simp [Set.indicator_of_notMem ha]

/-- GHP comparison of the lengths `(1, 2)` and `(1, 3)`, with `(δ, r, p) = (1/2, 2, 1/2)`. -/
example : MetricMeasure.ghpDistance
    (Measure.dirac ((pathW 2 two_pos).vertexEmbedding v0))
    (halfRootEnd : Measure (pathW 3 three_pos).realization) ≤
      2 * (1 / 2) + 4 * 2 + 1 / 2 := by
  have hW1 : ((pathW 2 two_pos).length [0] : ℝ) ≤ 2 := by simp [pathW, pathLength]
  have hW2 : ((pathW 2 two_pos).length [0, 0] : ℝ) ≤ 4 := by norm_num [pathW, pathLength]
  have hW'1 : ((pathW 3 three_pos).length [0] : ℝ) ≤ 2 := by simp [pathW, pathLength]
  have hW'2 : ((pathW 3 three_pos).length [0, 0] : ℝ) ≤ 4 := by norm_num [pathW, pathLength]
  have hemb : Measurable (pathW 3 three_pos).vertexEmbedding := measurable_of_countable _
  have hg := hemb.comp (measurable_pathFoot (pathW 2 two_pos))
  have hg' := hemb.comp (measurable_pathFoot (pathW 3 three_pos))
  refine ghpDistance_le_of_projected_approx (pathW 2 two_pos) (pathW 3 three_pos)
    ⟨Measure.dirac ((pathW 2 two_pos).vertexEmbedding v0), inferInstance⟩ halfRootEnd
    (pathFoot _) (pathFoot _) pathDist_pathW_sub_le
    (dist_pathFoot_le _ hW1 hW2) (dist_pathFoot_le _ hW'1 hW'2) (pathFoot_vertex _)
    (pathFoot_vertex _) (measurable_pathFoot _) (measurable_pathFoot _) ?_
  have hμ : (Measure.dirac ((pathW 2 two_pos).vertexEmbedding v0)).map
      ((pathW 3 three_pos).vertexEmbedding ∘ pathFoot (pathW 2 two_pos)) =
      Measure.dirac ((pathW 3 three_pos).vertexEmbedding v0) := by
    rw [Measure.map_dirac' hg, Function.comp_apply, pathFoot_vertex]
  have hν : Measure.map ((pathW 3 three_pos).vertexEmbedding ∘ pathFoot (pathW 3 three_pos))
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac ((pathW 3 three_pos).vertexEmbedding v0) +
        (2⁻¹ : ℝ≥0∞) • Measure.dirac ((pathW 3 three_pos).vertexEmbedding v2)) =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac ((pathW 3 three_pos).vertexEmbedding v0) +
        (2⁻¹ : ℝ≥0∞) • Measure.dirac ((pathW 3 three_pos).vertexEmbedding v2) := by
    rw [Measure.map_add _ _ hg', Measure.map_smul, Measure.map_smul, Measure.map_dirac' hg',
      Measure.map_dirac' hg', Function.comp_apply, Function.comp_apply, pathFoot_vertex,
      pathFoot_vertex]
    all_goals exact hg'.aemeasurable
  change levyProkhorovDist ((Measure.dirac _).map _) (Measure.map _ ((2⁻¹ : ℝ≥0∞) •
    Measure.dirac ((pathW 3 three_pos).vertexEmbedding v0) + (2⁻¹ : ℝ≥0∞) •
      Measure.dirac ((pathW 3 three_pos).vertexEmbedding v2))) ≤ 1 / 2
  rw [hμ, hν]
  exact levyProkhorovDist_dirac_halfRootEnd


/-! ### Comparing the lengths `(1, 2)` and `(1, 1/4)` -/

/-- The nonintegral weighted lengths `(1, 1/4)` on the three-vertex path. -/
noncomputable def pathQuarter : WeightedEdgeLengths path3 where
  length u := if u = [0, 0] then 1 / 4 else 1
  length_pos u _ _ := by
    split_ifs <;> norm_num

@[simp] theorem depth_pathQuarter_nil : pathQuarter.depth [] = 0 := by
  simp [WeightedEdgeLengths.depth]

@[simp] theorem depth_pathQuarter_zero : pathQuarter.depth [0] = 1 := by
  simp [WeightedEdgeLengths.depth, pathQuarter]

@[simp] theorem depth_pathQuarter_zero_zero : pathQuarter.depth [0, 0] = 1 + 1 / 4 := by
  simp [WeightedEdgeLengths.depth, pathQuarter, List.inits]

/-- The target parent-to-grandchild distance is exactly `1/4`. -/
theorem dist_pathQuarter_parent_grandchild :
    dist (pathQuarter.vertexEmbedding v1) (pathQuarter.vertexEmbedding v2) = 1 / 4 := by
  rw [dist_incomingEdge pathQuarter v1 v2 0 rfl]
  norm_num [pathQuarter, v2]

theorem pathDist_pathW_pathQuarter_sub_le (u v : path3.Vertex) :
    |(pathW 2 two_pos).pathDist u.val v.val - pathQuarter.pathDist u.val v.val| ≤
      2 * (7 / 8) := by
  rcases path3_vertex_cases u with rfl | rfl | rfl <;>
    rcases path3_vertex_cases v with rfl | rfl | rfl <;>
    norm_num [WeightedEdgeLengths.pathDist, v0, v1, v2, lca]

/-- The target probability: half at the parent and half at the grandchild. -/
noncomputable def halfParentGrandchild : ProbabilityMeasure pathQuarter.realization :=
  ⟨(2⁻¹ : ℝ≥0∞) • Measure.dirac (pathQuarter.vertexEmbedding v1) +
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (pathQuarter.vertexEmbedding v2),
    ⟨by simp [ENNReal.inv_two_add_inv_two]⟩⟩

/-- A parent Dirac mass is within `1/4` of the half parent, half grandchild mixture. -/
theorem levyProkhorovDist_dirac_halfParentGrandchild :
    levyProkhorovDist (Measure.dirac (pathQuarter.vertexEmbedding v1))
      (halfParentGrandchild : Measure pathQuarter.realization) ≤ 1 / 4 := by
  apply levyProkhorovDist_le_of_forall_le _ _ (by norm_num)
  intro ε B hε hB
  rw [Measure.dirac_apply' _ hB]
  by_cases ha : pathQuarter.vertexEmbedding v1 ∈ B
  · have hparent : pathQuarter.vertexEmbedding v1 ∈ thickening ε B :=
      self_subset_thickening (by linarith) B ha
    have hchild : pathQuarter.vertexEmbedding v2 ∈ thickening ε B := by
      rw [mem_thickening_iff]
      exact ⟨pathQuarter.vertexEmbedding v1, ha, by
        rw [dist_comm, dist_pathQuarter_parent_grandchild]
        exact hε⟩
    have hone : (1 : ℝ≥0∞) ≤ (halfParentGrandchild : Measure pathQuarter.realization)
        (thickening ε B) := by
      change (1 : ℝ≥0∞) ≤ ((2⁻¹ : ℝ≥0∞) •
        Measure.dirac (pathQuarter.vertexEmbedding v1) + (2⁻¹ : ℝ≥0∞) •
          Measure.dirac (pathQuarter.vertexEmbedding v2) :
            Measure pathQuarter.realization) (thickening ε B)
      rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
        Measure.dirac_apply_of_mem hparent, Measure.dirac_apply_of_mem hchild,
        smul_eq_mul, mul_one, ENNReal.inv_two_add_inv_two]
    simp only [Set.indicator_of_mem ha, Pi.one_apply]
    exact hone.trans le_self_add
  · simp [Set.indicator_of_notMem ha]

/-- GHP comparison of `(1, 2)` and `(1, 1/4)` at `(δ, r, p) = (7/8, 2, 1/4)`. -/
example : MetricMeasure.ghpDistance
    (Measure.dirac ((pathW 2 two_pos).vertexEmbedding v1))
    (halfParentGrandchild : Measure pathQuarter.realization) ≤
      2 * (7 / 8) + 4 * 2 + 1 / 4 := by
  have hW1 : ((pathW 2 two_pos).length [0] : ℝ) ≤ 2 := by simp [pathW, pathLength]
  have hW2 : ((pathW 2 two_pos).length [0, 0] : ℝ) ≤ 4 := by norm_num [pathW, pathLength]
  have hW'1 : (pathQuarter.length [0] : ℝ) ≤ 2 := by norm_num [pathQuarter]
  have hW'2 : (pathQuarter.length [0, 0] : ℝ) ≤ 4 := by norm_num [pathQuarter]
  have hemb : Measurable pathQuarter.vertexEmbedding := measurable_of_countable _
  have hg := hemb.comp (measurable_pathFoot (pathW 2 two_pos))
  have hg' := hemb.comp (measurable_pathFoot pathQuarter)
  refine ghpDistance_le_of_projected_approx (pathW 2 two_pos) pathQuarter
    ⟨Measure.dirac ((pathW 2 two_pos).vertexEmbedding v1), inferInstance⟩
    halfParentGrandchild (pathFoot _) (pathFoot _) (δ := 7 / 8) (r := 2) (p := 1 / 4)
    pathDist_pathW_pathQuarter_sub_le (dist_pathFoot_le _ hW1 hW2)
    (dist_pathFoot_le _ hW'1 hW'2) (pathFoot_vertex _) (pathFoot_vertex _)
    (measurable_pathFoot _) (measurable_pathFoot _) ?_
  have hμ : (Measure.dirac ((pathW 2 two_pos).vertexEmbedding v1)).map
      (pathQuarter.vertexEmbedding ∘ pathFoot (pathW 2 two_pos)) =
      Measure.dirac (pathQuarter.vertexEmbedding v1) := by
    rw [Measure.map_dirac' hg, Function.comp_apply, pathFoot_vertex]
  have hν : Measure.map (pathQuarter.vertexEmbedding ∘ pathFoot pathQuarter)
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac (pathQuarter.vertexEmbedding v1) +
        (2⁻¹ : ℝ≥0∞) • Measure.dirac (pathQuarter.vertexEmbedding v2)) =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (pathQuarter.vertexEmbedding v1) +
        (2⁻¹ : ℝ≥0∞) • Measure.dirac (pathQuarter.vertexEmbedding v2) := by
    rw [Measure.map_add _ _ hg', Measure.map_smul, Measure.map_smul, Measure.map_dirac' hg',
      Measure.map_dirac' hg', Function.comp_apply, Function.comp_apply, pathFoot_vertex,
      pathFoot_vertex]
    all_goals exact hg'.aemeasurable
  change levyProkhorovDist ((Measure.dirac _).map _) (Measure.map _ ((2⁻¹ : ℝ≥0∞) •
    Measure.dirac (pathQuarter.vertexEmbedding v1) + (2⁻¹ : ℝ≥0∞) •
      Measure.dirac (pathQuarter.vertexEmbedding v2))) ≤ 1 / 4
  rw [hμ, hν]
  exact levyProkhorovDist_dirac_halfParentGrandchild

end BGW.WeightedEdgeSubdivisionNarrow
