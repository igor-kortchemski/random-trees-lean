/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module
import BGW.Combinatorics.Dissection.RandomThreshold
/-! # Narrow consumer for the [CurienHaasKortchemski2015] random-threshold interface
The finite fixtures check the planted diameter, the geometric center, conditioning and
rerooting, and the factor of one half in the Gromov–Hausdorff estimate.
-/
assert_not_imported BrownianMotion
assert_not_imported KolmogorovExtension4
noncomputable section
open MeasureTheory ProbabilityTheory
open BGW.LocallyFinite hiding leaf
open BGW BGW.MetricMeasure BGW.PlaneTree
open BGW.Combinatorics.Dissection BGW.Combinatorics.Dissection.Internal
open scoped BigOperators ENNReal NNReal
example (t : PlantedTree) : 0 ≤ plantedDiam t := by
  simpa using length_le_plantedDiam t ⟨[], isVertex_nil t.1⟩
namespace BGWTest.RandomThreshold
local instance (t : PlaneTree) : Nonempty t.Vertex := ⟨⟨[], isVertex_nil t⟩⟩
private def cherry : BGW.PlaneTree := .node [leaf, leaf]
private def asymmetric : BGW.PlaneTree := .node [cherry, leaf]
private theorem plantedDiam_eq_of_depth (t : PlantedTree) (d : ℕ) (u : t.1.Vertex)
    (hu : u.1.length = d)
    (hb : ∀ x ∈ t.1.vertices, ∀ y ∈ t.1.vertices, graphDist x y ≤ d) :
    plantedDiam t = d := by
  apply le_antisymm
  · apply Metric.diam_le_of_forall_dist_le (by positivity)
    intro x _ y _; rw [dist_vertex_eq_graphDist]
    exact_mod_cast hb x.1 ((mem_vertices_iff _ _).2 x.2)
      y.1 ((mem_vertices_iff _ _).2 y.2)
  · simpa only [hu] using length_le_plantedDiam t u
private theorem planted_leaf_diam : plantedDiam (plantTree leaf) = 1 := by
  have hb : ∀ x ∈ (plantTree leaf).1.vertices, ∀ y ∈ (plantTree leaf).1.vertices,
      graphDist x y ≤ 1 := by decide
  simpa only [Nat.cast_one] using
    plantedDiam_eq_of_depth (plantTree leaf) 1
      ⟨[0], (mem_vertices_iff _ _).1 (by decide)⟩ rfl hb
private theorem planted_cherry_diam : plantedDiam (plantTree cherry) = 2 := by
  apply plantedDiam_eq_of_depth _ 2 ⟨[0, 0], (mem_vertices_iff _ _).1 (by decide)⟩ rfl
  have hv : (plantTree cherry).1.vertices = [[], [0], [0, 0], [0, 1]] := by decide
  rw [hv]; decide
private theorem planted_asymmetric_diam : plantedDiam (plantTree asymmetric) = 3 := by
  apply plantedDiam_eq_of_depth _ 3 ⟨[0, 0, 0], (mem_vertices_iff _ _).1 (by decide)⟩ rfl
  have hv : (plantTree asymmetric).1.vertices =
      [[], [0], [0, 0], [0, 0, 0], [0, 0, 1], [0, 1]] := by decide
  rw [hv]; decide
private theorem planted_mirror_diam : plantedDiam (plantTree asymmetric.mirror) = 3 := by
  apply plantedDiam_eq_of_depth _ 3 ⟨[0, 1, 0], (mem_vertices_iff _ _).1 (by decide)⟩ rfl
  have hv : (plantTree asymmetric.mirror).1.vertices =
      [[], [0], [0, 0], [0, 1], [0, 1, 0], [0, 1, 1]] := by decide
  rw [hv]; decide
example (ε : ℝ) :
    diameterRandomThreshold ε 1 (plantTree leaf) = ε ∧
    diameterRandomThreshold ε 4 (plantTree cherry) = 2 * ε ∧
    diameterRandomThreshold ε 4 (plantTree asymmetric) = 3 * ε ∧
    diameterRandomThreshold ε 4 (plantTree asymmetric.mirror) = 3 * ε := by
  have hfour : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  simp [diameterRandomThreshold, planted_leaf_diam, planted_cherry_diam,
    planted_asymmetric_diam, planted_mirror_diam, hfour,
    max_eq_left (by norm_num : (2 : ℝ) ≤ 3), mul_comm]
private def threeLeaves : LeafOnlyTree 3 := ⟨asymmetric, ⟨by decide, by decide⟩⟩
example (l : PlantedLeafPoint (plantTree threeLeaves.1)) :
    plantedDiam (plantTree (leafOnlyReroot threeLeaves l).1) = 3 := by
  rw [plantedDiam_leafOnlyReroot]; exact planted_asymmetric_diam
private def smallWeights (b : ℕ) (p q r : ℝ≥0) (k : ℕ) : ℝ≥0∞ :=
  if k = 0 then p else if k = 2 then q else if k = b then r else 0
private def smallPMF (b : ℕ) (hb : 2 < b) (p q r : ℝ≥0) (hsum : p + q + r = 1) : PMF ℕ :=
  PMF.ofFinset (smallWeights b p q r) {0, 2, b} (by
    have h0b : (0 : ℕ) ≠ b := by omega
    have h2b : (2 : ℕ) ≠ b := by omega
    have hb0 : b ≠ 0 := by omega
    have hb2 : b ≠ 2 := by omega
    simp [smallWeights, h0b, h2b, hb0, hb2, ← ENNReal.coe_add, ← add_assoc, hsum]) (by
    intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [smallWeights, hk.1, hk.2.1, hk.2.2])
private def fairBinary : PMF ℕ := smallPMF 3 (by decide) (1 / 2) (1 / 2) 0 (by norm_num)
private def ternary : PMF ℕ := smallPMF 3 (by decide) (2 / 3) 0 (1 / 3) (by norm_num)
private def rootLaw : PMF ℕ := smallPMF 20 (by decide) (29 / 40) (10 / 40) (1 / 40) (by norm_num)
private def mixedLaw : PMF ℕ := smallPMF 3 (by decide) (2047 / 4096) (1 / 2) (1 / 4096)
  (by norm_num)
private def criticalQuad : PMF ℕ := smallPMF 3 (by decide) (4097 / 8192) (4093 / 8192)
  (2 / 8192) (by norm_num)
private theorem smallPMF_integrable (b : ℕ) (hb : 2 < b) (p q r : ℝ≥0)
    (hsum : p + q + r = 1) (f : ℕ → ℝ) :
    Integrable f (smallPMF b hb p q r hsum).toMeasure := by
  let μ := smallPMF b hb p q r hsum
  refine ⟨(measurable_of_countable f).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, lintegral_countable']
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rw [tsum_eq_sum (s := {0, 2, b}) (fun k hk => ?_)]
  · exact ENNReal.sum_lt_top.2 fun k _ => ENNReal.mul_lt_top (by simp) (μ.apply_ne_top k).lt_top
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [smallPMF, smallWeights, hk.1, hk.2.1, hk.2.2]
private theorem smallPMF_mean (b : ℕ) (hb : 2 < b) (p q r : ℝ≥0)
    (hsum : p + q + r = 1) :
    offspringMean (smallPMF b hb p q r hsum).toMeasure = ↑(2 * q + b * r : ℝ≥0) := by
  rw [offspringMean_toMeasure, tsum_eq_sum (s := {0, 2, b}) (fun k hk => ?_)]
  · have h2b : (2 : ℕ) ≠ b := by omega
    have hb0 : b ≠ 0 := by omega
    have hb2 : b ≠ 2 := by omega
    simp [smallPMF, smallWeights, h2b, hb0, hb2, ENNReal.coe_add, ENNReal.coe_mul]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [smallPMF, smallWeights, hk.1, hk.2.1, hk.2.2]
private theorem fairBinary_critical : offspringMean fairBinary.toMeasure = 1 := by
  unfold fairBinary; rw [smallPMF_mean]; norm_num
private theorem criticalQuad_critical : offspringMean criticalQuad.toMeasure = 1 := by
  unfold criticalQuad; rw [smallPMF_mean]; norm_num
example : 0 < meanGeodesicIncrement fairBinary.toMeasure :=
  meanGeodesicIncrement_pos fairBinary fairBinary_critical (by simp [fairBinary, smallPMF, smallWeights])
private theorem smallPMF_integral (b : ℕ) (hb : 2 < b) (p q r : ℝ≥0)
    (hsum : p + q + r = 1) (f : ℕ → ℝ) :
    ∫ k, f k ∂(smallPMF b hb p q r hsum).toMeasure =
      (p : ℝ) * f 0 + (q : ℝ) * f 2 + (r : ℝ) * f b := by
  rw [integral_countable (smallPMF_integrable b hb p q r hsum f)]
  simp_rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    smul_eq_mul]
  rw [tsum_eq_sum (s := {0, 2, b}) (fun k hk => ?_)]
  · have h2b : (2 : ℕ) ≠ b := by omega
    have hb0 : b ≠ 0 := by omega
    have hb2 : b ≠ 2 := by omega
    rw [Finset.sum_insert (by simp [show (0 : ℕ) ≠ b by omega]),
      Finset.sum_insert (by simpa using h2b), Finset.sum_singleton]
    simp [smallPMF, smallWeights, hb0, hb2, add_assoc]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [smallPMF, smallWeights, hk.1, hk.2.1, hk.2.2]
private theorem smallPMF_even_three (p q r : ℝ≥0) (hsum : p + q + r = 1) :
    offspringEvenMass (smallPMF 3 (by decide) p q r hsum).toMeasure = ↑(p + q) := by
  rw [offspringEvenMass]; simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rw [tsum_eq_sum (s := {0, 1}) (fun k hk => ?_)]
  · simp [smallPMF, smallWeights, ← ENNReal.coe_add]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have h0 : 2 * k ≠ 0 := by omega
    have h2 : 2 * k ≠ 2 := by omega
    have h3 : 2 * k ≠ 3 := by omega
    simp [smallPMF, smallWeights, h0, h2, h3]
private theorem fairBinary_center : meanGeodesicIncrement fairBinary.toMeasure = 1 / 3 := by
  have hev : offspringEvenMass fairBinary.toMeasure = 1 := by
    unfold fairBinary; rw [smallPMF_even_three]; norm_num
  have hv : ProbabilityTheory.variance (fun k : ℕ => (k : ℝ)) fairBinary.toMeasure = 1 := by
    rw [ProbabilityTheory.variance_eq_integral (measurable_of_countable _).aemeasurable]
    unfold fairBinary; rw [smallPMF_integral, smallPMF_integral]; norm_num
  rw [meanGeodesicIncrement, hev, hv, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  norm_num [fairBinary, smallPMF, smallWeights]
example : ∃ a C c : ℝ, 0 < a ∧ 0 < C ∧ 0 < c ∧ ∀ N : ℕ,
    (bienaymeLaw fairBinary.toMeasure).real
      (BGW.StableTrees.LeafConditioning.finiteTreeEvent fun t =>
        ∃ u : (plantTree t).1.Vertex,
          diameterRandomThreshold 1 N (plantTree t) ≤
            |(explorationHeight (plantTree t).1 u.1 : ℝ) - (1 / 3) * u.1.length|) ≤
      C * Real.exp (-c * (N : ℝ) ^ a) := by
  rw [← fairBinary_center]; exact exploration_rootDeviation_le_exp fairBinary fairBinary_critical
    (by simp [fairBinary, smallPMF, smallWeights])
    ⟨1, by norm_num, smallPMF_integrable _ _ _ _ _ _ _⟩ (by norm_num)
private def star : BGW.PlaneTree := .node [leaf, leaf, leaf]
private def ternaryTree : LeafOnlyTree 3 := ⟨star, ⟨by decide, by decide⟩⟩
private theorem ternary_normalizer_pos : 0 < leafOnlyNormalizer ternary 3 := by
  rw [leafOnlyNormalizer_pos_iff]; refine ⟨ternaryTree, ?_⟩; rw [leafOnlyWeight_def]
  apply (weight_ne_zero_iff _ _).mpr; intro k hk; change k ∈ ([3, 0, 0, 0] : List ℕ) at hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl <;> norm_num [ternary, smallPMF, smallWeights]
example : 0 < clockwiseDissectionNormalizer ternary 3 :=
  clockwiseDissectionNormalizer_pos_of_leafOnlyNormalizer_pos _ (by decide) ternary_normalizer_pos
private theorem sum_degrees_ternary (ds : List ℕ)
    (hd : ∀ d ∈ ds, d = 0 ∨ d = 3) :
    ds.sum + 3 * ds.count 0 = 3 * ds.length := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have h := ih fun k hk => hd k (List.mem_cons_of_mem _ hk)
    rcases hd d (by simp) with rfl | rfl <;> simp <;> omega
private theorem ternary_leaf_zero : leafOnlyNormalizer ternary 4 = 0 := by
  apply le_antisymm _ zero_le
  by_contra! hp
  obtain ⟨t, ht⟩ := (leafOnlyNormalizer_pos_iff _ _).mp hp
  have hs := sum_degrees_ternary t.1.degrees (fun d hd => by
    have hn := (weight_ne_zero_iff _ _).mp ht d hd
    by_contra! hx
    apply hn; simp [ternary, smallPMF, smallWeights, hx.1, hx.2])
  rw [length_degrees] at hs; have hsum := sum_degrees_add_one t.1
  have hleaves : t.1.degrees.count 0 = 4 := t.2.1; omega
example : clockwiseDissectionNormalizer ternary 4 = 0 := by
  rw [clockwiseDissectionNormalizer_eq]; have h := ternary_leaf_zero
  rw [leafOnlyNormalizer_eq ternary (by decide)] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num [ternary, smallPMF, smallWeights])
private theorem root_normalizer_pos : 0 < leafOnlyNormalizer rootLaw 3 := by
  rw [leafOnlyNormalizer_pos_iff]; refine ⟨threeLeaves, ?_⟩; rw [leafOnlyWeight_def]
  apply (weight_ne_zero_iff _ _).mpr; intro k hk; change k ∈ ([2, 2, 0, 0, 0] : List ℕ) at hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl <;> norm_num [rootLaw, smallPMF, smallWeights]
private def rootBad {n : ℕ} (hn : 2 ≤ n) (c ε : ℝ) : Set (ClockwiseDissection (n + 1)) :=
  {D | ∃ l : PlantedLeafPoint (plantTree (clockwiseSuccessorDualTree hn D).mirror),
    diameterRandomThreshold ε (n + 1) (plantTree (clockwiseSuccessorDualTree hn D).mirror) ≤
      |((ClockwiseDissection.graph hn D).dist 0 ((clockwiseVertexEquivPlantedDualLeaf hn D).symm l) : ℝ) -
        c * (graphDist [] l.1.1 : ℝ)|}
private theorem root_face_pos : 0 < clockwiseDissectionNormalizer rootLaw 3 :=
  clockwiseDissectionNormalizer_pos_of_leafOnlyNormalizer_pos _ (by decide) root_normalizer_pos
private theorem root_even_mass : offspringEvenMass rootLaw.toMeasure = 1 := by
  rw [offspringEvenMass]; simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rw [tsum_eq_sum (s := {0, 1, 10}) (fun k hk => ?_)]
  · norm_num [rootLaw, smallPMF, smallWeights, ← ENNReal.coe_add]
    have hc := congrArg (fun r : ℝ≥0 => (r : ℝ≥0∞))
      (show (29 / 40 : ℝ≥0) + (4⁻¹ + 40⁻¹) = 1 by norm_num)
    simpa [ENNReal.coe_div, ENNReal.coe_inv, ENNReal.coe_add] using hc
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have h0 : 2 * k ≠ 0 := by omega
    have h2 : 2 * k ≠ 2 := by omega
    have h20 : 2 * k ≠ 20 := by omega
    simp [rootLaw, smallPMF, smallWeights, h0, h2, h20]
private theorem root_center : meanGeodesicIncrement rootLaw.toMeasure = 539 / 204 := by
  rw [meanGeodesicIncrement, root_even_mass, PMF.toMeasure_apply_singleton _ _
    (measurableSet_singleton _),
    ProbabilityTheory.variance_eq_integral (measurable_of_countable _).aemeasurable]
  unfold rootLaw; rw [smallPMF_integral, smallPMF_integral]; norm_num [smallPMF, smallWeights]
private theorem root_conditional_comparison :
    (clockwiseDissectionPMF rootLaw 3 root_face_pos).toOuterMeasure
      (rootBad (by decide) (539 / 204) 1) ≤
      (bienaymeLaw rootLaw.toMeasure (BGW.StableTrees.LeafConditioning.finiteTreeEvent fun t =>
        ∃ u : (plantTree t).1.Vertex,
          diameterRandomThreshold (1 / 2) 4 (plantTree t) ≤
            |(explorationHeight (plantTree t).1 u.1 : ℝ) - (539 / 204 : ℝ) * u.1.length|)) /
        leafOnlyNormalizer rootLaw 3 := by
  have hfour : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [← root_center]
  exact dissection_rootExists_cond_le rootLaw _ (by norm_num) (by decide) root_face_pos
    root_normalizer_pos (by norm_num [show (3 : ℝ) + 1 = 4 by norm_num, hfour])
private def pairBad {n : ℕ} (hn : 2 ≤ n) (c ε : ℝ) : Set (ClockwiseDissection (n + 1)) :=
  {D | ∃ u v : Fin (n + 1),
    diameterRandomThreshold ε (n + 1) (plantTree (clockwiseSuccessorDualTree hn D).mirror) ≤
      |((ClockwiseDissection.graph hn D).dist u v : ℝ) -
        c * (graphDist ((clockwiseVertexEquivPlantedDualLeaf hn D) u).1.1
          ((clockwiseVertexEquivPlantedDualLeaf hn D) v).1.1 : ℝ)|}
private theorem quad_pair_comparison (μ : PMF ℕ) (h : 0 < clockwiseDissectionNormalizer μ 3) :
    let p := clockwiseDissectionPMF μ 3 h; let c := meanGeodesicIncrement μ.toMeasure
    p.toOuterMeasure (pairBad (by decide) c (1 / 6)) ≤
      (16 : ℝ≥0∞) * p.toOuterMeasure (rootBad (by decide) c (1 / 6)) := by
  have hpow : ((4 : ℝ≥0∞) ^ 2) = 16 := by exact_mod_cast (show (4 : ℕ) ^ 2 = 16 by decide)
  simpa only [pairBad, rootBad, Nat.reduceAdd, Nat.cast_ofNat, hpow] using
    dissection_allPairs_le_sq_rootExists μ (by decide) h (meanGeodesicIncrement μ.toMeasure) (1 / 6)
example (h : 0 < clockwiseDissectionNormalizer mixedLaw 3) := quad_pair_comparison mixedLaw h
private def ghBad {n : ℕ} (hn : 2 ≤ n) (c : Set.Ioi (0 : ℝ)) (ε : ℝ) :
    Set (ClockwiseDissection (n + 1)) :=
  {D | letI := (ClockwiseDissection.graph_connected hn D).metricSpace
       diameterRandomThreshold ε (n + 1) (plantTree (clockwiseSuccessorDualTree hn D).mirror) ≤
         GromovHausdorff.ghDist (Fin (n + 1))
           (ScaledMetric c (PlantedLeafPoint (plantTree (clockwiseSuccessorDualTree hn D).mirror)))}
private theorem ghBad_subset_pairBad {n : ℕ} (hn : 2 ≤ n) (c : Set.Ioi (0 : ℝ)) (ε : ℝ) :
    ghBad hn c ε ⊆ pairBad hn c (2 * ε) := by
  intro D hD; let t := plantTree (clockwiseSuccessorDualTree hn D).mirror
  have hp := ghDist_clockwiseDissection_le_boundaryDistortion hn D c
  have hdist : diameterRandomThreshold (2 * ε) (n + 1) t ≤ clockwiseBoundaryDistortion hn D c := by
    change diameterRandomThreshold ε (n + 1) t ≤ _ at hD; have h := hD.trans hp
    rw [diameterRandomThreshold, mul_assoc]; rw [diameterRandomThreshold] at h; linarith
  obtain ⟨uv, _, huv⟩ :=
    Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin (n + 1) × Fin (n + 1)))
      (fun uv : Fin (n + 1) × Fin (n + 1) =>
        |((ClockwiseDissection.graph hn D).dist uv.1 uv.2 : ℝ) -
          (c : ℝ) * dist (clockwiseVertexEquivPlantedDualLeaf hn D uv.1) (clockwiseVertexEquivPlantedDualLeaf hn D uv.2)|)
  use uv.1, uv.2
  rw [clockwiseBoundaryDistortion, huv] at hdist
  simpa only [PlantedLeafPoint.dist_eq,
    BGW.PlaneTree.dist_vertex_eq_graphDist] using hdist
private theorem quad_exponential :
    ∃ t : ℝ, 0 < t ∧ Integrable (fun k : ℕ => Real.exp (t * k))
      criticalQuad.toMeasure :=
  ⟨1, by norm_num, smallPMF_integrable _ _ _ _ _ _ _⟩
private theorem quad_no_unary : criticalQuad 1 = 0 := by simp [criticalQuad, smallPMF, smallWeights]
private theorem quad_center : meanGeodesicIncrement criticalQuad.toMeasure = 4195327 / 12577792 := by
  unfold criticalQuad; rw [meanGeodesicIncrement, smallPMF_even_three, PMF.toMeasure_apply_singleton _ _
    (measurableSet_singleton _),
    ProbabilityTheory.variance_eq_integral (measurable_of_countable _).aemeasurable]
  rw [smallPMF_integral, smallPMF_integral]; norm_num [smallPMF, smallWeights]
private theorem mixed_center : meanGeodesicIncrement mixedLaw.toMeasure = 137472444425 / 412249751552 := by
  unfold mixedLaw; rw [meanGeodesicIncrement, smallPMF_even_three, PMF.toMeasure_apply_singleton _ _
    (measurableSet_singleton _),
    ProbabilityTheory.variance_eq_integral (measurable_of_countable _).aemeasurable]
  rw [smallPMF_integral, smallPMF_integral]; norm_num [smallPMF, smallWeights]
private def qScale : Set.Ioi (0 : ℝ) := ⟨meanGeodesicIncrement criticalQuad.toMeasure,
    meanGeodesicIncrement_pos criticalQuad criticalQuad_critical quad_no_unary⟩
private def quadGHBound : Prop := ∃ a C c : ℝ, 0 < a ∧ 0 < C ∧ 0 < c ∧
    ∀ (n : ℕ) (hn : 2 ≤ n) (h : 0 < clockwiseDissectionNormalizer criticalQuad n),
      ((clockwiseDissectionPMF criticalQuad n h).toOuterMeasure (ghBad hn qScale (1 / 6))).toReal ≤
        C * Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ a)
example : quadGHBound :=
  ghDist_dissection_plantedLeafSpace_probability_le_stretchedExp criticalQuad criticalQuad_critical quad_no_unary
    quad_exponential (by norm_num)
example : quadGHBound := by
  obtain ⟨a, C, c, ha, hC, hc, hb⟩ := allPairs_distortion_probability_le_stretchedExp criticalQuad
    criticalQuad_critical quad_no_unary quad_exponential (show 0 < 2 * (1 / 6 : ℝ) by norm_num)
  refine ⟨a, C, c, ha, hC, hc, fun n hn h => ?_⟩; let p := clockwiseDissectionPMF criticalQuad n h
  have hu : p.toOuterMeasure Set.univ = 1 :=
    (PMF.toOuterMeasure_apply_eq_one_iff p Set.univ).2 (Set.subset_univ _)
  have hfin := ne_top_of_le_ne_top (show p.toOuterMeasure Set.univ ≠ ∞ by rw [hu]; simp)
    (p.toOuterMeasure.mono (Set.subset_univ (pairBad hn qScale (2 * (1 / 6)))))
  exact (ENNReal.toReal_mono hfin
    (p.toOuterMeasure.mono (ghBad_subset_pairBad hn qScale (1 / 6)))).trans (hb n hn h)
example {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n + 1)) :
    GromovHausdorff.ghDist (PlantedLeafPoint (plantTree (clockwiseSuccessorDualTree hn D).mirror))
        (plantTree (clockwiseSuccessorDualTree hn D).mirror).1.Vertex ≤
      Real.log ((n + 1 : ℕ) : ℝ) / Real.log 2 :=
  ghDist_clockwiseMirroredDual_leaves_vertices_le_log hn D
private theorem planted_star_diam : plantedDiam (plantTree star) = 2 := by
  apply plantedDiam_eq_of_depth _ 2 ⟨[0, 0], (mem_vertices_iff _ _).1 (by decide)⟩ rfl
  have hv : (plantTree star).1.vertices = [[], [0], [0, 0], [0, 1], [0, 2]] := by decide
  rw [hv]; decide
private theorem sqrt_four : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
  rw [Nat.cast_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
private theorem empty_quad_tree :
    (clockwiseSuccessorDualTree (n := 3) (by decide) (reflectToClockwise (PolygonDissection.empty 3))).mirror = star := by
  rw [clockwiseSuccessorDualTree_reflectToClockwise, dualTree_empty]; rfl
private theorem empty_quad_threshold :
    diameterRandomThreshold (1 / 6) 4 (plantTree star) = 2 * (1 / 6 : ℝ) := by
  rw [diameterRandomThreshold, planted_star_diam, sqrt_four]; norm_num
private theorem criticalQuad_pos : 0 < clockwiseDissectionNormalizer criticalQuad 3 := by
  rw [clockwiseDissectionNormalizer_eq, dissectionNormalizer_pos_iff]
  refine ⟨PolygonDissection.empty 3, ?_⟩
  norm_num [dissectionWeight_empty _ (show 2 ≤ 3 by decide),
    criticalQuad, smallPMF, smallWeights]
example := quad_pair_comparison criticalQuad criticalQuad_pos
example : ∃ a C c : ℝ, 0 < a ∧ 0 < C ∧ 0 < c ∧
    ((clockwiseDissectionPMF criticalQuad 3 criticalQuad_pos).toOuterMeasure
      (pairBad (by decide) qScale (1 / 6))).toReal ≤
        C * Real.exp (-c * ((4 : ℕ) : ℝ) ^ a) := by
  obtain ⟨a, C, c, ha, hC, hc, hb⟩ := allPairs_distortion_probability_le_stretchedExp criticalQuad
    criticalQuad_critical quad_no_unary quad_exponential (show 0 < 1 / 6 by norm_num)
  exact ⟨a, C, c, ha, hC, hc, hb 3 (by decide) criticalQuad_pos⟩
/-! The finite labelling certificate below is adapted from `PlantedRerootingNarrow`.
The fixture lives here because that standalone consumer has no importable build target. -/
local notation "hn₃" => (by decide : 2 ≤ (3 : ℕ))
private local instance (n : ℕ) (e : Sym2 (Fin (n + 1))) : Decidable (IsBoundary e) := by
  delta IsBoundary
  infer_instance
private local instance (n : ℕ) (D : ClockwiseDissection (n + 1)) (a : Dart n) :
    Decidable (IsClockwiseDart D a) := by
  delta IsClockwiseDart
  infer_instance
private local instance (n : ℕ) (D : ClockwiseDissection (n + 1)) (e : Sym2 (Fin (n + 1))) :
    Decidable (IsEdge D.dissection e) := by
  delta IsEdge
  infer_instance
private def computedNext {n : ℕ} (D : ClockwiseDissection (n + 1)) (a : Dart n) : Dart n :=
  let C := (Finset.univ : Finset (Fin (n + 1))).filter
    (fun k : Fin (n + 1) => k ≠ 0 ∧ IsEdge (n := n) D.dissection s(a.2, a.1 + k))
  (a.2, if h : C.Nonempty then a.1 + C.min' h else a.1)
private theorem computedNext_eq {n : ℕ} (D : ClockwiseDissection (n + 1)) :
    computedNext D = clockwiseNextDart D := by
  funext a
  let C := (Finset.univ : Finset (Fin (n + 1))).filter
    (fun k : Fin (n + 1) => k ≠ 0 ∧ IsEdge (n := n) D.dissection s(a.2, a.1 + k))
  let S := {w | w ≠ a.1 ∧ IsEdge D.dissection s(a.2,w)}
  have coord (k : Fin (n + 1)) : k ∈ C ↔ a.1 + k ∈ S := by
    simp [C, S]
  have coord' {w : Fin (n + 1)} (h : w ∈ S) : w - a.1 ∈ C := by
    apply (coord _).mpr
    simpa [add_comm] using h
  refine Prod.ext (by rfl) ?_
  change (if h : C.Nonempty then a.1 + C.min' h else a.1) = clockwiseNextVertex D a.2 a.1
  by_cases h : C.Nonempty
  · rw [dite_eq_left h]
    have hw := (coord _).mp (Finset.min'_mem C h); have hS : Set.Nonempty S := ⟨_, hw⟩
    rw [clockwiseNextVertex, dite_eq_left hS]; let f := fun w : Fin (n + 1) => (w - a.1).val
    let b := Function.argminOn f S hS; have hb := Function.argminOn_mem f S hS
    have h₁ : C.min' h ≤ b - a.1 := Finset.min'_le C _ (coord' hb)
    have h₂ : b - a.1 ≤ C.min' h := by
      change f b ≤ (C.min' h).val
      simpa [f, add_comm] using Function.argminOn_le f S hw
    have he := congrArg (a.1 + ·) (le_antisymm h₁ h₂); change a.1 + C.min' h = b
    simpa [add_comm] using he
  · have hS : ¬ Set.Nonempty S := by rintro ⟨w, hw⟩; exact h ⟨_, coord' hw⟩
    rw [dite_eq_right h, clockwiseNextVertex, dite_eq_right hS]
private def computedFaces {n : ℕ} (D : ClockwiseDissection (n + 1))
    (next : Dart n → Dart n) : Finset (Finset (Dart n)) :=
  ((Finset.univ : Finset (Dart n)).filter (IsClockwiseDart D)).image fun a =>
    (List.iterate next a (Fintype.card (Dart n))).toFinset
private theorem computedFaces_eq {n : ℕ} (D : ClockwiseDissection (n + 1))
    (next : Dart n → Dart n) (hnext : next = clockwiseNextDart D) :
    computedFaces D next = (clockwiseDarts D).image (clockwiseFaceOf D) := by
  unfold computedFaces clockwiseFaceOf; rw [hnext]
  congr 1
  ext a
  simp
private abbrev Raw (n : ℕ) := Finset (Dart n) ⊕ Fin (n + 1)
private def rawConnect {n : ℕ} (D : ClockwiseDissection (n + 1)) (a : Dart n) (x : Raw n) : Prop :=
  match x with
  | .inl F => s(a.1, a.2) ∈ D.dissection.diagonals ∧ (a.2, a.1) ∈ F
  | .inr k => a = (k, k - 1)
private local instance {n : ℕ} (D : ClockwiseDissection (n + 1)) (a : Dart n) (x : Raw n) :
    Decidable (rawConnect D a x) :=
  match x with
  | .inl F => inferInstanceAs
    (Decidable (s(a.1, a.2) ∈ D.dissection.diagonals ∧ (a.2, a.1) ∈ F))
  | .inr k => inferInstanceAs (Decidable (a = (k, k - 1)))
private def rawAdj {n : ℕ} (D : ClockwiseDissection (n + 1)) (x y : Raw n) : Prop := match x, y with
  | .inl F, _ => ∃ a ∈ F, rawConnect D a y
  | .inr _, .inl F => ∃ a ∈ F, rawConnect D a x
  | .inr _, .inr _ => False
private local instance {n : ℕ} (D : ClockwiseDissection (n + 1)) (x y : Raw n) :
    Decidable (rawAdj D x y) :=
  match x, y with
  | .inl F, y => inferInstanceAs (Decidable (∃ a ∈ F, rawConnect D a y))
  | .inr k, .inl F => inferInstanceAs (Decidable (∃ a ∈ F, rawConnect D a (.inr k)))
  | .inr _, .inr _ => isFalse id
private def isChild (p u : List ℕ) : Prop := u = p ++ [u.getLastD 0]
private local instance (p u : List ℕ) : Decidable (isChild p u) := by
  delta isChild
  infer_instance
private theorem isChild_append (p : List ℕ) (i : ℕ) : isChild p (p ++ [i]) := by simp [isChild]
private def rawOrder {n : ℕ} (D : ClockwiseDissection (n + 1)) (next : Dart n → Dart n)
    (x y : Raw n) (a : Dart n) (F : Finset (Dart n)) : Prop :=
  ∃ b ∈ F, ∃ c ∈ F, rawConnect D b x ∧ rawConnect D c y ∧
    ∃ r s : Fin F.card, 0 < r.val ∧ r < s ∧
      next^[r.val] a = c ∧ next^[s.val] a = b
private local instance {n : ℕ} (D : ClockwiseDissection (n + 1)) (next : Dart n → Dart n)
    (x y : Raw n) (a : Dart n) (F : Finset (Dart n)) : Decidable (rawOrder D next x y a F) := by
  delta rawOrder
  infer_instance
private def forgetFace {n : ℕ} {D : ClockwiseDissection (n + 1)}
    (x : ClockwiseDualFaces D ⊕ Fin (n + 1)) : Raw n :=
  x.map Subtype.val id
private theorem forgetFace_injective {n : ℕ} {D : ClockwiseDissection (n + 1)} :
    Function.Injective (forgetFace (D := D)) := by
  intro x y h; rcases x with x | x <;> rcases y with y | y
  · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
  · cases h
  · cases h
  · exact congrArg Sum.inr (Sum.inr.inj h)
private theorem rawConnect_iff {n : ℕ} (D : ClockwiseDissection (n + 1)) (d : Dart n)
    (x : ClockwiseDualFaces D ⊕ Fin (n + 1)) :
    rawConnect D d (forgetFace x) ↔ ClockwiseDualConnects D d x := by cases x <;> rfl
private def faceMem {n : ℕ} (faces : Finset (Finset (Dart n))) (x : Raw n) : Prop := match x with
  | .inl F => F ∈ faces
  | .inr _ => True
private local instance {n : ℕ} (faces : Finset (Finset (Dart n))) (x : Raw n) :
    Decidable (faceMem faces x) :=
  match x with
  | .inl F => inferInstanceAs (Decidable (F ∈ faces))
  | .inr _ => isTrue True.intro
private def childrenInOrder {n : ℕ} (D : ClockwiseDissection (n + 1))
    (t : PlaneTree) (lab : List ℕ → Raw n) (next : Dart n → Dart n)
    (p u : List ℕ) (x : Raw n) : Prop :=
  match x with
  | .inr _ => True
  | .inl F =>
    ∀ a ∈ F, rawConnect D a (lab p) →
      ∀ v ∈ t.vertices, ∀ w ∈ t.vertices, isChild u v → isChild u w →
        (v.getLastD 0 < w.getLastD 0 ↔ rawOrder D next (lab v) (lab w) a F)
private local instance {n : ℕ} (D : ClockwiseDissection (n + 1))
    (t : PlaneTree) (lab : List ℕ → Raw n) (next : Dart n → Dart n)
    (p u : List ℕ) (x : Raw n) : Decidable (childrenInOrder D t lab next p u x) :=
  match x with
  | .inr _ => isTrue True.intro
  | .inl F => inferInstanceAs (Decidable (
      ∀ a ∈ F, rawConnect D a (lab p) →
        ∀ v ∈ t.vertices, ∀ w ∈ t.vertices, isChild u v → isChild u w →
          (v.getLastD 0 < w.getLastD 0 ↔ rawOrder D next (lab v) (lab w) a F)))
private def verifiedModel {n : ℕ} (D : ClockwiseDissection (n + 1)) (t : PlaneTree)
    (lab : List ℕ → Raw n) (next : Dart n → Dart n)
    (faces : Finset (Finset (Dart n))) : Prop :=
  lab [] = .inr 0 ∧
  (∀ u ∈ t.vertices, faceMem faces (lab u)) ∧
  (∀ u ∈ t.vertices, ∀ v ∈ t.vertices, lab u = lab v → u = v) ∧
  (∀ F ∈ faces, ∃ u ∈ t.vertices, lab u = .inl F) ∧
  (∀ k, ∃ u ∈ t.vertices, lab u = .inr k) ∧
  (∀ u ∈ t.vertices, ∀ v ∈ t.vertices,
    (u ≠ v ∧ (isChild u v ∨ isChild v u)) ↔ rawAdj D (lab u) (lab v)) ∧
  (∀ p ∈ t.vertices, ∀ u ∈ t.vertices,
    isChild p u → childrenInOrder D t lab next p u (lab u))
private structure Fixture {n : ℕ} (D : ClockwiseDissection (n + 1)) (t : PlaneTree)
    (lab : List ℕ → Raw n) where
  next : Dart n → Dart n
  faces : Finset (Finset (Dart n))
  next_eq : next = clockwiseNextDart D
  faces_eq : faces = (clockwiseDarts D).image (clockwiseFaceOf D)
  spec : verifiedModel D t lab next faces
private def verifyTables {n : ℕ} {D : ClockwiseDissection (n + 1)} {t : PlaneTree}
    {lab : List ℕ → Raw n} (next : Dart n → Dart n) (faces : Finset (Finset (Dart n)))
    (hn : ∀ a, next a = computedNext D a) (hf : faces = computedFaces D next)
    (hv : verifiedModel D t lab next faces) : Fixture D t lab :=
  let hnext := (funext hn).trans (computedNext_eq D)
  ⟨next, faces, hnext, hf.trans (computedFaces_eq D next hnext), hv⟩
private theorem isChild_iff (p u : List ℕ) :
    isChild p u ↔ ∃ i, u = p ++ [i] :=
  ⟨fun h => ⟨_, h⟩, fun ⟨i, h⟩ => h.symm ▸ isChild_append p i⟩
private theorem lab_mem {n : ℕ} {D : ClockwiseDissection (n + 1)} {t : PlaneTree}
    {lab : List ℕ → Raw n} (h : Fixture D t lab) {u : List ℕ} (hu : u ∈ t.vertices)
    {F : Finset (Dart n)} (hF : lab u = .inl F) :
    F ∈ (clockwiseDarts D).image (clockwiseFaceOf D) := by
  have hm := h.spec.2.1 u hu; rw [hF] at hm; exact h.faces_eq ▸ hm
private noncomputable def certifiedFun {n : ℕ} {D : ClockwiseDissection (n + 1)} {t : PlaneTree}
    {lab : List ℕ → Raw n} (h : Fixture D t lab) (u : t.Vertex) :
    ClockwiseDualFaces D ⊕ Fin (n + 1) :=
  match hF : lab u.1 with
  | .inl F => .inl ⟨F, lab_mem h ((mem_vertices_iff t u.1).mpr u.2) hF⟩
  | .inr k => .inr k
private theorem certifiedFun_val {n : ℕ} {D : ClockwiseDissection (n + 1)} {t : PlaneTree}
    {lab : List ℕ → Raw n} (h : Fixture D t lab) (u : t.Vertex) :
    forgetFace (certifiedFun h u) = lab u.1 := by
  unfold certifiedFun
  split <;> simp [forgetFace, *]
private noncomputable def certifiedLabel {n : ℕ} {D : ClockwiseDissection (n + 1)} {t : PlantedTree}
    {lab : List ℕ → Raw n} (h : Fixture D t.1 lab) : ClockwiseDualLabelling D t :=
  Equiv.ofBijective (certifiedFun h) ⟨by
    intro u v he; apply Subtype.ext; apply h.spec.2.2.1 u.1 ((mem_vertices_iff t.1 u.1).mpr u.2) v.1
      ((mem_vertices_iff t.1 v.1).mpr v.2)
    simpa only [certifiedFun_val] using congrArg forgetFace he, by
    intro x
    have hex : ∃ u ∈ t.1.vertices, lab u = forgetFace x := by
      cases x with
      | inl F => exact h.spec.2.2.2.1 F.1 (h.faces_eq.symm ▸ F.2)
      | inr k => exact h.spec.2.2.2.2.1 k
    obtain ⟨u, hu, he⟩ := hex; exact ⟨⟨u, (mem_vertices_iff t.1 u).mp hu⟩,
      forgetFace_injective ((certifiedFun_val h _).trans he)⟩⟩
private theorem certifiedLabel_val {n : ℕ} {D : ClockwiseDissection (n + 1)} {t : PlantedTree}
    {lab : List ℕ → Raw n} (h : Fixture D t.1 lab) (u : t.1.Vertex) :
    forgetFace (certifiedLabel h u) = lab u.1 :=
  certifiedFun_val h u
private theorem certifiedLabel_spec {n : ℕ} {D : ClockwiseDissection (n + 1)} {t : PlantedTree}
    {lab : List ℕ → Raw n} (h : Fixture D t.1 lab) :
    IsClockwiseMirroredPlantedDualLabel D t (certifiedLabel h) := by
  let L := certifiedLabel h
  have hmem (u : t.1.Vertex) : u.1 ∈ t.1.vertices := (mem_vertices_iff t.1 _).mpr u.2
  refine ⟨forgetFace_injective ((certifiedLabel_val h _).trans h.spec.1), ?_, ?_⟩
  · intro u v; rw [vertexGraph_adj_iff, ← isChild_iff, ← isChild_iff]
    have he : u ≠ v ↔ u.1 ≠ v.1 := not_congr Subtype.ext_iff
    rw [he, h.spec.2.2.2.2.2.1 _ (hmem u) _ (hmem v),
      ← certifiedLabel_val h u, ← certifiedLabel_val h v]
    change rawAdj D (forgetFace (L u)) (forgetFace (L v)) ↔ _; generalize L u = x
    generalize L v = y; cases x <;> cases y <;> rfl
  · intro p u k F hpu hu a ha hp v w i j hv hw
    have H := h.spec.2.2.2.2.2.2 _ (hmem p) _ (hmem u) (hpu ▸ isChild_append p.1 k)
    rw [← certifiedLabel_val h u, hu] at H; unfold childrenInOrder at H
    have hp' : rawConnect D a (lab p.1) := by
      rw [← certifiedLabel_val h p]; exact (rawConnect_iff D _ _).mpr hp
    have hv' : isChild u.1 v.1 := hv.symm ▸ isChild_append u.1 i
    have hw' : isChild u.1 w.1 := hw.symm ▸ isChild_append u.1 j
    have Ho := H a ha hp' _ (hmem v) _ (hmem w) hv' hw'
    have hvi : v.1.getLastD 0 = i := by simp [hv]
    have hwj : w.1.getLastD 0 = j := by simp [hw]
    rw [hvi, hwj, ← certifiedLabel_val h v, ← certifiedLabel_val h w] at Ho; refine Ho.trans ?_
    unfold rawOrder; rw [h.next_eq]
    refine exists_congr fun b => and_congr_right fun _ =>
      exists_congr fun c => and_congr_right fun _ => ?_
    rw [rawConnect_iff, rawConnect_iff]; refine and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor
    · rintro ⟨r, s, r0, hrs, hr, hs⟩; exact ⟨r.val, s.val, r0, hrs, s.isLt, hr, hs⟩
    · rintro ⟨r, s, r0, hrs, hs, he, he'⟩
      exact ⟨⟨r, hrs.trans hs⟩, ⟨s, hs⟩, r0, hrs, he, he'⟩
private theorem fixture_tree {n : ℕ} (hn : 2 ≤ n) {D : ClockwiseDissection (n + 1)}
    {t : PlantedTree} {lab : List ℕ → Raw n} (h : Fixture D t.1 lab) :
    t = plantTree (clockwiseSuccessorDualTree hn D).mirror :=
  (isClockwiseMirroredPlantedDual_iff_eq_plant_mirror hn D t).mp
    ((isClockwiseMirroredPlantedDual_iff_exists_label D t).mpr ⟨hn, _, certifiedLabel_spec h⟩)
private theorem fixture_address {n : ℕ} (hn : 2 ≤ n) {D : ClockwiseDissection (n + 1)}
    {t : PlantedTree} {lab : List ℕ → Raw n} (h : Fixture D t.1 lab)
    (k : Fin (n + 1)) (a : List ℕ) (ha : a ∈ t.1.vertices) (hl : lab a = .inr k) :
    (clockwiseBoundaryDual hn D k).1 = a := by
  have H (s : PlantedTree) (he : t = s) :
      ∃ L : ClockwiseDualLabelling D s, IsClockwiseMirroredPlantedDualLabel D s L ∧
        (L.symm (.inr k)).1 = a := by
    subst s
    let u : t.1.Vertex := ⟨a, (mem_vertices_iff _ _).mp ha⟩
    have hu : certifiedLabel h u = .inr k :=
      forgetFace_injective ((certifiedLabel_val h u).trans hl)
    refine ⟨certifiedLabel h, certifiedLabel_spec h, ?_⟩; rw [← hu, Equiv.symm_apply_apply]
  obtain ⟨L, hL, haddr⟩ := H _ (fixture_tree hn h)
  rwa [clockwiseBoundaryDual_eq_of_label hn D k hL] at haddr
private def diagonal02 : ClockwiseDissection 4 :=
  ⟨PolygonDissection.singleton s(0,2) (by unfold IsDiagonal; decide)⟩
local notation "E₀₂" => diagonal02
local notation "Q₀₂" => plantTree (BGW.PlaneTree.node
  [BGW.PlaneTree.node [BGW.PlaneTree.leaf, BGW.PlaneTree.leaf], BGW.PlaneTree.leaf])
private def diagonal02Label : List ℕ → Raw 3
  | [0] => .inl {(0, 3), (3, 2), (2, 0)}
  | [0, 0] => .inl {(0, 2), (2, 1), (1, 0)}
  | [0, 0, 0] => .inr 1
  | [0, 0, 1] => .inr 2
  | [0, 1] => .inr 3
  | _ => .inr 0
private def diagonal02Next (a : Dart 3) : Dart 3 := (a.2, (![
    ![1, 2, 1, 2],
    ![2, 2, 3, 2],
    ![3, 0, 3, 0],
    ![1, 0, 0, 0]
  ]) a.1 a.2)
private def diagonal02Faces : Finset (Finset (Dart 3)) :=
  {{(0, 3), (3, 2), (2, 0)}, {(0, 2), (2, 1), (1, 0)}}
set_option maxRecDepth 4096 in
private def diagonal02Certificate : Fixture E₀₂ Q₀₂.1 diagonal02Label :=
  verifyTables diagonal02Next diagonal02Faces (by decide) (by decide) (by
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · decide
    · decide
    · intro F hF; simp only [diagonal02Faces, Finset.mem_insert, Finset.mem_singleton] at hF
      rcases hF with rfl | rfl
      · exact ⟨[0], by decide, rfl⟩
      · exact ⟨[0, 0], by decide, rfl⟩
    · decide
    · decide
    · decide)
private def diagonal13 : ClockwiseDissection 4 :=
  ⟨PolygonDissection.singleton s(1,3) (by unfold IsDiagonal; decide)⟩
local notation "E₁₃" => diagonal13
private def addressP (k : Fin 4) : List ℕ := ![[], [0,0,0], [0,0,1], [0,1]] k
private def addressQ (k : Fin 4) : List ℕ := ![[], [0,0], [0,1,0], [0,1,1]] k
private theorem addr02 (k : Fin 4) : (clockwiseVertexEquivPlantedDualLeaf hn₃ E₀₂ k).1.1 = addressP k := by
  rw [clockwiseVertexEquivPlantedDualLeaf_apply]
  fin_cases k
  · exact congrArg Subtype.val (clockwiseBoundaryDual_zero hn₃ E₀₂)
  · exact fixture_address hn₃ diagonal02Certificate 1 [0, 0, 0] (by decide) rfl
  · exact fixture_address hn₃ diagonal02Certificate 2 [0, 0, 1] (by decide) rfl
  · exact fixture_address hn₃ diagonal02Certificate 3 [0, 1] (by decide) rfl
private theorem quadPlanted02 : (plantTree (clockwiseSuccessorDualTree hn₃ E₀₂).mirror) = Q₀₂ :=
  (fixture_tree hn₃ diagonal02Certificate).symm
private def diagonal13Label : List ℕ → Raw 3
  | [0] => .inl {(0, 3), (3, 1), (1, 0)}
  | [0, 1] => .inl {(1, 3), (3, 2), (2, 1)}
  | [0, 0] => .inr 1
  | [0, 1, 0] => .inr 2
  | [0, 1, 1] => .inr 3
  | _ => .inr 0
private def diagonal13Next (a : Dart 3) : Dart 3 :=
  (a.2, (![![1, 2, 1, 1], ![3, 2, 3, 2], ![3, 3, 3, 0], ![1, 0, 1, 0]]) a.1 a.2)
private def diagonal13Faces : Finset (Finset (Dart 3)) :=
  {{(0, 3), (3, 1), (1, 0)}, {(1, 3), (3, 2), (2, 1)}}
set_option maxRecDepth 4096 in
private def diagonal13Certificate :
    Fixture E₁₃ (plantTree asymmetric.mirror).1 diagonal13Label :=
  verifyTables diagonal13Next diagonal13Faces (by decide) (by decide) (by
    refine ⟨rfl, by decide, by decide, ?_, by decide, by decide, by decide⟩; intro F hF
    simp only [diagonal13Faces, Finset.mem_insert, Finset.mem_singleton] at hF
    rcases hF with rfl | rfl
    · exact ⟨[0], by decide, rfl⟩
    · exact ⟨[0, 1], by decide, rfl⟩)
private theorem addr13 (k : Fin 4) : (clockwiseVertexEquivPlantedDualLeaf hn₃ E₁₃ k).1.1 = addressQ k := by
  rw [clockwiseVertexEquivPlantedDualLeaf_apply]
  fin_cases k
  · exact congrArg Subtype.val (clockwiseBoundaryDual_zero hn₃ E₁₃)
  · exact fixture_address hn₃ diagonal13Certificate 1 [0, 0] (by decide) rfl
  · exact fixture_address hn₃ diagonal13Certificate 2 [0, 1, 0] (by decide) rfl
  · exact fixture_address hn₃ diagonal13Certificate 3 [0, 1, 1] (by decide) rfl
local notation "E₀" => reflectToClockwise (PolygonDissection.empty 3)
private def emptyFace : Finset (Dart 3) := {(0, 3), (3, 2), (2, 1), (1, 0)}
private def emptyLabel : List ℕ → Raw 3
  | [] => .inr 0
  | [0] => .inl emptyFace
  | [0, 0] => .inr 1
  | [0, 1] => .inr 2
  | [0, 2] => .inr 3
  | _ => .inr 0
private def emptyNext : Dart 3 → Dart 3 := computedNext E₀
set_option maxRecDepth 4096 in
private def emptyCertificate : Fixture E₀ (plantTree star).1 emptyLabel :=
  verifyTables emptyNext {emptyFace} (fun _ => rfl) (by decide) (by
    refine ⟨rfl, by decide, by decide, ?_, by decide, by decide, by decide⟩; intro F hF
    rw [Finset.mem_singleton] at hF
    subst F
    exact ⟨[0], by decide, rfl⟩)
private def addressR (k : Fin 4) : List ℕ := ![[], [0, 0], [0, 1], [0, 2]] k
private theorem addrEmpty (k : Fin 4) : (clockwiseVertexEquivPlantedDualLeaf hn₃ E₀ k).1.1 = addressR k := by
  rw [clockwiseVertexEquivPlantedDualLeaf_apply]
  fin_cases k
  · exact congrArg Subtype.val (clockwiseBoundaryDual_zero hn₃ E₀)
  · exact fixture_address hn₃ emptyCertificate 1 [0, 0] (by decide) rfl
  · exact fixture_address hn₃ emptyCertificate 2 [0, 1] (by decide) rfl
  · exact fixture_address hn₃ emptyCertificate 3 [0, 2] (by decide) rfl
private theorem quad_dist (D : ClockwiseDissection 4) (i j : Fin 4) :
    (ClockwiseDissection.graph hn₃ D).dist i j =
      if i = j then 0 else if IsEdge D.dissection s(i,j) then 1 else 2 := by
  by_cases h : i = j
  · simp [h]
  rw [ite_eq_right h]; have hconn := ClockwiseDissection.graph_connected hn₃ D
  by_cases he : IsEdge D.dissection s(i,j)
  · rw [ite_eq_left he]; exact SimpleGraph.dist_eq_one_iff_adj.mpr he
  rw [ite_eq_right he]; have hd : ¬IsBoundary (n := 3) s(i,j) := fun hb => he (Or.inl hb)
  have hb : ∀ u v : Fin 4, u ≠ v → ¬IsBoundary (n := 3) s(u,v) →
      ∃ k : Fin 4, IsBoundary (n := 3) s(u,k) ∧ IsBoundary (n := 3) s(k,v) := by decide
  obtain ⟨k, hi, hj⟩ := hb i j h hd; have hi' : (ClockwiseDissection.graph hn₃ D).dist i k = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr (Or.inl hi)
  have hj' : (ClockwiseDissection.graph hn₃ D).dist k j = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr (Or.inl hj)
  have ht : (ClockwiseDissection.graph hn₃ D).dist i j ≤
      (ClockwiseDissection.graph hn₃ D).dist i k + (ClockwiseDissection.graph hn₃ D).dist k j :=
    hconn.dist_triangle
  rw [hi', hj'] at ht; have hzero : (ClockwiseDissection.graph hn₃ D).dist i j ≠ 0 :=
    fun h0 => h (hconn.dist_eq_zero_iff.mp h0)
  have hone : (ClockwiseDissection.graph hn₃ D).dist i j ≠ 1 :=
    fun h => he (SimpleGraph.dist_eq_one_iff_adj.mp h)
  omega
example (i j : Fin 4) :
    ((ClockwiseDissection.graph hn₃ E₀₂).dist i j,
      graphDist ((clockwiseVertexEquivPlantedDualLeaf hn₃ E₀₂) i).1.1
        ((clockwiseVertexEquivPlantedDualLeaf hn₃ E₀₂) j).1.1) =
    (if i = j then 0 else if i.val % 2 = 1 ∧ j.val % 2 = 1 then 2 else 1,
      graphDist (addressP i) (addressP j)) := by
  refine Prod.ext ?_ (congrArg₂ graphDist (addr02 i) (addr02 j)); rw [quad_dist]
  fin_cases i <;> fin_cases j <;> rfl
private theorem dist02 (k : Fin 4) :
    (ClockwiseDissection.graph hn₃ E₀₂).dist 0 k = if k = 0 then 0 else 1 := by
  rw [quad_dist]
  fin_cases k <;> decide
private theorem dist13 (k : Fin 4) :
    (ClockwiseDissection.graph hn₃ E₁₃).dist 0 k = ![0, 1, 2, 1] k := by
  rw [quad_dist]
  fin_cases k <;> decide
private theorem dE (k : Fin 4) : (ClockwiseDissection.graph hn₃ E₀).dist 0 k = ![0, 1, 2, 1] k := by
  rw [quad_dist]
  fin_cases k <;> decide
private theorem wt02 (w : ℕ → ℝ≥0∞) : clockwiseDissectionWeight w E₀₂ = w 2 * w 2 := by
  have hn : diagonal02Next = clockwiseNextDart E₀₂ := diagonal02Certificate.next_eq
  have hf : computedFaces E₀₂ diagonal02Next = diagonal02Faces := by decide
  rw [clockwiseDissectionWeight_eq_prod w hn₃, ← computedFaces_eq E₀₂ _ hn, hf]
  rw [diagonal02Faces, Finset.prod_insert (by decide), Finset.prod_singleton]; rfl
private theorem wt13 (w : ℕ → ℝ≥0∞) : clockwiseDissectionWeight w E₁₃ = w 2 * w 2 := by
  have hn : diagonal13Next = clockwiseNextDart E₁₃ := diagonal13Certificate.next_eq
  have hf : computedFaces E₁₃ diagonal13Next = diagonal13Faces := by decide
  rw [clockwiseDissectionWeight_eq_prod w hn₃, ← computedFaces_eq E₁₃ _ hn, hf]
  rw [diagonal13Faces, Finset.prod_insert (by decide), Finset.prod_singleton]; rfl
private theorem quadPlanted13 : plantTree (clockwiseSuccessorDualTree hn₃ E₁₃).mirror =
    plantTree asymmetric.mirror :=
  (fixture_tree hn₃ diagonal13Certificate).symm
private theorem threshold02 (ε : ℝ) :
    diameterRandomThreshold ε 4 (plantTree (clockwiseSuccessorDualTree hn₃ E₀₂).mirror) = 3 * ε := by
  rw [quadPlanted02, diameterRandomThreshold]
  change ε * max (plantedDiam (plantTree asymmetric)) (Real.sqrt ((4 : ℕ) : ℝ)) = _
  rw [planted_asymmetric_diam, sqrt_four, max_eq_left (by norm_num : (2 : ℝ) ≤ 3), mul_comm]
private theorem threshold13 (ε : ℝ) :
    diameterRandomThreshold ε 4 (plantTree (clockwiseSuccessorDualTree hn₃ E₁₃).mirror) = 3 * ε := by
  rw [quadPlanted13, diameterRandomThreshold, planted_mirror_diam, sqrt_four,
    max_eq_left (by norm_num : (2 : ℝ) ≤ 3), mul_comm]
private theorem quad02_bad (c : ℝ) (hc : 1 / 2 ≤ |2 - 3 * c|) :
    E₀₂ ∈ pairBad hn₃ c (1 / 6) := by
  refine ⟨1, 3, ?_⟩
  have hd : (ClockwiseDissection.graph hn₃ E₀₂).dist 1 3 = 2 := by rw [quad_dist]; rfl
  have ht : graphDist ((clockwiseVertexEquivPlantedDualLeaf hn₃ E₀₂) 1).1.1
      ((clockwiseVertexEquivPlantedDualLeaf hn₃ E₀₂) 3).1.1 = 3 := by rw [addr02, addr02]; decide
  rw [threshold02, hd, ht]; norm_num [mul_comm c, hc]
example : clockwiseDissectionWeight mixedLaw E₀₂ = ↑((1 / 2 : ℝ≥0) ^ 2) ∧
    clockwiseDissectionWeight mixedLaw E₁₃ = ↑((1 / 2 : ℝ≥0) ^ 2) ∧
    clockwiseDissectionWeight mixedLaw (reflectToClockwise (PolygonDissection.empty 3)) =
      ↑(1 / 4096 : ℝ≥0) := by
  rw [wt02, wt13, clockwiseDissectionWeight, Equiv.symm_apply_apply,
    dissectionWeight_empty _ hn₃]
  simp [mixedLaw, smallPMF, smallWeights, pow_two, ENNReal.coe_mul]
example : E₀₂ ∈ pairBad hn₃ (meanGeodesicIncrement mixedLaw.toMeasure) (1 / 6) := by
  apply quad02_bad; rw [mixed_center]; norm_num
example : 0 < (clockwiseDissectionPMF criticalQuad 3 criticalQuad_pos).toOuterMeasure
    (pairBad hn₃ qScale (1 / 6)) := by
  let p := clockwiseDissectionPMF criticalQuad 3 criticalQuad_pos
  have hb : E₀₂ ∈ pairBad hn₃ qScale (1 / 6) := by
    apply quad02_bad; change 1 / 2 ≤ |2 - 3 * meanGeodesicIncrement criticalQuad.toMeasure|; rw [quad_center]
    norm_num
  apply lt_of_lt_of_le (b := p.toOuterMeasure {E₀₂}) _ (p.toOuterMeasure.mono
    (Set.singleton_subset_iff.mpr hb))
  rw [PMF.toOuterMeasure_apply_singleton, clockwiseDissectionPMF_apply, wt02]
  exact ENNReal.div_pos (by norm_num [criticalQuad, smallPMF, smallWeights])
    (clockwiseDissectionNormalizer_ne_top _ _)
private theorem root_bad_of_depth (D : ClockwiseDissection 4) (k : Fin 4)
    (ht : diameterRandomThreshold 1 4 (plantTree (clockwiseSuccessorDualTree hn₃ D).mirror) = 3)
    (hl : ((clockwiseVertexEquivPlantedDualLeaf hn₃ D) k).1.1.length = 3) :
    D ∈ rootBad hn₃ (meanGeodesicIncrement rootLaw.toMeasure) 1 := by
  rw [root_center]; refine ⟨clockwiseVertexEquivPlantedDualLeaf hn₃ D k, ?_⟩
  rw [Equiv.symm_apply_apply, graphDist_root, ht, hl]; have h := quad_dist D 0 k
  have hk : (ClockwiseDissection.graph hn₃ D).dist 0 k ≤ 2 := by rw [h]; split_ifs <;> decide
  have hk' : ((ClockwiseDissection.graph hn₃ D).dist 0 k : ℝ) ≤ 2 := by exact_mod_cast hk
  refine le_trans ?_ (neg_le_abs _); norm_num; linarith
example : ∀ D ∈ ({E₀₂, E₁₃} : Set (ClockwiseDissection 4)),
    0 < clockwiseDissectionPMF rootLaw 3 root_face_pos D ∧ D ∈ rootBad hn₃ (539 / 204) 1 := by
  rw [← root_center]; intro D hD; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hD
  have hm : 0 < rootLaw 2 * rootLaw 2 := by norm_num [rootLaw, smallPMF, smallWeights]
  rcases hD with rfl | rfl
  · refine ⟨?_, root_bad_of_depth E₀₂ 1 (by rw [threshold02]; norm_num)
      (by rw [addr02]; rfl)⟩
    rw [clockwiseDissectionPMF_apply, wt02]
    exact ENNReal.div_pos hm.ne' (clockwiseDissectionNormalizer_ne_top _ _)
  · refine ⟨?_, root_bad_of_depth E₁₃ 2 (by rw [threshold13]; norm_num)
      (by rw [addr13]; rfl)⟩
    rw [clockwiseDissectionPMF_apply, wt13]
    exact ENNReal.div_pos hm.ne' (clockwiseDissectionNormalizer_ne_top _ _)
private def mirrorLeaves : LeafOnlyTree 3 := ⟨asymmetric.mirror, ⟨by decide, by decide⟩⟩
private theorem dualLeaf02 : clockwiseMirroredDualLeafTree hn₃ E₀₂ = threeLeaves := by
  apply Subtype.ext; change (clockwiseSuccessorDualTree hn₃ E₀₂).mirror = asymmetric
  simpa only [asymmetric, cherry, unplantTree_plantTree] using congrArg unplantTree quadPlanted02
private theorem dualLeaf13 : clockwiseMirroredDualLeafTree hn₃ E₁₃ = mirrorLeaves := by
  apply Subtype.ext; change (clockwiseSuccessorDualTree hn₃ E₁₃).mirror = asymmetric.mirror
  simpa only [unplantTree_plantTree] using congrArg unplantTree quadPlanted13
private theorem dualLeafE : clockwiseMirroredDualLeafTree hn₃ E₀ = ternaryTree := Subtype.ext empty_quad_tree
private local instance : DecidableEq (ClockwiseDissection 4) := Classical.decEq _
private local instance : DecidableEq (LeafOnlyTree 3) := Classical.decEq _
private theorem quad_diag {e : Sym2 (Fin 4)} (he : IsDiagonal (n := 3) e) :
    e = s(0,2) ∨ e = s(1,3) := by
  let _ : DecidablePred (IsDiagonal (n := 3)) := fun e => by
    unfold IsDiagonal IsBoundary boundarySide
    infer_instance
  revert he
  refine Sym2.inductionOn e (fun a b => ?_); intro hdiag
  fin_cases a <;> fin_cases b <;> revert hdiag <;> decide
private theorem crossQuad : Cross (n := 3) s(0,2) s(1,3) := by
  let _ : Decidable (Cross (n := 3) s(0,2) s(1,3)) := by
    unfold Cross CyclicBetween
    infer_instance
  decide
private theorem clockwiseDissection_ext {D E : ClockwiseDissection 4} (h : D.dissection = E.dissection) : D = E := by
  cases D; cases E; cases h; rfl
private theorem quad_cases (D : ClockwiseDissection 4) : D = E₀₂ ∨ D = E₁₃ ∨ D = E₀ := by
  by_cases h02 : s(0,2) ∈ D.dissection.diagonals
  · by_cases h13 : s(1,3) ∈ D.dissection.diagonals
    · exact (D.dissection.noncrossing _ h02 _ h13 crossQuad).elim
    · have hs : D.dissection.diagonals = {s(0,2)} := by
        apply Finset.Subset.antisymm
        · intro e he; rcases quad_diag (D.dissection.isDiagonal e he) with rfl | rfl
          · exact Finset.mem_singleton_self _
          · exact (h13 he).elim
        · exact Finset.singleton_subset_iff.mpr h02
      exact Or.inl (clockwiseDissection_ext (PolygonDissection.ext hs))
  · by_cases h13 : s(1,3) ∈ D.dissection.diagonals
    · have hs : D.dissection.diagonals = {s(1,3)} := by
        apply Finset.Subset.antisymm
        · intro e he; rcases quad_diag (D.dissection.isDiagonal e he) with rfl | rfl
          · exact (h02 he).elim
          · exact Finset.mem_singleton_self _
        · exact Finset.singleton_subset_iff.mpr h13
      exact Or.inr (Or.inl (clockwiseDissection_ext (PolygonDissection.ext hs)))
    · have hs : D.dissection.diagonals = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr; intro e he
        rcases quad_diag (D.dissection.isDiagonal e he) with rfl | rfl
        · exact h02 he
        · exact h13 he
      exact Or.inr (Or.inr (clockwiseDissection_ext (PolygonDissection.ext hs)))
private theorem quniv : (Finset.univ : Finset (ClockwiseDissection 4)) = {E₀₂, E₁₃, E₀} := by
  ext D; simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton]
  exact quad_cases D
private theorem quad02_not_mem : E₀₂ ∉ ({E₁₃, E₀} : Finset (ClockwiseDissection 4)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; constructor <;> intro h
  · have hd := congrArg (fun E : ClockwiseDissection 4 => E.dissection.diagonals) h
    exact (by decide : (E₀₂).dissection.diagonals ≠ (E₁₃).dissection.diagonals) hd
  · have hd := congrArg (fun E : ClockwiseDissection 4 => E.dissection.diagonals) h
    exact (by decide : (E₀₂).dissection.diagonals ≠ (E₀).dissection.diagonals) hd
private theorem quad13_not_mem : E₁₃ ∉ ({E₀} : Finset (ClockwiseDissection 4)) := by
  rw [Finset.mem_singleton]; intro h
  have hd := congrArg (fun E : ClockwiseDissection 4 => E.dissection.diagonals) h
  exact (by decide : (E₁₃).dissection.diagonals ≠ (E₀).dissection.diagonals) hd
private theorem mixed_norm : clockwiseDissectionNormalizer mixedLaw 3 = 2049 / 4096 := by
  rw [clockwiseDissectionNormalizer, quniv, Finset.sum_insert quad02_not_mem,
    Finset.sum_insert quad13_not_mem, Finset.sum_singleton, wt02, wt13,
    clockwiseDissectionWeight, Equiv.symm_apply_apply, dissectionWeight_empty _ hn₃]
  norm_num [mixedLaw, smallPMF, smallWeights, pow_two, ENNReal.coe_mul]
  have hc := congrArg (fun r : ℝ≥0 => (r : ℝ≥0∞))
    (show (2⁻¹ * 2⁻¹ : ℝ≥0) + (2⁻¹ * 2⁻¹ + 4096⁻¹) = 2049 / 4096 by norm_num)
  simpa [ENNReal.coe_div, ENNReal.coe_inv, ENNReal.coe_add, ENNReal.coe_mul] using hc
private theorem mixed_face_pos : 0 < clockwiseDissectionNormalizer mixedLaw 3 := by norm_num [mixed_norm]
private theorem face02 : clockwiseDissectionPMF mixedLaw 3 mixed_face_pos E₀₂ = 1024 / 2049 := by
  rw [clockwiseDissectionPMF_apply, wt02, mixed_norm]
  norm_num [mixedLaw, smallPMF, smallWeights, pow_two, ENNReal.coe_mul]
  have hc := congrArg (fun r : ℝ≥0 => (r : ℝ≥0∞))
    (show (2⁻¹ * 2⁻¹ : ℝ≥0) / (2049 / 4096) = 1024 / 2049 by norm_num)
  simpa [ENNReal.coe_div, ENNReal.coe_inv, ENNReal.coe_mul] using hc
private theorem face13 : clockwiseDissectionPMF mixedLaw 3 mixed_face_pos E₁₃ = 1024 / 2049 := by
  rw [clockwiseDissectionPMF_apply, wt13, mixed_norm]
  norm_num [mixedLaw, smallPMF, smallWeights, pow_two, ENNReal.coe_mul]
  have hc := congrArg (fun r : ℝ≥0 => (r : ℝ≥0∞))
    (show (2⁻¹ * 2⁻¹ : ℝ≥0) / (2049 / 4096) = 1024 / 2049 by norm_num)
  simpa [ENNReal.coe_div, ENNReal.coe_inv, ENNReal.coe_mul] using hc
private theorem mixed_faceEmpty : clockwiseDissectionPMF mixedLaw 3 mixed_face_pos E₀ = 1 / 2049 := by
  rw [clockwiseDissectionPMF_apply, clockwiseDissectionWeight, Equiv.symm_apply_apply,
    dissectionWeight_empty _ hn₃, mixed_norm]
  norm_num [mixedLaw, smallPMF, smallWeights]
  have hc := congrArg (fun r : ℝ≥0 => (r : ℝ≥0∞))
    (show (4096⁻¹ : ℝ≥0) / (2049 / 4096) = 2049⁻¹ by norm_num)
  simpa [ENNReal.coe_div, ENNReal.coe_inv] using hc
private def mixedAtom (x : LeafDistanceTreeTriple 3) : ℝ≥0∞ :=
  (if x = (0, 0, threeLeaves) then (4 : ℝ≥0∞)⁻¹ * (1024 / 2049) else 0) +
  (if x = (1, 3, threeLeaves) then (4 : ℝ≥0∞)⁻¹ * (1024 / 2049) else 0) +
  (if x = (1, 3, threeLeaves) then (4 : ℝ≥0∞)⁻¹ * (1024 / 2049) else 0) +
  (if x = (1, 2, threeLeaves) then (4 : ℝ≥0∞)⁻¹ * (1024 / 2049) else 0) +
  (if x = (0, 0, mirrorLeaves) then (4 : ℝ≥0∞)⁻¹ else 0) * (1024 / 2049) +
  (if x = (1, 2, mirrorLeaves) then (4 : ℝ≥0∞)⁻¹ * (1024 / 2049) else 0) +
  (if x = (2, 3, mirrorLeaves) then (4 : ℝ≥0∞)⁻¹ * (1024 / 2049) else 0) +
  (if x = (1, 3, mirrorLeaves) then (4 : ℝ≥0∞)⁻¹ * (1024 / 2049) else 0) +
  (2049 : ℝ≥0∞)⁻¹ * (if x = (0, 0, ternaryTree) then (4 : ℝ≥0∞)⁻¹ else 0) +
  (if x = (1, 2, ternaryTree) then (4 : ℝ≥0∞)⁻¹ * (2049 : ℝ≥0∞)⁻¹ else 0) +
  (if x = (2, 2, ternaryTree) then (4 : ℝ≥0∞)⁻¹ * (2049 : ℝ≥0∞)⁻¹ else 0) +
  (if x = (1, 2, ternaryTree) then (4 : ℝ≥0∞)⁻¹ * (2049 : ℝ≥0∞)⁻¹ else 0)
private theorem root_map_apply (D : ClockwiseDissection 4) (x : LeafDistanceTreeTriple 3) :
    ((uniformPlantedLeafPMF (plantTree (clockwiseSuccessorDualTree hn₃ D).mirror)).map fun l =>
      ((ClockwiseDissection.graph hn₃ D).dist 0 ((clockwiseVertexEquivPlantedDualLeaf hn₃ D).symm l),
        graphDist [] l.1.1, clockwiseMirroredDualLeafTree hn₃ D)) x =
      ∑ k : Fin 4, if x = (((ClockwiseDissection.graph hn₃ D).dist 0 k : ℕ),
        graphDist [] ((clockwiseVertexEquivPlantedDualLeaf hn₃ D) k).1.1,
          clockwiseMirroredDualLeafTree hn₃ D) then (4 : ℝ≥0∞)⁻¹ else 0 := by
  rw [PMF.map_apply, ← (clockwiseVertexEquivPlantedDualLeaf hn₃ D).tsum_eq, tsum_fintype]
  apply Finset.sum_congr rfl; intro k _
  rw [Equiv.symm_apply_apply, uniformPlantedLeafPMF_clockwiseMirroredDual_apply]; norm_num
private theorem mixed_root_law (x : LeafDistanceTreeTriple 3) :
    rootLeafTripleLaw mixedLaw hn₃ mixed_face_pos x = mixedAtom x := by
  rw [rootLeafTripleLaw, PMF.bind_apply, tsum_fintype, quniv,
    Finset.sum_insert quad02_not_mem, Finset.sum_insert quad13_not_mem, Finset.sum_singleton]
  rw [face02, face13, mixed_faceEmpty, root_map_apply, root_map_apply,
    root_map_apply]
  simp only [Fin.sum_univ_four, dualLeaf02, dualLeaf13, dualLeafE, addr02, addr13,
    addrEmpty, addressP, addressQ, addressR, dist02, dist13, dE,
    graphDist_root]
  norm_num only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
  conv_lhs =>
    norm_num [mul_add, add_mul, mul_ite, ite_mul, mul_zero, zero_mul]
  rw [mixedAtom]; ac_rfl
example (x : LeafDistanceTreeTriple 3) :
    rerootedJointTripleLaw mixedLaw hn₃ mixed_face_pos x = mixedAtom x ∧
      rootLeafTripleLaw mixedLaw hn₃ mixed_face_pos x = mixedAtom x := by
  rw [rerootedJointTripleLaw_eq_rootLeafTripleLaw]; exact ⟨mixed_root_law x, mixed_root_law x⟩
private theorem empty_quad_opposite :
    (ClockwiseDissection.graph hn₃ (reflectToClockwise (PolygonDissection.empty 3))).dist 0 2 = 2 := by
  rw [quad_dist]; rfl
private theorem gh_lower_of_dist_le {X Y : Type} [MetricSpace X] [MetricSpace Y]
    [CompactSpace X] [CompactSpace Y] [Nonempty X] [Nonempty Y] (x z : X) (b : ℝ)
    (hb : ∀ y w : Y, dist y w ≤ b) :
    (dist x z - b) / 2 ≤ GromovHausdorff.ghDist X Y := by
  obtain ⟨f, g, hf, hg, he⟩ := GromovHausdorff.ghDist_eq_hausdorffDist X Y
  by_contra! h
  rw [he] at h; have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    (Set.range_nonempty f) (Set.range_nonempty g)
    (isCompact_range hf.continuous).isBounded (isCompact_range hg.continuous).isBounded
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ :=
    Metric.exists_dist_lt_of_hausdorffDist_lt (Set.mem_range_self x) h hfin
  obtain ⟨_, ⟨w, rfl⟩, hw⟩ :=
    Metric.exists_dist_lt_of_hausdorffDist_lt (Set.mem_range_self z) h hfin
  have htriangle := dist_triangle4 (f x) (g y) (g w) (f z)
  rw [hf.dist_eq, hg.dist_eq, dist_comm (g w) (f z)] at htriangle; linarith [hb y w]
private theorem empty_quad_gh_bad :
    reflectToClockwise (PolygonDissection.empty 3) ∈ ghBad (by decide) qScale (1 / 6) := by
  let D := reflectToClockwise (PolygonDissection.empty 3)
  let t := plantTree (clockwiseSuccessorDualTree (n := 3) (by decide) D).mirror
  let _ := (ClockwiseDissection.graph_connected (n := 3) (by decide) D).metricSpace
  have ht : t = plantTree star := congrArg plantTree empty_quad_tree
  have hl := gh_lower_of_dist_le (Y := ScaledMetric qScale (PlantedLeafPoint t))
    (0 : Fin 4) 2 (2 * (qScale : ℝ)) (by
      intro y w; change (qScale : ℝ) * dist (ScaledMetric.ofScaled qScale y)
        (ScaledMetric.ofScaled qScale w) ≤ _
      rw [PlantedLeafPoint.dist_eq]; rw [mul_comm 2 (qScale : ℝ)]
      apply mul_le_mul_of_nonneg_left _ qScale.2.le; rw [← planted_star_diam, ← ht, plantedDiam]
      exact Metric.dist_le_diam_of_mem (Set.toFinite _).isBounded
        (Set.mem_univ _) (Set.mem_univ _))
  change _ / 2 ≤ _ at hl
  have h02 : dist (0 : Fin 4) (2 : Fin 4) = 2 := by
    change ((ClockwiseDissection.graph (n := 3) (by decide) D).dist 0 2 : ℝ) = 2
    exact_mod_cast empty_quad_opposite
  rw [h02] at hl; change diameterRandomThreshold _ _ t ≤ _; rw [ht, empty_quad_threshold]
  refine le_trans ?_ hl; norm_num [qScale, quad_center]
example : 0 < (clockwiseDissectionPMF criticalQuad 3 criticalQuad_pos).toOuterMeasure
    (ghBad (by decide) qScale (1 / 6)) := by
  let p := clockwiseDissectionPMF criticalQuad 3 criticalQuad_pos
  let D := reflectToClockwise (PolygonDissection.empty 3)
  apply lt_of_lt_of_le (b := p.toOuterMeasure {D}) _ (p.toOuterMeasure.mono
    (Set.singleton_subset_iff.mpr empty_quad_gh_bad))
  rw [PMF.toOuterMeasure_apply_singleton, clockwiseDissectionPMF_apply]
  change 0 < clockwiseDissectionWeight criticalQuad (reflectToClockwise (PolygonDissection.empty 3)) / _
  rw [clockwiseDissectionWeight, Equiv.symm_apply_apply, dissectionWeight_empty _ (by decide)]
  exact ENNReal.div_pos (by norm_num [criticalQuad, smallPMF, smallWeights])
    (clockwiseDissectionNormalizer_ne_top _ _)
example (ε : ℝ) (hε : 0 < ε) :
    reflectToClockwise (PolygonDissection.empty 2) ∉ ghBad (by decide) ⟨1 / 2, by norm_num⟩ ε := by
  let hn : 2 ≤ 2 := by decide
  let D := reflectToClockwise (PolygonDissection.empty 2); let t := plantTree (clockwiseSuccessorDualTree hn D).mirror
  have ht : (clockwiseSuccessorDualTree hn D).mirror = cherry := by
    dsimp [D]
    rw [clockwiseSuccessorDualTree_reflectToClockwise, dualTree_empty]; rfl
  have ha (x : PlantedLeafPoint t) : x.1.1 = [] ∨ x.1.1 = [0, 0] ∨ x.1.1 = [0, 1] := by
    rcases x with ⟨⟨u, hu⟩, hp⟩
    change (plantTree (clockwiseSuccessorDualTree hn D).mirror).1.IsVertex u at hu
    change u = [] ∨ (plantTree (clockwiseSuccessorDualTree hn D).mirror).1.IsLeaf u at hp; rw [ht] at hu hp
    have hm := (mem_vertices_iff _ _).2 hu
    change u ∈ ([[], [0], [0, 0], [0, 1]] : List (List ℕ)) at hm
    rcases (show u = [] ∨ u = [0] ∨ u = [0, 0] ∨ u = [0, 1] by simpa using hm) with
      rfl | rfl | rfl | rfl <;> simp_all [IsLeaf, plantTree, PlaneTree.plant, cherry, leaf]
  have hdist : clockwiseBoundaryDistortion hn D ⟨1 / 2, by norm_num⟩ ≤ 0 := by
    apply clockwiseBoundaryDistortion_le; intro k l
    by_cases he : k = l
    · subst l; simp
    have hg : (ClockwiseDissection.graph hn D).dist k l = 1 := by
      rw [SimpleGraph.dist_eq_one_iff_adj, ClockwiseDissection.graph_adj]
      fin_cases k <;> fin_cases l <;> first | contradiction | decide
    rw [hg, PlantedLeafPoint.dist_eq, dist_vertex_eq_graphDist]
    rcases ha (clockwiseVertexEquivPlantedDualLeaf hn D k) with hx | hx | hx <;>
      rcases ha (clockwiseVertexEquivPlantedDualLeaf hn D l) with hy | hy | hy
    all_goals first
      | exact (he ((clockwiseVertexEquivPlantedDualLeaf hn D).injective
          (PlantedLeafPoint.ext (Subtype.ext (hx.trans hy.symm))))).elim
      | rw [hx, hy]; norm_num [graphDist, lca]
  intro h; have hg := h.trans ((ghDist_clockwiseDissection_le_boundaryDistortion hn D
    ⟨1 / 2, by norm_num⟩).trans (div_nonpos_of_nonpos_of_nonneg hdist (by norm_num)))
  exact (mul_pos hε ((Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).trans_le
    (le_max_right (plantedDiam t) _))).not_ge hg
end BGWTest.RandomThreshold
