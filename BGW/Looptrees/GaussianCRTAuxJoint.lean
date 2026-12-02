/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Looptrees.GaussianIdentification
import BGW.StableTrees.ExactContourJoint
import BGW.MetricMeasure.WeakPerturbation

/-!
# Joint law from uniform loop-height approximation

A uniform path error in probability transfers the exact contour/height law to the joint
contour, height, and loop-height observation of the same tree.
-/

open BGW.PlaneTree BGW.StableTrees
open BGW.StableTrees.DiscreteForest BGW.StableTrees.ExactContour BGW.StableTrees.TailPair
open Filter MeasureTheory ProbabilityTheory Topology
open scoped NNReal Topology

namespace BGW.Looptrees

attribute [local instance] BGW.Probability.planeTreeMeasurableSpace

private theorem tendsto_contourHeightLoopHeight_of_uniformError
    {μ : PMF ℕ} {B : ℕ → ℝ} (h : StableDomain μ 2 B)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, Admissible μ (q k)) (a : ℝ)
    (herr : ∀ ε > 0, Tendsto (fun k =>
      (exactTreeLaw μ (q k) : Measure BGW.LocallyFinite.Tree).real
        {τ | ε < dist (loopHeightPath B (q k) (finiteTreeOrLeaf τ))
          (a • treeHeightPath B (q k) 1 τ)}) atTop (𝓝 0)) :
    Tendsto (fun k => (exactTreeLaw μ (q k)).map (fun τ =>
      (treeContourPath B (q k) 1 τ, treeHeightPath B (q k) 1 τ,
        loopHeightPath B (q k) (finiteTreeOrLeaf τ)))) atTop
      (𝓝 ((excLaw 2).map (fun p => (p.2, p.2, a • p.2)))) := by
  let CPath := C(Set.Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ), ℝ)
  let P k := exactTreeLaw μ (q k)
  let G : CPath × CPath → CPath × CPath × CPath := fun p => (p.2, p.1, a • p.1)
  have hG : Continuous G := by
    exact continuous_snd.prodMk (continuous_fst.prodMk (continuous_fst.const_smul a))
  let F k τ : CPath × CPath × CPath :=
    (treeContourPath B (q k) 1 τ, treeHeightPath B (q k) 1 τ,
      loopHeightPath B (q k) (finiteTreeOrLeaf τ))
  let F' k τ := G (heightContourPath B (q k) τ)
  have hF k : Measurable (F k) := (measurable_treeContourPath B (q k) 1).prodMk
    ((measurable_treeHeightPath B (q k) 1).prodMk
      ((measurable_from_top : Measurable (loopHeightPath B (q k))).comp
        measurable_finiteTreeOrLeaf))
  have hF' k : Measurable (F' k) := hG.measurable.comp (measurable_heightContourPath B (q k))
  have hseq k : (exactHeightContourLaw μ B (q k) (hq k)).map G = (P k).map (F' k) := by
    apply Subtype.ext
    change (Measure.map (heightContourPath B (q k)) (P k).toMeasure).map G =
      (P k).toMeasure.map (F' k)
    exact Measure.map_map hG.measurable (measurable_heightContourPath B (q k))
  have hlim : (((excLaw 2).map (fun p => (p.2, p.2))).map G) =
      (excLaw 2).map (fun p => (p.2, p.2, a • p.2)) := by
    apply Subtype.ext
    change (Measure.map (fun p => (p.2, p.2)) (excLaw 2).toMeasure).map G =
      (excLaw 2).toMeasure.map (fun p => (p.2, p.2, a • p.2))
    exact Measure.map_map hG.measurable (measurable_snd.prodMk measurable_snd)
  have hconv := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (tendsto_exactHeightContourLaw h hqtop hq) hG
  rw [hlim] at hconv
  have hclose : ∀ ε > 0, Tendsto (fun k =>
      (P k : Measure BGW.LocallyFinite.Tree).real {τ | ε < dist (F k τ) (F' k τ)})
      atTop (𝓝 0) := by
    intro ε hε
    convert herr ε hε using 1
    funext k
    congr 1
    ext τ
    change (ε < dist
      (treeContourPath B (q k) 1 τ, treeHeightPath B (q k) 1 τ,
        loopHeightPath B (q k) (finiteTreeOrLeaf τ))
      (treeContourPath B (q k) 1 τ, treeHeightPath B (q k) 1 τ,
        a • treeHeightPath B (q k) 1 τ)) ↔ _
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg,
      Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    rfl
  simp only [hseq] at hconv
  exact BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability P hF hF' hclose hconv

end BGW.Looptrees
