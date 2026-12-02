/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.Dissection.Rerooting
public import Mathlib.Analysis.Real.Sqrt

/-!
# Private fixed-leaf normalizing estimate

The generic conditioning identity is stated for arbitrary Bienaymé laws. On positive leaf mass,
conditioning bounds the dissection event by the corresponding unconditioned tree event normalized
by the leaf-only normalizer.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open BGW.LocallyFinite

namespace BGW.Combinatorics.Dissection

private theorem leafOnlyPMF_event_le_div (μ : PMF ℕ) (n : ℕ)
    (hT : 0 < leafOnlyNormalizer μ n) (A : Set Tree)
    (hA : MeasurableSet A) :
    (leafOnlyPMF μ n hT).toOuterMeasure {t | t.1.toLocallyFinite ∈ A} ≤
      bienaymeLaw μ.toMeasure A / leafOnlyNormalizer μ n := by
  change (leafOnlyPMF μ n hT).toOuterMeasure
    ((fun t : LeafOnlyTree n => t.1.toLocallyFinite) ⁻¹' A) ≤ _
  rw [← PMF.toOuterMeasure_map_apply]
  rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hA]
  rw [map_leafOnlyPMF_toMeasure_eq_cond_leafOnlyEvent, cond_apply' hA,
    bienaymeLaw_leafOnlyEvent, Set.inter_comm, ENNReal.div_eq_inv_mul]
  exact mul_le_mul_right (measure_mono Set.inter_subset_left) _


private theorem leafOnlyPMF_finiteTreeEvent_le_div (μ : PMF ℕ) (n : ℕ)
    (hT : 0 < leafOnlyNormalizer μ n) (Q : BGW.PlaneTree → Prop) :
    (leafOnlyPMF μ n hT).toOuterMeasure {t | Q t.1} ≤
      bienaymeLaw μ.toMeasure
        (BGW.StableTrees.LeafConditioning.finiteTreeEvent Q) / leafOnlyNormalizer μ n := by
  apply le_trans _ (leafOnlyPMF_event_le_div μ n hT _
    (BGW.StableTrees.LeafConditioning.measurableSet_finiteTreeEvent Q))
  apply (leafOnlyPMF μ n hT).toOuterMeasure.mono
  intro t ht
  exact (BGW.StableTrees.LeafConditioning.toLocallyFinite_mem_finiteTreeEvent_iff Q t.1).2 ht

private theorem dissection_rootExists_cond_le_of_normalizer_pos (μ : PMF ℕ) (c : ℝ)
    {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 2 ≤ n)
    (h : 0 < clockwiseDissectionNormalizer μ n) (hT : 0 < leafOnlyNormalizer μ n)
    (hN : 2 / ε ≤ Real.sqrt (n + 1)) :
    (clockwiseDissectionPMF μ n h).toOuterMeasure {D |
      ∃ l : PlantedLeafPoint (plantTree (clockwiseSuccessorDualTree hn D).mirror),
        ε * max (Metric.diam (Set.univ : Set (plantTree (clockwiseSuccessorDualTree hn D).mirror).1.Vertex))
          (Real.sqrt (n + 1)) ≤ |((((ClockwiseDissection.graph hn D).dist 0
              ((clockwiseVertexEquivPlantedDualLeaf hn D).symm l) : ℕ) : ℝ) -
            c * ((BGW.PlaneTree.graphDist [] l.1.1 : ℕ) : ℝ))|} ≤
      (bienaymeLaw μ.toMeasure
        (BGW.StableTrees.LeafConditioning.finiteTreeEvent fun t =>
          ∃ u : (plantTree t).1.Vertex,
            (ε / 2) * max (Metric.diam (Set.univ : Set (plantTree t).1.Vertex))
              (Real.sqrt (n + 1)) ≤ |(explorationHeight (plantTree t).1 u.1 : ℝ) -
                c * (u.1.length : ℝ)|)) / leafOnlyNormalizer μ n := by
  classical
  let t (D : ClockwiseDissection (n + 1)) := plantTree (clockwiseSuccessorDualTree hn D).mirror
  let Q : BGW.PlaneTree → Prop := fun s => ∃ u : (plantTree s).1.Vertex,
    (ε / 2) * max (Metric.diam (Set.univ : Set (plantTree s).1.Vertex))
      (Real.sqrt (n + 1)) ≤ |(explorationHeight (plantTree s).1 u.1 : ℝ) -
        c * (u.1.length : ℝ)|
  let E : Set (ClockwiseDissection (n + 1)) := {D | D ∈ {D |
    ∃ l : PlantedLeafPoint (t D),
      ε * max (Metric.diam (Set.univ : Set (t D).1.Vertex)) (Real.sqrt (n + 1)) ≤
        |((((ClockwiseDissection.graph hn D).dist 0 ((clockwiseVertexEquivPlantedDualLeaf hn D).symm l) : ℕ) : ℝ) -
          c * ((BGW.PlaneTree.graphDist [] l.1.1 : ℕ) : ℝ))|}}
  let E₀ : Set (LeafOnlyTree n) := {s | Q s.1}
  have hsub : E ⊆ (fun D => clockwiseDissectionEquivLeafOnlyTree hn D) ⁻¹' E₀ := by
    intro D hD
    obtain ⟨l, hl⟩ := hD
    change Q (clockwiseMirroredDualLeafTree hn D).1
    refine ⟨l.1, ?_⟩
    have hH := abs_clockwiseGraph_dist_zero_sub_explorationHeight_le_one hn D
      ((clockwiseVertexEquivPlantedDualLeaf hn D).symm l)
    have hH' : |((((ClockwiseDissection.graph hn D).dist 0
          ((clockwiseVertexEquivPlantedDualLeaf hn D).symm l) : ℕ) : ℝ) -
          (explorationHeight (t D).1 l.1.1 : ℝ))| ≤ 1 := by
      simpa only [← clockwiseVertexEquivPlantedDualLeaf_apply hn D ((clockwiseVertexEquivPlantedDualLeaf hn D).symm l),
        Equiv.apply_symm_apply] using hH
    have htri : |((((ClockwiseDissection.graph hn D).dist 0
          ((clockwiseVertexEquivPlantedDualLeaf hn D).symm l) : ℕ) : ℝ) -
          c * ((BGW.PlaneTree.graphDist [] l.1.1 : ℕ) : ℝ))| ≤
        1 + |(explorationHeight (t D).1 l.1.1 : ℝ) - c * (l.1.1.length : ℝ)| := by
      rw [BGW.PlaneTree.graphDist_root]
      calc
        _ = |(((((ClockwiseDissection.graph hn D).dist 0
              ((clockwiseVertexEquivPlantedDualLeaf hn D).symm l) : ℕ) : ℝ) -
              (explorationHeight (t D).1 l.1.1 : ℝ)) +
            ((explorationHeight (t D).1 l.1.1 : ℝ) - c * (l.1.1.length : ℝ)))| := by
          congr 1
          ring
        _ ≤ |((((ClockwiseDissection.graph hn D).dist 0
              ((clockwiseVertexEquivPlantedDualLeaf hn D).symm l) : ℕ) : ℝ) -
              (explorationHeight (t D).1 l.1.1 : ℝ))| +
            |(explorationHeight (t D).1 l.1.1 : ℝ) - c * (l.1.1.length : ℝ)| :=
          abs_add_le _ _
        _ ≤ _ := add_le_add_left hH' _
    have htwo : (2 : ℝ) ≤ Real.sqrt (n + 1) * ε := (div_le_iff₀ hε).1 hN
    have hmax : Real.sqrt (n + 1) ≤
        max (Metric.diam (Set.univ : Set (t D).1.Vertex)) (Real.sqrt (n + 1)) :=
      le_max_right _ _
    have hhalf : 1 ≤ (ε / 2) *
        max (Metric.diam (Set.univ : Set (t D).1.Vertex)) (Real.sqrt (n + 1)) := by
      have hs : 0 ≤ (ε / 2) := by positivity
      have hm := mul_le_mul_of_nonneg_left hmax hs
      nlinarith
    rw [BGW.PlaneTree.graphDist_root] at hl
    change ε * max (Metric.diam (Set.univ : Set (t D).1.Vertex))
      (Real.sqrt (n + 1)) ≤ |((((ClockwiseDissection.graph hn D).dist 0
        ((clockwiseVertexEquivPlantedDualLeaf hn D).symm l) : ℕ) : ℝ) - c * (l.1.1.length : ℝ))| at hl
    rw [BGW.PlaneTree.graphDist_root] at htri
    change (ε / 2) * max (Metric.diam (Set.univ : Set (t D).1.Vertex))
      (Real.sqrt (n + 1)) ≤ |(explorationHeight (t D).1 l.1.1 : ℝ) -
        c * (l.1.1.length : ℝ)|
    linarith
  calc
    (clockwiseDissectionPMF μ n h).toOuterMeasure {D |
      ∃ l : PlantedLeafPoint (plantTree (clockwiseSuccessorDualTree hn D).mirror),
        ε * max (Metric.diam (Set.univ : Set (plantTree (clockwiseSuccessorDualTree hn D).mirror).1.Vertex))
          (Real.sqrt (n + 1)) ≤ |((((ClockwiseDissection.graph hn D).dist 0
              ((clockwiseVertexEquivPlantedDualLeaf hn D).symm l) : ℕ) : ℝ) -
            c * ((BGW.PlaneTree.graphDist [] l.1.1 : ℕ) : ℝ))|} =
          (clockwiseDissectionPMF μ n h).toOuterMeasure E := rfl
    _ ≤ ((clockwiseDissectionPMF μ n h).map (clockwiseDissectionEquivLeafOnlyTree hn)).toOuterMeasure E₀ := by
      rw [PMF.toOuterMeasure_map_apply]
      exact (clockwiseDissectionPMF μ n h).toOuterMeasure.mono hsub
    _ = (leafOnlyPMF μ n hT).toOuterMeasure E₀ := by
      rw [map_clockwiseDissectionPMF_clockwiseDissectionEquivLeafOnlyTree μ hn hT]
    _ ≤ _ := leafOnlyPMF_finiteTreeEvent_le_div μ n hT Q

end BGW.Combinatorics.Dissection
