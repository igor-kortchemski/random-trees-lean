/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.Dissection.Rerooting

/-!
# Private root-to-pair first-moment transfer

A uniform ordered pair is transferred through the joint/root law equality. The threshold is
represented by an arbitrary function invariant under fixed-leaf rerooting, so the rerooted tree
coordinate preserves the bad event.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
open BGW.LocallyFinite

namespace BGW.Combinatorics.Dissection

private theorem outerMeasure_le_one {α : Type} (p : PMF α) (E : Set α) :
    p.toOuterMeasure E ≤ 1 := by
  have h := (PMF.toOuterMeasure_apply_eq_one_iff p Set.univ).2 (Set.subset_univ _)
  rw [← h]
  exact p.toOuterMeasure.mono (Set.subset_univ _)

private def randomTripleBad {n : ℕ} (c : ℝ) (d : LeafOnlyTree n → ℝ)
    (x : LeafDistanceTreeTriple n) : Prop :=
  d x.2.2 ≤ |(x.1 : ℝ) - c * (x.2.1 : ℝ)|

private def randomRootBad {n : ℕ} (hn : 2 ≤ n) (c : ℝ) (d : LeafOnlyTree n → ℝ)
    (D : ClockwiseDissection (n + 1))
    (l : PlantedLeafPoint (plantTree (clockwiseSuccessorDualTree hn D).mirror)) : Prop :=
  d (clockwiseMirroredDualLeafTree hn D) ≤
    |((((ClockwiseDissection.graph hn D).dist 0 ((clockwiseVertexEquivPlantedDualLeaf hn D).symm l) : ℕ) : ℝ) -
      c * ((BGW.PlaneTree.graphDist [] l.1.1 : ℕ) : ℝ))|

private theorem jointRandomBad_le_root {μ : PMF ℕ} {n : ℕ} (hn : 2 ≤ n)
    (h : 0 < clockwiseDissectionNormalizer μ n) (c : ℝ) (d : LeafOnlyTree n → ℝ) :
    (rerootedJointTripleLaw μ hn h).toOuterMeasure {x | randomTripleBad c d x} ≤
      (clockwiseDissectionPMF μ n h).toOuterMeasure {D |
        ∃ l, randomRootBad hn c d D l} := by
  classical
  rw [rerootedJointTripleLaw_eq_rootLeafTripleLaw, rootLeafTripleLaw, PMF.toOuterMeasure_bind_apply,
    PMF.toOuterMeasure_apply]
  apply ENNReal.tsum_le_tsum
  intro D
  rw [PMF.toOuterMeasure_map_apply]
  by_cases hD : ∃ l, randomRootBad hn c d D l
  · rw [Set.indicator_of_mem (show D ∈ {D | ∃ l, randomRootBad hn c d D l} from hD)]
    exact mul_le_of_le_one_right' (outerMeasure_le_one _ _)
  · rw [Set.indicator_of_notMem (show D ∉ {D | ∃ l, randomRootBad hn c d D l} from hD)]
    have he : (fun l => ((ClockwiseDissection.graph hn D).dist 0
          ((clockwiseVertexEquivPlantedDualLeaf hn D).symm l), BGW.PlaneTree.graphDist [] l.1.1,
          clockwiseMirroredDualLeafTree hn D)) ⁻¹' {x | randomTripleBad c d x} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro l hl
      exact hD ⟨l, hl⟩
    rw [he]
    simp

private theorem uniformPair_union_le {n : ℕ} [NeZero n] {α : Type} [Fintype α]
    (B : α × α → Prop) [DecidablePred B]
    [Decidable (∃ p, B p)] :
    (if ∃ p : α × α, B p then (1 : ℝ≥0∞) else 0) ≤
      ((n : ℝ≥0∞) ^ 2) * ∑' p : α × α,
        (((n : ℝ≥0∞))⁻¹ * ((n : ℝ≥0∞))⁻¹) * (if B p then 1 else 0) := by
  classical
  by_cases hB : ∃ p, B p
  · obtain ⟨p, hp⟩ := hB
    rw [ite_eq_left ⟨p, hp⟩, tsum_fintype]
    have hle : ((n : ℝ≥0∞))⁻¹ * ((n : ℝ≥0∞))⁻¹ ≤
        ∑ q : α × α, (((n : ℝ≥0∞))⁻¹ * ((n : ℝ≥0∞))⁻¹) *
          (if B q then 1 else 0) := by
      have hs := Finset.single_le_sum (f := fun q : α × α =>
        (((n : ℝ≥0∞))⁻¹ * ((n : ℝ≥0∞))⁻¹) * (if B q then 1 else 0))
        (fun _ _ => bot_le) (Finset.mem_univ p)
      simpa [hp] using hs
    apply le_trans _ (mul_le_mul_right hle _)
    have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (NeZero.ne n)
    have hnt : (n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top n
    calc
      (1 : ℝ≥0∞) = ((n : ℝ≥0∞) ^ 2) *
        (((n : ℝ≥0∞))⁻¹ * ((n : ℝ≥0∞))⁻¹) := by
        rw [pow_two]
        symm
        calc
          (n : ℝ≥0∞) * n * ((n : ℝ≥0∞)⁻¹ * (n : ℝ≥0∞)⁻¹) =
              ((n : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹) *
                ((n : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹) := by
            ac_rfl
          _ = 1 := by rw [ENNReal.mul_inv_cancel hn0 hnt, one_mul]
      _ ≤ _ := le_rfl
  · rw [ite_eq_right hB]
    exact bot_le

private theorem allPairs_le_sq_root_core {μ : PMF ℕ} {n : ℕ} (hn : 2 ≤ n)
    (h : 0 < clockwiseDissectionNormalizer μ n) (c : ℝ) (d : LeafOnlyTree n → ℝ)
    (hd : ∀ (t : LeafOnlyTree n) (l : PlantedLeafPoint (plantTree t.1)),
      d (leafOnlyReroot t l) = d t) :
    (clockwiseDissectionPMF μ n h).toOuterMeasure {D |
      ∃ u v : Fin (n + 1),
        d (clockwiseMirroredDualLeafTree hn D) ≤ |((((ClockwiseDissection.graph hn D).dist u v : ℕ) : ℝ) -
          c * ((BGW.PlaneTree.graphDist ((clockwiseVertexEquivPlantedDualLeaf hn D) u).1.1
            ((clockwiseVertexEquivPlantedDualLeaf hn D) v).1.1 : ℕ) : ℝ))|} ≤
      (((n + 1 : ℕ) : ℝ≥0∞) ^ 2) *
        (rerootedJointTripleLaw μ hn h).toOuterMeasure {x | randomTripleBad c d x} := by
  classical
  let E : Set (ClockwiseDissection (n + 1)) := {D |
    ∃ u v : Fin (n + 1),
      d (clockwiseMirroredDualLeafTree hn D) ≤ |((((ClockwiseDissection.graph hn D).dist u v : ℕ) : ℝ) -
        c * ((BGW.PlaneTree.graphDist ((clockwiseVertexEquivPlantedDualLeaf hn D) u).1.1
          ((clockwiseVertexEquivPlantedDualLeaf hn D) v).1.1 : ℕ) : ℝ))|}
  change (clockwiseDissectionPMF μ n h).toOuterMeasure E ≤ _
  rw [PMF.toOuterMeasure_apply, rerootedJointTripleLaw, PMF.toOuterMeasure_bind_apply]
  calc
    _ ≤ ∑' D : ClockwiseDissection (n + 1), (clockwiseDissectionPMF μ n h) D *
        ((((n + 1 : ℕ) : ℝ≥0∞) ^ 2) *
          (((independentPlantedLeafPairPMF (plantTree (clockwiseSuccessorDualTree hn D).mirror)).map fun p =>
            ((ClockwiseDissection.graph hn D).dist ((clockwiseVertexEquivPlantedDualLeaf hn D).symm p.1)
              ((clockwiseVertexEquivPlantedDualLeaf hn D).symm p.2),
              BGW.PlaneTree.graphDist p.1.1.1 p.2.1.1,
              leafOnlyReroot (clockwiseMirroredDualLeafTree hn D) p.1)).toOuterMeasure
            {x | randomTripleBad c d x})) := by
      apply ENNReal.tsum_le_tsum
      intro D
      by_cases hD : D ∈ E
      · rw [Set.indicator_of_mem hD, ← mul_assoc]
        conv_lhs => rw [← mul_one ((clockwiseDissectionPMF μ n h) D)]
        rw [mul_assoc]
        apply mul_le_mul_right
        rw [PMF.toOuterMeasure_map_apply]
        let e := clockwiseVertexEquivPlantedDualLeaf hn D
        let B : (PlantedLeafPoint (plantTree (clockwiseSuccessorDualTree hn D).mirror) ×
          PlantedLeafPoint (plantTree (clockwiseSuccessorDualTree hn D).mirror)) → Prop := fun p =>
            d (clockwiseMirroredDualLeafTree hn D) ≤
          |((((ClockwiseDissection.graph hn D).dist (e.symm p.1) (e.symm p.2) : ℕ) : ℝ) -
            c * ((BGW.PlaneTree.graphDist p.1.1.1 p.2.1.1 : ℕ) : ℝ))|
        have hset : (fun p : PlantedLeafPoint (plantTree (clockwiseSuccessorDualTree hn D).mirror) ×
            PlantedLeafPoint (plantTree (clockwiseSuccessorDualTree hn D).mirror) =>
            ((ClockwiseDissection.graph hn D).dist (e.symm p.1) (e.symm p.2),
              BGW.PlaneTree.graphDist p.1.1.1 p.2.1.1,
              leafOnlyReroot (clockwiseMirroredDualLeafTree hn D) p.1)) ⁻¹'
              {x | randomTripleBad c d x} = {p | B p} := by
          ext p
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, randomTripleBad, B]
          simp only [hd (clockwiseMirroredDualLeafTree hn D) p.1]
        rw [hset]
        have hEB : (∃ u v : Fin (n + 1),
            d (clockwiseMirroredDualLeafTree hn D) ≤ |((((ClockwiseDissection.graph hn D).dist u v : ℕ) : ℝ) -
              c * ((BGW.PlaneTree.graphDist (e u).1.1
                (e v).1.1 : ℕ) : ℝ))|) ↔
        ∃ p : PlantedLeafPoint (plantTree (clockwiseSuccessorDualTree hn D).mirror) ×
          PlantedLeafPoint (plantTree (clockwiseSuccessorDualTree hn D).mirror), B p := by
          constructor
          · rintro ⟨u, v, huv⟩
            exact ⟨(e u, e v), by simpa only [B, Equiv.symm_apply_apply] using huv⟩
          · rintro ⟨⟨l₁, l₂⟩, hl⟩
            exact ⟨e.symm l₁, e.symm l₂, by simpa only [B, Equiv.apply_symm_apply] using hl⟩
        have hex : ∃ p : PlantedLeafPoint (plantTree (clockwiseSuccessorDualTree hn D).mirror) ×
          PlantedLeafPoint (plantTree (clockwiseSuccessorDualTree hn D).mirror), B p := hEB.mp hD
        have hu := uniformPair_union_le (n := n + 1) B
        rw [ite_eq_left hex] at hu
        simpa only [PMF.toOuterMeasure_apply, uniformPlantedLeafPMF_apply,
          card_plantedLeafPoint_clockwiseMirroredDual, independentPlantedLeafPairPMF_apply, tsum_fintype,
          Set.mem_ofPred_eq, Set.indicator_apply, mul_ite, mul_zero, mul_one] using hu
      · rw [Set.indicator_of_notMem hD]
        exact bot_le
    _ = _ := by
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro D
      ac_rfl


end BGW.Combinatorics.Dissection
