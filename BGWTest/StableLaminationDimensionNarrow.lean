/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.RecordRangeDimension
public import BGW.Laminations.StableDimension

/-!
# Narrow checks for stable-lamination dimensions

Deterministic degeneracy checks accompanying the stochastic dimension statements.
-/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology BGW.Laminations
open BGW.Skorokhod

namespace BGWTest.StableLaminationDimensionNarrow

open BGW.StableTrees BGW.Laminations

/-- Zero horizon on the zero càdlàg path gives the singleton closed range. -/
private theorem subordinatorRange_zero_zero :
    subordinatorRange BGW.Skorokhod.DLoc.zero 0 = {0} := by
  simp [subordinatorRange, BGW.Skorokhod.DLoc.zero]

/-- The compact coded by the empty relation has no nondegenerate-chord endpoint time. -/
private example : laminationEndpointTimes (codedCompactsOfRelation ∅) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro u ⟨v, huv, hchord⟩
  have hs : (codedCompactsOfRelation (∅ : Set (unitInterval × unitInterval)) :
      Set ClosedDisk) = {boundaryPoint 0} := by
    simp [codedCompactsOfRelation, codedSet, chord]
    have he : {z : ClosedDisk | (z : ℂ) = (boundaryPoint 0 : ℂ)} =
        {boundaryPoint 0} := by
      ext z
      change (z : ℂ) = (boundaryPoint 0 : ℂ) ↔ z = boundaryPoint 0
      exact Subtype.ext_iff.symm
    rw [he, closure_singleton]
  have hu : boundaryPoint u ∈ chord u v := by
    exact left_mem_segment ℝ _ _
  have hv : boundaryPoint v ∈ chord u v := by
    exact right_mem_segment ℝ _ _
  have hu' := hchord hu
  have hv' := hchord hv
  rw [hs, Set.mem_singleton_iff] at hu' hv'
  exact huv (hu'.trans hv'.symm)

/-- The actual index-`1/2` passage-time law gives dimension `1/2` and a finite covering
coefficient at exponent `3/4`. -/
private theorem subordinator_range_at_one_half :
    (∀ᵐ f : DLoc ∂(passageSubordinatorLaw (2 : ℝ) : Measure DLoc),
        ∀ t : ℝ≥0, 0 < t →
          dimH (subordinatorRange f t) = ENNReal.ofReal (1 / 2)) ∧
      ∀ᵐ f : DLoc ∂(passageSubordinatorLaw (2 : ℝ) : Measure DLoc),
        ∀ t : ℝ≥0, 0 < t →
          ∃ c : ℝ≥0∞, c ≠ ∞ ∧
            Metric.HasCoveringExponent (subordinatorRange f t) c (3 / 4) := by
  have hθ : (1 : ℝ) < 2 ∧ (2 : ℝ) ≤ 2 := by norm_num
  have hP := (isStableSubordinatorLaw_passage hθ).1
  have hρ : (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 := by norm_num
  refine ⟨ae_stableSubordinatorRange_dimH hρ _ hP, ?_⟩
  filter_upwards [ae_stableSubordinatorRange_coveringExponent hρ _ hP] with f hf t ht
  exact hf t ht _ (by norm_num)

/-- A nonpositive jump gives a singleton face boundary, hence dimension zero; this is the hand
check preventing an erroneous all-times interpretation of “every face”. -/
private theorem nonjump_face_dimension (Z : D 1 ℝ) {u : unitInterval}
    (hu : Z u - Function.leftLim Z u ≤ 0) :
    dimH (boundaryPoint '' faceBoundary Z u) = 0 := by
  rw [faceBoundary_eq_singleton Z hu]
  simp

/-- At `θ = 2`, both record dimensions equal `1/2`. -/
private theorem record_dimensions_at_two :
    (∀ᵐ f : DLoc ∂(stableLocalLaw 2 : Measure DLoc), ∀ t : ℝ≥0, 0 < t →
        dimH (stableSupRecordSet f t) = ENNReal.ofReal (1 / 2)) ∧
      ∀ᵐ f : DLoc ∂(stableLocalLaw 2 : Measure DLoc), ∀ t : ℝ≥0, 0 < t →
        dimH (stableInfRecordSet f t) = ENNReal.ofReal (1 / 2) := by
  have hθ : (1 : ℝ) < 2 ∧ (2 : ℝ) ≤ 2 := by norm_num
  have hidx : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  exact ⟨by simpa only [hidx] using ae_stableSupRecordRange_dimH hθ,
    ae_stableInfRecordRange_dimH hθ⟩

/-- At `θ = 2`, both record ranges have finite covering coefficients at exponent `3/4`. -/
private theorem record_covering_at_two :
    (∀ᵐ f : DLoc ∂(stableLocalLaw 2 : Measure DLoc), ∀ t : ℝ≥0, 0 < t →
        ∃ c : ℝ≥0∞, c ≠ ∞ ∧
          Metric.HasCoveringExponent (stableSupRecordSet f t) c (3 / 4)) ∧
      ∀ᵐ f : DLoc ∂(stableLocalLaw 2 : Measure DLoc), ∀ t : ℝ≥0, 0 < t →
        ∃ c : ℝ≥0∞, c ≠ ∞ ∧
          Metric.HasCoveringExponent (stableInfRecordSet f t) c (3 / 4) := by
  have hθ : (1 : ℝ) < 2 ∧ (2 : ℝ) ≤ 2 := by norm_num
  constructor
  · filter_upwards [ae_stableSupRecordRange_coveringExponent hθ] with f hf t ht
    exact hf t ht _ (by norm_num)
  · filter_upwards [ae_stableInfRecordRange_coveringExponent hθ] with f hf t ht
    exact hf t ht _ (by norm_num)

private theorem ae_pos_jump_at_three_halves :
    ∀ᵐ Z : D 1 ℝ ∂(levyExcLaw (3 / 2 : ℝ) : Measure (D 1 ℝ)),
      ∃ u : unitInterval, 0 < Z u - Function.leftLim Z u := by
  have hθ₁ : (1 : ℝ) < 3 / 2 := by norm_num
  have hθ₂ : (3 / 2 : ℝ) < 2 := by norm_num
  filter_upwards [ae_denseJumpTimes_levyExcLaw ⟨hθ₁, hθ₂⟩,
    ae_leftLim_le_levyExcLaw ⟨hθ₁, hθ₂.le⟩] with Z hdense hnonneg
  have hne : (Set.Ioo (0 : unitInterval) 1).Nonempty := by
    refine ⟨⟨1 / 2, by constructor <;> norm_num⟩, ⟨?_, ?_⟩⟩
    · change (0 : ℝ) < 1 / 2
      norm_num
    · change (1 / 2 : ℝ) < 1
      norm_num
  obtain ⟨u, hu, _⟩ := hdense.exists_mem_open isOpen_Ioo hne
  refine ⟨u, sub_pos.mpr ((hnonneg u).lt_of_ne ?_)⟩
  intro heq
  apply hu
  simp [pathJump, heq]

/-- At `θ = 3/2`, coded and geometric face boundaries simultaneously have dimension `2/3`, and
a positive jump exists, on one almost-sure event. -/
private theorem face_dimensions_at_three_halves :
    ∀ᵐ Z : D 1 ℝ ∂(levyExcLaw (3 / 2 : ℝ) : Measure (D 1 ℝ)),
      (∀ u : unitInterval, 0 < Z u - Function.leftLim Z u →
          dimH (boundaryPoint '' faceBoundary Z u) = ENNReal.ofReal (2 / 3)) ∧
        (∀ z : ClosedDisk, z ∈ ((cadlagCompacts Z : Set ClosedDisk)ᶜ) →
          dimH (stableFaceCircle Z z) = ENNReal.ofReal (2 / 3)) ∧
        ∃ u : unitInterval, 0 < Z u - Function.leftLim Z u := by
  have hθ : (1 : ℝ) < 3 / 2 ∧ (3 / 2 : ℝ) < 2 := by norm_num
  have h : (1 : ℝ) / (3 / 2) = 2 / 3 := by norm_num
  filter_upwards [ae_stableFaceBoundary_dimH hθ, ae_stableFaceCircle_dimH hθ,
    ae_pos_jump_at_three_halves] with Z hB hC hJ
  exact ⟨by simpa only [h] using hB, by simpa only [h] using hC, hJ⟩

/-- At `θ = 2`, the endpoint and total-lamination dimensions are respectively `1/2` and `3/2`. -/
private theorem lamination_dimensions_at_two :
    (∀ᵐ L : NonemptyCompacts ClosedDisk ∂(stableLaminationLaw 2 :
        Measure (NonemptyCompacts ClosedDisk)),
        dimH (boundaryPoint '' laminationEndpointTimes L) = ENNReal.ofReal (1 / 2)) ∧
      ∀ᵐ L : NonemptyCompacts ClosedDisk ∂(stableLaminationLaw 2 :
        Measure (NonemptyCompacts ClosedDisk)),
        dimH (L : Set ClosedDisk) = ENNReal.ofReal (3 / 2) := by
  have hθ : (1 : ℝ) < 2 ∧ (2 : ℝ) ≤ 2 := by norm_num
  exact ⟨by simpa only [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] using
      ae_stableLaminationEndpoints_dimH hθ,
    by simpa only [show (2 - 1 / 2 : ℝ) = 3 / 2 by norm_num] using ae_stableLamination_dimH hθ⟩

end BGWTest.StableLaminationDimensionNarrow
