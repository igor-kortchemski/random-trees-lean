/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.MetricMeasure.RootedMeasuredGHSpace
public import BGW.MetricMeasure.ProkhorovIsometry

/-!
# Finite distance matrices for rooted sampled reconstruction

Distance rows give a common ambient space for finite arrays, including repeated samples.
-/

open Filter MeasureTheory Metric Set Topology

universe u

@[expose] public section

namespace BGW.MetricMeasure.RootedSampledReconstruction

/-- All rooted compact probability spaces with a single point represent the same class. -/
theorem subsingleton_class_eq (M N : RootedCompactMeasuredSpace.{u})
    (hM : Subsingleton M.space) (hN : Subsingleton N.space) :
    toRootedMeasuredGHSpace M = toRootedMeasuredGHSpace N := by
  let _ := hM
  let _ := hN
  let e : M.space ≃ᵢ N.space :=
    { toFun := fun _ ↦ N.root
      invFun := fun _ ↦ M.root
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _
      isometry_toFun := isometry_subsingleton }
  apply (RootedMeasuredGHSpace.toRootedMeasuredGHSpace_eq_iff M N).mpr
  refine ⟨e, ?_, rfl⟩
  ext s hs
  by_cases h : N.root ∈ s
  · have he : s = univ := eq_univ_iff_forall.mpr fun x ↦ Subsingleton.elim N.root x ▸ h
    rw [he, Measure.map_apply e.continuous.measurable MeasurableSet.univ]
    simp
  · have he : s = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦
      h (Subsingleton.elim x N.root ▸ hx)
    simp only [he, measure_empty]

variable {I : Type} [Fintype I]

private def row (D : I → I → ℝ) (i : I) : ULift.{u} (I → ℝ) :=
  ULift.up (D i)

private theorem dist_row_le (D E : I → I → ℝ) (i : I) :
    dist (row.{u} D i) (row.{u} E i) ≤ dist D E :=
  dist_le_pi_dist D E i

private theorem dist_row {X : Type*} [PseudoMetricSpace X] (v : I → X) (i j : I) :
    dist (row.{u} (fun a b ↦ dist (v a) (v b)) i)
      (row.{u} (fun a b ↦ dist (v a) (v b)) j) = dist (v i) (v j) := by
  change dist (fun k ↦ dist (v i) (v k)) (fun k ↦ dist (v j) (v k)) = _
  apply le_antisymm
  · rw [dist_pi_le_iff dist_nonneg]
    exact fun k ↦ abs_dist_sub_le (v i) (v j) (v k)
  · simpa only [dist_self, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using
      dist_le_pi_dist (fun k ↦ dist (v i) (v k)) (fun k ↦ dist (v j) (v k)) j

variable [MeasurableSpace I] [MeasurableSingletonClass I]

/-- Lévy–Prokhorov distance between two sampling laws realized by the finite distance rows. -/
@[no_expose]
noncomputable def matrixProkhorov (α β : ProbabilityMeasure I) (D : I → I → ℝ) : ℝ :=
  levyProkhorovDist ((α : Measure I).map (row.{0} D)) ((β : Measure I).map (row.{0} D))

/-- The finite-matrix Lévy–Prokhorov test depends continuously on the matrix. -/
theorem continuous_matrixProkhorov (α β : ProbabilityMeasure I) :
    Continuous (matrixProkhorov α β) := by
  apply LipschitzWith.continuous (K := 2)
  apply LipschitzWith.of_dist_le_mul
  intro D E
  let a := fun D : I → I → ℝ ↦ (α : Measure I).map (row.{0} D)
  let b := fun D : I → I → ℝ ↦ (β : Measure I).map (row.{0} D)
  have ha (D E : I → I → ℝ) : levyProkhorovDist (a D) (a E) ≤ dist D E :=
    levyProkhorovDist_map_le_of_dist_le (α : Measure I) (measurable_of_countable _)
      (measurable_of_countable _) dist_nonneg (dist_row_le.{0} D E)
  have hb (D E : I → I → ℝ) : levyProkhorovDist (b D) (b E) ≤ dist D E :=
    levyProkhorovDist_map_le_of_dist_le (β : Measure I) (measurable_of_countable _)
      (measurable_of_countable _) dist_nonneg (dist_row_le.{0} D E)
  have h (D E : I → I → ℝ) :
      levyProkhorovDist (a D) (b D) - levyProkhorovDist (a E) (b E) ≤ 2 * dist D E := by
    have h₁ := levyProkhorovDist_triangle (a D) (a E) (b D)
    have h₂ := levyProkhorovDist_triangle (a E) (b E) (b D)
    rw [levyProkhorovDist_comm (b E) (b D)] at h₂
    linarith only [h₁, h₂, ha D E, hb D E]
  rw [Real.dist_eq]
  change |levyProkhorovDist (a D) (b D) - levyProkhorovDist (a E) (b E)| ≤ 2 * dist D E
  apply abs_le.mpr
  refine ⟨?_, h D E⟩
  have he := h E D
  rw [dist_comm E D] at he
  linarith only [he]

omit [MeasurableSpace I] [MeasurableSingletonClass I] in
private noncomputable def finiteRowToSample {X : Type*} [MetricSpace X] (v : I → X) :
    range (row.{u} (fun i j ↦ dist (v i) (v j))) → X :=
  fun p ↦ v p.property.choose

omit [MeasurableSpace I] [MeasurableSingletonClass I] in
private theorem finiteRowToSample_row {X : Type*} [MetricSpace X] (v : I → X) (i : I) :
    finiteRowToSample v ⟨row.{u} (fun i j ↦ dist (v i) (v j)) i, mem_range_self i⟩ = v i := by
  let p : range (row.{u} (fun i j ↦ dist (v i) (v j))) := ⟨_, mem_range_self i⟩
  apply eq_of_dist_eq_zero
  change dist (v p.property.choose) (v i) = 0
  rw [← dist_row.{u} v, p.property.choose_spec, dist_self]

omit [MeasurableSpace I] [MeasurableSingletonClass I] in
private theorem isometry_finiteRowToSample {X : Type*} [MetricSpace X] (v : I → X) :
    Isometry (finiteRowToSample v :
      range (row.{u} (fun i j ↦ dist (v i) (v j))) → X) := by
  apply Isometry.of_dist_eq
  rintro ⟨p, ⟨i, rfl⟩⟩ ⟨q, ⟨j, rfl⟩⟩
  rw [finiteRowToSample_row, finiteRowToSample_row]
  exact (dist_row.{u} v i j).symm

/-- On genuine finite distance data the row test is exactly the distance of the sampled laws. -/
theorem matrixProkhorov_eq {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (α β : ProbabilityMeasure I) (v : I → X) :
    matrixProkhorov α β (fun i j ↦ dist (v i) (v j)) =
      levyProkhorovDist ((α : Measure I).map v) ((β : Measure I).map v) := by
  let D := fun i j ↦ dist (v i) (v j)
  let P := range (row.{0} D)
  let p : I → P := fun i ↦ ⟨row D i, mem_range_self i⟩
  let _ : CompactSpace P := Finite.compactSpace
  let μ := α.map p
  let ν := β.map p
  have hrow := levyProkhorovDist_map_isometry (μ : Measure P) (ν : Measure P)
    (isometry_subtype_coe (s := P))
  have hs := levyProkhorovDist_map_isometry (μ : Measure P) (ν : Measure P)
    (show Isometry (finiteRowToSample v : P → X) from isometry_finiteRowToSample v)
  dsimp only [μ, ν] at hrow hs
  simp only [ProbabilityMeasure.toMeasure_map] at hrow hs
  rw [Measure.map_map measurable_subtype_coe (measurable_of_countable _),
    Measure.map_map measurable_subtype_coe (measurable_of_countable _)] at hrow
  rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)] at hs
  have hp : finiteRowToSample v ∘ p = v :=
    funext (finiteRowToSample_row v)
  rw [hp] at hs
  exact hrow.trans hs.symm

private noncomputable def model (α : ProbabilityMeasure I) (r : I) (D : I → I → ℝ) :
    RootedCompactMeasuredSpace.{u} := by
  let p : I → range (row.{u} D) := fun i ↦ ⟨row D i, mem_range_self i⟩
  letI : Nonempty (range (row.{u} D)) := ⟨p r⟩
  letI : CompactSpace (range (row.{u} D)) := Finite.compactSpace
  exact ⟨CompactMeasuredSpace.of _ (α.map p), p r⟩

/-- The rooted class of all the rows with a fixed sampling law on the indices. -/
@[no_expose]
noncomputable def matrixClass (α : ProbabilityMeasure I) (r : I) (D : I → I → ℝ) :
    RootedMeasuredGHSpace.{u} :=
  toRootedMeasuredGHSpace (model α r D)

private theorem model_map_val (α : ProbabilityMeasure I) (r : I) (D : I → I → ℝ) :
    ((model.{u} α r D).space.law : Measure (model.{u} α r D).space).map
      (Subtype.val : range (row.{u} D) → ULift.{u} (I → ℝ)) =
        (α : Measure I).map (row D) := by
  let P := range (row.{u} D)
  let p : I → P := fun i ↦ ⟨row D i, mem_range_self i⟩
  change ((α.map p : ProbabilityMeasure P) : Measure P).map
    (Subtype.val : P → ULift.{u} (I → ℝ)) = _
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_subtype_coe
    (measurable_of_countable _)]
  rfl

/-- A fixed indexed finite model is continuous in the distance data. -/
theorem continuous_matrixClass (α : ProbabilityMeasure I) (r : I) :
    Continuous (matrixClass.{u} α r) := by
  apply LipschitzWith.continuous (K := 3)
  apply LipschitzWith.of_dist_le_mul
  intro D E
  let M := model.{u} α r D
  let N := model.{u} α r E
  have hG := rootedGHPDistance_le_of_isometries (M.space.law : Measure M.space)
    (N.space.law : Measure N.space) M.root N.root (ULift.{u} (I → ℝ))
    Subtype.val Subtype.val isometry_subtype_coe isometry_subtype_coe
  have hb : borel (ULift.{u} (I → ℝ)) = (inferInstance : MeasurableSpace _) :=
    BorelSpace.measurable_eq.symm
  rw [hb] at hG
  change dist (matrixClass.{u} α r D) (matrixClass.{u} α r E) ≤ _ at hG
  change _ ≤ dist (row.{u} D r) (row.{u} E r) +
    (levyProkhorovDist
      (((model.{u} α r D).space.law : Measure (model.{u} α r D).space).map Subtype.val)
      (((model.{u} α r E).space.law : Measure (model.{u} α r E).space).map Subtype.val) +
      hausdorffDist (range (Subtype.val : range (row.{u} D) → ULift.{u} (I → ℝ)))
        (range (Subtype.val : range (row.{u} E) → ULift.{u} (I → ℝ)))) at hG
  simp only [model_map_val, Subtype.range_coe] at hG
  have hP := levyProkhorovDist_map_le_of_dist_le (α : Measure I) (F := row.{u} D)
    (G := row.{u} E) (measurable_of_countable _) (measurable_of_countable _)
    dist_nonneg (dist_row_le.{u} D E)
  have hH : hausdorffDist (range (row.{u} D)) (range (row.{u} E)) ≤ dist D E := by
    apply hausdorffDist_le_of_mem_dist dist_nonneg
    · rintro _ ⟨i, rfl⟩
      exact ⟨_, mem_range_self i, dist_row_le.{u} D E i⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨_, mem_range_self i, by
        rw [dist_comm]
        exact dist_row_le.{u} D E i⟩
  change _ ≤ 3 * dist D E
  linarith only [hG, hP, hH, dist_row_le.{u} D E r]

/-- The rooted quotient distance to a finite sampled model is bounded by the ambient
Prokhorov and Hausdorff errors, with the finite model rooted at the distinguished sample. -/
theorem dist_matrixClass_le {X : Type u} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    (α : ProbabilityMeasure I) (r : I) (v : I → X) (ν : ProbabilityMeasure X) :
    dist (matrixClass.{u} α r (fun i j ↦ dist (v i) (v j)))
      (toRootedMeasuredGHSpace ⟨CompactMeasuredSpace.of X ν, v r⟩) ≤
        levyProkhorovDist ((α : Measure I).map v) (ν : Measure X) +
          hausdorffDist (range v) univ := by
  let D := fun i j ↦ dist (v i) (v j)
  let M := model.{u} α r D
  let f : M.space → X := finiteRowToSample v
  have hf : Isometry f := isometry_finiteRowToSample v
  have hroot : f M.root = v r := finiteRowToSample_row v r
  have hrange : range f = range v := by
    ext x
    constructor
    · rintro ⟨⟨p, ⟨i, rfl⟩⟩, rfl⟩
      exact ⟨i, (finiteRowToSample_row v i).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨⟨row D i, mem_range_self i⟩, finiteRowToSample_row v i⟩
  have hmap : (M.space.law : Measure M.space).map f = (α : Measure I).map v := by
    let p : I → M.space := fun i ↦ ⟨row D i, mem_range_self i⟩
    change ((α.map p : ProbabilityMeasure M.space) : Measure M.space).map f = _
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_map
      hf.continuous.measurable (measurable_of_countable _)]
    congr 1
    exact funext (finiteRowToSample_row v)
  have h := rootedGHPDistance_le_of_isometries (M.space.law : Measure M.space)
    (ν : Measure X) M.root (v r) X f id hf isometry_id
  have hb : borel X = ‹MeasurableSpace X› := BorelSpace.measurable_eq.symm
  rw [hb] at h
  change dist (toRootedMeasuredGHSpace M)
    (toRootedMeasuredGHSpace ⟨CompactMeasuredSpace.of X ν, v r⟩) ≤ _
  rw [RootedMeasuredGHSpace.dist_toRootedMeasuredGHSpace]
  apply h.trans
  rw [hmap, hroot, hrange]
  simp only [id_eq, dist_self, zero_add, Measure.map_id, range_id, le_refl]

end BGW.MetricMeasure.RootedSampledReconstruction
