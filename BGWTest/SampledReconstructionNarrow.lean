/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.MetricMeasure.SampledReconstruction

/-!
# Narrow consumer for sampled reconstruction

Checks the endpoint-Dirac obstruction, support laws and isometries, and full-support recovery for
two uniform unit intervals. The Dirac computation deliberately omits second countability.
-/

open MeasureTheory
open scoped Topology

universe u

namespace BGW.MetricMeasure

private noncomputable def intervalDirac : ProbabilityMeasure unitInterval :=
  ⟨Measure.dirac 0, inferInstance⟩

private noncomputable def singletonDirac : ProbabilityMeasure PUnit :=
  ⟨Measure.dirac PUnit.unit, inferInstance⟩

private noncomputable def endpointSpace : CompactMeasuredSpace :=
  CompactMeasuredSpace.of unitInterval intervalDirac

private noncomputable def singletonSpace : CompactMeasuredSpace :=
  CompactMeasuredSpace.of PUnit singletonDirac

private theorem iidDistanceLawOn_dirac {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (x : X) (k : ℕ) :
    iidDistanceLawOn (⟨Measure.dirac x, inferInstance⟩ : ProbabilityMeasure X) k =
      (⟨Measure.dirac (fun _ _ ↦ 0), inferInstance⟩ :
        ProbabilityMeasure (Fin k → Fin k → ℝ)) := by
  apply ProbabilityMeasure.toMeasure_injective
  change (Measure.pi (fun _ : Fin k ↦ Measure.dirac x)).map (distanceMatrix k) = _
  have hpi : Measure.pi (fun _ : Fin k ↦ Measure.dirac x) =
      Measure.dirac (fun _ ↦ x) := by
    apply Measure.pi_eq
    intro s hs
    symm
    by_cases h : ∀ i, x ∈ s i
    · have hx : (fun _ ↦ x) ∈ Set.pi Set.univ s := fun i _ ↦ h i
      rw [Measure.dirac_apply_of_mem hx]
      exact Finset.prod_eq_one fun i _ ↦ Measure.dirac_apply_of_mem (h i)
    · push Not at h
      obtain ⟨i, hi⟩ := h
      have hnot : (fun _ ↦ x) ∉ Set.pi Set.univ s := by
        intro hx
        exact hi (hx i (Set.mem_univ i))
      rw [Measure.dirac_apply, Set.indicator_of_notMem hnot]
      have hzi : Measure.dirac x (s i) = 0 := by
        rw [Measure.dirac_apply, Set.indicator_of_notMem hi]
      exact Finset.prod_eq_zero (Finset.mem_univ i) hzi
  rw [hpi, Measure.map_dirac]
  congr 1
  funext i j
  exact dist_self x

private theorem endpoint_singleton_laws (k : ℕ) :
    iidDistanceLaw endpointSpace k = iidDistanceLaw singletonSpace k := by
  change iidDistanceLawOn intervalDirac k = iidDistanceLawOn singletonDirac k
  rw [intervalDirac, singletonDirac, iidDistanceLawOn_dirac, iidDistanceLawOn_dirac]

-- First test: the same zero matrix laws, support reconstruction, no whole-carrier converse.
private theorem endpoint_singleton_support_isometry :
    CompactMeasuredSpace.MeasuredIsometry (sampledReconstructSupport endpointSpace)
      (sampledReconstructSupport singletonSpace) := by
  exact measuredIsometry_support_of_iidDistanceLaw_eq endpoint_singleton_laws

private theorem endpoint_singleton_not_isometry :
    ¬ CompactMeasuredSpace.MeasuredIsometry endpointSpace singletonSpace := by
  rintro ⟨e, -⟩
  change (unitInterval ≃ᵢ PUnit) at e
  have hdist := e.isometry.dist_eq (0 : unitInterval) 1
  have heq : e 0 = e 1 := Subsingleton.elim _ _
  rw [heq, dist_self] at hdist
  norm_num [Real.dist_eq] at hdist

private theorem endpoint_not_fullSupport :
    ¬ (endpointSpace.law : Measure endpointSpace).IsOpenPosMeasure := by
  intro h
  let U : Set unitInterval := {x | (1 / 2 : ℝ) < (x : ℝ)}
  have hopen : IsOpen U := isOpen_lt continuous_const continuous_subtype_val
  have hne : U.Nonempty := ⟨1, by norm_num [U]⟩
  have hpos := h.open_pos U hopen hne
  have hzero : (endpointSpace.law : Measure endpointSpace) U = 0 := by
    change Measure.dirac (0 : unitInterval) U = 0
    norm_num [Measure.dirac_apply, U]
  exact hpos hzero

private theorem support_law_and_matrix_checks (X : CompactMeasuredSpace.{u}) (k : ℕ) :
    ((sampledReconstructSupport X).law : Measure (sampledReconstructSupport X)).map
        Subtype.val = (X.law : Measure X) ∧
      iidDistanceLaw (sampledReconstructSupport X) k = iidDistanceLaw X k ∧
      HasFullSupport (sampledReconstructSupport X) := by
  exact ⟨sampledReconstructSupport_law_map_subtype X,
    iidDistanceLaw_sampledReconstructSupport X k,
    (hasFullSupport_iff_isOpenPosMeasure _).mpr
      (hasFullSupport_sampledReconstructSupport X)⟩

private theorem endpoint_support_law_order_zero :
    ((sampledReconstructSupport endpointSpace).law :
        Measure (sampledReconstructSupport endpointSpace)).map Subtype.val =
      (endpointSpace.law : Measure endpointSpace) :=
  sampledReconstructSupport_law_map_subtype endpointSpace

private theorem endpoint_matrix_law_order_zero :
    iidDistanceLaw (sampledReconstructSupport endpointSpace) 0 =
      iidDistanceLaw endpointSpace 0 :=
  iidDistanceLaw_sampledReconstructSupport endpointSpace 0

private theorem endpoint_support_law_order_one :
    ((sampledReconstructSupport endpointSpace).law :
        Measure (sampledReconstructSupport endpointSpace)).map Subtype.val =
      (endpointSpace.law : Measure endpointSpace) :=
  sampledReconstructSupport_law_map_subtype endpointSpace

private theorem endpoint_matrix_law_order_one :
    iidDistanceLaw (sampledReconstructSupport endpointSpace) 1 =
      iidDistanceLaw endpointSpace 1 :=
  iidDistanceLaw_sampledReconstructSupport endpointSpace 1

private theorem endpoint_support_law_order_two :
    ((sampledReconstructSupport endpointSpace).law :
        Measure (sampledReconstructSupport endpointSpace)).map Subtype.val =
      (endpointSpace.law : Measure endpointSpace) :=
  sampledReconstructSupport_law_map_subtype endpointSpace

private theorem endpoint_reconstructed_matrix_law_order_two :
    iidDistanceLaw (sampledReconstructSupport endpointSpace) 2 =
      (⟨Measure.dirac (fun _ _ ↦ 0), inferInstance⟩ :
        ProbabilityMeasure (Fin 2 → Fin 2 → ℝ)) := by
  rw [iidDistanceLaw_sampledReconstructSupport]
  change iidDistanceLawOn intervalDirac 2 = _
  exact iidDistanceLawOn_dirac 0 2

private theorem support_space_isometry_of_fullSupport {X : CompactMeasuredSpace.{u}}
    (hX : HasFullSupport X) :
    CompactMeasuredSpace.MeasuredIsometry X (sampledReconstructSupport X) :=
  measuredIsometry_sampledReconstructSupport_of_hasFullSupport hX

private noncomputable def uniformIntervalLaw : ProbabilityMeasure unitInterval := by
  letI : MeasureSpace unitInterval := Measure.Subtype.measureSpace
  letI : IsProbabilityMeasure (volume : Measure unitInterval) :=
    ⟨by rw [Measure.Subtype.volume_univ nullMeasurableSet_Icc, Real.volume_Icc]; norm_num⟩
  exact ⟨volume, inferInstance⟩

private noncomputable def uniformIntervalSpaceA : CompactMeasuredSpace :=
  CompactMeasuredSpace.of unitInterval uniformIntervalLaw

private noncomputable def uniformIntervalSpaceB : CompactMeasuredSpace :=
  CompactMeasuredSpace.of unitInterval uniformIntervalLaw

private theorem uniformIntervalLaw_isOpenPosMeasure :
    (uniformIntervalLaw : Measure unitInterval).IsOpenPosMeasure := by
  refine ⟨fun U hU hne ↦ ?_⟩
  obtain ⟨a, b, hab, habU⟩ := hU.exists_Ioo_subset hne
  have hpos : 0 < (uniformIntervalLaw : Measure unitInterval) (Set.Ioo a b) := by
    change 0 < (Measure.comap Subtype.val (volume : Measure ℝ)) (Set.Ioo a b)
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply,
      Set.image_subtype_val_Ioo, Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  exact ne_of_gt (hpos.trans_le (measure_mono habU))

private theorem uniform_interval_support_space_isometry :
    CompactMeasuredSpace.MeasuredIsometry uniformIntervalSpaceA
      (sampledReconstructSupport uniformIntervalSpaceA) := by
  apply measuredIsometry_sampledReconstructSupport_of_hasFullSupport
  exact (hasFullSupport_iff_isOpenPosMeasure _).mpr uniformIntervalLaw_isOpenPosMeasure

private theorem uniform_interval_reconstruction :
    toMeasuredGHSpace uniformIntervalSpaceA =
      toMeasuredGHSpace uniformIntervalSpaceB := by
  apply (MeasuredGHSpace.toMeasuredGHSpace_eq_iff _ _).mpr
  apply measuredIsometry_of_iidDistanceLaw_eq_of_fullSupport
  · exact uniformIntervalLaw_isOpenPosMeasure
  · exact uniformIntervalLaw_isOpenPosMeasure
  · intro k
    rfl

end BGW.MetricMeasure
