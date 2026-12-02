/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.MetricMeasure.SampledDistanceLaw
public import BGW.MetricMeasure.CompactSupportLimit
import all BGW.MetricMeasure.SampledReconstructionAuxFinite
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Sampled reconstruction of measured metric supports

The only sampling observable is `iidDistanceLaw`, the law of the literal finite distance
matrix, including repeated samples. The compact measured space `sampledReconstructSupport X`
retains exactly the topological support of `X.law`, with the subtype metric and a probability law
whose inclusion pushforward is `X.law`. No points outside the support are retained, and no quotient
by null points is taken.

Equality of every finite matrix law determines the two support spaces up to whole-space
measure-preserving isometry. The whole original carriers are recovered when both sampling measures
have full support, expressed by
`IsOpenPosMeasure` or equivalently `HasFullSupport`; each carrier is then measured-isometric to its
support space. There is no unconditional whole-carrier converse: a singleton and a nontrivial
compact interval with unit Dirac mass at one endpoint have the same zero matrix laws but are not
isometric, although their one-point supports satisfy the support theorem.
-/

@[expose] public section

open MeasureTheory
open scoped Topology

universe u

namespace BGW.MetricMeasure

/-- A compact measured space has full support when every point belongs to the support of its
sampling law. Null points outside the support are not admitted. -/
def HasFullSupport (X : CompactMeasuredSpace.{u}) : Prop :=
  (X.law : Measure X).support = Set.univ

/-- Equality of the support with the carrier is equivalent to positive mass on every nonempty
open set. -/
theorem hasFullSupport_iff_isOpenPosMeasure (X : CompactMeasuredSpace.{u}) :
    HasFullSupport X ↔ (X.law : Measure X).IsOpenPosMeasure := by
  constructor
  · intro h
    refine ⟨fun U hU hne ↦ ?_⟩
    obtain ⟨x, hx⟩ := hne
    have hxS : x ∈ (X.law : Measure X).support := by rw [h]; trivial
    exact ((Measure.mem_support_iff_forall x).mp hxS U (hU.mem_nhds hx)).ne'
  · intro h
    exact @Measure.support_eq_univ X _ _ (X.law : Measure X) h

/-- The sampling law restricted to its exact topological support. It is chosen from the
compact-support restriction theorem; its underlying measure is the subtype comap and its inclusion
pushforward is the original law. -/
noncomputable def supportLaw (X : CompactMeasuredSpace.{u}) :
    ProbabilityMeasure ↥(X.law : Measure X).support := by
  let L : TopologicalSpace.NonemptyCompacts X :=
    { carrier := (X.law : Measure X).support
      isCompact' := Measure.isClosed_support.isCompact
      nonempty' := Measure.nonempty_support (IsProbabilityMeasure.ne_zero _) }
  have hmass : (X.law : Measure X) (L : Set X) = 1 := by
    change (X.law : Measure X) (X.law : Measure X).support = 1
    exact (mem_ae_iff_prob_eq_one Measure.isClosed_support.measurableSet).mp
      Measure.support_mem_ae
  exact Classical.choose (exists_probabilityMeasure_on_compact X.law L hmass)

/-- The compact measured space carried by the exact support of the sampling law. -/
noncomputable def sampledReconstructSupport (X : CompactMeasuredSpace.{u}) :
    CompactMeasuredSpace.{u} := by
  letI : Nonempty ↥(X.law : Measure X).support :=
    (Measure.nonempty_support (IsProbabilityMeasure.ne_zero _)).to_subtype
  letI : CompactSpace ↥(X.law : Measure X).support :=
    isCompact_iff_compactSpace.mp Measure.isClosed_support.isCompact
  exact CompactMeasuredSpace.of ↥(X.law : Measure X).support (supportLaw X)

/-- The canonical inclusion pushes the support law forward to the original sampling law. -/
theorem sampledReconstructSupport_law_map_subtype (X : CompactMeasuredSpace.{u}) :
    ((sampledReconstructSupport X).law : Measure (sampledReconstructSupport X)).map
      Subtype.val = (X.law : Measure X) := by
  change (supportLaw X : Measure ↥(X.law : Measure X).support).map
    (Subtype.val : ↥(X.law : Measure X).support → X) = _
  let L : TopologicalSpace.NonemptyCompacts X :=
    { carrier := (X.law : Measure X).support
      isCompact' := Measure.isClosed_support.isCompact
      nonempty' := Measure.nonempty_support (IsProbabilityMeasure.ne_zero _) }
  have hmass : (X.law : Measure X) (L : Set X) = 1 := by
    change (X.law : Measure X) (X.law : Measure X).support = 1
    exact (mem_ae_iff_prob_eq_one Measure.isClosed_support.measurableSet).mp
      Measure.support_mem_ae
  exact Classical.choose_spec (exists_probabilityMeasure_on_compact X.law L hmass)

/-- Every nonempty relatively open subset of the support has positive restricted mass, so no
further support reduction occurs. -/
theorem hasFullSupport_sampledReconstructSupport (X : CompactMeasuredSpace.{u}) :
    ((sampledReconstructSupport X).law :
      Measure (sampledReconstructSupport X)).IsOpenPosMeasure := by
  change (supportLaw X : Measure ↥(X.law : Measure X).support).IsOpenPosMeasure
  refine ⟨fun U hU hne ↦ ?_⟩
  obtain ⟨V, hV, hVU⟩ := isOpen_induced_iff.mp hU
  obtain ⟨x, hx⟩ := hne
  have hxS : (x : X) ∈ (X.law : Measure X).support := x.property
  have hpos : 0 < (X.law : Measure X) V :=
    (Measure.mem_support_iff_forall (x : X)).mp hxS V
      (hV.mem_nhds (show (x : X) ∈ V by
        change x ∈ Subtype.val ⁻¹' V
        rw [hVU]
        exact hx))
  have himage : Subtype.val '' U = (X.law : Measure X).support ∩ V := by
    rw [← hVU, Subtype.image_preimage_coe]
  have hmap := sampledReconstructSupport_law_map_subtype X
  change (supportLaw X : Measure ↥(X.law : Measure X).support).map
    (Subtype.val : ↥(X.law : Measure X).support → X) = _ at hmap
  have hmimg : MeasurableSet (Subtype.val '' U) := by
    rw [himage]
    exact Measure.isClosed_support.measurableSet.inter hV.measurableSet
  have heq := Measure.map_apply
    (μ := (supportLaw X : Measure ↥(X.law : Measure X).support)) measurable_subtype_coe hmimg
  rw [Set.preimage_image_eq _ Subtype.val_injective, hmap, himage] at heq
  rw [← heq]
  have hconull := Measure.measure_inter_eq_of_ae (μ := (X.law : Measure X))
    (t := (X.law : Measure X).support) (s := V) Measure.support_mem_ae
  have hinter : 0 < (X.law : Measure X) ((X.law : Measure X).support ∩ V) := by
    rw [hconull]
    exact hpos
  exact hinter.ne'

/-- A full-support compact measured space is measured-isometric to its exact support space. -/
theorem measuredIsometry_sampledReconstructSupport_of_hasFullSupport
    {X : CompactMeasuredSpace.{u}} (hX : HasFullSupport X) :
    CompactMeasuredSpace.MeasuredIsometry X (sampledReconstructSupport X) := by
  let _ : Nonempty ↥(X.law : Measure X).support :=
    (Measure.nonempty_support (IsProbabilityMeasure.ne_zero _)).to_subtype
  let _ : CompactSpace ↥(X.law : Measure X).support :=
    isCompact_iff_compactSpace.mp Measure.isClosed_support.isCompact
  let e : X ≃ᵢ (X.law : Measure X).support :=
    { toFun := fun x ↦ ⟨x, by rw [hX]; trivial⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      isometry_toFun := fun _ _ ↦ rfl }
  change CompactMeasuredSpace.MeasuredIsometry X
    (CompactMeasuredSpace.of ↥(X.law : Measure X).support (supportLaw X))
  refine ⟨e, ?_⟩
  change (X.law : Measure X).map e = (supportLaw X : Measure _)
  apply (MeasurableEmbedding.subtype_coe Measure.isClosed_support.measurableSet).map_injective
  rw [Measure.map_map measurable_subtype_coe e.continuous.measurable]
  rw [show (Subtype.val ∘ (e : X → ↥(X.law : Measure X).support)) = id from rfl,
    Measure.map_id]
  exact (sampledReconstructSupport_law_map_subtype X).symm

/-- Restricting to support preserves every finite sampled-distance matrix law. -/
theorem iidDistanceLaw_sampledReconstructSupport (X : CompactMeasuredSpace.{u}) (k : ℕ) :
    iidDistanceLaw (sampledReconstructSupport X) k = iidDistanceLaw X k := by
  change iidDistanceLawOn (sampledReconstructSupport X).law k = iidDistanceLawOn X.law k
  have hmap := sampledReconstructSupport_law_map_subtype X
  change (supportLaw X : Measure ↥(X.law : Measure X).support).map
    (Subtype.val : ↥(X.law : Measure X).support → X) = (X.law : Measure X) at hmap
  have hmapP : (sampledReconstructSupport X).law.map Subtype.val = X.law :=
    ProbabilityMeasure.toMeasure_injective hmap
  rw [← hmapP]
  exact (iidDistanceLawOn_map_isometry (sampledReconstructSupport X).law Subtype.val
    isometry_subtype_coe k).symm

/-- Equality of all finite matrix laws determines the sampling-measure supports up to a
measure-preserving isometry of their entire support subtypes. -/
theorem measuredIsometry_support_of_iidDistanceLaw_eq {X Y : CompactMeasuredSpace.{u}}
    (h : ∀ k : ℕ, iidDistanceLaw X k = iidDistanceLaw Y k) :
    CompactMeasuredSpace.MeasuredIsometry
      (sampledReconstructSupport X) (sampledReconstructSupport Y) := by
  let _ : (sampledReconstructSupport X).law.toMeasure.IsOpenPosMeasure :=
    hasFullSupport_sampledReconstructSupport X
  let _ : (sampledReconstructSupport Y).law.toMeasure.IsOpenPosMeasure :=
    hasFullSupport_sampledReconstructSupport Y
  apply SampledReconstruction.measuredIsometry_of_iidDistanceLaw_eq_aux
  intro k
  rw [iidDistanceLaw_sampledReconstructSupport, iidDistanceLaw_sampledReconstructSupport]
  exact h k

/-- Under full support, equality of all finite matrix laws determines the whole compact measured
carriers up to whole-space measure-preserving isometry. -/
theorem measuredIsometry_of_iidDistanceLaw_eq_of_fullSupport {X Y : CompactMeasuredSpace.{u}}
    (hX : (X.law : Measure X).IsOpenPosMeasure)
    (hY : (Y.law : Measure Y).IsOpenPosMeasure)
    (h : ∀ k : ℕ, iidDistanceLaw X k = iidDistanceLaw Y k) :
    CompactMeasuredSpace.MeasuredIsometry X Y := by
  have hs := measuredIsometry_support_of_iidDistanceLaw_eq (X := X) (Y := Y) h
  exact CompactMeasuredSpace.measuredIsometry_trans
    (measuredIsometry_sampledReconstructSupport_of_hasFullSupport
      ((hasFullSupport_iff_isOpenPosMeasure X).mpr hX))
    (CompactMeasuredSpace.measuredIsometry_trans hs
      (CompactMeasuredSpace.measuredIsometry_symm
        (measuredIsometry_sampledReconstructSupport_of_hasFullSupport
          ((hasFullSupport_iff_isOpenPosMeasure Y).mpr hY))))

end BGW.MetricMeasure
