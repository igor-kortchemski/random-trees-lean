/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.BrownianBridgeUniqueMinimum
public import BGW.Laminations.Convergence
public import Mathlib.Topology.Order.LocalExtr

import BGW.Laminations.BrownianAux
import BGW.Laminations.ContinuousCodingClosed
import BGW.Laminations.MinimalityChords
import BGW.Laminations.ContinuousCodingMeasurable
import BGW.Laminations.LusinImage
import BGW.Laminations.VervaatRegularity

/-!
# Brownian regularity and continuous chord coding

Interior local-minimum regularity for continuous paths, which makes the minimality chords
noncrossing; chord-adjoining maximality of the coding of an excursion-like path, which needs no
regularity; and the probability law obtained by coding the constructed Vervaat bridge.
The compact-set target carries scoped Borel instances for its Hausdorff topology.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open TopologicalSpace
open scoped NNReal

namespace BGW.Laminations

/-- Borel σ-algebra of the Hausdorff topology on compact disk subsets. -/
noncomputable scoped instance instMeasurableSpaceLaminationCompacts :
    MeasurableSpace (NonemptyCompacts ClosedDisk) := borel _

/-- The hyperspace's measurable structure is the Borel σ-algebra of its Hausdorff topology. -/
scoped instance instBorelSpaceLaminationCompacts :
    BorelSpace (NonemptyCompacts ClosedDisk) := ⟨rfl⟩

/-- Interior local minima have distinct values: two such minimizers with the same value
must be the same time. Endpoint minima are excluded. -/
def DistinctLocalMinima (f : C(unitInterval, ℝ)) : Prop :=
  ∀ ⦃s t : unitInterval⦄, s ∈ Ioo 0 1 → t ∈ Ioo 0 1 →
    IsLocalMin f s → IsLocalMin f t → f s = f t → s = t

/-- Every nonempty open subinterval of the unit interval contains a local minimizer.
The returned time is interior to the unit interval as well as to the given interval. -/
def DenseLocalMinima (f : C(unitInterval, ℝ)) : Prop :=
  ∀ ⦃a b : unitInterval⦄, a < b → ∃ s ∈ Ioo a b, IsLocalMin f s

/-- The deterministic local-minimum regularity of Brownian chord coding: its distinct part
gives noncrossing, and with it the lamination property; chord-adjoining maximality needs only the
excursion conditions. Non-vacuity follows from `ae_regularLocalMinima_vervaatBridge`, since its
law is a probability measure, rather than from a separate elementary witness. -/
def RegularLocalMinima (f : C(unitInterval, ℝ)) : Prop :=
  DistinctLocalMinima f ∧ DenseLocalMinima f

/-- For a continuous path the total compact coding is already the raw chord union:
no additional closure appears. Reflexivity also makes the zero fallback redundant. -/
theorem coe_continuousCompacts (f : C(unitInterval, ℝ)) :
    (continuousCompacts f : Set ClosedDisk) = codedSet (continuousChordRelation f) :=
  BrownianAux.coe_continuousCompacts f

/-- Distinct values of interior local minima imply that the continuous minimality chords
form a noncrossing family. -/
theorem nonCrossingFamily_continuousChordRelation
    (f : C(unitInterval, ℝ)) (hf : DistinctLocalMinima f) :
    NonCrossingFamily (continuousChordRelation f) :=
  BrownianAux.nonCrossingFamily_of_distinct f hf

/-- For a path with `f 0 = f 1` and `f 0` a global minimum, every chord noncrossing with all
minimality chords lies in the coded set: the chord-adjoining maximality hypothesis of
`tendsto_codedCompactsOfRelation_of_maximal`. No local-minimum regularity is needed. -/
theorem continuousCompacts_maximal
    (f : C(unitInterval, ℝ))
    (hloop : f 0 = f 1) (hmin : ∀ t : unitInterval, f 0 ≤ f t) :
    ∀ p : unitInterval × unitInterval,
      (∀ q ∈ continuousChordRelation f, NonCrossingPair p q) →
      chord p.1 p.2 ⊆ (continuousCompacts f : Set ClosedDisk) := by
  intro p hp
  rw [coe_continuousCompacts]
  exact BrownianAux.chord_subset_codedSet_of_compatible f hloop hmin p hp

/-- The constructed Vervaat bridge almost surely has distinct and dense interior local
minima. This is stronger than uniqueness of its global minimum. -/
theorem ae_regularLocalMinima_vervaatBridge :
    ∀ᵐ f ∂(BGW.ContinuumTrees.VervaatBridge.law : Measure C(unitInterval, ℝ)),
      RegularLocalMinima f :=
  BrownianAux.ae_regular_vervaatBridge

/-- `continuousCompacts` is measurable from `C(unitInterval, ℝ)` with its Borel σ-algebra
(the Mathlib instance, where compact-open and sup-norm topologies agree) to
`NonemptyCompacts ClosedDisk` with the exported Borel σ-algebra of the Hausdorff topology,
`instMeasurableSpaceLaminationCompacts`. -/
theorem measurable_continuousCompacts : Measurable continuousCompacts :=
  BrownianAux.measurable_continuousCompacts_borel

/-- The Brownian triangulation coded directly from the constructed Vervaat path. -/
noncomputable def brownianTriangulation (ω : ℝ≥0 → ℝ) : NonemptyCompacts ClosedDisk :=
  continuousCompacts (BGW.ContinuumTrees.VervaatBridge.path ω)

/-- `brownianTriangulation` is measurable from `ℝ≥0 → ℝ` with the product σ-algebra on
which `gaussianLimit` lives, to `NonemptyCompacts ClosedDisk` with the exported Borel
σ-algebra. The direct-image formula is governed by this measurability rather than by the
fallback for a nonmeasurable map. -/
theorem measurable_brownianTriangulation : Measurable brownianTriangulation :=
  measurable_continuousCompacts.comp BGW.ContinuumTrees.VervaatBridge.measurable_path

/-- The genuine probability law obtained as the direct image of `gaussianLimit`. -/
noncomputable def brownianTriangulationLaw :
    ProbabilityMeasure (NonemptyCompacts ClosedDisk) :=
  ⟨Measure.map brownianTriangulation gaussianLimit, inferInstance⟩

/-- For measurable `A`, the underlying `Measure` of `brownianTriangulationLaw` satisfies an
`ℝ≥0∞`-valued equality, not an `ℝ≥0` coercion: its value on `A` is `gaussianLimit` of the
source preimage `brownianTriangulation ⁻¹' A`. The preimage is measurable by
`measurable_brownianTriangulation`, so no outer-measure subtlety arises. -/
theorem brownianTriangulationLaw_apply
    {A : Set (NonemptyCompacts ClosedDisk)} (hA : MeasurableSet A) :
    (brownianTriangulationLaw : Measure (NonemptyCompacts ClosedDisk)) A =
      gaussianLimit (brownianTriangulation ⁻¹' A) :=
  Measure.map_apply measurable_brownianTriangulation hA

/-- Direct source coding agrees with pushing the Vervaat path law through continuous coding. -/
theorem brownianTriangulationLaw_eq_map :
    brownianTriangulationLaw =
      BGW.ContinuumTrees.VervaatBridge.law.map continuousCompacts := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map brownianTriangulation gaussianLimit =
    Measure.map continuousCompacts
      (Measure.map BGW.ContinuumTrees.VervaatBridge.path gaussianLimit)
  rw [Measure.map_map measurable_continuousCompacts
    BGW.ContinuumTrees.VervaatBridge.measurable_path]
  rfl

/-- Almost every Brownian triangulation is coded by a regular excursion, hence is a geodesic
lamination and satisfies precisely the chord-adjoining maximality predicate for that
path's continuous chord relation. The witness includes the loop and endpoint-global-minimum
conditions. It is existential and no path selection is exported. -/
theorem ae_brownianTriangulationLaw_good :
    ∀ᵐ K ∂(brownianTriangulationLaw : Measure (NonemptyCompacts ClosedDisk)),
      ∃ f : C(unitInterval, ℝ), RegularLocalMinima f ∧
        f 0 = f 1 ∧ (∀ t : unitInterval, f 0 ≤ f t) ∧
        K = continuousCompacts f ∧ IsGeodesicLamination K ∧
        ∀ p : unitInterval × unitInterval,
          (∀ q ∈ continuousChordRelation f, NonCrossingPair p q) →
          chord p.1 p.2 ⊆ (K : Set ClosedDisk) := by
  let μ : Measure C(unitInterval, ℝ) := BGW.ContinuumTrees.VervaatBridge.law
  let G : Set C(unitInterval, ℝ) :=
    {f | RegularLocalMinima f ∧ f 0 = f 1 ∧ ∀ t : unitInterval, f 0 ≤ f t}
  have hG : ∀ᵐ f ∂μ, f ∈ G := by
    filter_upwards [ae_regularLocalMinima_vervaatBridge,
      BrownianAux.ae_vervaatBridge_loop_min] with f h₁ h₂
    exact ⟨h₁, h₂⟩
  let A : Set C(unitInterval, ℝ) := (toMeasurable μ Gᶜ)ᶜ
  have hA : MeasurableSet A := (measurableSet_toMeasurable μ Gᶜ).compl
  have hAG : A ⊆ G := fun f hf => by
    by_contra hfG
    exact hf (subset_toMeasurable μ Gᶜ hfG)
  have hAc : μ Aᶜ = 0 := by
    rw [compl_compl, measure_toMeasurable]
    exact ae_iff.mp hG
  have himage := BrownianAux.ae_map_mem_image μ measurable_continuousCompacts hA hAc
  have hlaw : (brownianTriangulationLaw : Measure (NonemptyCompacts ClosedDisk)) =
      μ.map continuousCompacts := by
    rw [brownianTriangulationLaw_eq_map]
    rfl
  rw [hlaw]
  filter_upwards [himage] with K hK
  obtain ⟨f, hfA, rfl⟩ := hK
  obtain ⟨hreg, hloop, hmin⟩ := hAG hfA
  exact ⟨f, hreg, hloop, hmin, rfl,
    isGeodesicLamination_continuousCompacts f
      (nonCrossingFamily_continuousChordRelation f hreg.1),
    continuousCompacts_maximal f hloop hmin⟩

end BGW.Laminations
