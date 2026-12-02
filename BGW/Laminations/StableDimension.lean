/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.StableTrees.RecordRangeDimension
public import BGW.Laminations.ConditionedDissection
public import BGW.Laminations.DecoratedFaces
public import Mathlib.Topology.MetricSpace.HausdorffDimension
import BGW.Laminations.StableDimensionAuxCover
import BGW.Laminations.StableDimensionAuxFaces
import BGW.Laminations.StableDimensionAuxFull

/-!
# Hausdorff dimensions of stable laminations

This module defines the geometric chord-endpoint times of a compact lamination and the circle
boundaries of the connected components of the complement of the stable lamination. For
`1 < θ ≤ 2` it computes, almost surely, the Hausdorff dimension `1 - 1/θ` of the chord-endpoint
set and `2 - 1/θ` of the stable lamination, including the Brownian endpoint `θ = 2`. For
`1 < θ < 2` it identifies the component circles with the coded positive-jump face circles, in
both directions, and shows that almost surely every face circle has dimension `1/θ`.

The record-range estimates come from `BGW.StableTrees.RecordRangeDimension`. This module supplies
them, with the covering bound on Hausdorff dimension, to the deterministic reductions of the
auxiliary modules.
-/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology
open BGW.Skorokhod

namespace BGW.Laminations

open BGW.StableTrees

/-- Boundary-time parameters which occur as an endpoint of a nondegenerate chord contained in the
compact lamination `L`. For the stable coded lamination, diagonal chords put the whole circle in
that compact; the distinct-circle-point condition excludes diagonal chords. In particular, the
chord joining seam times zero and one is excluded, but either time can still qualify through
another chord. The whole-circle observation does not extend to arbitrary compacts. -/
def laminationEndpointTimes (L : NonemptyCompacts ClosedDisk) : Set unitInterval :=
  {u | ∃ v : unitInterval, boundaryPoint u ≠ boundaryPoint v ∧
    chord u v ⊆ (L : Set ClosedDisk)}

/-- For `1 < θ < 2`, almost every stable excursion simultaneously has face-circle Hausdorff
dimension `1/θ` at every positive jump time, measured on the geometric boundary image. On the
intended almost-sure event the raw `faceBoundary Z u` sets are closed; positive jumps index the
faces. -/
theorem ae_stableFaceBoundary_dimH {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ Z : D 1 ℝ ∂(levyExcLaw θ : Measure (D 1 ℝ)), ∀ u : unitInterval,
      0 < Z u - Function.leftLim Z u →
        dimH (boundaryPoint '' faceBoundary Z u) = ENNReal.ofReal (1 / θ) := by
  have hθ' : 1 < θ ∧ θ ≤ 2 := ⟨hθ.1, hθ.2.le⟩
  have htime := RecordRangeDimensionAux.ae_excursion_postJump_record_dimH hθ'
    (ae_stableInfRecordRange_dimH hθ')
  filter_upwards [htime, levyExcLaw_endpoints_pos hθ'] with Z hZ hpos u hu
  have hreturn := isFirstReturn_jumpLabelPoint_one Z hpos.2.2.1
    (fun t ht ht' => hpos.2.1 t ht ht') hu
  have hdim := hZ u (jumpLabelPoint Z u 1) hreturn.1 hu
  have hset : faceBoundary Z u =
      {r : unitInterval | u ≤ r ∧ r ≤ jumpLabelPoint Z u 1 ∧
        ∀ s : unitInterval, u ≤ s → s ≤ r → Z r ≤ Z s} := by
    ext r
    constructor
    · rintro ⟨hur, hrv, he⟩
      exact ⟨hur, hrv, fun s hus hsr => he.trans_le (cadlagWindowInf_le Z ⟨hus, hsr⟩)⟩
    · rintro ⟨hur, hrv, h⟩
      exact ⟨hur, hrv, le_antisymm (le_cadlagWindowInf Z ⟨r, hur, le_rfl⟩
        (fun s hs => h s hs.1 hs.2)) (cadlagWindowInf_le Z (t := r) ⟨hur, le_rfl⟩)⟩
  rw [StableLaminationDimension.dimH_boundaryPoint_image, hset]
  rwa [isometry_subtype_coe.dimH_image] at hdim

/-- The circle boundary of the connected component of the disk complement containing `z`.
It is empty when `z` belongs to the lamination. -/
def stableFaceCircle (Z : D 1 ℝ) (z : ClosedDisk) : Set ClosedDisk :=
  closure (connectedComponentIn ((cadlagCompacts Z : Set ClosedDisk)ᶜ) z) ∩
    Set.range boundaryPoint

/-- Almost surely, the connected-component circles are exactly the coded positive-jump face
circles, in both directions. This supplies the geometric characterization behind the source's
quantification over every face. -/
theorem ae_stableFaceBoundary_characterization {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ Z : D 1 ℝ ∂(levyExcLaw θ : Measure (D 1 ℝ)),
      (∀ z : ClosedDisk, z ∈ ((cadlagCompacts Z : Set ClosedDisk)ᶜ) →
        ∃ u : unitInterval, 0 < Z u - Function.leftLim Z u ∧
          stableFaceCircle Z z = boundaryPoint '' faceBoundary Z u) ∧
        ∀ u : unitInterval, 0 < Z u - Function.leftLim Z u →
          ∃ z : ClosedDisk, z ∈ ((cadlagCompacts Z : Set ClosedDisk)ᶜ) ∧
            boundaryPoint '' faceBoundary Z u = stableFaceCircle Z z := by
  have hθ' : 1 < θ ∧ θ ≤ 2 := ⟨hθ.1, hθ.2.le⟩
  filter_upwards [levyExcLaw_endpoints_pos hθ', ae_leftLim_le_levyExcLaw hθ',
    ae_stableLaminationRegularity_levyExcLaw hθ] with Z ⟨hZ0, hpos, hZ1, _⟩ hj
      ⟨_, hmin, hafter, hbefore, hlocal⟩
  let R := cadlagChordRelation Z
  have hcoe := coe_cadlagCompacts Z hZ0 hZ1 hpos hj hmin hafter hbefore hlocal
  have hclosed : IsClosed (codedSet R) :=
    isCompact_codedSet_of_isClosed
      (isClosed_cadlagChordRelation Z hZ0 hZ1 hpos hj hmin hafter hbefore hlocal) |>.isClosed
  have hdiag := cadlagChordRelation_refl Z
  have hNC := nonCrossingFamily_cadlagChordRelation Z hj
  let ℓ : unitInterval → unitInterval := fun _ => 0
  let T := triangulatedChordRelation Z ℓ
  have hdiagT (t : unitInterval) : (t, t) ∈ T := Or.inl (hdiag t)
  have hface {z : ClosedDisk} (hz : z ∈ (codedSet R)ᶜ) {u r : unitInterval}
      (hu : 0 < Z u - Function.leftLim Z u) (hr : r ∈ faceBoundary Z u)
      (huz : z ∈ openChord u r) :
      stableFaceCircle Z z = boundaryPoint '' faceBoundary Z u :=
    StableLaminationDimension.faceCircle_eq_of_fan Z hZ0 hZ1 hpos hj hafter hbefore hcoe (hcoe.symm ▸ hz) hu hr huz
  constructor
  · intro z hz
    have hzd : z ∈ (codedSet R)ᶜ := hcoe ▸ hz
    let U := connectedComponentIn (codedSet R)ᶜ z
    have hm : ∃ a b : unitInterval, boundaryPoint a ∈ closure U ∧
        boundaryPoint b ∈ closure U ∧ boundaryPoint a ≠ boundaryPoint b ∧
        ∃ w ∈ openChord a b, w ∈ (codedSet R)ᶜ := by
      by_contra! h
      obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
        StableLaminationDimension.geomComponent_vertices hdiag hclosed hNC hzd
      have hret {a b : unitInterval} (ha : boundaryPoint a ∈ closure U)
          (hb : boundaryPoint b ∈ closure U) (hneq : boundaryPoint a ≠ boundaryPoint b)
          (hab : a < b) : IsFirstReturn Z a b := by
        obtain ⟨w, hw⟩ := StableLaminationDimension.exists_mem_openChord a b
        have hwR : w ∈ codedSet R := by
          by_contra hwR
          exact h a b ha hb hneq w hw hwR
        obtain ⟨q, hq, he⟩ := StableLaminationDimension.compatibleChord_eq_of_mem hdiag (p := (a, b)) hneq
          (StableLaminationDimension.closedComponent_pair_compatible hdiag hzd ha hb) hw hwR
        exact StableLaminationDimension.firstReturn_of_compatibleChord_eq Z hZ0 hZ1 hpos hj hbefore hab hneq hq he
      have hstart {a b c : unitInterval} (ha : boundaryPoint a ∈ closure U)
          (hb : boundaryPoint b ∈ closure U) (hc : boundaryPoint c ∈ closure U)
          (hab : a < b) (hac : a < c) (h₁ : boundaryPoint a ≠ boundaryPoint b)
          (h₂ : boundaryPoint a ≠ boundaryPoint c)
          (h₃ : boundaryPoint b ≠ boundaryPoint c) :
          False :=
        h₃ (congrArg boundaryPoint
          (Subtype.ext ((hret ha hb h₁ hab).2.trans (hret ha hc h₂ hac).2.symm)))
      rcases lt_or_gt_of_ne (fun e => hab (congrArg boundaryPoint e)) with hab' | hab'
      · rcases lt_or_gt_of_ne (fun e => hac (congrArg boundaryPoint e)) with hac' | hac'
        · exact hstart ha hb hc hab' hac' hab hac hbc
        · exact hstart hc ha hb hac' (hac'.trans hab') hac.symm hbc.symm hab
      · rcases lt_or_gt_of_ne (fun e => hbc (congrArg boundaryPoint e)) with hbc' | hbc'
        · exact hstart hb ha hc hab' hbc' hab.symm hbc hac
        · exact hstart hc ha hb (hbc'.trans hab') hbc' hac.symm hbc.symm hab
    obtain ⟨a, b, ha, hb, hab, w, hw, hwR⟩ := hm
    let p : unitInterval × unitInterval := (a, b)
    have hcompat := StableLaminationDimension.closedComponent_pair_compatible hdiag hzd ha hb
    have hU {x : ClosedDisk} (hx : x ∈ openChord a b) : x ∈ U := by
      have hx' := openSegment_subset_segment ℝ _ _ hx
      have hxR : x ∈ (codedSet R)ᶜ := by
        intro h
        obtain ⟨q, hq, he⟩ := StableLaminationDimension.compatibleChord_eq_of_mem hdiag (p := p) hab hcompat hx h
        have hwq : w ∈ chord q.1 q.2 := he ▸ openSegment_subset_segment ℝ _ _ hw
        exact hwR ((StableLaminationDimension.mem_codedSet_iff hdiag).mpr ⟨q, hq, hwq⟩)
      exact StableLaminationDimension.mem_component_of_mem_closure hclosed
        (StableLaminationDimension.closure_component_segment hdiag hzd ha hb hx') hxR
    have hfan : ∃ x ∈ U, ∃ q ∈ faceFanRelation Z ℓ, x ∈ openChord q.1 q.2 := by
      by_cases hall : ∀ q ∈ T, NonCrossingPair p q
      · have hall' := triangulatedCompacts_maximal Z hZ0 hZ1 hpos hj hmin hafter hbefore hlocal ℓ
          p hall (openSegment_subset_segment ℝ _ _ hw)
        rw [coe_triangulatedCompacts Z hZ0 hZ1 hpos hj hmin hafter hbefore hlocal ℓ] at hall'
        obtain ⟨q, hq, hwq⟩ := (StableLaminationDimension.mem_codedSet_iff hdiagT).mp hall'
        rcases hq with hq | hq
        · exact (hwR ((StableLaminationDimension.mem_codedSet_iff hdiag).mpr ⟨q, hq, hwq⟩)).elim
        · exact ⟨w, hU hw, q, hq, StableLaminationDimension.chord_mem_openChord_of_norm_lt hwq
            (StableLaminationDimension.norm_lt_of_mem_openChord (p := p) hab hw)⟩
      · push Not at hall
        obtain ⟨q, hq, hnc⟩ := hall
        have hdis : ¬ Disjoint (openChord a b) (openChord q.1 q.2) := fun hd =>
          hnc (Or.inr hd)
        obtain ⟨x, hx, hxq⟩ := Set.not_disjoint_iff.mp hdis
        rcases hq with hq | hq
        · exact (hnc (hcompat q hq)).elim
        · exact ⟨x, hU hx, q, hq, hxq⟩
    obtain ⟨x, hxU, q, ⟨u, hu, r, hr, he | he⟩, hxq⟩ := hfan
    all_goals
      have hxR : x ∈ (codedSet R)ᶜ := connectedComponentIn_subset _ _ hxU
      have hxu : x ∈ openChord u r := by
        rw [he] at hxq
        simp only [ℓ, jumpLabelPoint_zero] at hxq
        first
        | exact hxq
        | unfold openChord at *
          rwa [openSegment_symm]
      have hEq := hface hxR hu hr hxu
      refine ⟨u, hu, ?_⟩
      unfold stableFaceCircle at hEq ⊢
      rw [hcoe] at hEq ⊢
      rwa [connectedComponentIn_eq hxU]
  · intro u hu
    let v := jumpLabelPoint Z u 1
    let l : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
    let r := jumpLabelPoint Z u l
    have hr := jumpLabelPoint_mem_faceBoundary Z hZ1 hpos hj u l
    have huv := isFirstReturn_jumpLabelPoint_one Z hZ1 hpos hu
    have ⟨hu₀, hv₁⟩ := StableLaminationDimension.face_jump_interior Z hZ0 hZ1 hpos hj hbefore hu
    have hhit := jumpLabelPoint_hit Z hZ1 hpos hj u l
    have hur : u < r := lt_of_le_of_ne hr.1 fun he => by
      change Z r = _ at hhit
      rw [← he] at hhit
      change Z u = Z u - (Z u - Function.leftLim Z u) * (1 / 2) at hhit
      linarith
    have hrv : r < v := lt_of_le_of_ne hr.2.1 fun he => by
      have hv := (isFirstReturn_iff Z hj).mp huv |>.2.1
      change Z r = _ at hhit
      rw [he, hv] at hhit
      change Function.leftLim Z u = Z u - (Z u - Function.leftLim Z u) * (1 / 2) at hhit
      linarith
    have hne : boundaryPoint u ≠ boundaryPoint r := fun he =>
      hur.ne (StableLaminationDimension.boundaryPoint_interior_inj ⟨hu₀, huv.1.trans hv₁⟩ he)
    obtain ⟨z, hz⟩ := StableLaminationDimension.exists_mem_openChord u r
    have hcompat (q) (hq : q ∈ R) : NonCrossingPair (u, r) q := by
      have hp := mem_faceFanRelation_of_mem_faceBoundary Z ℓ hu hr
      have hp' : (u, r) ∈ T := Or.inr (by simpa only [ℓ, jumpLabelPoint_zero] using hp)
      exact nonCrossingFamily_triangulatedChordRelation Z hZ1 hpos hj ℓ _ hp' q (Or.inl hq)
    have hzR : z ∈ (codedSet R)ᶜ := by
      intro h
      obtain ⟨q, hq, he⟩ := StableLaminationDimension.compatibleChord_eq_of_mem hdiag (p := (u, r)) hne hcompat hz h
      have hret := StableLaminationDimension.firstReturn_of_compatibleChord_eq Z hZ0 hZ1 hpos hj hbefore hur hne hq he
      exact hrv.ne (Subtype.ext (hret.2.trans huv.2.symm))
    exact ⟨z, hcoe.symm ▸ hzR, (hface hzR hu hr hz).symm⟩

/-- For `1 < θ < 2`, every geometric face of the compact stable lamination simultaneously has
circle-boundary Hausdorff dimension `1/θ` almost surely. -/
theorem ae_stableFaceCircle_dimH {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ Z : D 1 ℝ ∂(levyExcLaw θ : Measure (D 1 ℝ)), ∀ z : ClosedDisk,
      z ∈ ((cadlagCompacts Z : Set ClosedDisk)ᶜ) →
        dimH (stableFaceCircle Z z) = ENNReal.ofReal (1 / θ) := by
  filter_upwards [ae_stableFaceBoundary_characterization hθ,
    ae_stableFaceBoundary_dimH hθ] with Z hfaces hdim z hz
  obtain ⟨u, hu, he⟩ := hfaces.1 z hz
  rw [he]
  exact hdim u hu

private theorem laminationEndpointTimes_eq (L : NonemptyCompacts ClosedDisk) :
    laminationEndpointTimes L = StableLaminationDimension.endpointTimesOn (L : Set ClosedDisk) := rfl

/-- Both lamination dimensions on one almost-sure event, through `θ = 2`. The record-range
results supply the excursion record estimates of the auxiliary dimension route. -/
private theorem ae_stableLamination_dimensions {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    ∀ᵐ L : NonemptyCompacts ClosedDisk ∂(stableLaminationLaw θ :
      Measure (NonemptyCompacts ClosedDisk)),
      dimH (boundaryPoint '' laminationEndpointTimes L) = ENNReal.ofReal (1 - 1 / θ) ∧
        dimH (L : Set ClosedDisk) = ENNReal.ofReal (2 - 1 / θ) := by
  have hbound : StableLaminationDimension.CoveringDimensionBound := fun _ _ _ hA hc hd =>
    BGW.Geometry.Dimension.dimH_le_of_hasCoveringExponent hA hc hd
  have hpre : StableLaminationDimension.PreRecordEstimates θ :=
    RecordRangeDimensionAux.ae_excursion_preRecord_dimH_coveringExponent hθ
      (ae_stableSupRecordRange_dimH hθ) (ae_stableSupRecordRange_coveringExponent hθ)
  by_cases htwo : θ = 2
  · subst θ
    have hpost : StableLaminationDimension.PostRecordEstimatesTwo :=
      RecordRangeDimensionAux.ae_excursion_postRecord_coveringExponent_two
        (ae_stableInfRecordRange_coveringExponent hθ)
    simpa only [laminationEndpointTimes_eq, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
      show (2 - 1 / 2 : ℝ) = 3 / 2 by norm_num] using
      StableLaminationDimension.ae_stable_dimensions_two hbound hpre hpost
  · simpa only [laminationEndpointTimes_eq, show (1 - 1 / θ) + 1 = 2 - 1 / θ by ring] using
      StableLaminationDimension.ae_stable_dimensions_lt ⟨hθ.1, lt_of_le_of_ne hθ.2 htwo⟩ hbound hpre

/-- Almost surely, the geometric chord-endpoint set of the stable lamination has Hausdorff
dimension `1 - 1/θ`, including the Brownian endpoint `θ = 2`. -/
theorem ae_stableLaminationEndpoints_dimH {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    ∀ᵐ L : NonemptyCompacts ClosedDisk ∂(stableLaminationLaw θ :
      Measure (NonemptyCompacts ClosedDisk)),
      dimH (boundaryPoint '' laminationEndpointTimes L) = ENNReal.ofReal (1 - 1 / θ) := by
  exact (ae_stableLamination_dimensions hθ).mono fun _ h => h.1

/-- Almost surely, the compact stable lamination of the disk has Hausdorff dimension `2 - 1/θ`,
including the Brownian endpoint `θ = 2`. -/
theorem ae_stableLamination_dimH {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    ∀ᵐ L : NonemptyCompacts ClosedDisk ∂(stableLaminationLaw θ :
      Measure (NonemptyCompacts ClosedDisk)),
      dimH (L : Set ClosedDisk) = ENNReal.ofReal (2 - 1 / θ) := by
  exact (ae_stableLamination_dimensions hθ).mono fun _ h => h.2

end BGW.Laminations
