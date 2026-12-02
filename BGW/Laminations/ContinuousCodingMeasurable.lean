/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.ContinuousCodingClosed
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Borel measurability of continuous chord coding

The map `K ↦ (x ↦ infDist x K)` is an isometric embedding of the Hausdorff hyperspace of the closed
disk into `C(ClosedDisk, ℝ)`, so a map into the hyperspace is Borel as soon as its distance
functions are. For continuous coding these distance functions are lower semicontinuous: the
minimality relation has a closed graph, and chords of nearby paths accumulate on chords of the
limit path.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open TopologicalSpace

namespace BGW.Laminations
namespace BrownianAux

open BGW.ContinuumTrees

private def clampTime (s t r : unitInterval) : unitInterval :=
  max (min s t) (min (max s t) r)

private theorem range_clampTime (s t : unitInterval) :
    Set.range (clampTime s t) = Set.uIcc s t := by
  ext r
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨le_max_left _ _, max_le min_le_max (min_le_left _ _)⟩
  · intro hr
    refine ⟨r, ?_⟩
    change max (min s t) (min (max s t) r) = r
    rw [min_eq_right hr.2, max_eq_right hr.1]

private theorem continuous_clampTime :
    Continuous (fun p : (unitInterval × unitInterval) × unitInterval =>
      clampTime p.1.1 p.1.2 p.2) :=
  (continuous_fst.fst.min continuous_fst.snd).max
    ((continuous_fst.fst.max continuous_fst.snd).min continuous_snd)

/-- The interval minimum is jointly continuous in the path and both endpoints. -/
theorem continuous_intervalMin_prod :
    Continuous (fun x : C(unitInterval, ℝ) × (unitInterval × unitInterval) =>
      Coding.intervalMin x.1 x.2.1 x.2.2) := by
  have hcont : Continuous (fun y : (C(unitInterval, ℝ) × (unitInterval × unitInterval)) ×
      unitInterval => y.1.1 (clampTime y.1.2.1 y.1.2.2 y.2)) :=
    continuous_eval.comp (continuous_fst.fst.prodMk
      (continuous_clampTime.comp (continuous_fst.snd.prodMk continuous_snd)))
  have hmin := (isCompact_univ : IsCompact (univ : Set unitInterval)).continuous_sInf
    (f := fun (x : C(unitInterval, ℝ) × (unitInterval × unitInterval)) r =>
      x.1 (clampTime x.2.1 x.2.2 r)) hcont
  convert hmin using 2 with x
  rw [image_univ]
  change sInf (x.1 '' uIcc x.2.1 x.2.2) = sInf (Set.range (x.1 ∘ clampTime x.2.1 x.2.2))
  rw [Set.range_comp, range_clampTime]

/-- The minimality relation has a closed graph over the path space. -/
theorem isClosed_graph_continuousChordRelation :
    IsClosed {y : C(unitInterval, ℝ) × (unitInterval × unitInterval) |
      y.2 ∈ continuousChordRelation y.1} := by
  have h₁ : Continuous (fun y : C(unitInterval, ℝ) × (unitInterval × unitInterval) =>
      y.1 (min y.2.1 y.2.2)) :=
    continuous_eval.comp (continuous_fst.prodMk (continuous_snd.fst.min continuous_snd.snd))
  have h₂ : Continuous (fun y : C(unitInterval, ℝ) × (unitInterval × unitInterval) =>
      y.1 (max y.2.1 y.2.2)) :=
    continuous_eval.comp (continuous_fst.prodMk (continuous_snd.fst.max continuous_snd.snd))
  exact (isClosed_eq h₁ h₂).inter (isClosed_eq h₁ continuous_intervalMin_prod)

private theorem chordPoint_mem_continuousCompacts {f : C(unitInterval, ℝ)}
    {p : unitInterval × unitInterval} (hp : p ∈ continuousChordRelation f) (u : unitInterval) :
    chordPoint (p, u) ∈ (continuousCompacts f : Set ClosedDisk) := by
  rw [coe_continuousCompacts, mem_codedSet_iff]
  exact ⟨p, mem_insert_of_mem _ hp, u, rfl⟩

/-- Sublevel sets of the distance from a fixed point to the continuous coding are closed. -/
theorem isClosed_infDist_continuousCompacts_le (x : ClosedDisk) (c : ℝ) :
    IsClosed {f : C(unitInterval, ℝ) |
      Metric.infDist x (continuousCompacts f : Set ClosedDisk) ≤ c} := by
  have hset : {f : C(unitInterval, ℝ) |
      Metric.infDist x (continuousCompacts f : Set ClosedDisk) ≤ c} =
      Prod.fst '' {y : C(unitInterval, ℝ) × ((unitInterval × unitInterval) × unitInterval) |
        y.2.1 ∈ continuousChordRelation y.1 ∧ dist x (chordPoint y.2) ≤ c} := by
    ext f
    constructor
    · intro h
      obtain ⟨z, hz, hzd⟩ := (continuousCompacts f).isCompact.exists_infDist_eq_dist
        (continuousCompacts f).nonempty x
      have hz' := hz
      rw [coe_continuousCompacts, mem_codedSet_iff] at hz'
      obtain ⟨p, hp, u, rfl⟩ := hz'
      have hp' : p ∈ continuousChordRelation f := by
        rcases hp with rfl | hp
        · exact continuousChordRelation_refl f 0
        · exact hp
      refine ⟨(f, (p, u)), ⟨hp', ?_⟩, rfl⟩
      rw [← hzd]
      exact h
    · rintro ⟨⟨g, p, u⟩, ⟨hp, hd⟩, rfl⟩
      exact (Metric.infDist_le_dist_of_mem (chordPoint_mem_continuousCompacts hp u)).trans hd
  rw [hset]
  apply isClosedMap_fst_of_compactSpace
  exact (isClosed_graph_continuousChordRelation.preimage
      (continuous_fst.prodMk continuous_snd.fst)).inter
    (isClosed_le (continuous_const.dist (continuous_chordPoint.comp continuous_snd))
      continuous_const)

/-- Distance functions of nonempty compact subsets of the closed disk. -/
noncomputable def infDistMap (K : NonemptyCompacts ClosedDisk) : C(ClosedDisk, ℝ) :=
  ⟨fun x => Metric.infDist x (K : Set ClosedDisk), Metric.continuous_infDist_pt _⟩

/-- Distance functions embed the Hausdorff hyperspace isometrically in the sup-norm space. -/
theorem isometry_infDistMap : Isometry infDistMap := by
  apply Isometry.of_dist_eq
  intro K L
  apply le_antisymm
  · apply (ContinuousMap.dist_le dist_nonneg).mpr
    intro x
    have h := (NonemptyCompacts.lipschitz_infDist_const x).dist_le_mul K L
    rw [NNReal.coe_one, one_mul] at h
    exact h
  · rw [NonemptyCompacts.dist_eq]
    apply Metric.hausdorffDist_le_of_infDist dist_nonneg
    · intro x hx
      have h := ContinuousMap.dist_apply_le_dist (f := infDistMap K) (g := infDistMap L) x
      change dist (Metric.infDist x (K : Set ClosedDisk))
        (Metric.infDist x (L : Set ClosedDisk)) ≤ _ at h
      rwa [Metric.infDist_zero_of_mem hx, dist_zero_left, Real.norm_eq_abs,
        abs_of_nonneg Metric.infDist_nonneg] at h
    · intro x hx
      have h := ContinuousMap.dist_apply_le_dist (f := infDistMap K) (g := infDistMap L) x
      change dist (Metric.infDist x (K : Set ClosedDisk))
        (Metric.infDist x (L : Set ClosedDisk)) ≤ _ at h
      rwa [Metric.infDist_zero_of_mem hx, dist_zero_right, Real.norm_eq_abs,
        abs_of_nonneg Metric.infDist_nonneg] at h

/-- The Borel σ-algebra of the Hausdorff hyperspace is induced by distance functions. -/
theorem borel_eq_comap_infDistMap :
    borel (NonemptyCompacts ClosedDisk) =
      (borel C(ClosedDisk, ℝ)).comap infDistMap :=
  (congrArg (@borel (NonemptyCompacts ClosedDisk))
    isometry_infDistMap.isEmbedding.eq_induced).trans borel_comap

/-- A map into the hyperspace is Borel when all its distance functions are measurable. -/
theorem measurable_of_measurable_infDist {α : Type*} [MeasurableSpace α]
    {F : α → NonemptyCompacts ClosedDisk}
    (h : ∀ x : ClosedDisk, Measurable fun a => Metric.infDist x (F a : Set ClosedDisk)) :
    @Measurable α (NonemptyCompacts ClosedDisk) _ (borel _) F := by
  rw [measurable_iff_comap_le, borel_eq_comap_infDistMap, MeasurableSpace.comap_comp]
  exact (ContinuousMap.measurable_iff_eval.mpr h).comap_le

/-- Continuous coding is Borel for the Hausdorff hyperspace σ-algebra. -/
theorem measurable_continuousCompacts_borel :
    @Measurable C(unitInterval, ℝ) (NonemptyCompacts ClosedDisk) _ (borel _)
      continuousCompacts :=
  measurable_of_measurable_infDist fun x =>
    measurable_of_Iic fun c => (isClosed_infDist_continuousCompacts_le x c).measurableSet

end BrownianAux
end BGW.Laminations
