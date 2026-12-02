/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.Continuous

/-!
# Closedness of continuous chord coding

A continuous path has a closed minimality relation. Its raw coded set is a compact image of that
relation times the chord parameter interval, so the defining closure is redundant.
-/

@[expose] public section

open Set Filter Topology
open TopologicalSpace

namespace BGW.Laminations
namespace BrownianAux

/-- A point parametrized by a chord and a convex-combination parameter. -/
noncomputable def chordPoint (x : (unitInterval × unitInterval) × unitInterval) :
    ClosedDisk :=
  ⟨(1 - (x.2 : ℝ)) • (boundaryPoint x.1.1 : ℂ) + (x.2 : ℝ) •
      (boundaryPoint x.1.2 : ℂ),
    (convex_closedBall (0 : ℂ) 1).segment_subset (boundaryPoint x.1.1).property
      (boundaryPoint x.1.2).property ⟨1 - x.2, x.2, sub_nonneg.mpr x.2.2.2,
        x.2.2.1, sub_add_cancel _ _, rfl⟩⟩

theorem continuous_chordPoint : Continuous chordPoint := by
  unfold chordPoint
  fun_prop

/-- Membership in the raw coded set has an explicit chord parametrization. -/
theorem mem_codedSet_iff {E : Set (unitInterval × unitInterval)} {z : ClosedDisk} :
    z ∈ codedSet E ↔ ∃ p ∈ insert (0, 0) E, ∃ u : unitInterval,
      z = chordPoint (p, u) := by
  constructor
  · intro hz
    rcases hz with hz | hz
    · have hz' : z = boundaryPoint 0 := by
        apply Subtype.ext
        simpa [chord] using hz
      refine ⟨(0, 0), mem_insert _ _, 0, ?_⟩
      rw [hz']
      apply Subtype.ext
      simp [chordPoint]
    · obtain ⟨p, hz⟩ := Set.mem_iUnion.mp hz
      obtain ⟨hp, hz⟩ := Set.mem_iUnion.mp hz
      change (z : ℂ) ∈ segment ℝ (boundaryPoint p.1 : ℂ)
        (boundaryPoint p.2 : ℂ) at hz
      rw [segment_eq_image] at hz
      obtain ⟨u, hu, hzu⟩ := hz
      refine ⟨p, mem_insert_of_mem _ hp, ⟨u, hu.1, hu.2⟩, ?_⟩
      exact Subtype.ext hzu.symm
  · rintro ⟨p, hp, u, rfl⟩
    rcases hp with rfl | hp
    · apply Or.inl
      have hzero : chordPoint ((0, 0), u) = boundaryPoint 0 := by
        apply Subtype.ext
        change (1 - (u : ℝ)) • (boundaryPoint 0 : ℂ) +
          (u : ℝ) • (boundaryPoint 0 : ℂ) = boundaryPoint 0
        module
      change ((chordPoint ((0, 0), u) : ClosedDisk) : ℂ) ∈
        segment ℝ (boundaryPoint 0 : ℂ) (boundaryPoint 0 : ℂ)
      rw [segment_same]
      exact congrArg Subtype.val hzero
    · apply Or.inr
      apply Set.mem_iUnion.mpr
      refine ⟨p, Set.mem_iUnion.mpr ⟨hp, ?_⟩⟩
      exact ⟨1 - (u : ℝ), (u : ℝ), sub_nonneg.mpr u.2.2, u.2.1,
        sub_add_cancel _ _, rfl⟩

/-- The minimality relation of a continuous path is closed in the product of boundary times. -/
theorem isClosed_continuousChordRelation (f : C(unitInterval, ℝ)) :
    IsClosed (continuousChordRelation f) := by
  unfold continuousChordRelation
  apply IsClosed.inter
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · exact isClosed_eq (by fun_prop) (BGW.ContinuumTrees.Coding.continuous_intervalMin f)

/-- The raw continuous coding is compact, hence closed. -/
theorem isCompact_codedSet_continuousChordRelation (f : C(unitInterval, ℝ)) :
    IsCompact (codedSet (continuousChordRelation f)) := by
  let E := insert (0, 0) (continuousChordRelation f)
  have hE : IsCompact E := ((isClosed_continuousChordRelation f).isCompact).insert (0, 0)
  have himage : IsCompact (chordPoint '' (E ×ˢ (Set.univ : Set unitInterval))) :=
    (hE.prod isCompact_univ).image continuous_chordPoint
  convert himage using 1
  ext z
  rw [mem_codedSet_iff]
  constructor
  · rintro ⟨p, hp, u, rfl⟩
    exact ⟨(p, u), ⟨hp, mem_univ _⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.1, hx.1, x.2, rfl⟩

/-- For a continuous path, the compact coding equals the raw coded set without a closure. -/
theorem coe_continuousCompacts (f : C(unitInterval, ℝ)) :
    (continuousCompacts f : Set ClosedDisk) = codedSet (continuousChordRelation f) := by
  change closure (codedSet (continuousChordRelation f)) = _
  exact (isCompact_codedSet_continuousChordRelation f).isClosed.closure_eq

end BrownianAux
end BGW.Laminations
