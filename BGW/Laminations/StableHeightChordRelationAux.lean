/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.Continuous

/-!
# Continuous minimality relations

General ordered-membership, minimality and class-bound lemmas for continuous relations.
-/

@[expose] public section

open Set Filter Topology
open BGW.ContinuumTrees

namespace BGW.Laminations.StableHeightChordRelationAux

/-- Endpoint bounds reverse under `unitInterval.symm`. -/
theorem symm_min_max (s t : unitInterval) :
    min (unitInterval.symm t) (unitInterval.symm s) = unitInterval.symm (max s t) ∧
      max (unitInterval.symm t) (unitInterval.symm s) = unitInterval.symm (min s t) := by
  rcases le_total s t with h | h
  · have hr : unitInterval.symm t ≤ unitInterval.symm s := unitInterval.symm_le_symm.mpr h
    simp [min_eq_left h, max_eq_right h, min_eq_left hr, max_eq_right hr]
  · have hr : unitInterval.symm s ≤ unitInterval.symm t := unitInterval.symm_le_symm.mpr h
    simp [min_eq_right h, max_eq_left h, min_eq_right hr, max_eq_left hr]

/-- Ordered membership in the continuous minimality relation from a global lower bound. -/
theorem mem_continuousChordRelation_of_le (H : C(unitInterval, ℝ)) {s t : unitInterval}
    (hst : s ≤ t) (hend : H s = H t) (hmin : ∀ r ∈ Set.Icc s t, H s ≤ H r) :
    (s, t) ∈ continuousChordRelation H := by
  change H (min s t) = H (max s t) ∧ H (min s t) =
    BGW.ContinuumTrees.Coding.intervalMin H s t
  rw [min_eq_left hst, max_eq_right hst]
  refine ⟨hend, le_antisymm ?_
    (BGW.ContinuumTrees.Coding.intervalMin_le_left H s t)⟩
  obtain ⟨r, hr, heq⟩ := BGW.ContinuumTrees.Coding.exists_intervalMin H s t
  rw [heq]
  apply hmin
  simpa only [Set.uIcc_of_le hst] using hr

/-- An ordered continuous minimality chord bounds the height throughout its closed interval. -/
theorem height_le_of_mem_continuousChordRelation (H : C(unitInterval, ℝ))
    {s t : unitInterval} (hst : s ≤ t) (hp : (s, t) ∈ continuousChordRelation H)
    {r : unitInterval} (hr : r ∈ Set.Icc s t) : H s ≤ H r := by
  change H (min s t) = H (max s t) ∧ H (min s t) =
    BGW.ContinuumTrees.Coding.intervalMin H s t at hp
  rw [min_eq_left hst, max_eq_right hst] at hp
  rw [hp.2]
  apply BGW.ContinuumTrees.Coding.intervalMin_le
  simpa only [Set.uIcc_of_le hst] using hr

/-- The continuous minimality relation is transitive. -/
theorem continuousChordRelation_trans (H : C(unitInterval, ℝ)) {a b c : unitInterval}
    (hab : (a, b) ∈ continuousChordRelation H) (hbc : (b, c) ∈ continuousChordRelation H) :
    (a, c) ∈ continuousChordRelation H := by
  have hzero (x y : unitInterval) :
      (x, y) ∈ continuousChordRelation H ↔
        BGW.ContinuumTrees.Coding.codingDist H x y = 0 := by
    simp only [continuousChordRelation, Set.mem_ofPred_eq,
      BGW.ContinuumTrees.Coding.codingDist]
    rcases le_total x y with hxy | hyx
    · rw [min_eq_left hxy, max_eq_right hxy]
      have hl := BGW.ContinuumTrees.Coding.intervalMin_le_left H x y
      have hr := BGW.ContinuumTrees.Coding.intervalMin_le_right H x y
      constructor
      · rintro ⟨h₁, h₂⟩
        linarith
      · intro h
        exact ⟨by linarith, by linarith⟩
    · rw [min_eq_right hyx, max_eq_left hyx]
      have hl := BGW.ContinuumTrees.Coding.intervalMin_le_left H x y
      have hr := BGW.ContinuumTrees.Coding.intervalMin_le_right H x y
      constructor
      · rintro ⟨h₁, h₂⟩
        linarith
      · intro h
        exact ⟨by linarith, by linarith⟩
  apply (hzero a c).mpr
  have hle := BGW.ContinuumTrees.Coding.codingDist_triangle H a b c
  have hnonneg := BGW.ContinuumTrees.Coding.codingDist_nonneg H a c
  have hab0 := (hzero a b).mp hab
  have hbc0 := (hzero b c).mp hbc
  linarith

/-- A minimality chord with neither endpoint a local minimum spans its whole class. -/
theorem class_bounds_of_not_isLocalMin {H : C(unitInterval, ℝ)}
    {a b : unitInterval} (hab : a < b) (hp : (a, b) ∈ continuousChordRelation H)
    (ha : ¬ IsLocalMin H a) (hb : ¬ IsLocalMin H b)
    (r : unitInterval) (har : (a, r) ∈ continuousChordRelation H) : a ≤ r ∧ r ≤ b := by
  constructor
  · by_contra! hra
    apply ha
    have hrb := continuousChordRelation_trans H ((continuousChordRelation_symm H).mp har) hp
    have heq : H r = H a := by
      simpa only [min_eq_right hra.le, max_eq_left hra.le] using har.1
    filter_upwards [Ioo_mem_nhds hra hab] with x hx
    rw [← heq]
    exact height_le_of_mem_continuousChordRelation H (hra.trans hab).le hrb ⟨hx.1.le, hx.2.le⟩
  · by_contra! hbr
    apply hb
    have heq : H a = H b := by
      simpa only [min_eq_left hab.le, max_eq_right hab.le] using hp.1
    filter_upwards [Ioo_mem_nhds hab hbr] with x hx
    rw [← heq]
    exact height_le_of_mem_continuousChordRelation H (hab.trans hbr).le har ⟨hx.1.le, hx.2.le⟩

end BGW.Laminations.StableHeightChordRelationAux
