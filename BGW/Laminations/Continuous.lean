/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.Basic
public import BGW.ContinuumTrees.Coding
public import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Continuous-path coding of compact disk sets

A continuous real path defines an unordered-interval minimality relation on boundary times. Its
compact disk coding is the total closure coding of that relation. Positive scalar multiplication
leaves both the relation and the coded compact set unchanged.
-/

@[expose] public section

open Set Filter Topology
open TopologicalSpace

namespace BGW.Laminations

/-- The minimality relation `f(min s t) = f(max s t) = min f` on the unordered interval between
`s` and `t`, using the existing continuous-tree interval minimum. -/
def continuousChordRelation (f : C(unitInterval, ℝ)) :
    Set (unitInterval × unitInterval) :=
  {p |
    f (min p.1 p.2) = f (max p.1 p.2) ∧
      f (min p.1 p.2) = BGW.ContinuumTrees.Coding.intervalMin f p.1 p.2}

/-- The total compact set associated with the minimality relation of a continuous path. This
definition alone makes no lamination or maximality assertion. -/
noncomputable def continuousCompacts (f : C(unitInterval, ℝ)) :
    NonemptyCompacts ClosedDisk :=
  codedCompactsOfRelation (continuousChordRelation f)

/-- Every diagonal pair satisfies the continuous minimality relation. -/
@[simp] theorem continuousChordRelation_refl
    (f : C(unitInterval, ℝ)) (s : unitInterval) :
    (s, s) ∈ continuousChordRelation f := by
  simp [continuousChordRelation, BGW.ContinuumTrees.Coding.intervalMin_self]

/-- The continuous minimality relation is symmetric in its two endpoint times. -/
@[simp] theorem continuousChordRelation_symm
    (f : C(unitInterval, ℝ)) {s t : unitInterval} :
    (s, t) ∈ continuousChordRelation f ↔ (t, s) ∈ continuousChordRelation f := by
  simp only [continuousChordRelation, Set.mem_ofPred_eq]
  simp only [min_comm s t, max_comm s t,
    BGW.ContinuumTrees.Coding.intervalMin_comm f s t]

/-- Every parametrized boundary point belongs to the compact closure coded by a continuous path,
because the diagonal supplies its degenerate chord. -/
theorem boundaryPoint_mem_continuousCompacts
    (f : C(unitInterval, ℝ)) (t : unitInterval) :
    boundaryPoint t ∈ continuousCompacts f := by
  apply subset_closure
  apply Or.inr
  apply Set.mem_iUnion.mpr
  refine ⟨(t, t), Set.mem_iUnion.mpr ⟨continuousChordRelation_refl f t, ?_⟩⟩
  exact left_mem_segment ℝ _ _

/-- Under the explicit good-path condition that the minimality chord family is noncrossing, the
compact closure coded by `f` is a geodesic lamination. -/
theorem isGeodesicLamination_continuousCompacts
    (f : C(unitInterval, ℝ)) (hf : NonCrossingFamily (continuousChordRelation f)) :
    IsGeodesicLamination (continuousCompacts f) :=
  isGeodesicLamination_codedCompactsOfRelation hf

private theorem intervalMin_smul (f : C(unitInterval, ℝ)) {c : ℝ} (hc : 0 < c) (s t) :
    BGW.ContinuumTrees.Coding.intervalMin (c • f) s t =
      c * BGW.ContinuumTrees.Coding.intervalMin f s t := by
  apply le_antisymm
  · obtain ⟨r, hr, hmin⟩ := BGW.ContinuumTrees.Coding.exists_intervalMin f s t
    calc
      BGW.ContinuumTrees.Coding.intervalMin (c • f) s t ≤ (c • f) r :=
        BGW.ContinuumTrees.Coding.intervalMin_le (c • f) s t hr
      _ = c * BGW.ContinuumTrees.Coding.intervalMin f s t := by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, hmin]
  · obtain ⟨r, hr, hmin⟩ := BGW.ContinuumTrees.Coding.exists_intervalMin (c • f) s t
    rw [hmin]
    have h := mul_le_mul_of_nonneg_left
      (BGW.ContinuumTrees.Coding.intervalMin_le f s t hr) hc.le
    simpa only [ContinuousMap.smul_apply, smul_eq_mul] using h

private theorem continuousChordRelation_smul (f : C(unitInterval, ℝ))
    {c : ℝ} (hc : 0 < c) :
    continuousChordRelation (c • f) = continuousChordRelation f := by
  ext p
  simp only [continuousChordRelation, mem_ofPred_eq, ContinuousMap.smul_apply, smul_eq_mul,
    intervalMin_smul f hc]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨mul_left_cancel₀ hc.ne' h₁, mul_left_cancel₀ hc.ne' h₂⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨congrArg (c * ·) h₁, congrArg (c * ·) h₂⟩

/-- Positive, time-independent scaling does not change the coded compact set. The scale is measured
in the same real units as `f`; no path normalization is inserted. -/
theorem continuousCompacts_smul (f : C(unitInterval, ℝ))
    {c : ℝ} (hc : 0 < c) :
    continuousCompacts (c • f) = continuousCompacts f := by
  unfold continuousCompacts
  rw [continuousChordRelation_smul f hc]

end BGW.Laminations
