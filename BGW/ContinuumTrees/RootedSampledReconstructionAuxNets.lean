/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Topology.MetricSpace.Cover
public import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# Countable covering tests for rooted sampled reconstruction

Compactness and density can both be tested on a fixed dense family.
-/

open Set Metric

public section

namespace BGW.MetricMeasure.RootedSampledReconstruction

/-- Finite nets for a dense family test compactness in a complete metric space. -/
theorem compactSpace_iff_finite_cover {X I : Type*} [MetricSpace X] [CompleteSpace X]
    {f : I → X} (hf : DenseRange f) :
    CompactSpace X ↔ ∀ n : ℕ, ∃ s : Finset I, ∀ i, ∃ j ∈ s,
      dist (f i) (f j) < 1 / (n + 1 : ℝ) := by
  constructor
  · intro h n
    let r : ℝ := 1 / (n + 1 : ℝ)
    have hr : 0 < r := by dsimp [r]; positivity
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun j ↦ ball (f j) r)
      (fun _ ↦ isOpen_ball) (fun x _ ↦ by
        obtain ⟨j, hj⟩ := hf.exists_dist_lt x hr
        exact mem_iUnion.mpr ⟨j, hj⟩)
    exact ⟨s, fun i ↦ by
      simpa only [r, mem_iUnion, mem_ball, exists_prop] using hs (mem_univ (f i))⟩
  · intro h
    refine ⟨isCompact_iff_totallyBounded_isComplete.mpr
      ⟨?_, completeSpace_iff_isComplete_univ.mp inferInstance⟩⟩
    rw [← hf.closure_range]
    apply TotallyBounded.closure
    apply Metric.totallyBounded_iff.mpr
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨s, hs⟩ := h n
    refine ⟨f '' (s : Set I), s.finite_toSet.image _, ?_⟩
    rintro _ ⟨i, rfl⟩
    obtain ⟨j, hj, hij⟩ := hs i
    exact mem_iUnion.mpr ⟨f j, mem_iUnion.mpr ⟨mem_image_of_mem f hj, hij.trans hn⟩⟩

/-- Approximating every point of a dense family at each reciprocal radius tests density. -/
theorem denseRange_iff_cover_dense {X I J : Type*} [MetricSpace X]
    {f : I → X} (hf : DenseRange f) (g : J → X) :
    DenseRange g ↔ ∀ n : ℕ, ∀ i, ∃ j, dist (f i) (g j) < 1 / (n + 1 : ℝ) := by
  constructor
  · intro hg n i
    exact hg.exists_dist_lt (f i) (by positivity)
  · intro h
    have hsub : range f ⊆ closure (range g) := by
      rintro _ ⟨i, rfl⟩
      apply Metric.mem_closure_iff.mpr
      intro ε hε
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨j, hj⟩ := h n i
      exact ⟨g j, mem_range_self j, hj.trans hn⟩
    intro x
    exact closure_minimal hsub isClosed_closure (hf x)

end BGW.MetricMeasure.RootedSampledReconstruction
