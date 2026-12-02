/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Hausdorff convergence of finite rooted samples

The initial portions of a dense sequence eventually cover a compact space at each radius.
-/

open Filter Metric Set Topology

public section

namespace BGW.MetricMeasure.RootedSampledReconstruction

/-- Finite subsets containing successive prefixes of a dense sequence converge in Hausdorff
distance to the whole compact space. -/
theorem tendsto_hausdorffDist_prefix {X : Type*} [MetricSpace X] [CompactSpace X]
    (v : ℕ → X) (hv : DenseRange v) (F : ℕ → Set X)
    (hF : ∀ n k, k ≤ n → v k ∈ F n) :
    Tendsto (fun n ↦ hausdorffDist (F n) univ) atTop (𝓝 0) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hr : 0 < ε / 2 := by positivity
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun k ↦ ball (v k) (ε / 2))
    (fun _ ↦ isOpen_ball) (fun x _ ↦ by
      obtain ⟨k, hk⟩ := hv.exists_dist_lt x hr
      exact mem_iUnion.mpr ⟨k, hk⟩)
  refine ⟨s.sup id, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hausdorffDist_nonneg]
  refine (hausdorffDist_le_of_mem_dist hr.le ?_ ?_).trans_lt (by linarith)
  · intro x _
    exact ⟨x, mem_univ _, by simpa only [dist_self] using hr.le⟩
  · intro x hx
    obtain ⟨k, hk, hdx⟩ := (show ∃ k ∈ s, dist x (v k) < ε / 2 by
      simpa only [mem_iUnion, mem_ball, exists_prop] using hs hx)
    exact ⟨v k, hF n k ((Finset.le_sup (f := id) hk).trans hn), hdx.le⟩

end BGW.MetricMeasure.RootedSampledReconstruction
