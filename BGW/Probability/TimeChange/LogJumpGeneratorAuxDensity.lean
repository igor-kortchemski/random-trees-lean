/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.TimeChange.LogJumpGeneratorAuxCore

import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox

/-!
# Density of the smooth compactly supported [BertoinKortchemski2016] core

Uniform smooth approximation and a compact smooth cutoff approximate every continuous function
vanishing at infinity in the uniform norm. The linear span of these tests is therefore dense.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal NNReal Topology ProbabilityTheory ZeroAtInfty

namespace BGW.Probability.TimeChange

open BGW.Skorokhod BGW.Probability.Feller

namespace LogJumpApproximation

private theorem dist_mul_bump_le {g : ℝ} {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    dist g (g * b) ≤ |g| := by
  rw [Real.dist_eq]
  calc
    |g - g * b| = |g| * (1 - b) := by
      rw [← abs_of_nonneg (sub_nonneg.mpr hb1), ← abs_mul, mul_sub, mul_one]
    _ ≤ |g| := by nlinarith [abs_nonneg g]

/-- Smooth compactly supported functions are uniformly dense in `C₀(ℝ, ℝ)`. -/
theorem dense_smoothCompactSupportCore_aux : Dense (smoothCompactSupportCore : Set C₀(ℝ, ℝ)) := by
  apply Dense.mono (s₁ := {f : C₀(ℝ, ℝ) | (f : ℝ → ℝ) ∈ smoothCompactSupportTestSet})
  · intro f hf
    exact mem_smoothCompactSupportCore_of_mem_smoothCompactSupportTestSet f hf
  · intro f
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ := ε / 6
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨g, hgdiff, hg⟩ :=
      (ZeroAtInftyContinuousMap.uniformContinuous f).exists_contDiff_dist_le hδ
    obtain ⟨R, hR⟩ := (Metric.mem_cocompact_iff_closedBall_compl_subset (0 : ℝ)).1
      (Metric.tendsto_nhds.1 (zero_at_infty f) δ hδ)
    let R' := max 1 R
    let φ : ContDiffBump (0 : ℝ) := ⟨R', R' + 1, by dsimp [R']; positivity,
      by dsimp [R']; linarith⟩
    let h : ℝ → ℝ := fun x => g x * φ x
    have hφdiff : ContDiff ℝ ∞ φ := φ.contDiff
    have hdiff : ContDiff ℝ ∞ h := hgdiff.mul hφdiff
    have hsupp : HasCompactSupport h := φ.hasCompactSupport.mul_left
    let h0 : C₀(ℝ, ℝ) := ⟨⟨h, hdiff.continuous⟩, hsupp.is_zero_at_infty⟩
    refine ⟨h0, ?_, ?_⟩
    · change ContDiff ℝ ∞ h ∧ HasCompactSupport h
      exact ⟨hdiff, hsupp⟩
    have hpoint : ∀ x, dist (f x) (h x) ≤ 3 * δ := by
      intro x
      by_cases hx : x ∈ Metric.closedBall (0 : ℝ) R
      · have hxR' : x ∈ Metric.closedBall (0 : ℝ) R' := by
          apply Metric.mem_closedBall.2
          exact (Metric.mem_closedBall.1 hx).trans (le_max_right _ _)
        rw [show h x = g x by simp [h, φ.one_of_mem_closedBall hxR']]
        exact (by simpa [dist_comm] using (hg x).le.trans (by linarith [hδ]))
      · have hfx : dist (f x) 0 < δ := hR hx
        have hg0 : dist (g x) 0 < 2 * δ := by
          calc
            dist (g x) 0 ≤ dist (g x) (f x) + dist (f x) 0 := dist_triangle _ _ _
            _ < δ + δ := add_lt_add (hg x) hfx
            _ = 2 * δ := by ring
        calc
          dist (f x) (h x) ≤ dist (f x) (g x) + dist (g x) (h x) := dist_triangle _ _ _
          _ ≤ δ + 2 * δ := by
            apply add_le_add (by simpa [dist_comm] using (hg x).le)
            exact (dist_mul_bump_le φ.nonneg φ.le_one).trans
              (by simpa [Real.dist_eq] using hg0.le)
          _ = 3 * δ := by ring
    calc
      dist f h0 = dist f.toBCF h0.toBCF := by simp
      _ ≤ 3 * δ := (BoundedContinuousFunction.dist_le (by positivity)).2 hpoint
      _ < ε := by dsimp [δ]; linarith

end LogJumpApproximation

end BGW.Probability.TimeChange
