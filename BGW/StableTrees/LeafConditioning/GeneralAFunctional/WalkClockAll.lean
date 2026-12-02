/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.GeneralAFunctional.WalkClock

/-!
# Arbitrary-mark clocks at unit mark mass

All coordinates are almost surely marked at unit mark mass, so the first `n`th hit is exactly `n`.
Together with the nondegenerate concentration theorem, this gives the deviation estimate at
every positive mark mass.
-/

@[expose] public section

namespace BGW.StableTrees.LeafConditioning.GeneralAFunctional

open MeasureTheory ProbabilityTheory Filter BGW
open BGW.StableTrees
open scoped ENNReal Topology

noncomputable section

/-- At unit mark mass, almost surely every offspring coordinate belongs to the mark set. -/
theorem ae_all_marked (μ : PMF ℕ) (A : Set ℕ) (hA : μ.toMeasure A = 1) :
    ∀ᵐ ω ∂iidWalk μ, ∀ i, ω i ∈ A := by
  have hi : ∀ i : ℕ, ∀ᵐ ω ∂iidWalk μ, ω i ∈ A := by
    intro i
    have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ => μ.toMeasure) i
    have hμ : ∀ᵐ x ∂μ.toMeasure, x ∈ A := by
      rw [ae_iff]
      exact (prob_compl_eq_zero_iff MeasurableSet.of_discrete).2 hA
    exact hmp.quasiMeasurePreserving.ae hμ
  exact ae_all_iff.2 hi

/-- If every coordinate is marked, the first time at which the count reaches `n` is exactly `n`,
including the genuine zero hit at `n = 0`. -/
theorem isAMarkTime_of_forall_mem {A : Set ℕ} {ω : ℕ → ℕ}
    (hω : ∀ i, ω i ∈ A) (n : ℕ) : IsAMarkTime A n ω n := by
  constructor
  · simp [walkACount, hω]
  · intro q hq
    simp [walkACount, hω, hq]

/-- Extends `isOe_aMarkTime_ratio_deviation` to unit mark mass. For every positive mark mass,
the probability of a missing first hit or a normalized deviation exceeding `n^(-1/4)` is
exponentially small at scale `1/2`. At `n = 0`, the bad event is the whole space; its probability
one is absorbed by a constant `C ≥ 1`. At unit mass it is null for every positive `n`. -/
theorem isOe_aMarkTime_ratio_deviation_all (μ : PMF ℕ) (A : Set ℕ)
    (hA : μ.toMeasure A ≠ 0) :
    IsOe (1 / 2) fun n : ℕ =>
      (iidWalk μ).real {ω | (¬ ∃ k, IsAMarkTime A n ω k) ∨
        ∃ k, IsAMarkTime A n ω k ∧
          1 / (n : ℝ) ^ (1 / 4 : ℝ) < |(k : ℝ) / n - 1 / (μ.toMeasure A).toReal|} := by
  by_cases hA1 : μ.toMeasure A = 1
  · refine ⟨1, 1, by norm_num, by norm_num, fun n => ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · calc
        _ ≤ (iidWalk μ).real Set.univ :=
          measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)
        _ = 1 := by simp
        _ = 1 * Real.exp (-1 * ((0 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) := by norm_num
    · have hnull : (iidWalk μ).real {ω |
          (¬ ∃ k, IsAMarkTime A n ω k) ∨
            ∃ k, IsAMarkTime A n ω k ∧
              1 / (n : ℝ) ^ (1 / 4 : ℝ) <
                |(k : ℝ) / n - 1 / (μ.toMeasure A).toReal|} = 0 := by
        apply (measureReal_eq_zero_iff (measure_ne_top _ _)).2
        have hae : ∀ᵐ ω ∂iidWalk μ, ¬ ((¬ ∃ k, IsAMarkTime A n ω k) ∨
            ∃ k, IsAMarkTime A n ω k ∧
              1 / (n : ℝ) ^ (1 / 4 : ℝ) <
                |(k : ℝ) / n - 1 / (μ.toMeasure A).toReal|) := by
          filter_upwards [ae_all_marked μ A hA1] with ω hω
          rintro (hmissing | ⟨k, hk, hdev⟩)
          · exact hmissing ⟨n, isAMarkTime_of_forall_mem hω n⟩
          · have hkn : k = n := hk.unique (isAMarkTime_of_forall_mem hω n)
            have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
            rw [hA1, ENNReal.toReal_one, hkn, div_self hnR] at hdev
            norm_num at hdev
            exact (not_lt_of_ge (Real.rpow_nonneg (Nat.cast_nonneg n) _)) hdev
        simpa only [not_not] using ae_iff.mp hae
      dsimp only
      rw [hnull]
      positivity
  · exact isOe_aMarkTime_ratio_deviation μ A hA hA1

end
end BGW.StableTrees.LeafConditioning.GeneralAFunctional
