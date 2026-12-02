/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.BranchingRandomWalk.CriticalDaryAHZ

/-!
# Narrow consumer for the critical deterministic d-ary AHZ interface

The examples exercise the probability instance, binary bridges, fixed-start and connected-set
limits, and concrete root-only and ternary coefficients through the home module alone.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

example (d : ℕ) (hd : 2 ≤ d) : IsProbabilityMeasure (sharedShiftCriticalDaryLaw d hd) := by
  infer_instance

example : sharedShiftCriticalDaryLaw 2 (by omega) = sharedShiftCriticalBinaryLaw := by
  rw [sharedShiftCriticalDaryLaw_two]

example (x : ℝ) (n : ℕ) :
    criticalDaryProgenyTailStart 2 (by omega) x n = criticalProgenyTailStart x n := by
  rw [criticalDaryProgenyTailStart_two]

example (x : ℝ) : criticalDaryFixedStartWeight 2 x = criticalFixedStartWeight x := by
  rw [criticalDaryFixedStartWeight_two]

example (R : ℝ) : criticalDaryRandomStartWeight 2 R = criticalRandomStartWeight R := by
  rw [criticalDaryRandomStartWeight_two]

example (A : Finset Address) :
    criticalDaryBoundaryWeight 2 A = (1 + Real.sqrt 2) *
      ∑ u : ↥(chaseEscapeBoundary A), (u.1.length : ℝ) /
        (2 * (2 - Real.sqrt 2) ^ (u.1.length - 1)) := by
  rw [criticalDaryBoundaryWeight_two]

example (A : Finset Address) (hA : IsChaseEscapeInitialSet A) (n : ℕ) :
    criticalDaryConnectedFiniteSetTail 2 (by omega) A n = chaseEscapeFiniteSetTail A n := by
  rw [criticalDaryConnectedFiniteSetTail_two A hA]

example :
    letI : IsProbabilityMeasure (tiltedStepLaw (sharedShiftCriticalDaryLaw 2 (Nat.le_refl 2))
        (sharedShiftCriticalTilt 2)) :=
      isProbabilityMeasure_tiltedStepLaw_of_eq_one _
        (by
          have hm : 1 < (offspringMean (Measure.dirac 2)).toReal := by
            norm_num [offspringMean]
          have hmean : offspringMean (Measure.dirac 2) = ((2 : ℕ) : ℝ≥0∞) := by
            simp [offspringMean]
          simpa only [sharedShiftCriticalDaryLaw, hmean, Nat.cast_ofNat] using
            exponentialIntensity_sharedShiftLaw_criticalTilt (Measure.dirac 2) hm)
    criticalFixedStartWeight 1 =
    ((2 : ℝ) - 1)⁻¹ *
      (((∫⁻ ξ, ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt 2 *
          firstNegativeUndershoot (walkPositions 0 ξ)))
          ∂Measure.infinitePi (fun _ : ℕ =>
            tiltedStepLaw (sharedShiftCriticalDaryLaw 2 (Nat.le_refl 2))
              (sharedShiftCriticalTilt 2)))).toReal - 1) *
      (stoppedRenewal (tiltedStepLaw (sharedShiftCriticalDaryLaw 2 (Nat.le_refl 2))
        (sharedShiftCriticalTilt 2)) 1).toReal *
      Real.exp (sharedShiftCriticalTilt 2 * 1) := by
  have h := criticalDaryFixedStartWeight_eq_source 2 (Nat.le_refl 2)
    (show 0 ≤ (1 : ℝ) by norm_num)
  rw [criticalDaryFixedStartWeight_two] at h
  exact h

example : ∃ C : ℝ, Tendsto (fun n : ℕ =>
    (n * Real.log n ^ 2) * criticalDaryProgenyTailStart 2 (by omega) 1 n)
      atTop (𝓝 C) :=
  ⟨criticalDaryFixedStartWeight 2 1,
    ahzCriticalDaryFixedStartTail 2 (by omega) (by norm_num)⟩

example : ∃ C : ℝ, Tendsto (fun n : ℕ =>
    (n * Real.log n ^ 2) * criticalDaryProgenyTailStart 3 (by omega) 1 n)
      atTop (𝓝 C) :=
  ⟨criticalDaryFixedStartWeight 3 1,
    ahzCriticalDaryFixedStartTail 3 (by omega) (by norm_num)⟩

private theorem narrow_binaryAHZ : AHZCriticalBinaryFixedStartTail := by
  intro x hx
  have h := ahzCriticalDaryFixedStartTail 2 (by omega) hx
  simpa only [criticalDaryProgenyTailStart_two, criticalDaryFixedStartWeight_two] using h

private theorem narrow_chaseEscapeRootLimit :
    Tendsto (fun n : ℕ => (n * Real.log n ^ 2) * chaseEscapeFiniteSetTail {[]} n)
      atTop (𝓝 ((1 + Real.sqrt 2) * ∑ u : ↥(chaseEscapeBoundary {[]}),
        (u.1.length : ℝ) / (2 * (2 - Real.sqrt 2) ^ (u.1.length - 1)))) := by
  have hA : IsChaseEscapeInitialSet {[]} :=
    (isCriticalDaryInitialSet_two _).mp (isCriticalDaryInitialSet_singleton_root 2 (by omega))
  have hnew := tendsto_criticalDaryConnectedFiniteSetTail 2 (by omega) {[]}
    (isCriticalDaryInitialSet_singleton_root 2 (by omega))
  simpa only [criticalDaryConnectedFiniteSetTail_two {[]} hA,
    criticalDaryBoundaryWeight_two, criticalDaryBoundaryWeight_two_root] using hnew

private theorem narrow_daryRootLimit_fromChaseEscape :
    Tendsto (fun n : ℕ => (n * Real.log n ^ 2) *
        criticalDaryConnectedFiniteSetTail 2 (by omega) {[]} n)
      atTop (𝓝 (criticalDaryBoundaryWeight 2 {[]})) := by
  have hA : IsChaseEscapeInitialSet {[]} :=
    (isCriticalDaryInitialSet_two _).mp (isCriticalDaryInitialSet_singleton_root 2 (by omega))
  have h := tendsto_chaseEscape_finiteSet_tail_mul {[]} hA narrow_binaryAHZ
  simpa only [criticalDaryConnectedFiniteSetTail_two {[]} hA,
    criticalDaryBoundaryWeight_two] using h

private theorem narrow_chaseEscapeTwoVertexLimit :
    let A : Finset Address := {[], [1]}
    Tendsto (fun n : ℕ => (n * Real.log n ^ 2) * chaseEscapeFiniteSetTail A n)
      atTop (𝓝 ((1 + Real.sqrt 2) * ∑ u : ↥(chaseEscapeBoundary A),
        (u.1.length : ℝ) / (2 * (2 - Real.sqrt 2) ^ (u.1.length - 1)))) := by
  let A : Finset Address := {[], [1]}
  have hAd : IsCriticalDaryInitialSet 2 A := by
    norm_num [A, IsCriticalDaryInitialSet, IsDaryAddress]
  have hA : IsChaseEscapeInitialSet A := (isCriticalDaryInitialSet_two A).mp hAd
  have hnew := tendsto_criticalDaryConnectedFiniteSetTail 2 (by omega) A hAd
  simpa only [criticalDaryConnectedFiniteSetTail_two A hA,
    criticalDaryBoundaryWeight_two] using hnew

private theorem narrow_daryTwoVertexLimit_fromChaseEscape :
    Tendsto (fun n : ℕ => (n * Real.log n ^ 2) *
        criticalDaryConnectedFiniteSetTail 2 (by omega) {[], [1]} n)
      atTop (𝓝 (criticalDaryBoundaryWeight 2 {[], [1]})) := by
  have hAd : IsCriticalDaryInitialSet 2 ({[], [1]} : Finset Address) := by
    norm_num [IsCriticalDaryInitialSet, IsDaryAddress]
  have hA : IsChaseEscapeInitialSet ({[], [1]} : Finset Address) :=
    (isCriticalDaryInitialSet_two _).mp hAd
  have h := tendsto_chaseEscape_finiteSet_tail_mul {[], [1]} hA narrow_binaryAHZ
  simpa only [criticalDaryConnectedFiniteSetTail_two {[], [1]} hA,
    criticalDaryBoundaryWeight_two] using h

private theorem narrow_ternaryBoundaryWeight :
    criticalDaryBoundaryWeight 3 ({[], [1]} : Finset Address) =
      (1 + Real.sqrt (3 / 2)) * (2 / 3 + 2 / (3 - Real.sqrt 6)) := by
  have hb : criticalDaryBoundary 3 ({[], [1]} : Finset Address) =
      {[2], [3], [1, 1], [1, 2], [1, 3]} := by
    decide
  rw [criticalDaryBoundaryWeight, hb, ← Finset.sum_attach]
  norm_num [Finset.sum_insert, Finset.sum_singleton]
  left
  rw [Finset.sum_image]
  · norm_num
    have hs : ({[1, 3]} : Finset Address).attach = {⟨[1, 3], by simp⟩} := by
      ext x
      simp [Subtype.ext_iff]
      exact Finset.mem_singleton.mp x.property
    rw [hs]
    norm_num
    ring_nf
    rw [show (9 : ℝ) - Real.sqrt 6 * 3 = 3 * (3 - Real.sqrt 6) by ring,
      mul_inv_rev]
    ring
  · intro x _ y _ h
    apply Subtype.ext
    injection h

example : Tendsto (fun n : ℕ => (n * Real.log n ^ 2) *
    criticalDaryConnectedFiniteSetTail 3 (by omega) {[]} n) atTop
    (𝓝 (1 + Real.sqrt ((3 : ℝ) / ((3 : ℝ) - 1)))) := by
  have h := tendsto_criticalDaryConnectedFiniteSetTail 3 (by omega) {[]}
    (isCriticalDaryInitialSet_singleton_root 3 (by omega))
  rwa [criticalDaryBoundaryWeight_root 3 (by omega)] at h

example : Tendsto (fun n : ℕ => (n * Real.log n ^ 2) *
    criticalDaryConnectedFiniteSetTail 3 (by omega) {[], [1]} n) atTop
    (𝓝 ((1 + Real.sqrt (3 / 2)) * (2 / 3 + 2 / (3 - Real.sqrt 6)))) := by
  have hA : IsCriticalDaryInitialSet 3 ({[], [1]} : Finset Address) := by
    norm_num [IsCriticalDaryInitialSet, IsDaryAddress]
  have h := tendsto_criticalDaryConnectedFiniteSetTail 3 (by omega) _ hA
  rwa [narrow_ternaryBoundaryWeight] at h

example {R : ℝ} (hR : R ≤ 0) : criticalDaryRandomStartWeight 2 R = 0 := by
  rw [criticalDaryRandomStartWeight_eq 2 (by omega), max_eq_right hR]
  ring

example (d : ℕ) (hd : 2 ≤ d) :
    criticalDaryBoundaryWeight d {[]} =
      1 + Real.sqrt ((d : ℝ) / ((d : ℝ) - 1)) :=
  criticalDaryBoundaryWeight_root d hd

end BGW.BranchingRandomWalk
