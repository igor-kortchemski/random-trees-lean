/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.BridgeConvergence.CriticalDriftSourceNorming

/-!
# Explicit tilt identities for the [KortchemskiMarzouk2021] narrow consumer
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace BGWTest.CriticalDriftSourceNormingNarrow.TiltFixtures

open BGW.Probability BGW.Probability.RandomWalk
open BGW.Probability.BridgeConvergence
open BGW.StableTrees.Attraction (generatingFunction)

theorem tilt_identity_one (w : ℕ → ℝ≥0) (q : ℝ≥0)
    (hq0 : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ 0)
    (hqtop : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ ∞) :
    generatingFunction (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop)) 1 = 1 := by
  have hmass : (WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q)).toReal =
      ∑' k : ℕ, (w k : ℝ) * (q : ℝ) ^ k := by
    rw [WeightedBridge.stepTotalMass, ENNReal.tsum_toReal_eq]
    · apply tsum_congr
      intro k
      simp only [WeightedBridge.tilt, one_mul, ENNReal.coe_toReal, NNReal.coe_mul,
        NNReal.coe_pow]
      ring
    · exact fun k => ENNReal.coe_ne_top
  rw [generatingFunction_stepIntegerMeasure_tilt w q hq0 hqtop (by simp)]
  simp only [mul_one]
  have hden : (∑' k : ℕ, (w k : ℝ) * (q : ℝ) ^ k) ≠ 0 := by
    intro hzero
    exact (ENNReal.toReal_ne_zero.mpr ⟨hq0, hqtop⟩) (hmass.trans hzero)
  exact div_self hden

noncomputable def bernoulliWeight (k : ℕ) : ℝ≥0 :=
  if k = 0 then 1 else if k = 1 then 1 / 2 else 0

theorem bernoulli_hq0 :
    WeightedBridge.stepTotalMass
    (WeightedBridge.tilt bernoulliWeight 1 2) ≠ 0 := by
  rw [WeightedBridge.stepTotalMass, ne_eq, ENNReal.tsum_eq_zero, not_forall]
  exact ⟨0, by simp [WeightedBridge.tilt, bernoulliWeight]⟩

theorem bernoulli_hqtop :
    WeightedBridge.stepTotalMass
    (WeightedBridge.tilt bernoulliWeight 1 2) ≠ ∞ := by
  rw [WeightedBridge.stepTotalMass, ENNReal.tsum_coe_ne_top_iff_summable]
  apply summable_of_ne_finset_zero (s := {0, 1})
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  simp [WeightedBridge.tilt, bernoulliWeight, hk.1, hk.2]

private theorem tsum_two (f : ℕ → ℝ) (hf : ∀ k, 2 ≤ k → f k = 0) :
    (∑' k, f k) = f 0 + f 1 := by
  classical
  rw [tsum_eq_sum (s := {0, 1}) (by
    intro k hk
    exact hf k (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; omega))]
  simp

theorem tilt_identity_bernoulli :
    generatingFunction (stepIntegerMeasure
      (normalizedTiltAt bernoulliWeight 2 bernoulli_hq0 bernoulli_hqtop))
    (1 / 2 : ℝ) = 3 / 4 := by
  have hN : (∑' k : ℕ, (bernoulliWeight k : ℝ) *
      ((2 : ℝ) * (1 / 2 : ℝ)) ^ k) = 3 / 2 := by
    rw [tsum_two _ (by intro k hk; simp [bernoulliWeight, show k ≠ 0 by omega,
      show k ≠ 1 by omega])]
    norm_num [bernoulliWeight]
  have hD : (∑' k : ℕ, (bernoulliWeight k : ℝ) *
      (2 : ℝ) ^ k) = 2 := by
    rw [tsum_two _ (by intro k hk; simp [bernoulliWeight, show k ≠ 0 by omega,
      show k ≠ 1 by omega])]
    norm_num [bernoulliWeight]
  rw [generatingFunction_stepIntegerMeasure_tilt bernoulliWeight 2 bernoulli_hq0 bernoulli_hqtop
    (by norm_num)]
  push_cast
  rw [hN, hD]
  norm_num

noncomputable def zeroWeight (k : ℕ) : ℝ≥0 := if k = 0 then 1 else 0

theorem zero_hq0 :
    WeightedBridge.stepTotalMass (WeightedBridge.tilt zeroWeight 1 0) ≠ 0 := by
  rw [WeightedBridge.stepTotalMass, ne_eq, ENNReal.tsum_eq_zero, not_forall]
  exact ⟨0, by simp [WeightedBridge.tilt, zeroWeight]⟩

theorem zero_hqtop :
    WeightedBridge.stepTotalMass (WeightedBridge.tilt zeroWeight 1 0) ≠ ∞ := by
  rw [WeightedBridge.stepTotalMass, ENNReal.tsum_coe_ne_top_iff_summable]
  apply summable_of_ne_finset_zero (s := {0})
  intro k hk
  simp only [Finset.mem_singleton] at hk
  simp [WeightedBridge.tilt, zeroWeight, hk]

theorem tilt_identity_zero :
    generatingFunction (stepIntegerMeasure
      (normalizedTiltAt zeroWeight 0 zero_hq0 zero_hqtop)) (1 / 2 : ℝ) = 1 := by
  have hN : (∑' k : ℕ, (zeroWeight k : ℝ) * ((0 : ℝ) * (1 / 2 : ℝ)) ^ k) = 1 := by
    rw [tsum_eq_single 0 (by intro k hk; simp [zeroWeight, hk])]
    simp [zeroWeight]
  have hD : (∑' k : ℕ, (zeroWeight k : ℝ) * (0 : ℝ) ^ k) = 1 := by
    rw [tsum_eq_single 0 (by intro k hk; simp [zeroWeight, hk])]
    simp [zeroWeight]
  rw [generatingFunction_stepIntegerMeasure_tilt zeroWeight 0 zero_hq0 zero_hqtop
    (by norm_num)]
  push_cast
  rw [hN, hD]
  norm_num

end BGWTest.CriticalDriftSourceNormingNarrow.TiltFixtures
