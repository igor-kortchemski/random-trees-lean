/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.BridgeConvergence.TiltedA2

/-!
# Narrow moving-bridge checks

Fair-Bernoulli exponential tilt masses, zero-tilt recovery, and a size-two moving-bridge
identification with nonzero tilt.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace BGWTest.TiltedA2Narrow

open BGW.Probability
open BGW.Probability.BridgeConvergence
open BGW.Skorokhod
open BGW.Probability.WeightedBridge

private noncomputable def bernoulliHalf : PMF ℕ :=
  (PMF.ofFintype (fun b : Bool => cond b (1 / 2 : ℝ≥0∞) (1 / 2 : ℝ≥0∞))
    (by simpa [two_mul, one_div] using (ENNReal.add_halves (1 : ℝ≥0∞)))).map
    (fun b => cond b 1 0)

private theorem bernoulliHalf_exponentialSummable (θ : ℝ) :
    Summable (fun k : ℕ => Real.exp (θ * (k : ℝ)) * (bernoulliHalf k).toReal) := by
  apply summable_of_ne_finset_zero (s := {0, 1})
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  have hb : bernoulliHalf k = 0 := by
    simp [bernoulliHalf, PMF.map_apply, hk.1, hk.2]
  simp [hb]

private theorem bernoulliHalf_exponentialWeights_zero (θ : ℝ) :
    exponentialWeights bernoulliHalf θ 0 = 1 / 2 := by
  apply NNReal.eq
  simp [exponentialWeights, WeightedBridge.tilt, stepWeights, bernoulliHalf, PMF.map_apply]
  have hp : (((⟨Real.exp θ, Real.exp_nonneg θ⟩ : ℝ≥0) ^ 0 : ℝ≥0) : ℝ) = 1 := rfl
  calc
    _ = 1 * (↑(ENNReal.toNNReal 2) : ℝ)⁻¹ := by
      exact congrArg (fun c : ℝ => c * (↑(ENNReal.toNNReal 2) : ℝ)⁻¹) hp
    _ = _ := by
      simp only [ENNReal.toNNReal_ofNat]
      norm_num

private theorem bernoulliHalf_exponentialWeights_one (θ : ℝ) :
    exponentialWeights bernoulliHalf θ 1 = ⟨Real.exp θ, Real.exp_nonneg θ⟩ / 2 := by
  apply NNReal.eq
  simp [exponentialWeights, WeightedBridge.tilt, stepWeights, bernoulliHalf, PMF.map_apply,
    div_eq_mul_inv]
  change (Real.exp θ) ^ 1 * (2 : ℝ)⁻¹ = Real.exp θ / 2
  ring

private theorem bernoulliHalf_stepTotalMass (θ : ℝ) :
    WeightedBridge.stepTotalMass (exponentialWeights bernoulliHalf θ) =
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) +
        ((⟨Real.exp θ, Real.exp_nonneg θ⟩ / 2 : ℝ≥0) : ℝ≥0∞) := by
  rw [WeightedBridge.stepTotalMass, tsum_eq_sum (s := {0, 1}) (fun k hk => ?_)]
  · simp [bernoulliHalf_exponentialWeights_zero, bernoulliHalf_exponentialWeights_one]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have hb : bernoulliHalf k = 0 := by
      simp [bernoulliHalf, PMF.map_apply, hk.1, hk.2]
    simp [exponentialWeights, WeightedBridge.tilt, stepWeights, hb]

private theorem bernoulliHalf_zeroTilt_mass_one :
    tiltedStepLaw bernoulliHalf 0 (bernoulliHalf_exponentialSummable 0) 1 = 1 / 2 := by
  rw [tiltedStepLaw_zero]
  simp [bernoulliHalf, PMF.map_apply, tsum_fintype]

private theorem exponentialWeights_zero_eq_stepWeights (k : ℕ) :
    exponentialWeights bernoulliHalf 0 k = stepWeights bernoulliHalf k := by
  apply NNReal.eq
  change 1 * (Real.exp 0) ^ k * (stepWeights bernoulliHalf k : ℝ) =
    (stepWeights bernoulliHalf k : ℝ)
  simp

private theorem bernoulliHalf_stepWeights_zero :
    stepWeights bernoulliHalf 0 = 1 / 2 := by
  rw [← exponentialWeights_zero_eq_stepWeights]
  exact bernoulliHalf_exponentialWeights_zero 0

private theorem bernoulliHalf_stepWeights_one :
    stepWeights bernoulliHalf 1 = 1 / 2 := by
  calc
    stepWeights bernoulliHalf 1 = exponentialWeights bernoulliHalf 0 1 :=
      (exponentialWeights_zero_eq_stepWeights 1).symm
    _ = ⟨Real.exp 0, Real.exp_nonneg 0⟩ / 2 := bernoulliHalf_exponentialWeights_one 0
    _ = 1 / 2 := by
      apply NNReal.eq
      change Real.exp 0 / 2 = (1 / 2 : ℝ)
      norm_num

private theorem bernoulliHalf_normalizer_two_one :
    0 < WeightedBridge.normalizer (stepWeights bernoulliHalf) 2 1 := by
  let p : WeightedBridge.Bridge 2 1 := ⟨![0, 1], by simp⟩
  rw [WeightedBridge.normalizer]
  apply Finset.sum_pos' (fun _ _ => zero_le)
  refine ⟨p, Finset.mem_univ _, ?_⟩
  simp [WeightedBridge.weight, p, Fin.prod_univ_two, bernoulliHalf_stepWeights_zero,
    bernoulliHalf_stepWeights_one]

private theorem bernoulliHalf_two_movingBridgeLaw_eq_conditionedIid :
    (movingBridgeLaw bernoulliHalf (fun _ => 1) (fun _ => 1) 2
      bernoulliHalf_normalizer_two_one : Measure (D 1 ℝ)) =
      Measure.map (fun p : Fin 2 → ℕ => movingWalkPath 1 1 2 (extendIncrements p))
        (WeightedBridge.conditionedIidMeasure (exponentialWeights bernoulliHalf 1)
          (exponentialWeights_totalMass_ne_zero bernoulliHalf 1
            (bernoulliHalf_exponentialSummable 1))
          (exponentialWeights_totalMass_ne_top bernoulliHalf 1
            (bernoulliHalf_exponentialSummable 1)) 2 1) := by
  exact movingBridgeLaw_eq_conditionedIid bernoulliHalf (fun _ => 1) (fun _ => 1)
    (fun _ => 1) (fun _ => bernoulliHalf_exponentialSummable 1) 2
    bernoulliHalf_normalizer_two_one

end BGWTest.TiltedA2Narrow
