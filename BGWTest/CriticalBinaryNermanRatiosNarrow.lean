/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.BranchingRandomWalk.CriticalBinaryNermanRatios

/-!
# Narrow consumer of the implemented critical-binary Nerman interface

Checks the public explicit denominator and ratio computations, denominator nondegeneracy, and
the common almost-sure finite/positive-line event, and both almost-sure Nerman averages, against
only the J3 module import.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

private def zeroField : ReproductionField := fun _ => (0, fun _ => 0)

private def oneChildField : ReproductionField := fun u =>
  if u = [] then (1, fun _ => -2) else (0, fun _ => 0)


private theorem tilt_pos : 0 < criticalBinaryTilt :=
  criticalBinaryTilt_pos

private theorem present_zeroField_iff (u : Address) :
    Present (tree zeroField) u ↔ u = [] := by
  cases u with
  | nil => simp
  | cons j u =>
    constructor
    · intro hu
      have hj0 := hu.1
      have hj := hu.2.1
      rw [degree_tree] at hj
      change j ≤ 0 at hj
      omega
    · intro h
      simp at h

private theorem present_oneChildField_iff (u : Address) :
    Present (tree oneChildField) u ↔ u = [] ∨ u = [1] := by
  constructor
  · intro hu
    cases u with
    | nil => exact Or.inl rfl
    | cons j u =>
      have hj : j = 1 := by
        have hj0 := hu.1
        have hj1 := hu.2.1
        rw [degree_tree] at hj1
        change j ≤ 1 at hj1
        omega
      subst j
      have hp := hu.2.2
      rw [child_tree_eq oneChildField (by norm_num [degree_tree, oneChildField])] at hp
      have hzero : subfield oneChildField 1 = zeroField := by
        funext v
        cases v <;> simp [subfield, oneChildField, zeroField]
      rw [hzero, present_zeroField_iff] at hp
      exact Or.inr (by rw [hp])
  · rintro (rfl | rfl)
    · simp
    · refine ⟨by norm_num, ?_, by simp⟩
      norm_num [degree_tree, oneChildField]

private theorem zeroFieldLine (t : ℝ) (ht : 0 ≤ t) : criticalStoppedLine t zeroField = ∅ := by
  ext u
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hu
  rcases present_zeroField_iff u |>.mp hu.1 with rfl
  have hendpoint := hu.2.2
  simp only [position_nil] at hendpoint
  linarith

private theorem zeroTiltLine (s : ℝ) (hs : 0 ≤ s) :
    criticalTiltOneStoppedLine s zeroField = ∅ := by
  rw [criticalTiltOneStoppedLine, zeroFieldLine]
  exact div_nonneg hs tilt_pos.le

private theorem zeroTiltCount (s : ℝ) (hs : 0 ≤ s) :
    criticalTiltOneStoppedLineCount s zeroField = 0 := by
  simp [criticalTiltOneStoppedLineCount, criticalStoppedLineCount,
    zeroFieldLine (s / criticalBinaryTilt) (div_nonneg hs tilt_pos.le)]

private theorem oneChildLine_one : criticalStoppedLine 1 oneChildField = {[1]} := by
  ext u
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hu
    rcases present_oneChildField_iff u |>.mp hu.1 with rfl | rfl
    · exfalso
      norm_num [criticalStoppedLine] at hu
    · rfl
  · rintro rfl
    refine ⟨present_oneChildField_iff [1] |>.mpr (Or.inr rfl), ?_, ?_⟩
    · intro k hk
      have hk0 : k = 0 := by simpa using hk
      subst k
      norm_num
    · norm_num [position, oneChildField]

private theorem oneChildTiltLine :
    criticalTiltOneStoppedLine criticalBinaryTilt oneChildField = {[1]} := by
  rw [criticalTiltOneStoppedLine, div_self tilt_pos.ne']
  exact oneChildLine_one

example : criticalLadderChild oneChildField [] [1] := by
  refine ⟨by simp, by simp, (present_oneChildField_iff [1]).mpr (Or.inr rfl), ?_, ?_⟩
  · intro k _hk hk'
    have hk1 : k < 1 := by simpa using hk'
    have hk0 : k = 0 := by omega
    subst k
    norm_num
  · norm_num [position, oneChildField]

private theorem tiltLine_of_neg {s : ℝ} (hs : s < 0) (ω : ReproductionField) :
    criticalTiltOneStoppedLine s ω = {[]} := by
  rw [criticalTiltOneStoppedLine]
  have ht : s / criticalBinaryTilt < 0 := div_neg_of_neg_of_pos hs tilt_pos
  ext u
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hu
    cases u with
    | nil => rfl
    | cons j u =>
      have hroot := hu.2.1 0 (by simp)
      simp only [List.take_zero, position_nil] at hroot
      linarith
  · rintro rfl
    exact ⟨present_nil _, by simp, by simpa using ht⟩

example (ω : ReproductionField) :
    criticalLadderGeneration ω 0 = {[]} ∧ criticalLadderPosition ω [] = 0 := by
  simp [criticalLadderGeneration, criticalLadderPosition]

private theorem zeroField_generations : ∀ n : ℕ,
    criticalLadderGeneration zeroField (n + 1) = ∅ := by
  have hone : criticalLadderGeneration zeroField 1 = ∅ := by
    rw [criticalLadderGeneration_one]
    exact zeroFieldLine 0 le_rfl
  intro n
  induction n with
  | zero => exact hone
  | succ n ih =>
    rw [criticalLadderGeneration]
    simp [ih]

example (ω : ReproductionField) (u : Address) (hu : u ∈ criticalStoppedLine 0 ω) :
    position 0 ω u < 0 := by simpa using hu.2.2

example {s : ℝ} (hs : s < 0) (ω : ReproductionField) :
    criticalTiltOneStoppedLineCount s ω = 1 := by
  rw [criticalTiltOneStoppedLineCount, criticalStoppedLineCount_eq_firstNegativeProgeny]
  exact firstNegativeProgeny_eq_one_of_neg (div_neg_of_neg_of_pos hs tilt_pos)

example {s : ℝ} (hs : s < 0) (ω : ReproductionField) :
    criticalTiltOneStoppedLineExponentialAverage s ω = Real.exp s := by
  have hc : criticalTiltOneStoppedLineCount s ω = 1 := by
    rw [criticalTiltOneStoppedLineCount, criticalStoppedLineCount_eq_firstNegativeProgeny]
    exact firstNegativeProgeny_eq_one_of_neg (div_neg_of_neg_of_pos hs tilt_pos)
  simp [criticalTiltOneStoppedLineExponentialAverage, criticalTiltOneStoppedLineExponentialSum,
    tiltLine_of_neg hs, hc]

example {s : ℝ} (hs : s < 0) (ω : ReproductionField) :
    criticalTiltOneStoppedLineRemainder s ω = -s * Real.exp s := by
  simp [criticalTiltOneStoppedLineRemainder, tiltLine_of_neg hs]

example (s : ℝ) (hs : 0 ≤ s) :
    criticalTiltOneStoppedLineCount s zeroField = 0 ∧
      criticalTiltOneStoppedLineExponentialSum s zeroField = 0 ∧
      criticalTiltOneStoppedLineRemainder s zeroField = 0 := by
  simp [criticalTiltOneStoppedLineExponentialSum, criticalTiltOneStoppedLineRemainder,
    zeroTiltLine s hs, zeroTiltCount s hs]

example : criticalTiltOneStoppedLineCount criticalBinaryTilt oneChildField = 1 := by
  rw [criticalTiltOneStoppedLineCount, div_self tilt_pos.ne']
  simp [criticalStoppedLineCount, oneChildLine_one]

example : criticalTiltOneStoppedLineExponentialSum criticalBinaryTilt oneChildField =
    Real.exp (criticalBinaryTilt - 2 * criticalBinaryTilt) := by
  simp [criticalTiltOneStoppedLineExponentialSum, oneChildTiltLine, position, oneChildField]
  ring_nf

example : criticalTiltOneStoppedLineRemainder criticalBinaryTilt oneChildField =
    (2 * criticalBinaryTilt - criticalBinaryTilt) *
      Real.exp (criticalBinaryTilt - 2 * criticalBinaryTilt) := by
  simp [criticalTiltOneStoppedLineRemainder, oneChildTiltLine, position, oneChildField]
  ring

example : criticalLadderCountCharacteristic oneChildField [] (2 * criticalBinaryTilt) = 0 := by
  classical
  have hno (v : Address) : ¬(criticalLadderChild oneChildField [] v ∧
      2 * criticalBinaryTilt < criticalLadderPosition oneChildField v -
        criticalLadderPosition oneChildField []) := by
    rintro ⟨hc, hcross⟩
    rcases present_oneChildField_iff v |>.mp hc.2.2.1 with rfl | rfl
    · simp [criticalLadderChild] at hc
    · simp only [criticalLadderPosition, position_cons, position_nil, oneChildField,
        ↓reduceIte, Nat.reduceSub, zero_add] at hcross
      nlinarith
  have hnonneg : 0 ≤ 2 * criticalBinaryTilt := mul_nonneg (by norm_num) tilt_pos.le
  simp only [criticalLadderCountCharacteristic, hnonneg, ite_true]
  have hzero (v : Address) :
      {v | criticalLadderChild oneChildField [] v ∧
        2 * criticalBinaryTilt < criticalLadderPosition oneChildField v -
          criticalLadderPosition oneChildField []}.indicator (fun _ => (1 : ℝ)) v = 0 := by
    rw [Set.indicator_of_notMem]
    exact hno v
  simp_rw [hzero]
  simp

example (ω : ReproductionField) :
    criticalTiltOneStoppedLineCount (-1) ω = firstNegativeProgeny (-1 / criticalBinaryTilt) ω ∧
      criticalTiltOneStoppedLineCount 0 ω = firstNegativeProgeny 0 ω ∧
      criticalTiltOneStoppedLineCount 1 ω = firstNegativeProgeny (1 / criticalBinaryTilt) ω := by
  simp only [criticalTiltOneStoppedLineCount, zero_div,
    criticalStoppedLineCount_eq_firstNegativeProgeny, and_self]

example (s : ℝ) (ω : ReproductionField) :
    criticalTiltOneStoppedLineCount s ω = (criticalTiltOneStoppedLine s ω).encard :=
  criticalTiltOneStoppedLineCount_eq_encard s ω

example : IsProbabilityMeasure (fieldLaw sharedShiftCriticalBinaryLaw) := inferInstance

example : Integrable (fun ξ : ℕ → ℝ => Real.exp
    (criticalBinaryTilt * firstNegativeUndershoot (walkPositions 0 ξ)))
    (Measure.infinitePi fun _ : ℕ => criticalBinaryStepLaw) :=
  integrable_criticalHighStartExpUndershoot

example : Integrable (fun ξ : ℕ → ℝ => firstNegativeUndershoot (walkPositions 0 ξ))
    (Measure.infinitePi fun _ : ℕ => criticalBinaryStepLaw) :=
  integrable_criticalHighStartUndershoot

example :
    (Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw)).map
      (fun ξ : ℕ → ℝ => firstNegativeUndershoot (walkPositions 0 ξ)) =
        expMeasure ((1 + criticalBinaryRate) / 2) :=
  criticalBinaryStepLaw_map_undershoot

example : Integrable (fun ξ : ℕ → ℝ =>
    firstNegativeUndershoot (walkPositions 0 ξ) ^ 2)
    (Measure.infinitePi fun _ : ℕ => criticalBinaryStepLaw) :=
  integrable_criticalUndershoot_sq

example : IsProbabilityMeasure criticalBinaryStepLaw := by
  let _ : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
  infer_instance

example : criticalNermanDenominator ≠ 0 :=
  ne_of_gt criticalNermanDenominator_pos

example : criticalNermanDenominator = 1 + Real.sqrt 2 := criticalNermanDenominator_eq

example : criticalNermanNumerator = Real.sqrt 2 / 2 := criticalNermanNumerator_eq

example : criticalNermanRemainderNumerator = 1 / 2 := criticalNermanRemainderNumerator_eq

example : criticalNermanRatioLimit = (Real.sqrt 2 - 1) / Real.sqrt 2 :=
  criticalNermanRatioLimit_eq

example : criticalNermanRemainderRatioLimit = (Real.sqrt 2 - 1) / 2 :=
  criticalNermanRemainderRatioLimit_eq

example : ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
    (∀ s : ℝ, criticalTiltOneStoppedLineCount s ω ≠ ⊤) ∧
      ∀ s : ℝ, 0 ≤ s → 0 < criticalTiltOneStoppedLineCount s ω :=
  ae_criticalTiltOneStoppedLineCount_finite_and_pos


example (ω : ReproductionField) : criticalLadderGeneration ω 1 = criticalStoppedLine 0 ω :=
  criticalLadderGeneration_one ω

example : criticalLadderCountCharacteristicSum (-1) zeroField = 0 ∧
    criticalLadderExponentialCharacteristicSum (-1) zeroField = 0 ∧
    criticalLadderRemainderCharacteristicSum (-1) zeroField = 0 := by
  have hladder : criticalLadderTree zeroField = {[]} := by
    ext u
    simp only [criticalLadderTree, Set.mem_iUnion, Set.mem_singleton_iff]
    constructor
    · rintro ⟨n, hn⟩
      cases n with
      | zero => simpa [criticalLadderGeneration] using hn
      | succ n => rw [zeroField_generations n] at hn; simp at hn
    · rintro rfl
      exact ⟨0, by simp [criticalLadderGeneration]⟩
  simp [criticalLadderCountCharacteristicSum, criticalLadderExponentialCharacteristicSum,
    criticalLadderRemainderCharacteristicSum, criticalLadderCountCharacteristic,
    criticalLadderExponentialCharacteristic, criticalLadderRemainderCharacteristic,
    criticalLadderPosition, hladder]

example : criticalLadderCountCharacteristicSum criticalBinaryTilt oneChildField = 1 := by
  have hfin : criticalTiltOneStoppedLineCount criticalBinaryTilt oneChildField ≠ ⊤ := by
    simp [criticalTiltOneStoppedLineCount, div_self tilt_pos.ne', criticalStoppedLineCount,
      oneChildLine_one]
  rw [criticalLadderCountCharacteristicSum_eq _ _ tilt_pos.le hfin]
  simp [criticalTiltOneStoppedLineCount, div_self tilt_pos.ne', criticalStoppedLineCount,
    oneChildLine_one]

example : criticalLadderExponentialCharacteristicSum criticalBinaryTilt oneChildField =
    criticalTiltOneStoppedLineExponentialSum criticalBinaryTilt oneChildField := by
  have hfin : criticalTiltOneStoppedLineCount criticalBinaryTilt oneChildField ≠ ⊤ := by
    simp [criticalTiltOneStoppedLineCount, div_self tilt_pos.ne', criticalStoppedLineCount,
      oneChildLine_one]
  exact criticalLadderExponentialCharacteristicSum_eq _ _ tilt_pos.le hfin

example : criticalLadderRemainderCharacteristicSum criticalBinaryTilt oneChildField =
    criticalTiltOneStoppedLineRemainder criticalBinaryTilt oneChildField := by
  have hfin : criticalTiltOneStoppedLineCount criticalBinaryTilt oneChildField ≠ ⊤ := by
    simp [criticalTiltOneStoppedLineCount, div_self tilt_pos.ne', criticalStoppedLineCount,
      oneChildLine_one]
  exact criticalLadderRemainderCharacteristicSum_eq _ _ tilt_pos.le hfin

example : criticalLadderCountCharacteristicSum 0 zeroField = 0 ∧
    criticalLadderExponentialCharacteristicSum 0 zeroField = 0 ∧
    criticalLadderRemainderCharacteristicSum 0 zeroField = 0 := by
  have hfin : criticalTiltOneStoppedLineCount 0 zeroField ≠ ⊤ := by
    simp [zeroTiltCount 0 le_rfl]
  rw [criticalLadderCountCharacteristicSum_eq _ _ le_rfl hfin,
    criticalLadderExponentialCharacteristicSum_eq _ _ le_rfl hfin,
    criticalLadderRemainderCharacteristicSum_eq _ _ le_rfl hfin]
  simp [zeroTiltCount 0 le_rfl, criticalTiltOneStoppedLineExponentialSum,
    criticalTiltOneStoppedLineRemainder, zeroTiltLine 0 le_rfl]

example (s : ℝ) (ω : ReproductionField) (hs : 0 ≤ s)
    (hfin : criticalTiltOneStoppedLineCount s ω ≠ ⊤) :
    criticalLadderCountCharacteristicSum s ω = (criticalTiltOneStoppedLineCount s ω).toReal :=
  criticalLadderCountCharacteristicSum_eq s ω hs hfin

example (s : ℝ) (ω : ReproductionField) (hs : 0 ≤ s)
    (hfin : criticalTiltOneStoppedLineCount s ω ≠ ⊤) :
    criticalLadderExponentialCharacteristicSum s ω =
      criticalTiltOneStoppedLineExponentialSum s ω :=
  criticalLadderExponentialCharacteristicSum_eq s ω hs hfin

example (s : ℝ) (ω : ReproductionField) (hs : 0 ≤ s)
    (hfin : criticalTiltOneStoppedLineCount s ω ≠ ⊤) :
    criticalLadderRemainderCharacteristicSum s ω = criticalTiltOneStoppedLineRemainder s ω :=
  criticalLadderRemainderCharacteristicSum_eq s ω hs hfin

example := integral_criticalStoppedLine_one_sub_exp
example := integral_criticalStoppedLine_neg_tiltedPosition_mul_exp
example := integral_criticalStoppedLine_sq_tiltedPosition_mul_exp

example : criticalNermanRatioLimit = criticalBinaryTilt / Real.sqrt 2 ∧
    criticalNermanRemainderRatioLimit = criticalBinaryTilt / 2 := by
  have hrho : criticalBinaryTilt = Real.sqrt 2 - 1 := criticalBinaryTilt_eq
  constructor
  · simpa [hrho] using criticalNermanRatioLimit_eq
  · simpa [hrho] using criticalNermanRemainderRatioLimit_eq


example := ae_tendsto_criticalTiltOneStoppedLineRemainder_div

example := ae_tendsto_criticalTiltOneStoppedLineExponentialAverage
example := ae_tendsto_criticalTiltOneStoppedLineRemainderAverage

-- Both almost-sure averages specialize on one event of the original field law, with the
-- limits `ρ / √2` and `ρ / 2`.
example : ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
    Tendsto (fun s : ℝ => criticalTiltOneStoppedLineExponentialAverage s ω) atTop
        (𝓝 (criticalBinaryTilt / Real.sqrt 2)) ∧
      Tendsto (fun s : ℝ => criticalTiltOneStoppedLineRemainderAverage s ω) atTop
        (𝓝 (criticalBinaryTilt / 2)) := by
  filter_upwards [ae_tendsto_criticalTiltOneStoppedLineExponentialAverage,
    ae_tendsto_criticalTiltOneStoppedLineRemainderAverage] with ω hexp hrem
  rw [criticalNermanRatioLimit_eq] at hexp
  rw [criticalNermanRemainderRatioLimit_eq] at hrem
  rw [criticalBinaryTilt_eq]
  exact ⟨hexp, hrem⟩

end BGW.BranchingRandomWalk
