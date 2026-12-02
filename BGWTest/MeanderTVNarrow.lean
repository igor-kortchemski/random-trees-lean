/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.IndexOne.MeanderTV
public import BGWTest.CriticalLogTailFixture

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity

/-!
# Narrow consumer for last ladder times and the index-one meander approximation

Explicit fair and deterministic step laws check the finite-horizon conventions. The common
critical log-tail fixture checks the asymptotic interfaces, including the whole-path total
variation limit and the good-event estimate along one extracted ladder window.
-/

@[expose] public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open BGW.Analysis.RegularVariation
open scoped Topology ENNReal BigOperators

namespace BGWTest.MeanderTVNarrow

open BGW.Probability.RandomWalk
open BGW.StableTrees.Attraction (tailQuantile)
open BGW.Probability.WordStatistics (incrementLaw)
open BGW.StableTrees.IndexOne
open BGWTest.CriticalLogTailFixture

noncomputable section

/-- The fair law on the two steps `-1` and `1`. -/
noncomputable def fairStep : Measure ℤ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (-1) + (1 / 2 : ℝ≥0∞) • Measure.dirac 1

private theorem isProbabilityMeasure_fairStep : IsProbabilityMeasure fairStep := by
  constructor
  simp [fairStep]
  exact ENNReal.inv_two_add_inv_two

local instance : IsProbabilityMeasure fairStep := isProbabilityMeasure_fairStep

section Fair

private theorem fairStep_real_negOne : fairStep.real {-1} = 1 / 2 := by
  simp [fairStep, measureReal_def]

private theorem fairStep_real_one : fairStep.real {1} = 1 / 2 := by
  simp [fairStep, measureReal_def]

private theorem infinitePi_real_singleton_zero (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (z : ℤ) :
    (Measure.infinitePi fun _ : ℕ => ν).real
        (Set.pi (↑({0} : Finset ℕ) : Set ℕ) (fun _ => {z})) =
      ν.real {z} := by
  rw [measureReal_def, Measure.infinitePi_pi (μ := fun _ : ℕ => ν) (s := ({0} : Finset ℕ))
    (t := fun _ => {z}) (by simp)]
  simp [measureReal_def]

private theorem infinitePi_real_pair (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (z₀ z₁ : ℤ) :
    (Measure.infinitePi fun _ : ℕ => ν).real
        (Set.pi (↑({0, 1} : Finset ℕ) : Set ℕ) (fun i => if i = 0 then {z₀} else {z₁})) =
      ν.real {z₀} * ν.real {z₁} := by
  rw [measureReal_def, Measure.infinitePi_pi (μ := fun _ : ℕ => ν) (s := ({0, 1} : Finset ℕ))
    (t := fun i => if i = 0 then {z₀} else {z₁}) (by
      intro i hi
      split_ifs <;> measurability)]
  norm_num [ENNReal.toReal_mul]
  rfl

private theorem fair_ae_mem (s : Finset ℕ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => fairStep),
      ∀ i ∈ s, ω i = -1 ∨ ω i = 1 := by
  have hi (i : ℕ) :
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => fairStep), ω i = -1 ∨ ω i = 1 := by
    apply ae_iff.2
    have heq : {ω : ℕ → ℤ | ¬(ω i = -1 ∨ ω i = 1)} =
        (fun ω : ℕ → ℤ => ω i) ⁻¹' {z : ℤ | z ≠ -1 ∧ z ≠ 1} := by
      ext ω
      simp
    rw [heq, ← Measure.map_apply (measurable_pi_apply i) MeasurableSet.of_discrete,
      Measure.infinitePi_map_eval]
    simp [fairStep]
  exact s.eventually_all.2 fun i _ => hi i

private theorem fair_survivalTail_two : survivalTail fairStep 2 = 1 / 2 := by
  rw [survivalTail]
  have hae : {ω : ℕ → ℤ | ∀ k < 2, 0 ≤ ∑ i ∈ Finset.range k, ω i} =ᵐ[
      Measure.infinitePi fun _ : ℕ => fairStep]
      (Set.pi (↑({0} : Finset ℕ) : Set ℕ) (fun _ => {1})) := by
    filter_upwards [fair_ae_mem {0}] with ω hω
    have h0 := hω 0 (by simp)
    simp only [Set.mem_pi, Finset.mem_coe, Finset.mem_singleton, forall_eq,
      Set.mem_singleton_iff]
    change (∀ k < 2, 0 ≤ ∑ i ∈ Finset.range k, ω i) = (ω 0 = 1)
    apply propext
    constructor
    · intro h
      have h1 := h 1 (by omega)
      simp only [Finset.sum_range_one] at h1
      rcases h0 with hneg | hpos
      · simp [hneg] at h1
      · exact hpos
    · intro h k hk
      interval_cases k <;> simp [h]
  rw [measureReal_congr hae, infinitePi_real_singleton_zero, fairStep_real_one]

private theorem fair_survivalTail_three : survivalTail fairStep 3 = 1 / 2 := by
  rw [survivalTail]
  have hae : {ω : ℕ → ℤ | ∀ k < 3, 0 ≤ ∑ i ∈ Finset.range k, ω i} =ᵐ[
      Measure.infinitePi fun _ : ℕ => fairStep]
      (Set.pi (↑({0} : Finset ℕ) : Set ℕ) (fun _ => {1})) := by
    filter_upwards [fair_ae_mem {0, 1}] with ω hω
    have h0 := hω 0 (by simp)
    have h1 := hω 1 (by simp)
    simp only [Set.mem_pi, Finset.mem_coe, Finset.mem_singleton, forall_eq,
      Set.mem_singleton_iff]
    change (∀ k < 3, 0 ≤ ∑ i ∈ Finset.range k, ω i) = (ω 0 = 1)
    apply propext
    constructor
    · intro h
      have hpos := h 1 (by omega)
      simp only [Finset.sum_range_one] at hpos
      rcases h0 with hneg | hpos0
      · simp [hneg] at hpos
      · exact hpos0
    · intro h k hk
      rcases h1 with h1 | h1 <;> interval_cases k <;>
        simp [h, h1, Finset.sum_range_succ]
  rw [measureReal_congr hae, infinitePi_real_singleton_zero, fairStep_real_one]

private theorem fair_weakLadderTail_one : weakLadderTail fairStep 1 = 1 / 2 := by
  rw [weakLadderTail]
  have hae : {ω : ℕ → ℤ | ∀ k < 1, walkPath ω (k + 1) < 0} =ᵐ[
      Measure.infinitePi fun _ : ℕ => fairStep]
      (Set.pi (↑({0} : Finset ℕ) : Set ℕ) (fun _ => {-1})) := by
    filter_upwards [fair_ae_mem {0}] with ω hω
    have h0 := hω 0 (by simp)
    rcases h0 with h0 | h0 <;> simp [walkPath, h0]
  rw [measureReal_congr hae, infinitePi_real_singleton_zero, fairStep_real_negOne]

private theorem fair_weakLadderTail_two : weakLadderTail fairStep 2 = 1 / 4 := by
  rw [weakLadderTail]
  have hae : {ω : ℕ → ℤ | ∀ k < 2, walkPath ω (k + 1) < 0} =ᵐ[
      Measure.infinitePi fun _ : ℕ => fairStep]
      Set.pi (↑({0, 1} : Finset ℕ) : Set ℕ) (fun i => if i = 0 then {-1} else {-1}) := by
    filter_upwards [fair_ae_mem {0, 1}] with ω hω
    have h0 := hω 0 (by simp)
    have h1 := hω 1 (by simp)
    simp only [Set.mem_pi, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
      forall_eq_or_imp, forall_eq, Set.mem_singleton_iff, ite_true]
    change (∀ k < 2, walkPath ω (k + 1) < 0) = (ω 0 = -1 ∧ ω 1 = -1)
    apply propext
    constructor
    · intro h
      have hneg0 := h 0 (by omega)
      have hneg1 := h 1 (by omega)
      simp [walkPath, Finset.sum_range_succ] at hneg0 hneg1
      have hz0 : ω 0 = -1 := by rcases h0 with hneg | hpos <;> omega
      have hz1 : ω 1 = -1 := by rcases h1 with hneg | hpos <;> omega
      exact ⟨hz0, hz1⟩
    · rintro ⟨hz0, hz1⟩ k hk
      interval_cases k <;> simp [walkPath, hz0, hz1, Finset.sum_range_succ]
  rw [measureReal_congr hae, infinitePi_real_pair, fairStep_real_negOne]
  norm_num

example :
    (Measure.infinitePi fun _ : ℕ => fairStep).real {ω | lastWeakLadder 2 ω = 0} = 1 / 4 ∧
      (Measure.infinitePi fun _ : ℕ => fairStep).real {ω | lastWeakLadder 2 ω = 0} =
        survivalTail fairStep 1 * weakLadderTail fairStep 2 := by
  rw [lastWeakLadder_law fairStep (by omega), survivalTail_one, fair_weakLadderTail_two]
  norm_num

example :
    (Measure.infinitePi fun _ : ℕ => fairStep).real {ω | lastWeakLadder 2 ω = 1} = 1 / 4 ∧
      (Measure.infinitePi fun _ : ℕ => fairStep).real {ω | lastWeakLadder 2 ω = 1} =
        survivalTail fairStep 2 * weakLadderTail fairStep 1 := by
  rw [lastWeakLadder_law fairStep (by omega), fair_survivalTail_two,
    fair_weakLadderTail_one]
  norm_num

example :
    (Measure.infinitePi fun _ : ℕ => fairStep).real {ω | lastWeakLadder 2 ω = 2} = 1 / 2 ∧
      (Measure.infinitePi fun _ : ℕ => fairStep).real {ω | lastWeakLadder 2 ω = 2} =
        survivalTail fairStep 3 * weakLadderTail fairStep 0 := by
  rw [lastWeakLadder_law fairStep (by omega), fair_survivalTail_three,
    weakLadderTail_zero]
  norm_num

end Fair

section Dirac

private theorem lastWeakLadder_negOne (n : ℕ) :
    lastWeakLadder n (fun _ => -1) = 0 := by
  rw [lastWeakLadder_eq_iff]
  refine ⟨Nat.zero_le n, ?_, ?_⟩
  · intro k hk
    have hk0 : k = 0 := by omega
    subst k
    rfl
  · intro k hk h0k
    have hkpos : (0 : ℤ) < k := by exact_mod_cast h0k
    simp only [walkPath, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_neg, mul_one]
    simpa using (neg_lt_zero.mpr hkpos)

private theorem lastWeakLadder_one (n : ℕ) :
    lastWeakLadder n (fun _ => 1) = n := by
  rw [lastWeakLadder_eq_iff]
  refine ⟨le_rfl, ?_, ?_⟩
  · intro k hk
    simp only [walkPath, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact_mod_cast hk
  · intro k hk hnk
    omega

example (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ => Measure.dirac (-1 : ℤ)).real
      {ω | lastWeakLadder n ω = 0} = 1 := by
  have hm : MeasurableSet {ω : ℕ → ℤ | lastWeakLadder n ω = 0} :=
    measurable_lastWeakLadder n (measurableSet_singleton 0)
  simp [measureReal_def, hm, lastWeakLadder_negOne]

example (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ => Measure.dirac (1 : ℤ)).real
      {ω | lastWeakLadder n ω = n} = 1 := by
  have hm : MeasurableSet {ω : ℕ → ℤ | lastWeakLadder n ω = n} :=
    measurable_lastWeakLadder n (measurableSet_singleton n)
  simp [measureReal_def, hm, lastWeakLadder_one]

end Dirac

private theorem measurable_lastWeakLadder_div (n : ℕ) :
    Measurable (fun ω : ℕ → ℤ => (lastWeakLadder n ω : ℝ) / (n : ℝ)) := by
  have hcast : Measurable (fun m : ℕ => (m : ℝ)) := measurable_of_countable _
  exact (hcast.comp (measurable_lastWeakLadder n)).div_const n

private theorem tendsto_lastWeakLadder_le_half (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (htail : Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => ν).real
      {ω | (1 / 2 : ℝ) < (lastWeakLadder n ω : ℝ) / (n : ℝ)}) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => ν).real
      {ω | (lastWeakLadder n ω : ℝ) / (n : ℝ) ≤ 1 / 2}) atTop (𝓝 1) := by
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub htail
  simp only [sub_zero] at hlim
  apply hlim.congr'
  filter_upwards [] with n
  have hm : MeasurableSet {ω : ℕ → ℤ |
      (1 / 2 : ℝ) < (lastWeakLadder n ω : ℝ) / (n : ℝ)} :=
    measurableSet_lt measurable_const (measurable_lastWeakLadder_div n)
  rw [show {ω : ℕ → ℤ | (lastWeakLadder n ω : ℝ) / (n : ℝ) ≤ 1 / 2} =
      {ω | (1 / 2 : ℝ) < (lastWeakLadder n ω : ℝ) / (n : ℝ)}ᶜ by
        ext ω
        simp,
    measureReal_compl hm, probReal_univ]

section CoordinateLaws

private theorem oneBigJumpAtLaw_real_jump (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (γ : ℝ) (n k : ℕ) (z : ℤ) :
    (oneBigJumpAtLaw ν γ n k).toMeasure.real {ω | ω k = z} =
      (tailStepLaw ν (γ * n)).toMeasure.real {z} := by
  have hm : MeasurableSet {ω : ℕ → ℤ | ω k = z} :=
    measurableSet_eq_fun (measurable_pi_apply k) measurable_const
  rw [oneBigJumpAtLaw_toMeasure, map_measureReal_apply (measurable_spliceIncrements k) hm]
  have heq : (fun q : (ℕ → ℤ) × ℤ × (ℕ → ℤ) =>
      spliceIncrements k q.1 q.2.1 q.2.2) ⁻¹' {ω | ω k = z} =
      (Set.univ : Set (ℕ → ℤ)) ×ˢ ({z} ×ˢ Set.univ) := by
    ext ⟨a, x, b⟩
    simp [spliceIncrements]
  rw [heq, measureReal_prod_prod, measureReal_prod_prod, probReal_univ, one_mul,
    probReal_univ, mul_one]

private theorem oneBigJumpAtLaw_real_suffix (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (γ : ℝ) (n k i : ℕ) (z : ℤ) :
    (oneBigJumpAtLaw ν γ n k).toMeasure.real {ω | ω (k + i + 1) = z} =
      (iidStepLaw ν).toMeasure.real {ω | ω i = z} := by
  have hm : MeasurableSet {ω : ℕ → ℤ | ω (k + i + 1) = z} :=
    measurableSet_eq_fun (measurable_pi_apply (k + i + 1)) measurable_const
  rw [oneBigJumpAtLaw_toMeasure, map_measureReal_apply (measurable_spliceIncrements k) hm]
  have heq : (fun q : (ℕ → ℤ) × ℤ × (ℕ → ℤ) =>
      spliceIncrements k q.1 q.2.1 q.2.2) ⁻¹' {ω | ω (k + i + 1) = z} =
      (Set.univ : Set (ℕ → ℤ)) ×ˢ (Set.univ ×ˢ {ω | ω i = z}) := by
    ext ⟨a, x, b⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ,
      true_and, spliceIncrements_apply_add]
  rw [heq, measureReal_prod_prod, measureReal_prod_prod]
  simp only [probReal_univ, one_mul]

private theorem oneBigJumpAtLaw_real_prefix (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (γ : ℝ) (n k i : ℕ) (hi : i < k) (z : ℤ) :
    (oneBigJumpAtLaw ν γ n k).toMeasure.real {ω | ω i = z} =
      (conditionedPathLaw ν (k + 1)).toMeasure.real {ω | ω i = z} := by
  have hm : MeasurableSet {ω : ℕ → ℤ | ω i = z} :=
    measurableSet_eq_fun (measurable_pi_apply i) measurable_const
  rw [oneBigJumpAtLaw_toMeasure, map_measureReal_apply (measurable_spliceIncrements k) hm]
  have heq : (fun q : (ℕ → ℤ) × ℤ × (ℕ → ℤ) =>
      spliceIncrements k q.1 q.2.1 q.2.2) ⁻¹' {ω | ω i = z} =
      {ω | ω i = z} ×ˢ (Set.univ : Set (ℤ × (ℕ → ℤ))) := by
    ext ⟨a, x, b⟩
    simp [spliceIncrements, hi]
  rw [heq, measureReal_prod_prod, probReal_univ, mul_one]

private theorem fair_iid_real_eval (i : ℕ) (z : ℤ) :
    (iidStepLaw fairStep).toMeasure.real {ω | ω i = z} = fairStep.real {z} := by
  rw [iidStepLaw_toMeasure]
  change (Measure.infinitePi fun _ : ℕ => fairStep).real
    ((fun ω : ℕ → ℤ => ω i) ⁻¹' {z}) = fairStep.real {z}
  rw [measureReal_def, ← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton z),
    Measure.infinitePi_map_eval, ← measureReal_def]

private theorem truncCentering_apply_zero (ν : Measure ℤ) (n : ℕ) :
    truncCentering ν (fun _ => 0) n = 0 := by
  have hzero : (fun z : ℤ => if |(z : ℝ)| ≤ 0 then (z : ℝ) else 0) =ᵐ[ν] 0 := by
    filter_upwards [] with z
    simp
  rw [truncCentering, truncMean, integral_eq_zero_of_ae hzero, mul_zero]

private theorem fair_tailStepLaw_zero_real_one :
    (tailStepLaw fairStep 0).toMeasure.real {1} = 1 := by
  have htail : fairStep {z : ℤ | 0 ≤ (z : ℝ)} ≠ 0 := by
    simp [fairStep]
  rw [tailStepLaw_toMeasure fairStep htail, measureReal_def,
    ProbabilityTheory.cond_apply MeasurableSet.of_discrete]
  have heq : {z : ℤ | 0 ≤ (z : ℝ)} ∩ {1} = {1} := by
    ext z
    simp
  rw [heq]
  have hmass : fairStep {z : ℤ | 0 ≤ (z : ℝ)} = fairStep {1} := by
    simp [fairStep]
  rw [hmass]
  have hne : fairStep {1} ≠ 0 := by simp [fairStep]
  rw [ENNReal.inv_mul_cancel hne (measure_ne_top _ _)]
  simp

private theorem fair_conditionedPathLaw_two_real_zero :
    (conditionedPathLaw fairStep 2).toMeasure.real {ω | ω 0 = 1} = 1 := by
  let μ := Measure.infinitePi fun _ : ℕ => fairStep
  have hreal : μ.real (prefixEvent 2) = 1 / 2 := by
    rw [← survivalTail_eq_measureReal_prefixEvent]
    exact fair_survivalTail_two
  have hpos : μ (prefixEvent 2) ≠ 0 := by
    rw [← measureReal_ne_zero_iff, hreal]
    norm_num
  rw [conditionedPathLaw_toMeasure fairStep hpos, measureReal_def,
    ProbabilityTheory.cond_apply (measurableSet_prefixEvent 2)]
  have heq : μ (prefixEvent 2 ∩ {ω | ω 0 = 1}) = μ (prefixEvent 2) := by
    apply measure_congr
    filter_upwards [fair_ae_mem {0}] with ω hω
    have h0 := hω 0 (by simp)
    change ((∀ k < 2, 0 ≤ walkPath ω k) ∧ ω 0 = 1) = ∀ k < 2, 0 ≤ walkPath ω k
    apply propext
    constructor
    · exact And.left
    · intro h
      refine ⟨h, ?_⟩
      have h1 := h 1 (by omega)
      rw [walkPath_succ, walkPath_zero, zero_add] at h1
      rcases h0 with hneg | hpos0
      · rw [hneg] at h1
        norm_num at h1
      · exact hpos0
  rw [heq, ENNReal.inv_mul_cancel hpos (measure_ne_top _ _)]
  simp

private theorem fair_weight_one_zero :
    (Measure.infinitePi fun _ : ℕ => fairStep).real {ω | lastWeakLadder 1 ω = 0} = 1 / 2 := by
  rw [lastWeakLadder_law fairStep (by omega), survivalTail_one, fair_weakLadderTail_one]
  norm_num

private theorem fair_weight_one_one :
    (Measure.infinitePi fun _ : ℕ => fairStep).real {ω | lastWeakLadder 1 ω = 1} = 1 / 2 := by
  rw [lastWeakLadder_law fairStep (by omega), fair_survivalTail_two, weakLadderTail_zero]
  norm_num

private theorem fair_threeBlock_real (S : Set (ℕ → ℤ)) :
    (cauchyThreeBlockLaw fairStep (fun _ => 0) 1).toMeasure.real S =
      (1 / 2) * (oneBigJumpAtLaw fairStep 0 1 0).toMeasure.real S +
        (1 / 2) * (oneBigJumpAtLaw fairStep 0 1 1).toMeasure.real S := by
  rw [cauchyThreeBlockLaw_toMeasure, Measure.sum_fintype, Fin.sum_univ_two,
    measureReal_add_apply (by
      simp only [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) (by
      simp only [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
  have h0 : ((0 : Fin 2) : ℕ) = 0 := rfl
  have h1 : ((1 : Fin 2) : ℕ) = 1 := rfl
  simp only [measureReal_ennreal_smul_apply, Fin.isValue, h0, h1,
    truncCentering_apply_zero, abs_zero]
  rw [fair_weight_one_zero, fair_weight_one_one]
  norm_num

example :
    (Measure.infinitePi fun _ : ℕ => fairStep).real {ω | lastWeakLadder 1 ω = 0} = 1 / 2 := by
  exact fair_weight_one_zero

example :
    (Measure.infinitePi fun _ : ℕ => fairStep).real {ω | lastWeakLadder 1 ω = 1} = 1 / 2 := by
  exact fair_weight_one_one

example :
    (Measure.infinitePi fun _ : ℕ => fairStep).real {ω | lastWeakLadder 1 ω = 0} +
      (Measure.infinitePi fun _ : ℕ => fairStep).real {ω | lastWeakLadder 1 ω = 1} = 1 := by
  rw [fair_weight_one_zero, fair_weight_one_one]
  norm_num

example :
    (cauchyThreeBlockLaw fairStep (fun _ => 0) 1).toMeasure.real {ω | ω 0 = 1} = 1 := by
  have hpre : (oneBigJumpAtLaw fairStep 0 1 1).toMeasure.real {ω | ω 0 = 1} =
      (conditionedPathLaw fairStep 2).toMeasure.real {ω | ω 0 = 1} :=
    oneBigJumpAtLaw_real_prefix fairStep 0 1 1 0 (by omega) 1
  have hjump : (oneBigJumpAtLaw fairStep 0 1 0).toMeasure.real {ω | ω 0 = 1} =
      (tailStepLaw fairStep 0).toMeasure.real {1} := by
    simpa using oneBigJumpAtLaw_real_jump fairStep 0 1 0 1
  rw [fair_threeBlock_real, hpre, hjump, fair_conditionedPathLaw_two_real_zero,
    fair_tailStepLaw_zero_real_one]
  norm_num

example :
    (cauchyThreeBlockLaw fairStep (fun _ => 0) 1).toMeasure.real {ω | ω 1 = 1} = 3 / 4 := by
  have hsuffix : (oneBigJumpAtLaw fairStep 0 1 0).toMeasure.real {ω | ω 1 = 1} =
      (iidStepLaw fairStep).toMeasure.real {ω | ω 0 = 1} := by
    simpa using oneBigJumpAtLaw_real_suffix fairStep 0 1 0 0 1
  have hjump : (oneBigJumpAtLaw fairStep 0 1 1).toMeasure.real {ω | ω 1 = 1} =
      (tailStepLaw fairStep 0).toMeasure.real {1} := by
    simpa using oneBigJumpAtLaw_real_jump fairStep 0 1 1 1
  rw [fair_threeBlock_real, hsuffix, hjump, fair_iid_real_eval,
    fair_tailStepLaw_zero_real_one, fairStep_real_one]
  norm_num

example :
    (cauchyThreeBlockLaw fairStep (fun _ => 0) 1).toMeasure.real {ω | ω 2 = 1} = 1 / 2 := by
  have hsuffix0 : (oneBigJumpAtLaw fairStep 0 1 0).toMeasure.real {ω | ω 2 = 1} =
      (iidStepLaw fairStep).toMeasure.real {ω | ω 1 = 1} := by
    simpa using oneBigJumpAtLaw_real_suffix fairStep 0 1 0 1 1
  have hsuffix1 : (oneBigJumpAtLaw fairStep 0 1 1).toMeasure.real {ω | ω 2 = 1} =
      (iidStepLaw fairStep).toMeasure.real {ω | ω 0 = 1} := by
    simpa using oneBigJumpAtLaw_real_suffix fairStep 0 1 1 0 1
  rw [fair_threeBlock_real, hsuffix0, hsuffix1, fair_iid_real_eval, fair_iid_real_eval,
    fairStep_real_one]
  norm_num

end CoordinateLaws

example (ν : Measure ℤ) (a : ℕ → ℝ) :
    cauchyGoodEvent ν a (fun _ => 1) 0 = ∅ := by
  ext ω
  simp [cauchyGoodEvent]

example (a : ℕ → ℝ) :
    (cauchyThreeBlockLaw fairStep a 0).toMeasure =
      ENNReal.ofReal ((Measure.infinitePi fun _ : ℕ => fairStep).real
        {ω | lastWeakLadder 0 ω = 0}) •
          (oneBigJumpAtLaw fairStep |truncCentering fairStep a 0| 1 0).toMeasure := by
  rw [cauchyThreeBlockLaw_toMeasure]
  simp

example :
    (conditionedPathLaw (Measure.dirac (-1 : ℤ)) 2).toMeasure =
      Measure.dirac (0 : ℕ → ℤ) := by
  apply conditionedPathLaw_eq_dirac
  rw [Measure.infinitePi_dirac]
  have hm : MeasurableSet (prefixEvent 2) := measurableSet_prefixEvent 2
  rw [Measure.dirac_apply' _ hm, Set.indicator_of_notMem]
  intro h
  have h1 := h 1 (by omega)
  norm_num [walkPath] at h1

example : (tailStepLaw (Measure.dirac (-1 : ℤ)) 0).toMeasure = Measure.dirac 0 := by
  classical
  simp [tailStepLaw, diracProba]


section CriticalFixture

local instance : IsProbabilityMeasure (incrementLaw criticalMeasure) := by
  unfold incrementLaw
  infer_instance

example : Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ =>
    incrementLaw criticalMeasure).real {ω |
      cauchyLambda (incrementLaw criticalMeasure) (lastWeakLadder n ω) /
        cauchyLambda (incrementLaw criticalMeasure) n ≤ 1 / 2}) atTop (𝓝 (1 / 2)) := by
  exact cauchy_lastLadder_lambda_ratio criticalIsIndexOneStepLaw criticalMeanZero
    (fun _ hx => criticalLogScale_pos hx) criticalLogScale_measurable
    criticalLogScale_slowlyVarying criticalRightTail_asymp criticalNorming
    (by norm_num) (by norm_num)

example : Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ =>
    incrementLaw criticalMeasure).real {ω |
      (1 / 2 : ℝ) < (lastWeakLadder n ω : ℝ) / (n : ℝ)}) atTop (𝓝 0) := by
  exact cauchy_lastLadder_div_tendsto_zero criticalIsIndexOneStepLaw criticalMeanZero
    (fun _ hx => criticalLogScale_pos hx) criticalLogScale_measurable
    criticalLogScale_slowlyVarying criticalRightTail_asymp criticalNorming (by norm_num)

example : Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ =>
    incrementLaw criticalMeasure).real {ω |
      (lastWeakLadder n ω : ℝ) / (n : ℝ) ≤ 1 / 2}) atTop (𝓝 1) := by
  apply tendsto_lastWeakLadder_le_half
  exact cauchy_lastLadder_div_tendsto_zero criticalIsIndexOneStepLaw criticalMeanZero
    (fun _ hx => criticalLogScale_pos hx) criticalLogScale_measurable
    criticalLogScale_slowlyVarying criticalRightTail_asymp criticalNorming (by norm_num)

example : ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
    Tendsto (fun n : ℕ => (k n : ℝ) / (n : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ =>
      incrementLaw criticalMeasure).real {ω | k n ≤ lastWeakLadder n ω}) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (cauchyThreeBlockLaw (incrementLaw criticalMeasure)
      (tailQuantile (incrementLaw criticalMeasure)) n).toMeasure.real
        (cauchyGoodEvent (incrementLaw criticalMeasure)
          (tailQuantile (incrementLaw criticalMeasure)) k n)) atTop (𝓝 1) := by
  obtain ⟨k, hk, hko, hxI⟩ := cauchy_exists_lastLadder_window criticalIsIndexOneStepLaw
    criticalMeanZero (fun _ hx => criticalLogScale_pos hx) criticalLogScale_measurable
    criticalLogScale_slowlyVarying criticalRightTail_asymp criticalNorming
  refine ⟨k, hk, hko, hxI, ?_⟩
  exact cauchyThreeBlock_mem_goodEvent_tendsto_one criticalIsIndexOneStepLaw criticalMeanZero
    (fun _ hx => criticalLogScale_pos hx) criticalLogScale_measurable
    criticalLogScale_slowlyVarying criticalRightTail_asymp criticalNorming hk hko hxI

example : Tendsto (fun n : ℕ => tvDist
    ((conditionedPathLaw (incrementLaw criticalMeasure) n).toMeasure.map walkPath)
    ((cauchyThreeBlockLaw (incrementLaw criticalMeasure)
      (tailQuantile (incrementLaw criticalMeasure)) n).toMeasure.map walkPath)) atTop (𝓝 0) := by
  exact cauchyMeander_tv criticalIsIndexOneStepLaw criticalMeanZero
    (fun _ hx => criticalLogScale_pos hx) criticalLogScale_measurable
    criticalLogScale_slowlyVarying criticalRightTail_asymp criticalNorming

end CriticalFixture

end

end BGWTest.MeanderTVNarrow
