/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.WeightedBridge.Conditioning

/-!
# Narrow checks for conditioned weighted bridges

These examples check empty vectors, singleton step support, and the two conditioned transport
laws for the geometric tilt of unit weights.
-/

@[expose] public section

namespace BGW.Probability.WeightedBridge

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal ProbabilityTheory

private def unitWeights : ℕ → ℝ≥0 := fun _ => 1

private noncomputable def geometricWeights : ℕ → ℝ≥0 :=
  tilt unitWeights 1 (1 / 2)

private theorem geometricWeights_stepTotalMass : stepTotalMass geometricWeights = 2 := by
  simp only [stepTotalMass, geometricWeights, tilt, unitWeights, one_mul, mul_one]
  have hinv : (1 - 1 / 2 : ℝ≥0)⁻¹ = 2 := by
    apply NNReal.eq
    norm_num
  refine (ENNReal.tsum_coe_eq
    (NNReal.hasSum_geometric (show (1 / 2 : ℝ≥0) < 1 by norm_num))).trans ?_
  exact congrArg (fun r : ℝ≥0 => (r : ℝ≥0∞)) hinv

private theorem geometricWeights_h0 : stepTotalMass geometricWeights ≠ 0 := by
  rw [geometricWeights_stepTotalMass]
  norm_num

private theorem geometricWeights_htop : stepTotalMass geometricWeights ≠ ∞ := by
  rw [geometricWeights_stepTotalMass]
  norm_num

private theorem normalizer_one (v : ℕ → ℝ≥0) (m : ℕ) : normalizer v 1 m = v m := by
  classical
  let p : Bridge 1 m := ⟨fun _ => m, by simp⟩
  rw [normalizer, Finset.sum_eq_single p]
  · simp [weight, p]
  · intro q _ hqp
    exfalso
    apply hqp
    apply Subtype.ext
    funext i
    have hi : q.val 0 = m := by simpa using q.property
    simpa [p, Fin.eq_zero i] using hi
  · simp

private theorem normalizer_two_one (v : ℕ → ℝ≥0) :
    normalizer v 2 1 = 2 * (v 0 * v 1) := by
  classical
  let p : Bridge 2 1 := ⟨![0, 1], by simp⟩
  let q : Bridge 2 1 := ⟨![1, 0], by simp⟩
  have hpq : p ≠ q := by
    intro h
    have h0 := congrArg (fun r : Bridge 2 1 => r.val 0) h
    norm_num [p, q] at h0
  have huniv : (Finset.univ : Finset (Bridge 2 1)) = {p, q} := by
    ext r
    simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton]
    have hr := r.property
    simp only [Fin.sum_univ_two] at hr
    have hr0 : r.val 0 = 0 ∨ r.val 0 = 1 := by omega
    rcases hr0 with hr0 | hr0
    · left
      apply Subtype.ext
      funext i
      fin_cases i
      · exact hr0
      · simpa [p] using (show r.val 1 = 1 by omega)
    · right
      apply Subtype.ext
      funext i
      fin_cases i
      · exact hr0
      · simpa [q] using (show r.val 1 = 0 by omega)
  rw [normalizer, huniv, Finset.sum_pair hpq]
  simp only [weight, p, q, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    ]
  rw [two_mul]
  ac_rfl

private theorem unitWeights_normalizer_two_one : 0 < normalizer unitWeights 2 1 := by
  let p : Bridge 2 1 := ⟨fun i => if i = 0 then 1 else 0, by simp⟩
  rw [normalizer]
  apply Finset.sum_pos' (fun _ _ => zero_le)
  exact ⟨p, Finset.mem_univ _, by simp [weight, unitWeights]⟩

private theorem unitWeights_normalizer_two_one_eq : normalizer unitWeights 2 1 = 2 := by
  rw [normalizer_two_one]
  norm_num [unitWeights]

example (v : ℕ → ℝ≥0) (hv0 : stepTotalMass v ≠ 0) (hvtop : stepTotalMass v ≠ ∞)
    (m : ℕ) :
    iidStepMeasure v hv0 hvtop 1 (sumEvent 1 m) =
      (v m : ℝ≥0∞) / stepTotalMass v ^ 1 := by
  rw [iidStepMeasure_sumEvent, normalizer_one]

example (v : ℕ → ℝ≥0) : normalizer v 2 1 = 2 * (v 0 * v 1) :=
  normalizer_two_one v

example (v : ℕ → ℝ≥0) (hv0 : stepTotalMass v ≠ 0) (hvtop : stepTotalMass v ≠ ∞) :
    conditionedIidMeasure v hv0 hvtop 0 0 =
      Measure.dirac (Fin.elim0 : Fin 0 → ℕ) := by
  exact conditionedIidMeasure_empty v hv0 hvtop

example (v : ℕ → ℝ≥0) (hv0 : stepTotalMass v ≠ 0) (hvtop : stepTotalMass v ≠ ∞) :
    conditionedIidMeasure v hv0 hvtop 0 1 = 0 := by
  apply conditionedIidMeasure_eq_zero v hv0 hvtop 0 1
  exact normalizer_empty_of_ne_zero v (by norm_num)

private noncomputable def singletonOne : ℕ → ℝ≥0 := Set.indicator {1} 1

private theorem singletonOne_stepTotalMass : stepTotalMass singletonOne = 1 := by
  simp [stepTotalMass, singletonOne, Set.indicator, apply_ite]

private theorem singletonOne_h0 : stepTotalMass singletonOne ≠ 0 := by
  rw [singletonOne_stepTotalMass]
  norm_num

private theorem singletonOne_htop : stepTotalMass singletonOne ≠ ∞ := by
  rw [singletonOne_stepTotalMass]
  norm_num

private theorem singletonOne_normalizer_one_one : 0 < normalizer singletonOne 1 1 := by
  let p : Bridge 1 1 := ⟨fun _ => 1, by simp⟩
  rw [normalizer]
  apply Finset.sum_pos' (fun _ _ => zero_le)
  exact ⟨p, Finset.mem_univ _, by simp [weight, singletonOne, Set.indicator, p]⟩

private theorem singletonOne_normalizer_one_two : normalizer singletonOne 1 2 = 0 := by
  rw [normalizer_eq_zero_iff]
  intro p
  simp only [weight, Fin.prod_univ_one]
  have hp : p.val 0 = 2 := by simpa using p.property
  simp [hp, singletonOne, Set.indicator]

private theorem unitWeights_increment_atom :
    ((law unitWeights 2 1 unitWeights_normalizer_two_one).map
      (fun p : Bridge 2 1 => p.val)).toMeasure {![0, 1]} = 1 / 2 := by
  classical
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.map_apply,
    tsum_fintype]
  let p : Bridge 2 1 := ⟨![0, 1], by simp⟩
  rw [Finset.sum_eq_single p]
  · rw [ite_eq_left rfl, law_apply, unitWeights_normalizer_two_one_eq]
    norm_num [weight, unitWeights, p, Fin.prod_univ_two]
  · intro q _ hqp
    have hne : (![0, 1] : Fin 2 → ℕ) ≠ q.val := by
      intro heq
      apply hqp
      exact Subtype.ext heq.symm
    simp [hne]
  · simp

private theorem unitWeights_position_atom :
    (positionLaw unitWeights 2 1 unitWeights_normalizer_two_one).toMeasure
      {partialSums 2 (![0, 1] : Fin 2 → ℕ)} = 1 / 2 := by
  classical
  let p : Bridge 2 1 := ⟨![0, 1], by simp⟩
  rw [← position_eq_partialSums p]
  unfold positionLaw
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.map_apply,
    tsum_fintype]
  rw [Finset.sum_eq_single p]
  · rw [ite_eq_left rfl, law_apply, unitWeights_normalizer_two_one_eq]
    norm_num [weight, unitWeights, p, Fin.prod_univ_two]
  · intro q _ hqp
    have hne : position p ≠ position q := by
      intro heq
      apply hqp
      apply (positionEquiv 2 1).injective
      exact Subtype.ext heq.symm
    simp [hne]
  · simp

example : IsProbabilityMeasure
    (conditionedIidMeasure singletonOne singletonOne_h0 singletonOne_htop 1 1) := by
  exact isProbabilityMeasure_conditionedIidMeasure singletonOne singletonOne_h0
    singletonOne_htop 1 1 singletonOne_normalizer_one_one

example : conditionedIidMeasure singletonOne singletonOne_h0 singletonOne_htop 1 2 = 0 := by
  exact conditionedIidMeasure_eq_zero singletonOne singletonOne_h0 singletonOne_htop 1 2
    singletonOne_normalizer_one_two

example :
    conditionedIidMeasure geometricWeights geometricWeights_h0 geometricWeights_htop 2 1
        {![0, 1]} =
      ((law unitWeights 2 1 unitWeights_normalizer_two_one).map
        (fun p : Bridge 2 1 => p.val)).toMeasure {![0, 1]} := by
  unfold geometricWeights
  rw [map_val_law_toMeasure_eq_conditionedIidMeasure_tilt unitWeights
    (by norm_num) (by norm_num) geometricWeights_h0 geometricWeights_htop 2 1
    unitWeights_normalizer_two_one]

example :
    conditionedIidMeasure geometricWeights geometricWeights_h0 geometricWeights_htop 2 1
      {![0, 1]} = 1 / 2 := by
  unfold geometricWeights
  rw [← map_val_law_toMeasure_eq_conditionedIidMeasure_tilt unitWeights
    (by norm_num) (by norm_num) geometricWeights_h0 geometricWeights_htop 2 1
    unitWeights_normalizer_two_one]
  exact unitWeights_increment_atom

example : (positionLaw unitWeights 2 1 unitWeights_normalizer_two_one).toMeasure
      {partialSums 2 (![0, 1] : Fin 2 → ℕ)} =
    (conditionedIidMeasure geometricWeights geometricWeights_h0 geometricWeights_htop 2 1).map
      (partialSums 2) {partialSums 2 (![0, 1] : Fin 2 → ℕ)} := by
  unfold geometricWeights
  rw [positionLaw_toMeasure_eq_map_conditionedIidMeasure_tilt unitWeights
    (by norm_num) (by norm_num) geometricWeights_h0 geometricWeights_htop 2 1
    unitWeights_normalizer_two_one]

example :
    (conditionedIidMeasure geometricWeights geometricWeights_h0 geometricWeights_htop 2 1).map
      (partialSums 2) {partialSums 2 (![0, 1] : Fin 2 → ℕ)} = 1 / 2 := by
  unfold geometricWeights
  rw [← positionLaw_toMeasure_eq_map_conditionedIidMeasure_tilt unitWeights
    (by norm_num) (by norm_num) geometricWeights_h0 geometricWeights_htop 2 1
    unitWeights_normalizer_two_one]
  exact unitWeights_position_atom

example :
    ((law unitWeights 2 1 unitWeights_normalizer_two_one).map
      (fun p : Bridge 2 1 => p.val)).toMeasure =
      conditionedIidMeasure geometricWeights geometricWeights_h0 geometricWeights_htop 2 1 := by
  apply map_val_law_toMeasure_eq_conditionedIidMeasure_tilt unitWeights
    (by norm_num) (by norm_num) geometricWeights_h0 geometricWeights_htop 2 1
    unitWeights_normalizer_two_one

example : (positionLaw unitWeights 2 1 unitWeights_normalizer_two_one).toMeasure =
    (conditionedIidMeasure geometricWeights geometricWeights_h0 geometricWeights_htop 2 1).map
      (partialSums 2) := by
  apply positionLaw_toMeasure_eq_map_conditionedIidMeasure_tilt unitWeights
    (by norm_num) (by norm_num) geometricWeights_h0 geometricWeights_htop 2 1
    unitWeights_normalizer_two_one

end BGW.Probability.WeightedBridge
