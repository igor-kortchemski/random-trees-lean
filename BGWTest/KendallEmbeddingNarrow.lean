/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomGrowth.KendallEmbedding

/-!
Narrow consumer for Kendall's path embedding and stopped reversal.
-/

@[expose] public section

namespace BGW.RandomGrowth

open MeasureTheory ProbabilityTheory Filter
open BGW.Probability
open scoped ENNReal NNReal

noncomputable section

example (lam : ℝ) (hlam : 0 < lam) :
    (yuleHoldingLaw lam).map (fun ω =>
        (yuleTerminalValue lam ω, fun t : ℝ≥0 =>
          kendallPopulation lam ω (yuleTerminalValue lam ω) t)) =
      (expMeasure 1).prod poissonProcessLaw :=
  kendall_conditional_processLaw lam hlam

example (lam : ℝ) (hlam : 0 < lam) :
    poissonTimeChangedYuleLaw lam = yuleProcessLaw lam :=
  poissonTimeChangedYuleLaw_eq_yuleProcessLaw lam hlam

example : Measurable (fun π : ℕ → ℝ => fun t : ℝ≥0 => poissonPopulation π t) :=
  measurable_poissonPath

example (lam : ℝ) : Measurable (fun z : (ℕ → ℝ) × ℝ =>
    fun t : ℝ≥0 => poissonTimeChangedYule lam z.1 z.2 t) :=
  measurable_poissonTimeChangedYulePath lam

example : IsProbabilityMeasure poissonProcessLaw :=
  isProbabilityMeasure_poissonProcessLaw

example : IsProbabilityMeasure poissonYuleSourceLaw :=
  isProbabilityMeasure_poissonYuleSourceLaw

example (lam : ℝ) : Measurable (fun ω =>
    (yuleTerminalValue lam ω,
      fun t : ℝ≥0 => kendallPopulation lam ω (yuleTerminalValue lam ω) t)) :=
  measurable_kendallTerminalPath lam

example (lam : ℝ) : IsProbabilityMeasure (poissonTimeChangedYuleLaw lam) :=
  isProbabilityMeasure_poissonTimeChangedYuleLaw lam

example (t : Fin 0 → ℝ≥0) :
    poissonProcessLaw.map (fun p : ℝ≥0 → ℕ => fun i => p (t i)) =
      Measure.dirac default := by
  rw [poissonProcessLaw_map_eval_eq_poissonCylinderLaw t
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)]
  exact poissonCylinderLaw_empty _

example : poissonProcessLaw.map (fun p : ℝ≥0 → ℕ => p 0) = Measure.dirac 0 :=
  poissonProcessLaw_map_eval_zero

example (t : Fin 2 → ℝ≥0) (htpos : ∀ i, 0 < t i) (htmono : StrictMono t) :
    poissonProcessLaw.map (fun p : ℝ≥0 → ℕ => fun i => p (t i)) =
      poissonCylinderLaw (fun i => (t i : ℝ)) :=
  poissonProcessLaw_map_eval_eq_poissonCylinderLaw t htpos htmono

example : poissonProcessLaw {p : ℝ≥0 → ℕ | p 1 = 0 ∧ p 2 = 1} =
    ENNReal.ofReal (Real.exp (-2)) := by
  calc
    _ = poissonProcessLaw.map (fun p : ℝ≥0 → ℕ => fun i => p (![1, 2] i)) {![0, 1]} := by
      rw [Measure.map_apply (measurable_poissonProcessEval ![1, 2])
        (measurableSet_singleton _)]
      congr 1
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h0, h1⟩
        funext i
        fin_cases i <;> simp_all
      · intro h
        have h0 := congrFun h 0
        have h1 := congrFun h 1
        norm_num at h0 h1
        exact ⟨h0, h1⟩
    _ = poissonCylinderLaw (fun i => ((![1, 2] i : ℝ≥0) : ℝ)) {![0, 1]} := by
      rw [poissonProcessLaw_map_eval_eq_poissonCylinderLaw ![1, 2]
        (by intro i; fin_cases i <;> norm_num)
        (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)]
    _ = ENNReal.ofReal (Real.exp (-2)) := by
      rw [poissonCylinderLaw_singleton]
      norm_num [Monotone, Fin.forall_fin_two, poissonCylinderTimeGap,
        poissonCylinderCountGap, poissonMeasure_singleton, Fin.prod_univ_two]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      norm_num

private def unitGaps : ℕ → ℝ := fun _ => 1

private theorem unitGaps_partialSum (n : ℕ) :
    RealWalk.partialSum unitGaps n = (n : ℝ) := by
  simp [RealWalk.partialSum, unitGaps]

private theorem unitGaps_strictMono : StrictMono (RealWalk.partialSum unitGaps) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [unitGaps_partialSum, unitGaps_partialSum]
  exact_mod_cast Nat.lt_succ_self n

private noncomputable def logTwoHalf : ℝ≥0 := ⟨Real.log 2 / 2, by positivity⟩

private noncomputable def logTwo : ℝ≥0 := ⟨Real.log 2, Real.log_nonneg (by norm_num)⟩

example (π : ℕ → ℝ) (e : ℝ) :
    ((fun z : (ℕ → ℝ) × ℝ =>
      ((fun t : ℝ≥0 => yuleReverseStopped 1 z.1 z.2 1 t),
        (fun t : ℝ≥0 => yuleReverseStopped 1 z.1 z.2 2 t))) (π, e)) =
      ((fun t : ℝ≥0 => yuleReverseStopped 1 π e 1 t),
        (fun t : ℝ≥0 => yuleReverseStopped 1 π e 2 t)) := rfl

example (π : ℕ → ℝ) : poissonPopulationLeft π 0 = -1 :=
  poissonPopulationLeft_zero π

example (π : ℕ → ℝ) (t : ℝ) :
    poissonPopulationLeft π t + 1 = (yulePopulationLeft π t : ℤ) :=
  poissonPopulationLeft_add_one π t

example (lam e : ℝ) (π : ℕ → ℝ) (N : ℕ) (t : ℝ≥0) :
    (yuleReverseStopped lam π e N t : ℤ) =
      poissonPopulationLeft π
        (e * (Real.exp (lam *
          (kendallTime lam e (RealWalk.partialSum π N) - t)) - 1)) + 1 :=
  yuleReverseStopped_eq lam e π N t

example (lam : ℝ) (hlam : 0 < lam) :
    ∀ᵐ z ∂poissonYuleSourceLaw, Tendsto
      (fun t : ℝ≥0 => Real.exp (-lam * (t : ℝ)) *
        (poissonTimeChangedYule lam z.1 z.2 t : ℝ))
      atTop (nhds z.2) :=
  ae_tendsto_poissonTimeChangedYule_terminal lam hlam

example : yuleReverseStopped 1 unitGaps 1 2 0 = 2 := by
  have h := yuleReverseStopped_at_jump 1 1 one_pos one_pos unitGaps
    unitGaps_strictMono (N := 2) (i := 0) (by omega)
  have ht : (⟨yuleReverseJumpTime 1 unitGaps 1 2 0,
      yuleReverseJumpTime_nonneg 1 1 one_pos one_pos unitGaps
        unitGaps_strictMono.monotone⟩ : ℝ≥0) = 0 := by
    apply Subtype.ext
    simp [yuleReverseJumpTime_zero]
  exact ht ▸ h

example : yuleReverseStopped 1 unitGaps 1 1 0 = 1 := by
  have h := yuleReverseStopped_at_jump 1 1 one_pos one_pos unitGaps
    unitGaps_strictMono (N := 1) (i := 0) (by omega)
  have ht : (⟨yuleReverseJumpTime 1 unitGaps 1 1 0,
      yuleReverseJumpTime_nonneg 1 1 one_pos one_pos unitGaps
        unitGaps_strictMono.monotone⟩ : ℝ≥0) = 0 := by
    apply Subtype.ext
    simp [yuleReverseJumpTime_zero]
  exact ht ▸ h

example : yuleReverseStopped 1 unitGaps 1 1 logTwo = 0 := by
  have h := yuleReverseStopped_at_jump 1 1 one_pos one_pos unitGaps
    unitGaps_strictMono (N := 1) (i := 1) (by omega)
  have ht : (⟨yuleReverseJumpTime 1 unitGaps 1 1 1,
      yuleReverseJumpTime_nonneg 1 1 one_pos one_pos unitGaps
        unitGaps_strictMono.monotone⟩ : ℝ≥0) = logTwo := by
    apply Subtype.ext
    norm_num [logTwo, yuleReverseJumpTime_last, kendallTime, unitGaps_partialSum]
  exact ht ▸ h

example : yuleReverseStopped 1 unitGaps 1 1 logTwoHalf = 1 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK : kendallTime 1 1 (RealWalk.partialSum unitGaps 1) = Real.log 2 := by
    norm_num [kendallTime, unitGaps_partialSum]
  have hu0 : 0 < Real.exp (Real.log 2 - Real.log 2 / 2) - 1 := by
    exact sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
  have hu1 : Real.exp (Real.log 2 - Real.log 2 / 2) - 1 < 1 := by
    have h := Real.exp_lt_exp.mpr (show Real.log 2 - Real.log 2 / 2 < Real.log 2 by linarith)
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
    linarith
  rw [yuleReverseStopped, hK]
  simp only [one_mul, logTwoHalf]
  change sInf {n : ℕ | Real.exp (Real.log 2 - Real.log 2 / 2) - 1 ≤
    RealWalk.partialSum unitGaps n} = 1
  simp only [unitGaps_partialSum]
  apply le_antisymm
  · apply Nat.sInf_le
    simpa using hu1.le
  · by_contra hnot
    have hz : sInf {n : ℕ | Real.exp (Real.log 2 - Real.log 2 / 2) - 1 ≤
        (n : ℝ)} = 0 := by omega
    have hm := Nat.sInf_mem (show {n : ℕ | Real.exp (Real.log 2 - Real.log 2 / 2) - 1 ≤
      (n : ℝ)}.Nonempty from ⟨1, by simpa using hu1.le⟩)
    rw [hz] at hm
    norm_num at hm
    linarith

example : yuleReverseStopped 1 unitGaps 1 1 logTwo = 0 := by
  apply yuleReverseStopped_beyond_stop 1 1 one_pos one_pos unitGaps 1
  have hK : kendallTime 1 1 (RealWalk.partialSum unitGaps 1) = Real.log 2 := by
    norm_num [kendallTime, unitGaps_partialSum]
  change kendallTime 1 1 (RealWalk.partialSum unitGaps 1) ≤ (logTwo : ℝ)
  rw [hK]
  exact le_rfl

example (lam : ℝ) (N : ℕ) (t : ℝ≥0) :
    Measurable (fun z : (ℕ → ℝ) × ℝ => yuleReverseStopped lam z.1 z.2 N t) :=
  measurable_yuleReverseStopped lam N t

example (lam : ℝ) (N : ℕ) : Measurable (fun z : (ℕ → ℝ) × ℝ =>
    fun t : ℝ≥0 => yuleReverseStopped lam z.1 z.2 N t) :=
  measurable_yuleReverseStoppedPath lam N

example (N : ℕ) : Measurable (fun π : ℕ → ℝ =>
    fun t : ℝ≥0 => yulePureDeathPopulation π N t) :=
  measurable_yulePureDeathPath N

example : yuleReverseStoppedLaw 1 1 = yulePureDeathLaw 1 1 :=
  yule_reverseStopped_processLaw 1 one_pos 1

example : yulePureDeathPopulation unitGaps 1 0 = 1 := by
  apply yulePureDeathPopulation_zero
  simp [unitGaps]

example : yulePureDeathPopulation unitGaps 1 (1 : ℝ≥0) = 0 := by
  apply yulePureDeathPopulation_eq_zero_of_ge unitGaps 1 unitGaps_strictMono.monotone
  norm_num [unitGaps_partialSum]

example : Measurable (fun ω : ℕ → ℝ => fun t : ℝ≥0 => yulePopulation ω t) :=
  measurable_yulePath

example (lam : ℝ) (hlam : 0 < lam) : IsProbabilityMeasure (yuleProcessLaw lam) :=
  isProbabilityMeasure_yuleProcessLaw lam hlam

example : Tendsto (yulePopulation unitGaps) (nhdsWithin 1 (Set.Iio 1))
    (nhds (yulePopulationLeft unitGaps 1)) := by
  apply tendsto_yulePopulation_nhdsLT unitGaps unitGaps_strictMono zero_lt_one
  exact ⟨1, by simp [unitGaps_partialSum]⟩

end

end BGW.RandomGrowth
