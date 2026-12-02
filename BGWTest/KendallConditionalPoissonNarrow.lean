/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.RandomGrowth.KendallConditionalPoisson

/-!
# Narrow checks for Kendall's conditional Poisson cylinders

These examples exercise the finite-cylinder interface and both source factorizations.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section

namespace BGW.RandomGrowth

example (t : Fin 0 → ℝ) : poissonCylinderLaw t {default} = 1 := by
  rw [poissonCylinderLaw_empty]
  simp

example {k : ℕ} : poissonCylinderLaw (0 : Fin k → ℝ) {0} = 1 := by
  simp

example {k : ℕ} (q : Fin k → ℕ) (hq : q ≠ 0) :
    poissonCylinderLaw (0 : Fin k → ℝ) {q} = 0 := by
  rw [poissonCylinderLaw_zero]
  simp [hq]

example : poissonCylinderLaw (![1, 2] : Fin 2 → ℝ) {![0, 1]} =
    ENNReal.ofReal (Real.exp (-2)) := by
  rw [poissonCylinderLaw_singleton]
  norm_num [Monotone, Fin.forall_fin_two, poissonCylinderTimeGap,
    poissonCylinderCountGap, poissonMeasure_singleton, Fin.prod_univ_two]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  norm_num

example : poissonCylinderLaw (![1, 2] : Fin 2 → ℝ) {![1, 0]} = 0 := by
  rw [poissonCylinderLaw_singleton]
  norm_num [Monotone, Fin.forall_fin_two]

example (lam t : ℝ) :
    Measurable (fun z : (ℕ → ℝ) × ℝ => kendallPopulation lam z.1 z.2 t) :=
  measurable_kendallPopulation lam t

example (lam t : ℝ) : Measurable (fun ω =>
    kendallPopulation lam ω (yuleTerminalValue lam ω) t) :=
  (measurable_yuleTerminalValue lam).kendallPopulation lam t

example : kendallTime 1 1 (Real.exp 1 - 1) = 1 := by
  simp [kendallTime]

example (lam : ℝ) :
    Measurable (fun z : ℝ × ℝ => kendallTime lam z.1 z.2) :=
  measurable_kendallTime_joint lam

example {k : ℕ} (lam : ℝ) (t : Fin k → ℝ) (n : Fin k → ℕ) (B : Set ℝ)
    (hB : MeasurableSet B) :
    MeasurableSet {ω | yuleTerminalValue lam ω ∈ B ∧
      ∀ i, kendallPopulation lam ω (yuleTerminalValue lam ω) (t i) = n i - 1} := by
  convert ((measurable_yuleTerminalValue lam) hB).inter (MeasurableSet.iInter fun i =>
    ((measurable_yuleTerminalValue lam).kendallPopulation lam (t i))
      (measurableSet_singleton (n i - 1))) using 1
  ext ω
  simp

example {k : ℕ} (lam : ℝ) (t : Fin k → ℝ) (n : Fin k → ℕ) (B : Set ℝ)
    (hB : MeasurableSet B) :
    MeasurableSet {ξ | yuleClockTerminalValue lam ξ ∈ B ∧
      ∀ i, kendallPopulation lam (fun j => yuleClockGap ξ j)
        (yuleClockTerminalValue lam ξ) (t i) = n i - 1} := by
  have h := (Measurable.of_eval fun j => measurable_yuleClockGap j).prodMk
    (measurable_yuleClockTerminalValue lam)
  convert ((measurable_yuleClockTerminalValue lam) hB).inter (MeasurableSet.iInter fun i =>
    ((measurable_kendallPopulation lam (t i)).comp h) (measurableSet_singleton (n i - 1)))
    using 1
  ext ξ
  simp [Function.comp_def]

example : poissonCylinderCountGap (![0, 1] : Fin 2 → ℕ) 0 = 0 ∧
    poissonCylinderCountGap (![0, 1] : Fin 2 → ℕ) 1 = 1 := by
  decide

example : poissonCylinderLaw (![2, 3] : Fin 2 → ℝ) {![0, 1]} =
    ENNReal.ofReal (Real.exp (-3)) := by
  rw [poissonCylinderLaw_singleton]
  norm_num [Monotone, Fin.forall_fin_two, poissonCylinderTimeGap,
    poissonCylinderCountGap, poissonMeasure_singleton, Fin.prod_univ_two]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  norm_num

private theorem one_pos_real : (0 : ℝ) < 1 := one_pos

example (lam : ℝ) (hlam : 0 < lam) (t : Fin 0 → ℝ) (n : Fin 0 → ℕ)
    (B : Set ℝ) (hB : MeasurableSet B) :
    (yuleHoldingLaw lam) {ω | yuleTerminalValue lam ω ∈ B ∧
        ∀ i, kendallPopulation lam ω (yuleTerminalValue lam ω) (t i) = n i - 1} =
      expMeasure 1 B ∧
    (yuleClockSourceLaw lam hlam) {ξ | yuleClockTerminalValue lam ξ ∈ B ∧
        ∀ i, kendallPopulation lam (fun j => yuleClockGap ξ j)
          (yuleClockTerminalValue lam ξ) (t i) = n i - 1} = expMeasure 1 B := by
  have htpos : ∀ i, 0 < t i := fun i => Fin.elim0 i
  have htmono : StrictMono t := fun i => Fin.elim0 i
  have hn : ∀ i, 1 ≤ n i := fun i => Fin.elim0 i
  have hq : {p | ∀ i, p i = n i - 1} = ({default} : Set (Fin 0 → ℕ)) := by
    ext p
    simp [Subsingleton.elim p default]
  rw [yuleHoldingLaw_kendall_cylinder lam hlam t htpos htmono n hn B hB,
    yuleClockSourceLaw_kendall_cylinder lam hlam t htpos htmono n hn B hB,
    hq, poissonCylinderLaw_empty]
  simp

private noncomputable def holdingMass (t : Fin 2 → ℝ) (n : Fin 2 → ℕ) (B : Set ℝ) :
    ℝ≥0∞ :=
  (yuleHoldingLaw 1) {ω | yuleTerminalValue 1 ω ∈ B ∧
    ∀ i, kendallPopulation 1 ω (yuleTerminalValue 1 ω) (t i) = n i - 1}

private noncomputable def clockMass (t : Fin 2 → ℝ) (n : Fin 2 → ℕ) (B : Set ℝ) :
    ℝ≥0∞ :=
  (yuleClockSourceLaw 1 one_pos_real) {ξ | yuleClockTerminalValue 1 ξ ∈ B ∧
    ∀ i, kendallPopulation 1 (fun j => yuleClockGap ξ j)
      (yuleClockTerminalValue 1 ξ) (t i) = n i - 1}

private theorem check_two_times (t : Fin 2 → ℝ) (n : Fin 2 → ℕ) (B : Set ℝ)
    (ht : 0 < t 0 ∧ t 0 < t 1) (hn : 1 ≤ n 0 ∧ 1 ≤ n 1) (hB : MeasurableSet B)
    (c : ℝ≥0∞) (hc : poissonCylinderLaw t {fun i => n i - 1} = c) :
    holdingMass t n B = expMeasure 1 B * c ∧
      clockMass t n B = expMeasure 1 B * c := by
  have htpos : ∀ i, 0 < t i := Fin.forall_fin_two.mpr ⟨ht.1, ht.1.trans ht.2⟩
  have htmono : StrictMono t := Fin.strictMono_iff_lt_succ.mpr fun i => by
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact ht.2
  have hN : ∀ i, 1 ≤ n i := Fin.forall_fin_two.mpr hn
  have hq : {p | ∀ i, p i = n i - 1} = {fun i => n i - 1} := by
    ext p
    exact ⟨fun h => Set.mem_singleton_iff.mpr (funext h),
      fun h => congrFun (Set.mem_singleton_iff.mp h)⟩
  unfold holdingMass clockMass
  rw [yuleHoldingLaw_kendall_cylinder 1 one_pos_real t htpos htmono n hN B hB,
    yuleClockSourceLaw_kendall_cylinder 1 one_pos_real t htpos htmono n hN B hB,
    hq, hc]
  exact ⟨rfl, rfl⟩

private theorem one_two_shift :
    (fun i => (![1, 2] : Fin 2 → ℕ) i - 1) = ![0, 1] := by decide

private theorem two_one_shift :
    (fun i => (![2, 1] : Fin 2 → ℕ) i - 1) = ![1, 0] := by decide

private theorem first_fixture_mass :
    poissonCylinderLaw (![1, 2] : Fin 2 → ℝ) {![0, 1]} =
      ENNReal.ofReal (Real.exp (-2)) := by
  rw [poissonCylinderLaw_singleton]
  norm_num [Monotone, Fin.forall_fin_two, poissonCylinderTimeGap, poissonCylinderCountGap,
    poissonMeasure_singleton, Fin.prod_univ_two]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  norm_num

example (B : Set ℝ) (hB : MeasurableSet B) :
    holdingMass ![1, 2] ![2, 1] B = 0 ∧ clockMass ![1, 2] ![2, 1] B = 0 := by
  have h := check_two_times ![1, 2] ![2, 1] B (by norm_num) (by decide) hB 0 (by
    rw [two_one_shift, poissonCylinderLaw_singleton]
    norm_num [Monotone, Fin.forall_fin_two])
  simpa only [mul_zero] using h

example :
    holdingMass ![1, 2] ![1, 2] Set.univ = ENNReal.ofReal (Real.exp (-2)) ∧
      clockMass ![1, 2] ![1, 2] Set.univ = ENNReal.ofReal (Real.exp (-2)) := by
  let _ := isProbabilityMeasure_expMeasure one_pos_real
  simpa only [measure_univ, one_mul] using
    check_two_times ![1, 2] ![1, 2] Set.univ (by norm_num) (by decide) MeasurableSet.univ _
      (by rw [one_two_shift, first_fixture_mass])

example :
    holdingMass ![2, 3] ![1, 2] Set.univ = ENNReal.ofReal (Real.exp (-3)) ∧
      clockMass ![2, 3] ![1, 2] Set.univ = ENNReal.ofReal (Real.exp (-3)) := by
  let _ := isProbabilityMeasure_expMeasure one_pos_real
  simpa only [measure_univ, one_mul] using
    check_two_times ![2, 3] ![1, 2] Set.univ (by norm_num) (by decide) MeasurableSet.univ _ (by
      rw [one_two_shift, poissonCylinderLaw_singleton]
      norm_num [Monotone, Fin.forall_fin_two, poissonCylinderTimeGap, poissonCylinderCountGap,
        poissonMeasure_singleton, Fin.prod_univ_two]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      norm_num)

example :
    holdingMass ![1, 2] ![1, 2] ∅ = 0 ∧ clockMass ![1, 2] ![1, 2] ∅ = 0 := by
  simpa only [measure_empty, zero_mul] using
    check_two_times ![1, 2] ![1, 2] ∅ (by norm_num) (by decide) MeasurableSet.empty _
      (by rw [one_two_shift, first_fixture_mass])

example :
    holdingMass ![1, 2] ![1, 2] (Set.Ioi 1) =
        ENNReal.ofReal (Real.exp (-1)) * ENNReal.ofReal (Real.exp (-2)) ∧
      clockMass ![1, 2] ![1, 2] (Set.Ioi 1) =
        ENNReal.ofReal (Real.exp (-1)) * ENNReal.ofReal (Real.exp (-2)) := by
  have h := check_two_times ![1, 2] ![1, 2] (Set.Ioi 1) (by norm_num) (by decide)
    measurableSet_Ioi _ (by rw [one_two_shift, first_fixture_mass])
  simpa only [BGW.Probability.expMeasure_Ioi_of_nonneg one_pos_real zero_le_one, one_mul] using h

end BGW.RandomGrowth
