/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.ExponentialResidual

/-!
# Narrow consumer for exponential residual clocks

These examples specialize the generic residual laws to small finite families and check the
measurability interface without introducing another BGW dependency.
-/

@[expose] public section

namespace BGW.Probability

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical

example (rate : Fin 1 → ℝ) (hr : ∀ j, 0 < rate j) :
    ((Measure.pi (fun j : Fin 1 => expMeasure (rate j))).restrict (clockWins 0)).map
      (fun t : Fin 1 → ℝ => (earliestClock t,
        fun j : {j // j ≠ 0} => t j - earliestClock t)) =
      (1 : ℝ≥0∞) • ((expMeasure (rate 0)).prod
        (Measure.pi (fun j : {j : Fin 1 // j ≠ 0} => expMeasure (rate j)))) := by
  convert independent_exponential_winner_minimum_residual_law rate hr 0 using 1
  simp [div_self (hr 0).ne']
  congr
  funext j
  exact Subsingleton.elim _ _

example (t : Fin 1 → ℝ) : earliestClock t = t 0 := by
  simpa using earliestClock_fin_one t

example (rate : Fin 1 → ℝ) (hr : ∀ j, 0 < rate j) :
    (Measure.pi (fun j : Fin 1 => expMeasure (rate j))) (clockWins 0) = 1 := by
  simpa using independent_exponential_fin_one_wins rate hr

example {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (_hab : a ≠ b) :
    ((Measure.pi (fun j : Fin 2 => expMeasure (![a, b] j))).restrict (clockWins 0)).map
      (fun t : Fin 2 → ℝ => (earliestClock t,
        fun j : {j // j ≠ 0} => t j - earliestClock t)) =
      ENNReal.ofReal (a / (a + b)) • ((expMeasure (a + b)).prod
        (Measure.pi (fun j : {j : Fin 2 // j ≠ 0} => expMeasure (![a, b] j)))) := by
  have hr : ∀ j, 0 < (![a, b] : Fin 2 → ℝ) j := by
    intro j
    fin_cases j
    · simpa using ha
    · simpa using hb
  convert independent_exponential_winner_minimum_residual_law
    (![a, b] : Fin 2 → ℝ) hr 0 using 1
  simp
  congr
  funext j
  exact Subsingleton.elim _ _

example {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (_hab : a ≠ b) :
    ((Measure.pi (fun j : Fin 2 => expMeasure (![a, b] j))).restrict (clockWins 1)).map
      (fun t : Fin 2 → ℝ => (earliestClock t,
        fun j : {j // j ≠ 1} => t j - earliestClock t)) =
      ENNReal.ofReal (b / (a + b)) • ((expMeasure (a + b)).prod
        (Measure.pi (fun j : {j : Fin 2 // j ≠ 1} => expMeasure (![a, b] j)))) := by
  have hr : ∀ j, 0 < (![a, b] : Fin 2 → ℝ) j := by
    intro j
    fin_cases j
    · simpa using ha
    · simpa using hb
  convert independent_exponential_winner_minimum_residual_law
    (![a, b] : Fin 2 → ℝ) hr 1 using 1
  simp
  congr
  funext j
  exact Subsingleton.elim _ _

example (rate : Fin 3 → ℝ) (hr : ∀ j, 0 < rate j) {s : ℝ} (hs : 0 ≤ s) :
    ((Measure.pi (fun j => expMeasure (rate j))).restrict {t | ∀ j, s < t j}).map
      (fun t : Fin 3 → ℝ => fun j => t j - s) =
      ENNReal.ofReal (Real.exp (-((∑ j, rate j) * s))) •
        Measure.pi (fun j => expMeasure (rate j)) := by
  exact independent_exponential_residual_law rate hr hs

example (rate : Fin 3 → ℝ) (hr : ∀ j, 0 < rate j) (i : Fin 3) :
    ((Measure.pi (fun j => expMeasure (rate j))).restrict (clockWins i)).map
      (winnerResidual i) = ENNReal.ofReal (rate i / ∑ j, rate j) •
        ((expMeasure (∑ j, rate j)).prod
          (Measure.pi (fun j : {j // j ≠ i} => expMeasure (rate j)))) := by
  convert independent_exponential_winner_residual_law rate hr i using 1
  congr
  funext j
  exact Subsingleton.elim _ _

example : MeasurableSet (allAfterFirst (ι := Fin 3)) := by
  exact measurableSet_allAfterFirst

example : Measurable (splitClockResidual (ι := Fin 3)) := by
  exact measurable_splitClockResidual

example (i : Fin 3) : Measurable (winnerResidual i) := by
  exact measurable_winnerResidual i

end BGW.Probability
