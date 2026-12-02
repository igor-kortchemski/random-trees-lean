/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.ExponentialWinner

/-!
# Narrow consumer checks for finite exponential races

These examples exercise the singleton laws, unequal two-clock winner probabilities, and uniqueness
and tie-freeness for a three-clock family through the public exponential-race interface.
-/

@[expose] public section

namespace BGW.Probability

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

example (t : Fin 1 → ℝ) : earliestClock t = t 0 :=
  earliestClock_fin_one t

example (rate : Fin 1 → ℝ) (hr : ∀ j, 0 < rate j) :
    (Measure.pi (fun j => expMeasure (rate j))).map (fun t => t 0) =
      expMeasure (rate 0) :=
  independent_exponential_fin_one_law rate hr

example (rate : Fin 1 → ℝ) (hr : ∀ j, 0 < rate j) :
    (Measure.pi (fun j : Fin 1 => expMeasure (rate j))).map earliestClock =
      expMeasure (rate 0) :=
  earliestClock_fin_one_law rate hr

example (rate : Fin 1 → ℝ) (hr : ∀ j, 0 < rate j) :
    (Measure.pi (fun j : Fin 1 => expMeasure (rate j))) (clockWins 0) = 1 :=
  independent_exponential_fin_one_wins rate hr

example {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    (Measure.pi (fun j : Fin 2 => expMeasure (![a, b] j))) (clockWins 0) =
      ENNReal.ofReal (a / (a + b)) :=
  independent_exponential_fin_two_wins_left_of_ne ha hb hab

example {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    (Measure.pi (fun j : Fin 2 => expMeasure (![a, b] j))) (clockWins 1) =
      ENNReal.ofReal (b / (a + b)) :=
  independent_exponential_fin_two_wins_right_of_ne ha hb hab

example : Measurable (earliestClock : (Fin 3 → ℝ) → ℝ) :=
  measurable_earliestClock

example (i : Fin 3) : MeasurableSet (clockWins i) :=
  measurableSet_clockWins i

example (rate : Fin 3 → ℝ) (hr : ∀ j, 0 < rate j) :
    (Measure.pi (fun j => expMeasure (rate j))).map earliestClock =
      expMeasure (∑ j, rate j) :=
  earliestClock_law rate hr

example (rate : Fin 3 → ℝ) (hr : ∀ j, 0 < rate j) (i : Fin 3) :
    (Measure.pi (fun j => expMeasure (rate j))) (clockWins i) =
      ENNReal.ofReal (rate i / ∑ j, rate j) :=
  independent_exponential_clock_wins rate hr i

example (rate : Fin 3 → ℝ) (hr : ∀ j, 0 < rate j) :
    ∀ᵐ t ∂Measure.pi (fun j => expMeasure (rate j)), ∃! i, t ∈ clockWins i :=
  independent_exponential_existsUnique_winner rate hr

example (rate : Fin 3 → ℝ) (hr : ∀ j, 0 < rate j) :
    ∀ᵐ t ∂Measure.pi (fun j => expMeasure (rate j)), Function.Injective t :=
  independent_exponential_no_ties rate hr

example {i j : Fin 3} (hij : i ≠ j) : Disjoint (clockWins i) (clockWins j) :=
  clockWins_disjoint hij

end BGW.Probability
