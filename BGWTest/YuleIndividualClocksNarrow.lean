/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.RandomGrowth.YuleIndividualClocks

/-!
# Narrow individual-clock consumer

Executable checks for deterministic survivor updates, finite gap laws, and measurability.
-/

@[expose] public section

namespace BGW.RandomGrowth

open MeasureTheory ProbabilityTheory
open BGW.Probability

private theorem winner_eq_zero_of_two (clock : Fin 2 → ℝ) (h : clock 0 < clock 1) :
    yuleClockWinner clock = 0 := by
  apply yuleClockWinner_eq_of_mem_clockWins
  intro j hj
  fin_cases j
  · simp at hj
  · exact h

private theorem winner_eq_one_of_two (clock : Fin 2 → ℝ) (h : clock 1 < clock 0) :
    yuleClockWinner clock = 1 := by
  apply yuleClockWinner_eq_of_mem_clockWins
  intro j hj
  fin_cases j
  · exact h
  · simp at hj

private theorem winner_eq_one_of_three_two_two (clock : Fin 3 → ℝ)
    (h0 : clock 0 = 3) (h1 : clock 1 = 2) (h2 : clock 2 = 2) :
    yuleClockWinner clock = 1 := by
  apply (yuleClockWinner_eq_iff clock 1).2
  constructor
  · intro j
    fin_cases j <;> norm_num [h0, h1, h2]
  · intro j hj
    fin_cases j
    · norm_num [h0, h1]
    · norm_num at hj
    · norm_num at hj

private theorem clocks_one_eq (ξ : ℕ → ℝ) (a b : ℝ) (ha : ξ 1 = a) (hb : ξ 2 = b) :
    yuleClocks ξ 1 = ![a, b] := by
  funext i
  fin_cases i
  · simpa [ha] using yuleClocks_succ_fresh ξ 0 (0 : Fin 2)
  · simpa [hb] using yuleClocks_succ_fresh ξ 0 (1 : Fin 2)

/-- Test (a): natural-number source clocks give gaps `0, 1` and clocks `(1, 3, 4)`. -/
example :
    let ξ : ℕ → ℝ := fun n => n
    yuleClockGap ξ 0 = 0 ∧ yuleClockGap ξ 1 = 1 ∧
      yuleClocks ξ 2 0 = 1 ∧ yuleClocks ξ 2 1 = 3 ∧ yuleClocks ξ 2 2 = 4 := by
  dsimp only
  let ξ : ℕ → ℝ := fun n => n
  have hc1 : yuleClocks ξ 1 = ![1, 2] :=
    clocks_one_eq ξ 1 2 (by norm_num [ξ]) (by norm_num [ξ])
  have hw1 : yuleClockWinner (yuleClocks ξ 1) = 0 := by
    apply winner_eq_zero_of_two
    simp [hc1]
  have he1 : earliestClock (yuleClocks ξ 1) = 1 := by
    rw [earliestClock_eq_apply_yuleClockWinner, hw1, hc1]
    rfl
  have hc2 : yuleClocks ξ 2 = ![1, 3, 4] := by
    funext i
    refine @Fin.addCases 1 2 (fun i => yuleClocks ξ 2 i = ![1, 3, 4] i) ?_ ?_ i
    · intro j
      rw [yuleClocks_succ_survivor, hw1, he1, hc1]
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      norm_num [Fin.succAbove]
    · intro j
      fin_cases j
      · have h := yuleClocks_succ_fresh ξ 1 (0 : Fin 2)
        norm_num [ξ] at h ⊢
        exact h
      · have h := yuleClocks_succ_fresh ξ 1 (1 : Fin 2)
        norm_num [ξ] at h ⊢
        exact h
  have hg0 : yuleClockGap ξ 0 = 0 := by
    simp [yuleClockGap, earliestClock_fin_one, ξ]
  exact ⟨hg0, he1, by simpa using congrFun hc2 0,
    by simpa using congrFun hc2 1, by simpa using congrFun hc2 2⟩

/-- Test (a), strict second winner: its survivor has residual one. -/
example :
    let ξ : ℕ → ℝ := fun n =>
      if n = 1 then 3 else if n = 2 then 2 else (n : ℝ) + 1
    yuleClockWinner (yuleClocks ξ 1) = 1 ∧ yuleClocks ξ 2 0 = 1 ∧
      yuleClocks ξ 2 1 = 4 ∧ yuleClocks ξ 2 2 = 5 := by
  dsimp only
  let ξ : ℕ → ℝ := fun n => if n = 1 then 3 else if n = 2 then 2 else (n : ℝ) + 1
  have hc1 : yuleClocks ξ 1 = ![3, 2] :=
    clocks_one_eq ξ 3 2 (by norm_num [ξ]) (by norm_num [ξ])
  have hw1 : yuleClockWinner (yuleClocks ξ 1) = 1 := by
    apply winner_eq_one_of_two
    norm_num [hc1]
  have he1 : earliestClock (yuleClocks ξ 1) = 2 := by
    rw [earliestClock_eq_apply_yuleClockWinner, hw1, hc1]
    rfl
  have hc2 : yuleClocks ξ 2 = ![1, 4, 5] := by
    funext i
    refine @Fin.addCases 1 2 (fun i => yuleClocks ξ 2 i = ![1, 4, 5] i) ?_ ?_ i
    · intro j
      rw [yuleClocks_succ_survivor, hw1, he1, hc1]
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      norm_num [Fin.succAbove]
    · intro j
      fin_cases j
      · have h := yuleClocks_succ_fresh ξ 1 (0 : Fin 2)
        norm_num [ξ] at h ⊢
        exact h
      · have h := yuleClocks_succ_fresh ξ 1 (1 : Fin 2)
        norm_num [ξ] at h ⊢
        exact h
  exact ⟨hw1, by simpa using congrFun hc2 0,
    by simpa using congrFun hc2 1, by simpa using congrFun hc2 2⟩

/-- Test (a), direct tie: the smallest minimizing index is selected. -/
example :
    yuleClockWinner (fun i : Fin 3 => if i = 0 then 3 else 2) = 1 := by
  apply winner_eq_one_of_three_two_two <;> norm_num

/-- Test (a), second survivor update: both residual coordinates are computed. -/
example :
    let ξ : ℕ → ℝ := fun n =>
      if n = 1 then 5 else if n = 2 ∨ n = 3 ∨ n = 4 then 2 else 0
    yuleClockWinner (yuleClocks ξ 2) = 1 ∧
      yuleClocks ξ 3 0 = 1 ∧ yuleClocks ξ 3 1 = 0 := by
  dsimp only
  let ξ : ℕ → ℝ := fun n => if n = 1 then 5 else if n = 2 ∨ n = 3 ∨ n = 4 then 2 else 0
  have hc1 : yuleClocks ξ 1 = ![5, 2] :=
    clocks_one_eq ξ 5 2 (by norm_num [ξ]) (by norm_num [ξ])
  have hw1 : yuleClockWinner (yuleClocks ξ 1) = 1 := by
    apply winner_eq_one_of_two
    norm_num [hc1]
  have he1 : earliestClock (yuleClocks ξ 1) = 2 := by
    rw [earliestClock_eq_apply_yuleClockWinner, hw1, hc1]
    rfl
  have hc2 : yuleClocks ξ 2 = ![3, 2, 2] := by
    funext i
    refine @Fin.addCases 1 2 (fun i => yuleClocks ξ 2 i = ![3, 2, 2] i) ?_ ?_ i
    · intro j
      rw [yuleClocks_succ_survivor, hw1, he1, hc1]
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      norm_num [Fin.succAbove]
    · intro j
      fin_cases j
      · have h := yuleClocks_succ_fresh ξ 1 (0 : Fin 2)
        norm_num [ξ] at h ⊢
        exact h
      · have h := yuleClocks_succ_fresh ξ 1 (1 : Fin 2)
        norm_num [ξ] at h ⊢
        exact h
  have hw2 : yuleClockWinner (yuleClocks ξ 2) = 1 := by
    apply winner_eq_one_of_three_two_two <;> simp [hc2]
  have he2 : earliestClock (yuleClocks ξ 2) = 2 := by
    rw [earliestClock_eq_apply_yuleClockWinner, hw2, hc2]
    rfl
  refine ⟨hw2, ?_, ?_⟩
  · rw [show (0 : Fin 4) = Fin.castAdd 2 (0 : Fin 2) by rfl,
      yuleClocks_succ_survivor, hw2, he2, hc2]
    norm_num [Fin.succAbove]
  · rw [show (1 : Fin 4) = Fin.castAdd 2 (1 : Fin 2) by rfl,
      yuleClocks_succ_survivor, hw2, he2, hc2]
    norm_num [Fin.succAbove]

/-- Test (b): the first individual clock has exponential law at rate two. -/
example :
    (yuleClockSourceLaw 2 (by norm_num)).map
        (fun ξ : ℕ → ℝ => yuleClockGap ξ 0) = expMeasure 2 := by
  simpa using yuleClockGap_law 2 (by norm_num) 0

/-- Test (b): the first two individual-clock gaps have the Yule prefix law. -/
example :
    (yuleClockSourceLaw 2 (by norm_num)).map
        (fun ξ : ℕ → ℝ => yuleClockGapPrefix ξ 2) =
      (yuleHoldingLaw 2).map (fun ω : ℕ → ℝ => RealWalk.prefixVec 2 ω) := by
  exact yuleClockGapPrefix_law 2 (by norm_num) 2

/-- Test (c): the first three gaps have explicit product law at rates `2, 4, 6`. -/
example :
    (yuleClockSourceLaw 2 (by norm_num)).map
        (fun ξ : ℕ → ℝ => yuleClockGapPrefix ξ 3) =
      Measure.pi (fun i : Fin 3 => expMeasure (2 * ((i : ℝ) + 1))) := by
  rw [yuleClockGapPrefix_law 2 (by norm_num) 3]
  exact yuleHoldingLaw_map_prefix 2 (by norm_num) 3

/-- Test (d): the empty-prefix law specializes without extra hypotheses. -/
example (lam : ℝ) (hlam : 0 < lam) :
    (yuleClockSourceLaw lam hlam).map (fun ξ : ℕ → ℝ => yuleClockGapPrefix ξ 0) =
      (yuleHoldingLaw lam).map (fun ω : ℕ → ℝ => RealWalk.prefixVec 0 ω) := by
  exact yuleClockGapPrefix_law lam hlam 0

/-- Test (e): both fresh-coordinate equations are used at arbitrary birth `n`. -/
example (ξ : ℕ → ℝ) (n : ℕ) :
    yuleClocks ξ (n + 1) (Fin.natAdd n (0 : Fin 2)) = ξ (2 * n + 1) ∧
      yuleClocks ξ (n + 1) (Fin.natAdd n (1 : Fin 2)) = ξ (2 * n + 2) := by
  constructor
  · convert yuleClocks_succ_fresh ξ n (0 : Fin 2) using 1
  · convert yuleClocks_succ_fresh ξ n (1 : Fin 2) using 1

/-- Test (e): all three functions needed to form measurable maps are public. -/
example (n : ℕ) :
    Measurable (fun ξ : ℕ → ℝ => yuleClocks ξ n) ∧
      Measurable (fun ξ : ℕ → ℝ => yuleClockGap ξ n) ∧
      Measurable (fun ξ : ℕ → ℝ => yuleClockGapPrefix ξ n) := by
  exact ⟨measurable_yuleClocks n, measurable_yuleClockGap n,
    measurable_yuleClockGapPrefix n⟩

end BGW.RandomGrowth
