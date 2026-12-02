/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.CriticalSurvival
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Concrete binary test of the critical survival estimates

The critical binary law with mass one-half at zero and two checks the residual, recurrence,
explicit ratio, and existential-ratio interfaces. Its correction is `r(s) = s / 2`, and its first
survival probabilities are `q 1 = 1 / 2` and `q 2 = 3 / 8`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace BGW.LocallyFinite

open BGW.StableTrees BGW.StableTrees.Survival

private noncomputable def criticalBinary : PMF ℕ :=
  PMF.ofFinset (fun n => if n = 0 ∨ n = 2 then (1 / 2 : ℝ≥0∞) else 0) {0, 2}
    (by
      norm_num
      exact ENNReal.inv_two_add_inv_two) (by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      simp [ha.1, ha.2])

private theorem criticalBinary_zero : criticalBinary 0 = (1 / 2 : ℝ≥0∞) := by
  norm_num [criticalBinary]

private theorem criticalBinary_two : criticalBinary 2 = (1 / 2 : ℝ≥0∞) := by
  norm_num [criticalBinary]

private theorem criticalBinary_isCritical : IsCritical criticalBinary := by
  unfold IsCritical
  rw [tsum_eq_sum (s := {0, 2}) (fun b hb => by
    have hb0 : b ≠ 0 := by intro h; subst b; simp at hb
    have hb2 : b ≠ 2 := by intro h; subst b; simp at hb
    simp [criticalBinary, hb0, hb2])]
  norm_num [criticalBinary]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

private theorem criticalBinary_nonunary : criticalBinary 1 ≠ 1 := by
  norm_num [criticalBinary]

private theorem criticalBinary_realGF (s : ℝ) :
    realGF criticalBinary s = (1 + s ^ 2) / 2 := by
  rw [realGF, tsum_eq_sum (s := {0, 2}) (fun b hb => by
    have hb0 : b ≠ 0 := by intro h; subst b; simp at hb
    have hb2 : b ≠ 2 := by intro h; subst b; simp at hb
    simp [criticalBinary, hb0, hb2])]
  norm_num [criticalBinary]
  ring

private theorem criticalBinary_correction {s : ℝ} (hs : 0 ≤ s) (hsone : s ≤ 1) :
    survivalCorrection criticalBinary.toMeasure s = s / 2 := by
  rw [survivalCorrection_eq_realGF_residual_of_critical criticalBinary
    criticalBinary_isCritical hs hsone, criticalBinary_realGF]
  by_cases hzero : s = 0
  · subst s
    norm_num
  · field_simp [hzero]
    ring

private theorem criticalBinary_q1 : survivalProb criticalBinary 1 = 1 / 2 := by
  have h := survivalProb_succ criticalBinary 0
  norm_num [survivalProb_zero, criticalBinary_realGF] at h
  exact h

private theorem criticalBinary_correction_one :
    survivalCorrection criticalBinary.toMeasure 1 = 1 / 2 := by
  exact criticalBinary_correction (by norm_num) (by norm_num)

private theorem criticalBinary_correction_half :
    survivalCorrection criticalBinary.toMeasure (1 / 2) = 1 / 4 := by
  have h := criticalBinary_correction (s := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

private theorem criticalBinary_q2 : survivalProb criticalBinary 2 = 3 / 8 := by
  have h := survivalProb_succ_correction_of_critical criticalBinary criticalBinary_isCritical 1
  norm_num only [Nat.reduceAdd] at h
  rw [criticalBinary_q1, criticalBinary_correction_half] at h
  norm_num at h
  exact h

private theorem criticalBinary_correction_three_eighths :
    survivalCorrection criticalBinary.toMeasure (3 / 8) = 3 / 16 := by
  have h := criticalBinary_correction (s := (3 / 8 : ℝ)) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

example : (4 : ℝ) ≤ 5 := by
  have h := critical_survival_ratio_bound criticalBinary criticalBinary_isCritical
    criticalBinary_nonunary 0
  simp only [Nat.zero_add] at h
  rw [survivalProb_zero, criticalBinary_q1, criticalBinary_correction_one,
    criticalBinary_correction_half] at h
  norm_num [criticalBinary] at h ⊢

example : (16 / 9 : ℝ) ≤ 3 := by
  have h := critical_survival_ratio_bound criticalBinary criticalBinary_isCritical
    criticalBinary_nonunary 1
  norm_num only [Nat.reduceAdd] at h
  rw [criticalBinary_q1, criticalBinary_q2, criticalBinary_correction_half,
    criticalBinary_correction_three_eighths] at h
  norm_num [criticalBinary] at h ⊢

example :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (1 / (1 - survivalCorrection criticalBinary.toMeasure (survivalProb criticalBinary n))) *
          (survivalCorrection criticalBinary.toMeasure (survivalProb criticalBinary n) /
            survivalCorrection criticalBinary.toMeasure (survivalProb criticalBinary (n + 1))) ≤
        1 + C * survivalCorrection criticalBinary.toMeasure (survivalProb criticalBinary n) := by
  obtain ⟨C, hC, hbound⟩ := exists_critical_survival_ratio_bound criticalBinary
    criticalBinary_isCritical criticalBinary_nonunary
  exact ⟨C, hC, fun n _ => hbound n⟩

example : criticalBinary 1 ≠ 1 := criticalBinary_nonunary

end BGW.LocallyFinite
