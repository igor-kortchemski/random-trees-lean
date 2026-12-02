/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.IndexOne.SmallMaximum

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Narrow checks for the small-maximum bound

The examples exercise the generic two-block bound on equal and unequal blocks with an explicit
two-point step law, and on the empty product. The numerical masses are computed from the product
law, not assumed.
-/

@[expose] public section

namespace BGWTest.IndexOneSmallMaximumNarrow

open MeasureTheory
open BGW.StableTrees.IndexOne
open scoped BigOperators ENNReal Classical

private noncomputable def narrowStepLaw : Measure ℤ :=
  (3 / 4 : ℝ≥0∞) • Measure.dirac 0 + (1 / 4 : ℝ≥0∞) • Measure.dirac 1

private instance : IsProbabilityMeasure narrowStepLaw := ⟨by
  apply (ENNReal.toReal_eq_toReal_iff'
    (by simp [narrowStepLaw, ENNReal.div_ne_top]) (by simp)).mp
  norm_num [narrowStepLaw, ENNReal.toReal_add, ENNReal.div_ne_top]⟩

private lemma narrowStepLaw_prod_toReal (S : Set (ℤ × ℤ)) :
    ((narrowStepLaw.prod narrowStepLaw) S).toReal =
      (3 / 4 : ℝ) * (3 / 4) * (if (0, 0) ∈ S then 1 else 0) +
      (3 / 4 : ℝ) * (1 / 4) * (if (0, 1) ∈ S then 1 else 0) +
      (1 / 4 : ℝ) * (3 / 4) * (if (1, 0) ∈ S then 1 else 0) +
      (1 / 4 : ℝ) * (1 / 4) * (if (1, 1) ∈ S then 1 else 0) := by
  simp only [narrowStepLaw, Measure.prod_add, Measure.add_prod, Measure.prod_smul_left,
    Measure.prod_smul_right, Measure.dirac_prod_dirac, Measure.add_apply,
    Measure.smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_apply,
    ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_ofNat]
  split_ifs <;> norm_num

private lemma pi_two_sum_real (s : ℤ) :
    (Measure.pi fun _ : Fin 2 => narrowStepLaw).real {x | ∑ i, x i = s} =
      ((narrowStepLaw.prod narrowStepLaw) {w | w.1 + w.2 = s}).toReal := by
  have hpre : MeasurableEquiv.finTwoArrow ⁻¹' {w : ℤ × ℤ | w.1 + w.2 = s} =
      {x : Fin 2 → ℤ | ∑ i, x i = s} := by
    ext x
    change (x 0 + x 1 = s) ↔ ∑ i, x i = s
    rw [Fin.sum_univ_two]
  rw [measureReal_def, ← hpre]
  exact congrArg ENNReal.toReal
    ((measurePreserving_finTwoArrow narrowStepLaw).measure_preimage
      MeasurableSet.of_discrete.nullMeasurableSet)

private lemma pi_two_large_real :
    (Measure.pi fun _ : Fin 2 => narrowStepLaw).real
      {x | (1 / 2 : ℝ) ≤ (∑ i, (x i : ℝ)) - 2 * 0 ∧
        ∀ i, (x i : ℝ) ≤ 1} =
      ((narrowStepLaw.prod narrowStepLaw) {w : ℤ × ℤ |
        (1 / 2 : ℝ) ≤ w.1 + w.2 ∧ (w.1 : ℝ) ≤ 1 ∧ (w.2 : ℝ) ≤ 1}).toReal := by
  let E : Set (Fin 2 → ℤ) := {x | (1 / 2 : ℝ) ≤ (∑ i, (x i : ℝ)) - 2 * 0 ∧
    ∀ i, (x i : ℝ) ≤ 1}
  let S : Set (ℤ × ℤ) := {w | (1 / 2 : ℝ) ≤ w.1 + w.2 ∧
    (w.1 : ℝ) ≤ 1 ∧ (w.2 : ℝ) ≤ 1}
  have hpre : MeasurableEquiv.finTwoArrow ⁻¹' S = E := by
    ext x
    change ((1 / 2 : ℝ) ≤ x 0 + x 1 ∧ (x 0 : ℝ) ≤ 1 ∧ (x 1 : ℝ) ≤ 1) ↔ _
    simp only [E, Set.mem_ofPred_eq, Fin.sum_univ_two, mul_zero, sub_zero]
    constructor
    · rintro ⟨h, h0, h1⟩
      refine ⟨h, ?_⟩
      intro i
      fin_cases i <;> assumption
    · rintro ⟨h, hi⟩
      exact ⟨h, hi 0, hi 1⟩
  change (Measure.pi fun _ : Fin 2 => narrowStepLaw).real E = _
  rw [measureReal_def, ← hpre]
  exact congrArg ENNReal.toReal
    ((measurePreserving_finTwoArrow narrowStepLaw).measure_preimage
      MeasurableSet.of_discrete.nullMeasurableSet)

private lemma one_sum_atom_le (s : ℤ) :
    (Measure.pi fun _ : Fin 1 => narrowStepLaw).real {x | ∑ i, x i = s} ≤ 3 / 4 := by
  have hset : {x : Fin 1 → ℤ | ∑ i, x i = s} = {fun _ => s} := by
    ext x
    simp only [Set.mem_ofPred_eq, Fin.sum_univ_one, Set.mem_singleton_iff]
    constructor
    · intro hx
      funext i
      fin_cases i
      exact hx
    · rintro rfl
      rfl
  rw [hset]
  simp only [measureReal_def, Measure.pi_singleton, Fin.prod_univ_one]
  by_cases h0 : s = 0
  · subst s
    norm_num [narrowStepLaw, ENNReal.toReal_add, ENNReal.div_ne_top]
  by_cases h1 : s = 1
  · subst s
    norm_num [narrowStepLaw, ENNReal.toReal_add, ENNReal.div_ne_top]
  · norm_num [narrowStepLaw, h0, h1, eq_comm, ENNReal.toReal_add, ENNReal.div_ne_top]

private lemma two_sum_atom_le (s : ℤ) :
    (Measure.pi fun _ : Fin 2 => narrowStepLaw).real {x | ∑ i, x i = s} ≤ 3 / 4 := by
  rw [pi_two_sum_real, narrowStepLaw_prod_toReal]
  by_cases h0 : s = 0
  · subst s
    norm_num
  by_cases h1 : s = 1
  · subst s
    norm_num
  by_cases h2 : s = 2
  · subst s
    norm_num
  · simp only [Set.mem_ofPred_eq]
    norm_num [show ¬(0 : ℤ) = s by omega, show ¬(1 : ℤ) = s by omega,
      show ¬(2 : ℤ) = s by omega]

private lemma one_large_le :
    (Measure.pi fun _ : Fin 1 => narrowStepLaw).real
      {x | (1 / 2 : ℝ) ≤ (∑ i, (x i : ℝ)) - 1 * 0 ∧
        ∀ i, (x i : ℝ) ≤ 1} ≤ 1 / 4 := by
  have hset : {x : Fin 1 → ℤ | (1 / 2 : ℝ) ≤ (∑ i, (x i : ℝ)) - 1 * 0 ∧
      ∀ i, (x i : ℝ) ≤ 1} = {fun _ => 1} := by
    ext x
    simp only [Set.mem_ofPred_eq, Fin.sum_univ_one, mul_zero, sub_zero,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx, hi⟩
      have hxle : x 0 ≤ 1 := by exact_mod_cast hi 0
      have hxge : 1 ≤ x 0 := by
        by_contra! h
        have hx0 : x 0 ≤ 0 := by omega
        have hx0Real : (x 0 : ℝ) ≤ 0 := by exact_mod_cast hx0
        linarith
      have heq : x 0 = 1 := le_antisymm hxle hxge
      funext i
      fin_cases i
      exact heq
    · rintro rfl
      norm_num
  rw [hset]
  simp only [measureReal_def, Measure.pi_singleton, Fin.prod_univ_one]
  norm_num [narrowStepLaw, ENNReal.toReal_add, ENNReal.div_ne_top]

private lemma two_large_le :
    (Measure.pi fun _ : Fin 2 => narrowStepLaw).real
      {x | (1 / 2 : ℝ) ≤ (∑ i, (x i : ℝ)) - 2 * 0 ∧
        ∀ i, (x i : ℝ) ≤ 1} ≤ 7 / 16 := by
  rw [pi_two_large_real, narrowStepLaw_prod_toReal]
  norm_num [show ¬(1 / 2 : ℝ) ≤ (0 : ℤ) + 0 by norm_num]

example :
    0 < (Measure.pi fun _ : Fin 2 => narrowStepLaw).real
      {x | ∑ i, x i = 2 ∧ ∀ i, (x i : ℝ) ≤ 1} ∧
      (Measure.pi fun _ : Fin 2 => narrowStepLaw).real
        {x | ∑ i, x i = 2 ∧ ∀ i, (x i : ℝ) ≤ 1} ≤ 2 * (3 / 4) * (1 / 4) := by
  have hbound := measureReal_pi_sum_eq_and_forall_le_le_two_mul_of_add_eq narrowStepLaw
    (p := 1) (q := 1) (n := 2) (by omega) 2 0 (1 / 2) 1 (3 / 4) (1 / 4)
    (by norm_num) (by rintro j (rfl | rfl) <;> exact one_sum_atom_le)
    (by
      rintro j (rfl | rfl) <;> simpa only [Nat.cast_one] using one_large_le)
  have hset : {x : Fin 2 → ℤ | ∑ i, x i = 2 ∧ ∀ i, (x i : ℝ) ≤ 1} =
      {fun _ => 1} := by
    ext x
    simp only [Set.mem_ofPred_eq, Fin.sum_univ_two, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hsum, hi⟩
      have h0 := hi 0
      have h1 := hi 1
      have h0' : x 0 ≤ 1 := by exact_mod_cast h0
      have h1' : x 1 ≤ 1 := by exact_mod_cast h1
      funext i
      fin_cases i
      · dsimp
        omega
      · dsimp
        omega
    · rintro rfl
      norm_num
  have hmass : (Measure.pi fun _ : Fin 2 => narrowStepLaw).real {fun _ => 1} =
      1 / 16 := by
    simp only [measureReal_def, Measure.pi_singleton, Fin.prod_univ_two]
    norm_num [narrowStepLaw, ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.div_ne_top]
  rw [hset, hmass] at hbound ⊢
  exact ⟨by norm_num, hbound⟩

example :
    0 < (Measure.pi fun _ : Fin 3 => narrowStepLaw).real
      {x | ∑ i, x i = 3 ∧ ∀ i, (x i : ℝ) ≤ 1} ∧
      (Measure.pi fun _ : Fin 3 => narrowStepLaw).real
        {x | ∑ i, x i = 3 ∧ ∀ i, (x i : ℝ) ≤ 1} ≤ 2 * (3 / 4) * (7 / 16) := by
  have hbound := measureReal_pi_sum_eq_and_forall_le_le_two_mul_of_add_eq narrowStepLaw
    (p := 2) (q := 1) (n := 3) (by omega) 3 0 (1 / 2) 1 (3 / 4) (7 / 16)
    (by norm_num) (by
      rintro j (rfl | rfl)
      · exact two_sum_atom_le
      · exact one_sum_atom_le) (by
      rintro j (rfl | rfl)
      · exact two_large_le
      · have h := one_large_le.trans (by norm_num : (1 / 4 : ℝ) ≤ 7 / 16)
        simpa only [Nat.cast_one] using h)
  have hset : {x : Fin 3 → ℤ | ∑ i, x i = 3 ∧ ∀ i, (x i : ℝ) ≤ 1} =
      {fun _ => 1} := by
    ext x
    simp only [Set.mem_ofPred_eq, Fin.sum_univ_three, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hsum, hi⟩
      have h0 := hi 0
      have h1 := hi 1
      have h2 := hi 2
      have h0' : x 0 ≤ 1 := by exact_mod_cast h0
      have h1' : x 1 ≤ 1 := by exact_mod_cast h1
      have h2' : x 2 ≤ 1 := by exact_mod_cast h2
      funext i
      fin_cases i <;> dsimp <;> omega
    · rintro rfl
      norm_num
  have hmass : (Measure.pi fun _ : Fin 3 => narrowStepLaw).real {fun _ => 1} =
      1 / 64 := by
    simp only [measureReal_def, Measure.pi_singleton, Fin.prod_univ_three]
    norm_num [narrowStepLaw, ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.div_ne_top]
  rw [hset, hmass] at hbound ⊢
  exact ⟨by norm_num, hbound⟩

example :
    (Measure.pi fun _ : Fin 0 => Measure.dirac (0 : ℤ)).real
      {x | ∑ i, x i = 0 ∧ ∀ i, (x i : ℝ) ≤ 0} = 1 ∧
      (Measure.pi fun _ : Fin 0 => Measure.dirac (0 : ℤ)).real
        {x | ∑ i, x i = 0 ∧ ∀ i, (x i : ℝ) ≤ 0} ≤ 2 * 1 * 1 := by
  have hbound := measureReal_pi_sum_eq_and_forall_le_le_two_mul_of_add_eq
    (Measure.dirac (0 : ℤ)) (p := 0) (q := 0) (n := 0) rfl 0 0 0 0 1 1
    (by norm_num) (by rintro j (rfl | rfl) <;> intro s <;> exact measureReal_le_one)
    (by rintro j (rfl | rfl) <;> exact measureReal_le_one)
  have hmass : (Measure.pi fun _ : Fin 0 => Measure.dirac (0 : ℤ)).real
      {x | ∑ i, x i = 0 ∧ ∀ i, (x i : ℝ) ≤ 0} = 1 := by
    norm_num [measureReal_def]
  exact ⟨hmass, hbound⟩

end BGWTest.IndexOneSmallMaximumNarrow
