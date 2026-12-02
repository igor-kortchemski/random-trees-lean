/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Fragmentation.ComponentMasses

/-! Narrow checks for ranked component masses and dust accounting. -/

open scoped BigOperators Classical ENNReal NNReal

open BGW.Probability MeasureTheory Set

private noncomputable def weights : Fin 4 → ℝ≥0 := ![1 / 4, 1 / 4, 1 / 3, 1 / 6]

private noncomputable def μ₄ : Measure (Fin 4) :=
  Measure.sum fun i => (weights i : ℝ≥0∞) • Measure.dirac i

private theorem μ₄_apply (s : Set (Fin 4)) (hs : MeasurableSet s) :
    μ₄ s = ∑' i, if i ∈ s then (weights i : ℝ≥0∞) else 0 := by
  rw [μ₄, Measure.sum_apply _ hs]
  apply tsum_congr
  intro i
  by_cases hi : i ∈ s <;> simp [Measure.smul_apply, hi]

private theorem μ₄_singleton (x : Fin 4) : μ₄ {x} = weights x := by
  rw [μ₄_apply _ (measurableSet_singleton x), tsum_eq_single x]
  · simp
  · intro i hi
    simp [hi]

private noncomputable instance : IsProbabilityMeasure μ₄ where
  measure_univ := by
    rw [μ₄_apply _ MeasurableSet.univ]
    simp only [mem_univ, ite_true]
    rw [tsum_fintype]
    norm_cast
    norm_num [weights, Fin.sum_univ_succ]

private noncomputable def components : Fin 2 → Set (Fin 4) :=
  ![{0}, {1}]

private noncomputable def removed₄ : Set (Fin 4) := {3}

private theorem components_family :
    BGW.Fragmentation.IsComponentFamily removed₄ components := by
  refine ⟨(MeasurableSet.of_discrete : MeasurableSet removed₄),
    fun _ => MeasurableSet.of_discrete, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [components, removed₄]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [components, Function.onFun,
      Set.disjoint_singleton_left]

private theorem componentMass_components (i : Fin 2) :
    BGW.Fragmentation.componentMass μ₄ components i = 1 / 4 := by
  apply NNReal.eq
  fin_cases i <;> simp [BGW.Fragmentation.componentMass_coe, components, weights,
    μ₄_singleton, Measure.real]

open BGW.Fragmentation

private theorem ranked_zero :
    (rankedComponentMasses μ₄ components components_family).1 0 = 1 / 4 := by
  rw [rankedComponentMasses_apply, rankedMasses_fin]
  simp [componentMass_components]

private theorem ranked_one :
    (rankedComponentMasses μ₄ components components_family).1 1 = 1 / 4 := by
  rw [rankedComponentMasses_apply, rankedMasses_fin]
  simp [componentMass_components]

private theorem ranked_later {k : ℕ} (hk : 2 ≤ k) :
    (rankedComponentMasses μ₄ components components_family).1 k = 0 := by
  rw [rankedComponentMasses_apply, rankedMasses_fin]
  simp [Nat.not_lt_of_ge hk]

private theorem total_components :
    MassPartition.totalMass
      (rankedComponentMasses μ₄ components components_family) = 1 / 2 := by
  rw [totalMass_rankedComponentMasses, tsum_fintype]
  norm_num [componentMass_components, Fin.sum_univ_two]

private theorem removed_value : removedMass μ₄ removed₄ = 1 / 6 := by
  simp [removedMass, removed₄, Measure.real, μ₄_singleton, weights]

private theorem surviving_value : survivingMass μ₄ removed₄ = 5 / 6 := by
  have h := probReal_add_probReal_compl (μ := μ₄)
    (MeasurableSet.of_discrete : MeasurableSet removed₄)
  have hr := removed_value
  change μ₄.real removed₄ = 1 / 6 at hr
  change μ₄.real removed₄ᶜ = 5 / 6
  linarith

private theorem dust_value : dustMass μ₄ components components_family = 1 / 3 := by
  unfold dustMass
  rw [surviving_value, total_components]
  norm_num

private theorem deficit_value :
    MassPartition.massDeficit (rankedComponentMasses μ₄ components components_family) = 1 / 2 := by
  rw [MassPartition.massDeficit, total_components]
  norm_num

example : MassPartition.totalMass (rankedComponentMasses μ₄ components components_family) = 1 / 2 :=
  total_components

example : survivingMass μ₄ removed₄ = 5 / 6 := surviving_value

example : removedMass μ₄ removed₄ = 1 / 6 := removed_value

example : dustMass μ₄ components components_family = 1 / 3 := dust_value

example : MassPartition.massDeficit
    (rankedComponentMasses μ₄ components components_family) = 1 / 2 :=
  deficit_value

example : MassPartition.totalMass (rankedComponentMasses μ₄ components components_family) +
    dustMass μ₄ components components_family = survivingMass μ₄ removed₄ := by
  rw [total_components, dust_value, surviving_value]
  norm_num

example : MassPartition.totalMass (rankedComponentMasses μ₄ components components_family) +
    dustMass μ₄ components components_family + removedMass μ₄ removed₄ = 1 := by
  rw [total_components, dust_value, removed_value]
  norm_num

example : MassPartition.massDeficit (rankedComponentMasses μ₄ components components_family) =
    dustMass μ₄ components components_family + removedMass μ₄ removed₄ := by
  rw [deficit_value, dust_value, removed_value]
  norm_num

example : (rankedComponentMasses μ₄ components components_family).1 0 = 1 / 4 := ranked_zero

example : (rankedComponentMasses μ₄ components components_family).1 1 = 1 / 4 := ranked_one

example {k : ℕ} (hk : 2 ≤ k) :
    (rankedComponentMasses μ₄ components components_family).1 k = 0 := ranked_later hk

example (k : ℕ) : rankedMasses (fun _ : Fin 4 => (0 : ℝ≥0)) k = 0 := by simp

open scoped BGW.Probability

example : ‖rankedComponentMasses μ₄ components components_family‖ = 1 / 2 := by
  rw [MassPartition.norm_eq_totalMass, total_components]

private noncomputable def untied : Fin 2 → ℝ≥0 := ![1 / 4, 3 / 4]

private theorem untied_monotone : Monotone untied := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact le_rfl
  · exact_mod_cast (show (1 / 4 : ℝ) ≤ 3 / 4 by norm_num)
  · exact ((not_le_of_gt (by decide : (0 : Fin 2) < 1)) hij).elim
  · exact le_rfl

private theorem sort_untied : Tuple.sort untied = Equiv.refl _ :=
  Tuple.sort_eq_refl_iff_monotone.2 untied_monotone

example : rankedMasses untied 0 = 3 / 4 := by
  rw [rankedMasses_fin]
  change untied (Tuple.sort untied 1) = 3 / 4
  rw [sort_untied]
  rfl

example : rankedMasses untied 1 = 1 / 4 := by
  rw [rankedMasses_fin]
  change untied (Tuple.sort untied 0) = 1 / 4
  rw [sort_untied]
  rfl

example {k : ℕ} (hk : 2 ≤ k) : rankedMasses untied k = 0 := by
  rw [rankedMasses_fin]
  simp [Nat.not_lt_of_ge hk]

private noncomputable def emptyComponents : Fin 2 → Set (Fin 4) := fun _ => ∅

private theorem empty_family : IsComponentFamily Set.univ emptyComponents := by
  refine ⟨(MeasurableSet.of_discrete : MeasurableSet (Set.univ : Set (Fin 4))),
    fun _ => MeasurableSet.of_discrete, ?_, ?_⟩
  · simp [emptyComponents]
  · intro i j hij
    simp [emptyComponents, Function.onFun]

example : survivingMass μ₄ Set.univ = 0 := by simp

example : removedMass μ₄ Set.univ = 1 := by simp

example : dustMass μ₄ emptyComponents empty_family = 0 := dustMass_univ μ₄ _ _

namespace BGW.Fragmentation

private theorem acceptance_tied_fin2_sum :
    (1 / 4 : ℝ) + 1 / 4 = 1 / 2 := by
  norm_num

private theorem acceptance_untied_fin2_order :
    (3 / 4 : ℝ) ≥ 1 / 4 := by
  norm_num

private theorem acceptance_fin4_arithmetic :
    (1 / 2 : ℝ) + 1 / 3 = 5 / 6 ∧
      (1 / 2 : ℝ) + 1 / 3 + 1 / 6 = 1 ∧
      1 - (1 / 2 : ℝ) = 1 / 3 + 1 / 6 := by
  norm_num

private theorem acceptance_univ_arithmetic :
    (0 : ℝ) + 0 = 0 ∧ (0 : ℝ) + 0 + 1 = 1 ∧ 1 - (0 : ℝ) = 0 + 1 := by
  norm_num

end BGW.Fragmentation
