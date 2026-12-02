/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.TotalVariation.Discrete
public import BGW.Probability.TotalVariation.Bounds

/-!
# Narrow consumer checks for total variation

These examples exercise the discrete formula, the empty typical set, contraction
under maps, and equality for an injective map between countable discrete spaces.
All distances use Mathlib's full `L^1` convention. No condensation statement is
made.
-/

@[expose] public section

open MeasureTheory
open BGW.Probability
open scoped ENNReal BigOperators

namespace BGWTest.TotalVariationNarrow

noncomputable section

/-- Two distinct Dirac masses on a finite discrete type have total variation `2`. -/
theorem tvDist_dirac_ne {α : Type*} [MeasurableSpace α] [Fintype α]
    [MeasurableSingletonClass α] (a b : α) (hab : a ≠ b) :
    tvDist (Measure.dirac a) (Measure.dirac b) = 2 := by
  classical
  rw [TotalVariation.tvDist_eq_tsum_abs, tsum_fintype]
  calc
    _ = ∑ x ∈ {a, b}, |(Measure.dirac a).real {x} - (Measure.dirac b).real {x}| := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro x _ hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp [Measure.real, Ne.symm hx.1, Ne.symm hx.2]
    _ = 2 := by norm_num [Measure.real, Set.indicator_apply, hab, hab.symm]

/-- The setwise bound with `η = 0` applies to two equal finite measures. -/
example {α : Type*} [MeasurableSpace α] (P : Measure α) [IsFiniteMeasure P] :
    tvDist P P ≤ 0 := by
  have h := TotalVariation.tvDist_le_of_forall_set P P 0 (fun _ _ => by simp)
  rw [mul_zero] at h
  exact h

/-- The typical-set estimate with an empty typical set gives the trivial bound `2`. -/
theorem tvDist_le_two_of_empty_typical {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (P Q : Measure α) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    tvDist P Q ≤ 2 := by
  have h := TotalVariation.tvDist_le_of_density_on_of_nonneg P Q (∅ : Set α)
    (fun _ => 0) 0 (le_refl 0) (by simp) (by simp)
  simpa using h

/-- Total variation contracts along a measurable embedding. -/
theorem tvDist_map_le_of_measurableEmbedding {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (P Q : Measure α) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (g : α → β) (hg : MeasurableEmbedding g) :
    tvDist (P.map g) (Q.map g) ≤ tvDist P Q :=
  TotalVariation.tvDist_map_le P Q g hg.measurable

/-- An injective measurable map between countable discrete spaces preserves total variation. -/
theorem tvDist_map_eq_of_injective {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Countable α] [Countable β] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (g : α → β) (hg : Measurable g) (hginj : Function.Injective g) :
    tvDist (P.map g) (Q.map g) = tvDist P Q := by
  rw [TotalVariation.tvDist_eq_tsum_abs, TotalVariation.tvDist_eq_tsum_abs]
  let F : β → ℝ := fun y => |(P.map g).real {y} - (Q.map g).real {y}|
  have hpre (x : α) : g ⁻¹' {g x} = {x} := by
    ext y
    simp [hginj.eq_iff]
  have hpoint (x : α) : F (g x) = |P.real {x} - Q.real {x}| := by
    simp only [F, Measure.real, Measure.map_apply hg (measurableSet_singleton _), hpre]
  have hzero (y : β) (hy : y ∉ Set.range g) : F y = 0 := by
    have hempty : g ⁻¹' {y} = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.notMem_empty, iff_false]
      intro hxy
      exact hy ⟨x, hxy⟩
    simp [F, Measure.real, Measure.map_apply hg, hempty]
  have hsupp : Function.support F ⊆ Set.range g := by
    intro y hy
    by_contra hyr
    exact hy (hzero y hyr)
  calc
    (∑' y, |(P.map g).real {y} - (Q.map g).real {y}|) = ∑' y, F y := rfl
    _ = ∑' x, F (g x) := (hginj.tsum_eq hsupp).symm
    _ = ∑' x, |P.real {x} - Q.real {x}| := tsum_congr hpoint

/-- Forgetting the first coordinate of a residual vector contracts total variation. -/
theorem tvDist_forgetFirst_le (P Q : Measure (Fin 3 → ℕ)) [IsFiniteMeasure P]
    [IsFiniteMeasure Q] :
    tvDist (P.map fun v => fun i : Fin 2 => v i.succ)
      (Q.map fun v => fun i : Fin 2 => v i.succ) ≤ tvDist P Q :=
  TotalVariation.tvDist_map_le P Q _ (measurable_of_countable _)

end
end BGWTest.TotalVariationNarrow
