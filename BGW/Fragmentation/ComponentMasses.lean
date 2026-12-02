/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.MassPartition
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Component masses and dust

Measurable disjoint component masses are ranked as a mass partition. Dust is the ordinary
real difference between surviving mass and ranked component mass.
-/

@[expose] public section

noncomputable section

open scoped Classical ENNReal ENat NNReal lp

open MeasureTheory Set

/-!
## Component masses and dust

Main interfaces: `IsComponentFamily`, `componentMass`, `survivingMass`, `removedMass`,
`rankedComponentMasses`, and `dustMass`, with their probability-accounting identities and bounds.
-/

namespace BGW.Fragmentation

open BGW.Probability
open scoped BGW.Probability

variable {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- Measurable pairwise-disjoint retained components contained in the complement of `C`. -/
def IsComponentFamily (C : Set Ω) (A : ι → Set Ω) : Prop :=
  MeasurableSet C ∧ (∀ i, MeasurableSet (A i)) ∧ (∀ i, A i ⊆ Cᶜ) ∧
    Pairwise (Function.onFun Disjoint A)

/-- The nonnegative real measure of one retained component. Measure `⊤` on `A i` converts
to `0`; finiteness of that measure is required for real-mass interpretation. -/
def componentMass (μ : Measure Ω) (A : ι → Set Ω) (i : ι) : ℝ≥0 :=
  (μ (A i)).toNNReal

/-- Real coercion of a component mass agrees with total real measure conversion. -/
@[simp] theorem componentMass_coe (A : ι → Set Ω) (i : ι) :
    (componentMass μ A i : ℝ) = μ.real (A i) := by
  rfl

/-- The mass on the retained region. Measure `⊤` on `Cᶜ` converts to `0`; finiteness of
that measure is required for real-mass interpretation. -/
def survivingMass (μ : Measure Ω) (C : Set Ω) : ℝ := μ.real Cᶜ

/-- The mass on the removed set. Measure `⊤` on `C` converts to `0`; finiteness of that
measure is required for real-mass interpretation. -/
def removedMass (μ : Measure Ω) (C : Set Ω) : ℝ := μ.real C

/-- A probability measure makes every measurable disjoint component family summable. -/
theorem summable_componentMass [IsProbabilityMeasure μ] {C : Set Ω}
    (A : ι → Set Ω) (hA : IsComponentFamily C A) : Summable (componentMass μ A) := by
  have hbound : ∑' i, (componentMass μ A i : ℝ≥0∞) ≤ 1 := by
    calc
      ∑' i, (componentMass μ A i : ℝ≥0∞) = ∑' i, μ (A i) := by
        apply tsum_congr
        intro i
        exact ENNReal.coe_toNNReal (measure_ne_top μ (A i))
      _ ≤ μ Set.univ := tsum_measure_le_measure_univ (μ := μ)
        (fun i => (hA.2.1 i).nullMeasurableSet)
        (fun _ _ hij => (hA.2.2.2 hij).aedisjoint)
      _ = 1 := measure_univ
  apply ENNReal.tsum_coe_ne_top_iff_summable.1
  exact (hbound.trans_lt ENNReal.one_lt_top).ne

/-- Component masses sum to at most the mass of the retained region. -/
theorem tsum_componentMass_le_survivingMass [IsProbabilityMeasure μ] {C : Set Ω}
    (A : ι → Set Ω) (hA : IsComponentFamily C A) :
    ∑' i, (componentMass μ A i : ℝ) ≤ survivingMass μ C := by
  have hbound : ∑' i, (componentMass μ A i : ℝ≥0∞) ≤ μ Cᶜ := by
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    calc
      ∑ i ∈ s, (componentMass μ A i : ℝ≥0∞) = ∑ i ∈ s, μ (A i) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact ENNReal.coe_toNNReal (measure_ne_top μ (A i))
      _ = μ (⋃ i ∈ s, A i) := by
        rw [measure_biUnion_finset (fun i _ j _ hij => hA.2.2.2 hij)
          (fun i _ => hA.2.1 i)]
      _ ≤ μ Cᶜ := measure_mono (Set.iUnion_subset fun i =>
        Set.iUnion_subset fun _ => hA.2.2.1 i)
  have hreal := ENNReal.toReal_mono (measure_ne_top μ Cᶜ) hbound
  rw [ENNReal.tsum_toReal_eq (fun i => ENNReal.coe_ne_top)] at hreal
  simpa [componentMass_coe, survivingMass, Measure.real] using hreal

/-- Component masses in a probability space have real total mass at most one. -/
theorem tsum_componentMass_le_one [IsProbabilityMeasure μ] {C : Set Ω}
    (A : ι → Set Ω) (hA : IsComponentFamily C A) :
    ∑' i, (componentMass μ A i : ℝ) ≤ 1 := by
  exact (tsum_componentMass_le_survivingMass μ A hA).trans (by
    change (μ Cᶜ).toReal ≤ 1
    calc
      (μ Cᶜ).toReal ≤ (μ Set.univ).toReal :=
        ENNReal.toReal_mono (measure_ne_top μ Set.univ) (measure_mono (Set.subset_univ _))
      _ = 1 := by simp)

/-- Rank the masses of a measurable disjoint family in a probability space. -/
def rankedComponentMasses [IsProbabilityMeasure μ] (A : ι → Set Ω) {C : Set Ω}
    (hA : IsComponentFamily C A) : MassPartition :=
  rankedMassPartition (componentMass μ A) (summable_componentMass μ A hA)
    (tsum_componentMass_le_one μ A hA)

/-- Entries of the ranked component package are ranked component masses, by
`rankedMassPartition_apply`. -/
@[simp] theorem rankedComponentMasses_apply [IsProbabilityMeasure μ]
    (A : ι → Set Ω) {C : Set Ω} (hA : IsComponentFamily C A) (k : ℕ) :
    (rankedComponentMasses μ A hA).1 k = (rankedMasses (componentMass μ A) k : ℝ) := by
  exact rankedMassPartition_apply _ _ _ _

/-- The ranked component total is the sum of the original component masses. -/
theorem totalMass_rankedComponentMasses [IsProbabilityMeasure μ]
    (A : ι → Set Ω) {C : Set Ω} (hA : IsComponentFamily C A) :
    MassPartition.totalMass (rankedComponentMasses μ A hA) =
      ∑' i, (componentMass μ A i : ℝ) := by
  exact MassPartition.totalMass_rankedMassPartition _ _ _

/-- Retained mass not accounted for by ranked components is dust. -/
def dustMass [IsProbabilityMeasure μ] (A : ι → Set Ω) {C : Set Ω}
    (hA : IsComponentFamily C A) : ℝ :=
  survivingMass μ C - MassPartition.totalMass (rankedComponentMasses μ A hA)

/-- Ranked components account for at most the surviving mass. -/
theorem totalMass_rankedComponentMasses_le [IsProbabilityMeasure μ]
    (A : ι → Set Ω) {C : Set Ω} (hA : IsComponentFamily C A) :
    MassPartition.totalMass (rankedComponentMasses μ A hA) ≤ survivingMass μ C := by
  rw [totalMass_rankedComponentMasses]
  exact tsum_componentMass_le_survivingMass μ A hA

/-- Dust is nonnegative. -/
theorem dustMass_nonneg [IsProbabilityMeasure μ] (A : ι → Set Ω)
    {C : Set Ω} (hA : IsComponentFamily C A) : 0 ≤ dustMass μ A hA := by
  exact sub_nonneg.2 (totalMass_rankedComponentMasses_le μ A hA)

/-- Ranked component mass plus dust recovers the surviving mass. -/
theorem sum_ranked_add_dust [IsProbabilityMeasure μ] (A : ι → Set Ω)
    {C : Set Ω} (hA : IsComponentFamily C A) :
    MassPartition.totalMass (rankedComponentMasses μ A hA) + dustMass μ A hA =
      survivingMass μ C := by
  unfold dustMass
  ring

/-- Ranked mass, dust, and removed mass add to one. -/
theorem sum_ranked_add_dust_add_removed [IsProbabilityMeasure μ]
    (A : ι → Set Ω) {C : Set Ω} (hA : IsComponentFamily C A) :
    MassPartition.totalMass (rankedComponentMasses μ A hA) + dustMass μ A hA +
        removedMass μ C = 1 := by
  rw [sum_ranked_add_dust]
  simpa [survivingMass, removedMass, add_comm] using
    probReal_add_probReal_compl (μ := μ) hA.1

/-- The unit-mass deficit separates into dust and removed mass. -/
theorem massDeficit_rankedComponentMasses [IsProbabilityMeasure μ]
    (A : ι → Set Ω) {C : Set Ω} (hA : IsComponentFamily C A) :
    MassPartition.massDeficit (rankedComponentMasses μ A hA) =
      dustMass μ A hA + removedMass μ C := by
  have h := sum_ranked_add_dust_add_removed μ A hA
  unfold MassPartition.massDeficit dustMass at *
  linarith

/-- Removing everything leaves no surviving mass. -/
@[simp] theorem survivingMass_univ :
    survivingMass μ Set.univ = 0 := by
  simp [survivingMass]

/-- Removing everything removes unit mass. -/
@[simp] theorem removedMass_univ [IsProbabilityMeasure μ] :
    removedMass μ Set.univ = 1 := by
  simp [removedMass, Measure.real]

/-- Removing everything leaves no dust, whatever measurable family was retained. -/
theorem dustMass_univ [IsProbabilityMeasure μ] (A : ι → Set Ω)
    (hA : IsComponentFamily Set.univ A) : dustMass μ A hA = 0 := by
  have hle := totalMass_rankedComponentMasses_le μ A hA
  rw [survivingMass_univ] at hle
  have hz := le_antisymm hle (MassPartition.totalMass_nonneg _)
  unfold dustMass
  rw [survivingMass_univ, hz]
  simp

end BGW.Fragmentation

