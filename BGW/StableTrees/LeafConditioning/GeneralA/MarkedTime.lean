/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.GeneralA.Moments
public import BGW.StableTrees.LeafConditioning.GeneralA.Regroup

/-!
Adapted from the formalization accompanying [Kortchemski2012],
`BGWLeaves/GeneralA/MarkedTime.lean`.

The probability law of one A-marked time increment.
-/

@[expose] public section
namespace BGW.StableTrees.LeafConditioning.GeneralA.MarkedTime

open MeasureTheory ProbabilityTheory BGW BGW.StableTrees BGW.Probability.RandomWalk
open BGW.StableTrees.Attraction
open MarkedWalk Regroup Moments
open scoped ENNReal Topology

noncomputable section
attribute [local instance] Classical.propDecidable

/-- A normalization at zero mass is immaterial after multiplication by that mass;
we use the probability law `δ₀` in that case. -/
noncomputable def normalizedFinite (ν : Measure ℤ) : Measure ℤ :=
  if ν Set.univ = 0 then Measure.dirac 0 else (ν Set.univ)⁻¹ • ν

/-- Normalization of a finite integer measure is a probability measure. -/
theorem normalized_probability (ν : Measure ℤ) [IsFiniteMeasure ν] :
    IsProbabilityMeasure (normalizedFinite ν) := by
  by_cases h : ν Set.univ = 0
  · simp only [normalizedFinite, ite_eq_left h]; infer_instance
  · constructor
    rw [normalizedFinite, ite_eq_right h, Measure.smul_apply, smul_eq_mul,
      ENNReal.inv_mul_cancel h (measure_ne_top _ _)]

/-- Scaling a normalizedFinite finite measure by its total mass recovers the original measure. -/
theorem mass_smul_normalized (ν : Measure ℤ) [IsFiniteMeasure ν] :
    (ν Set.univ) • normalizedFinite ν = ν := by
  by_cases h : ν Set.univ = 0
  · have hν : ν = 0 := Measure.measure_univ_eq_zero.mp h
    simp [hν]
  · rw [normalizedFinite, ite_eq_right h, smul_smul,
      ENNReal.mul_inv_cancel h (measure_ne_top _ _), one_smul]

/-- Integrability is preserved by normalization of a finite measure. -/
theorem integrable_normalized (ν : Measure ℤ) [IsFiniteMeasure ν] (f : ℤ → ℝ)
    (hf : Integrable f ν) : Integrable f (normalizedFinite ν) := by
  by_cases h : ν Set.univ = 0
  · rw [normalizedFinite, ite_eq_left h]
    exact integrable_dirac (by simp)
  · rw [normalizedFinite, ite_eq_right h]
    exact hf.smul_measure (ENNReal.inv_ne_top.mpr h)

/-- The marked step law is the shifted image of the offspring measure restricted to the mark
set. -/
theorem markedStep_eq_map_restrict (μ : PMF ℕ) (A : Set ℕ) :
    markedStep (fun k => μ k) A =
      (μ.toMeasure.restrict A).map (fun k : ℕ => (k : ℤ) - 1) := by
  rw [← Measure.sum_smul_dirac (μ.toMeasure.restrict A), Measure.map_sum (by fun_prop)]
  simp_rw [Measure.map_smul (f := fun k : ℕ => (k : ℤ) - 1) _
    (measurable_of_countable _).aemeasurable,
    Measure.map_dirac' (measurable_of_countable (fun k : ℕ => (k : ℤ) - 1))]
  unfold markedStep weightedStep
  congr 1
  funext k
  by_cases hk : k ∈ A <;>
    simp [Measure.restrict_apply (measurableSet_singleton _), hk,
      PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)]

private instance markedStep_finite (μ : PMF ℕ) (A : Set ℕ) :
    IsFiniteMeasure (markedStep (fun k => μ k) A) := by
  rw [markedStep_eq_map_restrict]
  infer_instance

private instance unmarkedStep_finite (μ : PMF ℕ) (A : Set ℕ) :
    IsFiniteMeasure (unmarkedStep (fun k => μ k) A) := by
  unfold unmarkedStep
  infer_instance

/-- The total mass of the marked step law is the offspring mass of the mark set. -/
theorem markedStep_mass (μ : PMF ℕ) (A : Set ℕ) :
    markedStep (fun k => μ k) A Set.univ = μ.toMeasure A := by
  rw [markedStep_eq_map_restrict, Measure.map_apply (by fun_prop) MeasurableSet.univ]
  simp

/-- The offspring step law is the sum of its marked and unmarked components. -/
theorem stepLaw_decomposition (μ : PMF ℕ) (A : Set ℕ) :
    stepLaw μ = markedStep (fun k => μ k) A + unmarkedStep (fun k => μ k) A := by
  rw [unmarkedStep, markedStep_eq_map_restrict, markedStep_eq_map_restrict,
    ← Measure.map_add _ _ (measurable_of_countable _),
    Measure.restrict_add_restrict_compl MeasurableSet.of_discrete]
  rfl

private theorem intWalk_smul (r : ℝ≥0∞) (ν : Measure ℤ)
    [IsProbabilityMeasure ν] (n : ℕ) :
    intWalk (r • ν) n = r ^ n • intWalk ν n := by
  induction n with
  | zero => simp [intWalk]
  | succ n ih =>
    rw [intWalk, ih, Measure.conv_smul_left, Measure.conv_smul_right, smul_smul, ← pow_succ]
    rfl

/-- The block law is the convolution of the normalizedFinite marked component with the geometric
unmarked block law. -/
theorem blockLaw_eq_normalized (μ : PMF ℕ) (A : Set ℕ) :
    blockLaw (markedStep (fun k => μ k) A) (unmarkedStep (fun k => μ k) A) =
      (normalizedFinite (markedStep (fun k => μ k) A)).conv
        (geometricLaw (μ.toMeasure A) (normalizedFinite (unmarkedStep (fun k => μ k) A))) := by
  let α := markedStep (fun k => μ k) A
  let β := unmarkedStep (fun k => μ k) A
  have := normalized_probability α
  have := normalized_probability β
  have hα : μ.toMeasure A • normalizedFinite α = α := by
    simpa only [α, markedStep_mass] using mass_smul_normalized α
  have hβ : (1 - μ.toMeasure A) • normalizedFinite β = β := by
    have hm : β Set.univ = 1 - μ.toMeasure A := by
      dsimp [β, unmarkedStep]
      rw [markedStep_mass, prob_compl_eq_one_sub MeasurableSet.of_discrete]
    rw [← hm]
    exact mass_smul_normalized β
  change blockLaw α β = _
  rw [blockLaw, ← hα, ← hβ]
  simp_rw [intWalk_smul]
  rw [Measure.conv_smul_left, ← Measure.conv_smul_right]
  congr 1
  ext s hs
  simp only [Measure.smul_apply, Measure.sum_apply _ hs, smul_eq_mul, geometricLaw]
  simp only [mul_assoc]
  rw [ENNReal.tsum_mul_left]

/-- For a mark set of positive offspring mass, the associated block law is a probability
measure. -/
theorem blockLaw_probability {μ : PMF ℕ} {A : Set ℕ} (hA : μ.toMeasure A ≠ 0) :
    IsProbabilityMeasure
      (blockLaw (markedStep (fun k => μ k) A) (unmarkedStep (fun k => μ k) A)) := by
  have := normalized_probability (markedStep (fun k => μ k) A)
  have := normalized_probability (unmarkedStep (fun k => μ k) A)
  have := geometricLaw_probability hA prob_le_one (normalizedFinite (unmarkedStep (fun k => μ k) A))
  rw [blockLaw_eq_normalized]
  infer_instance

end
end BGW.StableTrees.LeafConditioning.GeneralA.MarkedTime
