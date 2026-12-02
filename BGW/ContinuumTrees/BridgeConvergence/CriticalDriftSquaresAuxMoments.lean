/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.ContinuumTrees.BridgeConvergence.CriticalDriftSquaresAuxLLT
import BGW.Probability.BridgeConvergence.TriangularGaussianLLTAuxTilted
import Mathlib.Probability.Moments.Variance

/-!
# Moment transport for Gaussian raw squares

Private identities between natural-valued PMF moments and the integer random-walk
moments used by the attraction API.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace BGW.Probability.BridgeConvergence.CriticalDriftSquares

open BGW.Probability.RandomWalk
private theorem integrable_nat_of_integer {μ : PMF ℕ}
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure μ)) :
    Integrable (fun j : ℕ => (j : ℝ)) μ.toMeasure := by
  rw [stepIntegerMeasure, integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
    (measurable_of_countable _).aemeasurable] at hint
  simpa only [Function.comp_def, Int.cast_natCast] using hint

private theorem integrable_nat_sq_of_integer {μ : PMF ℕ}
    (hsq : Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepIntegerMeasure μ)) :
    Integrable (fun j : ℕ => (j : ℝ) ^ 2) μ.toMeasure := by
  rw [stepIntegerMeasure, integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
    (measurable_of_countable _).aemeasurable] at hsq
  simpa only [Function.comp_def, Int.cast_natCast] using hsq

private theorem integrable_integer_of_sq {μ : PMF ℕ}
    (hsq : Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepIntegerMeasure μ)) :
    Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure μ) := by
  let _ : IsProbabilityMeasure (stepIntegerMeasure μ) := by
    unfold stepIntegerMeasure
    infer_instance
  have hmem : MemLp (fun z : ℤ => (z : ℝ)) 2 (stepIntegerMeasure μ) :=
    (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).2 hsq
  exact memLp_one_iff_integrable.mp (hmem.mono_exponent one_le_two)

private theorem stepMean_eq_mean_of_integrable {μ : PMF ℕ}
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure μ)) :
    stepMean μ = mean (stepIntegerMeasure μ) := by
  apply stepMean_eq_randomWalkMean_of_summable
  have hnat := integrable_nat_of_integer hint
  have hs := (integrable_pmf_iff μ (fun j : ℕ => (j : ℝ))).mp hnat
  simpa [Real.norm_of_nonneg (Nat.cast_nonneg _), mul_comm] using hs

private theorem integral_sq_eq_variance_add_mean_sq {μ : PMF ℕ}
    (hsq : Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepIntegerMeasure μ)) :
    (∫ z, (z : ℝ) ^ 2 ∂stepIntegerMeasure μ) =
      variance (stepIntegerMeasure μ) + mean (stepIntegerMeasure μ) ^ 2 := by
  let _ : IsProbabilityMeasure (stepIntegerMeasure μ) := by
    unfold stepIntegerMeasure
    infer_instance
  have hmem : MemLp (fun z : ℤ => (z : ℝ)) 2 (stepIntegerMeasure μ) :=
    (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).2 hsq
  have hv := ProbabilityTheory.variance_eq_sub hmem
  rw [ProbabilityTheory.variance_eq_integral hmem.aemeasurable] at hv
  simp only [Pi.pow_apply] at hv
  change (∫ z, (z : ℝ) ^ 2 ∂stepIntegerMeasure μ) =
    (∫ z, ((z : ℝ) - mean (stepIntegerMeasure μ)) ^ 2 ∂stepIntegerMeasure μ) +
      mean (stepIntegerMeasure μ) ^ 2
  simp only [mean]
  rw [hv]
  ring

private theorem variance_pos_of_span {μ : PMF ℕ}
    (hsq : Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepIntegerMeasure μ))
    (hspan : HasSpan (stepIntegerMeasure μ) 1) :
    0 < variance (stepIntegerMeasure μ) := by
  let _ : IsProbabilityMeasure (stepIntegerMeasure μ) := by
    unfold stepIntegerMeasure
    infer_instance
  have hmem : MemLp (fun z : ℤ => (z : ℝ)) 2 (stepIntegerMeasure μ) :=
    (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).2 hsq
  have hne : variance (stepIntegerMeasure μ) ≠ 0 := by
    intro hv
    have hv' : Var[(fun z : ℤ => (z : ℝ)); stepIntegerMeasure μ] = 0 := by
      rw [ProbabilityTheory.variance_eq_integral hmem.aemeasurable]
      exact hv
    obtain ⟨z₀, hz₀⟩ := (ae_eq_integral_of_variance_eq_zero hmem hv').exists
    have hconst : ∀ᵐ z ∂stepIntegerMeasure μ, z = z₀ := by
      filter_upwards [ae_eq_integral_of_variance_eq_zero hmem hv'] with z hz
      have hzm : (z : ℝ) = (z₀ : ℝ) := hz.trans hz₀.symm
      exact_mod_cast hzm
    have hlat : IsLatticeLaw (stepIntegerMeasure μ) := by
      refine ⟨z₀, 2, by omega, ?_⟩
      filter_upwards [hconst] with z hz
      simp [hz]
    exact not_lattice_of_span_one hspan hlat
  have hnonneg : 0 ≤ variance (stepIntegerMeasure μ) := by
    unfold BGW.Probability.RandomWalk.variance
    exact integral_nonneg fun z => sq_nonneg _
  exact lt_of_le_of_ne hnonneg hne.symm

private theorem stepIntegerMeasure_lt_neg_one (μ : PMF ℕ) :
    stepIntegerMeasure μ {z : ℤ | z < -1} = 0 := by
  rw [stepIntegerMeasure, Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
  have hpre : (fun j : ℕ => (j : ℤ)) ⁻¹' {z : ℤ | z < -1} = ∅ := by
    ext j
    simp only [Set.preimage_ofPred_eq, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    have hj : (0 : ℤ) ≤ j := Int.natCast_nonneg j
    omega
  rw [hpre, measure_empty]

end BGW.Probability.BridgeConvergence.CriticalDriftSquares
