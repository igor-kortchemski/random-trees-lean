/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitRealizationAuxInner
import all BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitWindowFunctionals

/-!
# Continuity reductions for the inverse-spine realization

Positive-measure level sets of a measurable real variable are countable. Dominated convergence
reduces continuity of a parameter integral to almost-sure continuity of its integrand.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk.CriticalBinaryInverseSpineRealization

/-- The positive-measure level sets of a measurable real variable form a countable set. -/
theorem countable_positive_measure_levels {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ)
    (hX : Measurable X) :
    {t : ℝ | 0 < μ {ω | X ω = t}}.Countable := by
  exact Measure.countable_meas_level_set_pos hX

/-- Dominated convergence gives continuity of a scalar parameter integral from almost-sure
continuity of the integrand. -/
private theorem continuousAt_integral_of_ae {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : ℝ → Ω → ℝ) (C t : ℝ)
    (hmeas : ∀ s, AEStronglyMeasurable (F s) μ)
    (hbound : ∀ s, ∀ᵐ ω ∂μ, ‖F s ω‖ ≤ C)
    (hcont : ∀ᵐ ω ∂μ, ContinuousAt (fun s => F s ω) t) :
    ContinuousAt (fun s => ∫ ω, F s ω ∂μ) t := by
  exact tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (Eventually.of_forall hmeas) (Eventually.of_forall hbound)
    (integrable_const C) hcont

/-- Outside a countable exceptional set, almost-sure integrand continuity and a uniform bound
imply continuity of the parameter integral. -/
theorem countable_discontinuities_integral_of_ae {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : ℝ → Ω → ℝ) (C : ℝ)
    (hmeas : ∀ s, AEStronglyMeasurable (F s) μ)
    (hbound : ∀ s, ∀ᵐ ω ∂μ, ‖F s ω‖ ≤ C) (Λ : Set ℝ) (hΛ : Λ.Countable)
    (hcont : ∀ t ∉ Λ, ∀ᵐ ω ∂μ, ContinuousAt (fun s => F s ω) t) :
    {t : ℝ | 0 < t ∧ ¬ContinuousAt (fun s => ∫ ω, F s ω ∂μ) t}.Countable := by
  apply hΛ.mono
  intro t ht
  by_contra htΛ
  exact ht.2 (continuousAt_integral_of_ae μ F C t hmeas hbound (hcont t htΛ))


/-- The fixed litter-and-field law underlying all one-parameter infinite-window integrals. -/
private def oneParameterWindowLaw (K : ℕ) (z : Fin K → ℝ) :
    Measure ((Fin K → Reproduction × ℕ) × ((ℕ × ℕ) → ReproductionField)) :=
  (Measure.infinitePi fun i : Fin K => criticalSelectedIncrementSiblingKernel
    (criticalReverseWindowIncrement K (0, z) i)).prod
    (Measure.infinitePi fun _ : ℕ × ℕ => fieldLaw sharedShiftCriticalBinaryLaw)

private theorem oneParameterWindowLaw_probability (K : ℕ) (z : Fin K → ℝ) :
    IsProbabilityMeasure (oneParameterWindowLaw K z) := by
  let _ : IsProbabilityMeasure (criticalMarkedTiltedFieldLaw 0) :=
    criticalMarkedTiltedFieldLaw_probability 0
  let _ : IsMarkovKernel criticalSelectedIncrementSiblingKernel := by
    dsimp [criticalSelectedIncrementSiblingKernel]
    infer_instance
  dsimp [oneParameterWindowLaw]
  infer_instance

private theorem infiniteWindowFunctional_one_eq_fixed_integral (κ : Option ℝ)
    (K : ℕ) (f : ℝ → ℝ) (hf : Measurable f) (z : Fin K → ℝ) (t : ℝ) :
    criticalInfiniteWindowFunctional κ 1 K f (t, z) =
      ∫ p, criticalInfiniteWindowRatio κ 1 K f (t, z)
        (criticalReverseWindowAssemble 1 K (t, z) p.1 p.2)
        ∂oneParameterWindowLaw K z := by
  have heq : oneParameterWindowLaw K z =
      (Measure.infinitePi fun i : Fin K => criticalSelectedIncrementSiblingKernel
        (criticalReverseWindowIncrement K (t, z) i)).prod
        (Measure.infinitePi fun _ : ℕ × ℕ => fieldLaw sharedShiftCriticalBinaryLaw) := by
    simp only [oneParameterWindowLaw, criticalReverseWindowIncrement_def]
  simp only [criticalInfiniteWindowFunctional_def, criticalReverseWindowSiblingMarkMeasure_def]
  rw [heq, integral_map (measurable_criticalReverseWindowAssemble 1 K (t, z)).aemeasurable
    (measurable_criticalInfiniteWindowRatio κ 1 K f hf (t, z)).aestronglyMeasurable]

/-- For infinite-window functionals, only almost-sure continuity of the explicitly assembled
ratio remains after fixing the litter-and-field law and applying dominated convergence. -/
private theorem countable_discontinuities_infiniteWindowFunctional_one_of_ae
    (κ : Option ℝ) (K : ℕ) (f : ℝ → ℝ) (hf : Measurable f) (z : Fin K → ℝ)
    (Λ : Set ℝ) (hΛ : Λ.Countable)
    (hcont : ∀ t ∉ Λ, ∀ᵐ p ∂oneParameterWindowLaw K z,
      ContinuousAt (fun s => criticalInfiniteWindowRatio κ 1 K f (s, z)
        (criticalReverseWindowAssemble 1 K (s, z) p.1 p.2)) t) :
    {t : ℝ | 0 < t ∧ ¬ContinuousAt
      (fun t => criticalInfiniteWindowFunctional κ 1 K f (t, z)) t}.Countable := by
  let _ : IsProbabilityMeasure (oneParameterWindowLaw K z) :=
    oneParameterWindowLaw_probability K z
  let F : ℝ →
      ((Fin K → Reproduction × ℕ) × ((ℕ × ℕ) → ReproductionField)) → ℝ :=
    fun s p => criticalInfiniteWindowRatio κ 1 K f (s, z)
      (criticalReverseWindowAssemble 1 K (s, z) p.1 p.2)
  have hmeas (s : ℝ) : AEStronglyMeasurable (F s) (oneParameterWindowLaw K z) :=
    ((measurable_criticalInfiniteWindowRatio κ 1 K f hf (s, z)).comp
      (measurable_criticalReverseWindowAssemble 1 K (s, z))).aestronglyMeasurable
  have hbound (s : ℝ) : ∀ᵐ p ∂oneParameterWindowLaw K z, ‖F s p‖ ≤ 1 :=
    Eventually.of_forall fun p =>
      BGW.BranchingRandomWalk.critical_infiniteWindowRatio_norm_le_one κ 1 K f (s, z) _
  have hcount := countable_discontinuities_integral_of_ae (oneParameterWindowLaw K z)
    F 1 hmeas hbound Λ hΛ hcont
  simpa only [F, infiniteWindowFunctional_one_eq_fixed_integral κ K f hf z] using hcount

end BGW.BranchingRandomWalk.CriticalBinaryInverseSpineRealization
