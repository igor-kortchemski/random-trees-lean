/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module
public import BGW.StableTrees.LeafConditioning.GeneralAInf.Asymptotic
import BGW.StableTrees.Attraction.StableDomainTail

/-!
# Finite-variance marked-count asymptotics

The finite-variance local limit for arbitrary offspring marks and its exact leaf-count
formulation.
-/

@[expose] public section

namespace BGW.StableTrees.LeafConditioning.GeneralA.Asymptotic

open MeasureTheory ProbabilityTheory Filter BGW BGW.StableTrees BGW.LocallyFinite
open BGW.StableTrees.LeafConditioning
open BGW.StableTrees.Attraction BGW.Probability.RandomWalk
open scoped ENNReal Topology

/-- The finite-variance local limit for arbitrary offspring marks. The premise `_hap`
is retained for fidelity to the source statement; not used by the proof. -/
@[nolint unusedArguments]
theorem thm81_finiteVariance_corrected {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (_hap : Aperiodic μ) (hvar : Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepLaw μ))
    {A : Set ℕ} (hA : μ.toMeasure A ≠ 0) :
    (∀ n : ℕ, ¬ ((arithFactor μ A : ℤ) ∣ (n : ℤ) - 1) →
        bienaymeLaw μ.toMeasure {T | zetaA A T = n} = 0) ∧
    Tendsto (fun j : ℕ =>
        ((arithFactor μ A * j + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) *
          (bienaymeLaw μ.toMeasure).real
            {T | zetaA A T = ((arithFactor μ A * j + 1 : ℕ) : ℕ∞)})
      atTop
      (𝓝 ((arithFactor μ A : ℝ) * Real.sqrt (2 * (μ.toMeasure A).toReal) /
        (2 * Real.sqrt (Probability.RandomWalk.variance (stepLaw μ)) * Real.sqrt Real.pi))) := by
  have hDA : ∃ a, StableDomain μ 2 a := ⟨_, Scalar.stableDomain_of_finiteVariance hc hne
    (Attraction.memLp_offspring_of_integrable_sq hvar)⟩
  have hgeneral := GeneralAInf.BlockLocal.thm81_corrected_general hc hne hDA hA
  refine ⟨hgeneral.1, ?_⟩
  exact (GeneralAInf.Asymptotic.thm81_corrected_general_finiteVariance_iff
    hc hne hDA hvar hA).2.1 hgeneral.2

/-- Specialization to leaves: the finite-variance limit at `A = {0}`, expressed
with `leafCountEvent` and `leafProb`, without an additional aperiodicity hypothesis. -/
theorem thm81_finiteVariance_leaves {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hvar : Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepLaw μ)) :
    (∀ n : ℕ, ¬ ((arithFactor μ {0} : ℤ) ∣ (n : ℤ) - 1) →
        bienaymeLaw μ.toMeasure (leafCountEvent n) = 0) ∧
    Tendsto (fun j : ℕ =>
        ((arithFactor μ {0} * j + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) *
          leafProb μ (arithFactor μ {0} * j + 1))
      atTop
      (𝓝 ((arithFactor μ {0} : ℝ) * Real.sqrt (2 * (μ 0).toReal) /
        (2 * Real.sqrt (Probability.RandomWalk.variance (stepLaw μ)) * Real.sqrt Real.pi))) := by
  have hA : μ.toMeasure {0} ≠ 0 := by
    simpa only [PMF.toMeasure_apply_singleton μ 0 (measurableSet_singleton 0)] using
      hc.apply_zero_ne_zero hne
  have hDA : ∃ a, StableDomain μ 2 a := ⟨_, Scalar.stableDomain_of_finiteVariance hc hne
    (Attraction.memLp_offspring_of_integrable_sq hvar)⟩
  have hgeneral := GeneralAInf.BlockLocal.thm81_corrected_general hc hne hDA hA
  refine ⟨fun n hn => ?_, ?_⟩
  · rw [← GeneralAInf.Asymptotic.zetaA_zero_eq_leafCount hc hne n]
    exact hgeneral.1 n hn
  · have ht := (GeneralAInf.Asymptotic.thm81_corrected_general_finiteVariance_iff
      hc hne hDA hvar hA).2.1 hgeneral.2
    simpa only [zetaAProb_zero_eq_leafProb hc hne,
      PMF.toMeasure_apply_singleton μ 0 (measurableSet_singleton 0)] using ht

end BGW.StableTrees.LeafConditioning.GeneralA.Asymptotic
