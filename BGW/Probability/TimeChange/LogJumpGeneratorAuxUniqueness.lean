/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.TimeChange.LogJumpGeneratorAuxProcessBase

/-!
# Uniqueness for canonical [BertoinKortchemski2016] process laws

The canonical jump-and-hold specification determines minimal cemetery laws, and almost-everywhere
transport from a common cemetery law determines the resulting real path law.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal NNReal Topology ProbabilityTheory ZeroAtInfty

namespace BGW.Probability.TimeChange

open BGW.Skorokhod BGW.Probability.Feller

namespace LogJumpApproximation

private theorem canonicalCemeterySource_congr {κ₁ κ₂ : Kernel (WithTop ℝ) (WithTop ℝ)}
    (hκ₁ : IsMarkovKernel κ₁) (hκ₂ : IsMarkovKernel κ₂)
    (h : κ₁ = κ₂) (x : WithTop ℝ) :
    (canonicalCemeteryChainLaw κ₁ hκ₁ x).prod iidUnitExponentialLaw =
      (canonicalCemeteryChainLaw κ₂ hκ₂ x).prod iidUnitExponentialLaw := by
  cases h
  rfl

/-- Any two processes satisfying the canonical minimal specification have the same horizon laws. -/
theorem minimalCemeteryProcess_law_unique_of_spec (data : LogJumpGeneratorData) (n : ℕ) (x : ℝ)
    (Q R : MinimalCemeteryProcess data n x) (T : ℝ≥0) : Q.law T = R.law T := by
  have hkernel : Q.jumpKernel = R.jumpKernel := by
    apply Kernel.ext
    intro z
    rw [Q.jumpKernel_apply, R.jumpKernel_apply]
  have hsource : ((canonicalCemeteryChainLaw Q.jumpKernel Q.jumpKernel_markov (x : WithTop ℝ)).prod
      iidUnitExponentialLaw) =
      ((canonicalCemeteryChainLaw R.jumpKernel R.jumpKernel_markov (x : WithTop ℝ)).prod
        iidUnitExponentialLaw) :=
    canonicalCemeterySource_congr Q.jumpKernel_markov R.jumpKernel_markov hkernel x
  apply ProbabilityMeasure.toMeasure_injective
  rw [Q.law_eq T, R.law_eq T, hsource]
  apply Measure.map_congr
  have hQ := Q.path_eval T
  have hR := R.path_eval T
  filter_upwards [hsource ▸ hQ, hR] with w hwQ hwR
  apply Subtype.ext
  funext t
  rw [hwQ t, hwR t]

/-- Almost-everywhere transport from one cemetery law determines the real fixed-horizon law. -/
theorem realLaw_unique_of_transport {T : ℝ≥0}
    {μ : Measure (CemeteryPath (T : ℝ))}
    {ν ξ : ProbabilityMeasure (D (T : ℝ) ℝ)}
    (hν : ∃ F : CemeteryPath (T : ℝ) → D (T : ℝ) ℝ,
      Measurable F ∧ (ν : Measure _) = μ.map F ∧
        ∀ᵐ p ∂μ, ∀ t, F p t = (p.1 t).recTopCoe 0 id)
    (hξ : ∃ F : CemeteryPath (T : ℝ) → D (T : ℝ) ℝ,
      Measurable F ∧ (ξ : Measure _) = μ.map F ∧
        ∀ᵐ p ∂μ, ∀ t, F p t = (p.1 t).recTopCoe 0 id) :
    ν = ξ := by
  obtain ⟨F, hFmeas, hFlaw, hF⟩ := hν
  obtain ⟨G, hGmeas, hGlaw, hG⟩ := hξ
  apply ProbabilityMeasure.toMeasure_injective
  rw [hFlaw, hGlaw]
  apply Measure.map_congr
  filter_upwards [hF, hG] with q hqF hqG
  apply BGW.Skorokhod.ext
  intro t
  rw [hqF t, hqG t]

end LogJumpApproximation
end BGW.Probability.TimeChange
