/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitFiniteComputations

/-!
# Critical binary inverse-spine sample

The sample space of the inverse-spine realization, the critical binary constant `C_R`, the
inverse-mass normalizer and the `𝓡⁻¹`-biased law. The reverse-exit observations and window ratios
are those of `CriticalBinaryReverseExit`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

/-- A simultaneously monotone family of good measures, indexed by all real parameters but
constrained only for `1 ≤ κ ≤ κ'`. -/
abbrev CriticalHighBarrierGoodMeasureFamily :=
  {g : ℝ → Measure ℝ // ∀ κ κ' : ℝ,
    1 ≤ κ → κ ≤ κ' → g κ ≤ g κ'}

/-- A sample of the full inverse-spine measure, its good family, and its exponential mass. -/
abbrev CriticalHighBarrierInverseSpineSample :=
  (Measure ℝ × CriticalHighBarrierGoodMeasureFamily) × ℝ

/-- The critical binary value `C_R`. -/
def criticalHighBarrierCR : ℝ :=
  (1 + sharedShiftCriticalRate 2) / 2

/-- The normalizing inverse mass `C_R Λ(0)`. -/
def criticalHighBarrierInverseMassNormalizer : ℝ :=
  criticalHighBarrierCR * criticalHighBarrierLaplace (0 : ℝ → ℝ)

/-- The `𝓡⁻¹`-biased law, with density `1 / (C_R Λ(0) 𝓡)` with respect to `Q`.
Zero inverse mass and `𝓡 = 0` give zero density because real inverse maps zero to zero and
`ENNReal.ofReal` clips negative values. The probability interpretation uses `𝓡 > 0` almost
surely. -/
def criticalHighBarrierInverseSpineBiasedLaw
    (Q : Measure CriticalHighBarrierInverseSpineSample) :
    Measure CriticalHighBarrierInverseSpineSample :=
  Q.withDensity fun p => ENNReal.ofReal
    (criticalHighBarrierInverseMassNormalizer⁻¹ * p.2⁻¹)


end BGW.BranchingRandomWalk
