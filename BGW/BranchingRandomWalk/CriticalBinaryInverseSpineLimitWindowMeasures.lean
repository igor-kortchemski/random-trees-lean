/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitStoppedData

/-!
# Atomic expansion of nonkilled overshoot measures

The nonkilled high-barrier overshoot measure decomposes into unit Dirac atoms, which expands its
lower integrals. The window correction estimates are owned by
`CriticalBinaryReverseExitWindowFunctionals`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

/-- Addresses carry their discrete measurable structure for exit-address point measures. -/
local instance : MeasurableSpace (List ℕ) := ⊤

private theorem nonkilledHighBarrierOvershootMeasure_eq_sum (L x : ℝ)
    (ω : ReproductionField) :
    nonkilledHighBarrierOvershootMeasure L x ω =
      Measure.sum fun n : ℕ =>
        ∑ u ∈ (generation (tree ω) n).filter (fun u =>
          (∀ k < u.length, position x ω (u.take k) ≤ L) ∧ L < position x ω u),
          Measure.dirac (position x ω u - L) := by
  classical
  unfold nonkilledHighBarrierOvershootMeasure nonkilledHighBarrierExitAddressMeasure
  rw [Measure.map_sum (measurable_of_countable _).aemeasurable]
  congr 1
  funext n
  rw [Measure.map_finset_sum (measurable_of_countable _).aemeasurable]
  apply Finset.sum_congr rfl
  intro u hu
  exact Measure.map_dirac' (measurable_of_countable _) u

private theorem lintegral_nonkilledHighBarrierOvershootMeasure (L x : ℝ)
    (ω : ReproductionField) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ y, g y ∂nonkilledHighBarrierOvershootMeasure L x ω) =
      ∑' n : ℕ, ∑ u ∈ (generation (tree ω) n).filter (fun u =>
        (∀ k < u.length, position x ω (u.take k) ≤ L) ∧ L < position x ω u),
        g (position x ω u - L) := by
  classical
  rw [nonkilledHighBarrierOvershootMeasure_eq_sum, lintegral_sum_measure]
  congr 1
  funext n
  rw [lintegral_finsetSum_measure]
  apply Finset.sum_congr rfl
  intro u hu
  exact lintegral_dirac' _ hg

end BGW.BranchingRandomWalk
