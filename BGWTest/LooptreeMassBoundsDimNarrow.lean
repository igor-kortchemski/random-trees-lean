/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Looptrees.MassBounds
public import BGW.Geometry.Dimension.LocalMassDistribution

/-! Executable check: composition of the looptree mass bounds with the dimension bound. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical

namespace BGW.Looptrees.MassBoundsExamples

example (e : LoopExcursion) {α δ η : ℝ} (hα : 1 < α) (_hα2 : α < 2)
    (_hδ : 0 < δ) (hδα : δ < α) (hη : 0 < η) (_hη1 : η < 1)
    (hslack : (α - δ) * (1 / α + η) < 1 - η)
    (h : ∀ᵐ u : unitInterval, ∀ᶠ k : ℕ in atTop, ∃ T : unitInterval,
      IsLooptreeJumpBarrier e.1 u T ((2 : ℝ)⁻¹ ^ k) (((2 : ℝ)⁻¹ ^ k) ^ (1 - η))
        (((2 : ℝ)⁻¹ ^ k) ^ (1 / α + η))) :
    ((Real.toNNReal (α - δ) : ℝ≥0) : ℝ≥0∞) ≤
      dimH (univ : Set (CodedLooptree e)) := by
  have hd : ((Real.toNNReal (α - δ) : ℝ≥0) : ℝ) = α - δ :=
    Real.coe_toNNReal _ (sub_nonneg.mpr hδα.le)
  have hgood := ae_mem_looptreeMassGoodSet_of_ae_jumpBarrier e
    (d := Real.toNNReal (α - δ)) (by linarith) hη.le (by simpa only [hd] using hslack) h
  apply BGW.Geometry.Dimension.le_dimH_of_ae_small_closedBall_mass_bound
    (μ := (looptreeMass e : Measure (CodedLooptree e)))
    (d := Real.toNNReal (α - δ)) (s := univ)
  · simpa only [Measure.restrict_univ, looptreeMassGoodSet, mem_ofPred_eq] using hgood
  · simp

end BGW.Looptrees.MassBoundsExamples

#check BGW.Geometry.Dimension.le_dimH_of_ae_small_closedBall_mass_bound
