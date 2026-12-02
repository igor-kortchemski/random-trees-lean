/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitRealizationAuxContinuity

/-!
# The empty-window continuity endpoint

At retained length zero the assembled infinite-window ratio is the elementary quotient
`exp (-f t) / exp (criticalBinaryTilt * t)` near positive time.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk.CriticalBinaryInverseSpineRealization

/-- The zero-window observation with positive start `t` and no retained increments. -/
def zeroWindowObservation (t : ℝ) : ℝ × (Fin 0 → ℝ) :=
  (t, fun i => Fin.elim0 i)

private theorem infiniteWindowRatio_zeroWindow (κ : Option ℝ) (f : ℝ → ℝ)
    (hfnonneg : ∀ y, 0 ≤ f y) (t : ℝ) (ht : 0 < t)
    (litters : Fin 0 → Reproduction × ℕ) (fields : (ℕ × ℕ) → ReproductionField) :
    criticalInfiniteWindowRatio κ 1 0 f (zeroWindowObservation t)
        (criticalReverseWindowAssemble 1 0 (zeroWindowObservation t) litters fields) =
      Real.exp (-f t) / Real.exp (criticalBinaryTilt * t) := by
  cases κ <;>
    simp [zeroWindowObservation, criticalInfiniteWindowRatio_def, criticalReverseWindowDataOK_iff,
      ht, criticalReverseWindowAssemble_def, criticalReverseWindowDataSibling_iff,
      criticalReverseWindowOffSpineSibling_iff, criticalReverseWindowNumerator_def,
      criticalReverseWindowDenominator_def, criticalReverseWindowDenominatorMass_def,
      criticalReverseWindowNumeratorMass_def, criticalReverseWindowRootGood_iff,
      criticalReverseWindowGoodFrom_iff, ENNReal.toReal_ofReal (hfnonneg t),
      ENNReal.toReal_ofReal (Real.exp_nonneg _)]

/-- At retained length zero, the barrier-one functional is the elementary exponential
quotient at every positive start. -/
theorem infiniteWindowFunctional_zeroWindow (κ : Option ℝ) (f : ℝ → ℝ)
    (hfcont : Continuous f) (hfnonneg : ∀ y, 0 ≤ f y) (t : ℝ) (ht : 0 < t) :
    criticalInfiniteWindowFunctional κ 1 0 f (zeroWindowObservation t) =
      Real.exp (-f t) / Real.exp (criticalBinaryTilt * t) := by
  let _ : IsProbabilityMeasure (criticalMarkedTiltedFieldLaw 0) :=
    criticalMarkedTiltedFieldLaw_probability 0
  let _ : IsMarkovKernel criticalSelectedIncrementSiblingKernel := by
    dsimp [criticalSelectedIncrementSiblingKernel]
    infer_instance
  let w₀ := criticalReverseWindowAssemble 1 0 (zeroWindowObservation t)
    (fun i => Fin.elim0 i) (fun _ => criticalEmptyField)
  have hassemble : (fun p :
      (Fin 0 → Reproduction × ℕ) × ((ℕ × ℕ) → ReproductionField) =>
        criticalReverseWindowAssemble 1 0 (zeroWindowObservation t) p.1 p.2) = fun _ => w₀ := by
    funext p
    simp [criticalReverseWindowAssemble_def, criticalReverseWindowDataSibling_iff,
      criticalReverseWindowOffSpineSibling_iff, w₀]
  simp only [criticalInfiniteWindowFunctional_def, criticalReverseWindowSiblingMarkMeasure_def]
  rw [hassemble, Measure.map_const, measure_univ]
  simp only [one_smul]
  rw [integral_dirac' _ _ (measurable_criticalInfiniteWindowRatio κ 1 0 f
    hfcont.measurable (zeroWindowObservation t)).stronglyMeasurable]
  exact infiniteWindowRatio_zeroWindow κ f hfnonneg t ht _ _

private theorem continuousAt_infiniteWindowFunctional_zeroWindow (κ : Option ℝ)
    (f : ℝ → ℝ) (hfcont : Continuous f) (hfnonneg : ∀ y, 0 ≤ f y) {t : ℝ}
    (ht : 0 < t) :
    ContinuousAt (fun s => criticalInfiniteWindowFunctional κ 1 0 f
      (zeroWindowObservation s)) t := by
  have hc : ContinuousAt (fun s : ℝ =>
      Real.exp (-f s) / Real.exp (criticalBinaryTilt * s)) t := by
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · exact Real.exp_ne_zero _
  apply hc.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact infiniteWindowFunctional_zeroWindow κ f hfcont hfnonneg s hs

private theorem countable_discontinuities_infiniteWindowFunctional_zero
    (κ : Option ℝ) (f : ℝ → ℝ) (hfcont : Continuous f) (hfnonneg : ∀ y, 0 ≤ f y) :
    {t : ℝ | 0 < t ∧ ¬ContinuousAt (fun t =>
      criticalInfiniteWindowFunctional κ 1 0 f (t, fun i => Fin.elim0 i)) t}.Countable := by
  apply Set.countable_empty.mono
  rintro t ⟨ht, hcont⟩
  exact hcont (continuousAt_infiniteWindowFunctional_zeroWindow κ f hfcont hfnonneg ht)

end BGW.BranchingRandomWalk.CriticalBinaryInverseSpineRealization
