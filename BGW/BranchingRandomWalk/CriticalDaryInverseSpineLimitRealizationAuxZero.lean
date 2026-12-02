/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxContinuity
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxWindowInterface

/-!
# The empty-window continuity endpoint

At critical d-ary retained length zero the assembled infinite-window ratio is the elementary
quotient `exp (-f t) / exp (sharedShiftCriticalTilt _d₀ * t)` near positive time.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk.CriticalDaryInverseSpineRealization

/-- The zero-window observation with positive start `t` and no retained critical d-ary
increments. -/
private def zeroWindowObservation (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (t : ℝ) : ℝ × (Fin 0 → ℝ) :=
  (t, fun i => Fin.elim0 i)

private theorem infiniteWindowRatio_zeroWindow (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (κ : Option ℝ) (f : ℝ → ℝ)
    (hfnonneg : ∀ y, 0 ≤ f y) (t : ℝ) (ht : 0 < t)
    (litters : Fin 0 → Reproduction × ℕ) (fields : (ℕ × ℕ) → ReproductionField) :
    criticalDaryInfiniteWindowRatio _d₀ _hd₀ κ 1 0 f (zeroWindowObservation _d₀ _hd₀ t)
        (criticalReverseWindowAssemble 1 0 (zeroWindowObservation _d₀ _hd₀ t) litters fields) =
      Real.exp (-f t) / Real.exp (sharedShiftCriticalTilt _d₀ * t) := by
  cases κ <;>
    simp [zeroWindowObservation, criticalDaryInfiniteWindowRatio_def _d₀ _hd₀,
      criticalDaryReverseWindowDataOK_iff _d₀ _hd₀,
      ht, criticalReverseWindowAssemble_def, criticalReverseWindowDataSibling_iff,
      criticalReverseWindowOffSpineSibling_iff, criticalDaryReverseWindowNumerator_def _d₀ _hd₀,
      criticalDaryReverseWindowDenominator_def _d₀ _hd₀,
        criticalDaryReverseWindowDenominatorMass_def
        _d₀ _hd₀,
      criticalDaryReverseWindowNumeratorMass_def _d₀ _hd₀, criticalDaryReverseWindowRootGood_iff _d₀
        _hd₀,
      criticalDaryReverseWindowGoodFrom_iff _d₀ _hd₀, ENNReal.toReal_ofReal (hfnonneg t),
      ENNReal.toReal_ofReal (Real.exp_nonneg _)]

/-- At critical d-ary retained length zero, the barrier-one functional is the elementary exponential
quotient at every positive start. -/
private theorem infiniteWindowFunctional_zeroWindow (_d₀ : ℕ)
    (_hd₀ : 2 ≤ _d₀) (κ : Option ℝ) (f : ℝ → ℝ)
    (hfcont : Continuous f) (hfnonneg : ∀ y, 0 ≤ f y) (t : ℝ) (ht : 0 < t) :
    criticalDaryInfiniteWindowFunctional _d₀ _hd₀ κ 1 0 f (zeroWindowObservation _d₀ _hd₀ t) =
      Real.exp (-f t) / Real.exp (sharedShiftCriticalTilt _d₀ * t) := by
  let _ : IsProbabilityMeasure (criticalDaryMarkedTiltedFieldLaw _d₀ _hd₀ 0) :=
    criticalDaryMarkedTiltedFieldLaw_probability _d₀ _hd₀ 0
  let _ : IsMarkovKernel (selectedIncrementSiblingKernel
      (sharedShiftCriticalDaryLaw _d₀ _hd₀) (sharedShiftCriticalTilt _d₀)
      (criticalDaryLaw_isCriticalLaw _d₀ _hd₀).intensity_eq) := by
    dsimp [selectedIncrementSiblingKernel]
    infer_instance
  let w₀ := criticalReverseWindowAssemble 1 0 (zeroWindowObservation _d₀ _hd₀ t)
    (fun i => Fin.elim0 i) (fun _ => criticalEmptyField)
  have hassemble : (fun p :
      (Fin 0 → Reproduction × ℕ) × ((ℕ × ℕ) → ReproductionField) =>
        criticalReverseWindowAssemble 1 0 (zeroWindowObservation _d₀ _hd₀ t) p.1 p.2) = fun _ => w₀
          := by
    funext p
    simp [criticalReverseWindowAssemble_def, criticalReverseWindowDataSibling_iff,
      criticalReverseWindowOffSpineSibling_iff, w₀]
  simp only [criticalDaryInfiniteWindowFunctional, criticalDaryReverseWindowSiblingMarkMeasure_def
    _d₀ _hd₀]
  rw [hassemble, Measure.map_const, measure_univ]
  simp only [one_smul]
  rw [integral_dirac' _ _ (measurable_criticalDaryInfiniteWindowRatio _d₀ _hd₀ κ 1 0 f
    hfcont.measurable (zeroWindowObservation _d₀ _hd₀ t)).stronglyMeasurable]
  exact infiniteWindowRatio_zeroWindow _d₀ _hd₀ κ f hfnonneg t ht _ _

private theorem continuousAt_infiniteWindowFunctional_zeroWindow (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (κ :
  Option ℝ)
    (f : ℝ → ℝ) (hfcont : Continuous f) (hfnonneg : ∀ y, 0 ≤ f y) {t : ℝ}
    (ht : 0 < t) :
    ContinuousAt (fun s => criticalDaryInfiniteWindowFunctional _d₀ _hd₀ κ 1 0 f
      (zeroWindowObservation _d₀ _hd₀ s)) t := by
  have hc : ContinuousAt (fun s : ℝ =>
      Real.exp (-f s) / Real.exp (sharedShiftCriticalTilt _d₀ * s)) t := by
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · exact Real.exp_ne_zero _
  apply hc.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact infiniteWindowFunctional_zeroWindow _d₀ _hd₀ κ f hfcont hfnonneg s hs

private theorem countable_discontinuities_infiniteWindowFunctional_zero (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀)
    (κ : Option ℝ) (f : ℝ → ℝ) (hfcont : Continuous f) (hfnonneg : ∀ y, 0 ≤ f y) :
    {t : ℝ | 0 < t ∧ ¬ContinuousAt (fun t =>
      criticalDaryInfiniteWindowFunctional _d₀ _hd₀ κ 1 0 f (t, fun i => Fin.elim0 i)) t}.Countable
        := by
  apply Set.countable_empty.mono
  rintro t ⟨ht, hcont⟩
  exact hcont (continuousAt_infiniteWindowFunctional_zeroWindow _d₀ _hd₀ κ f hfcont hfnonneg ht)

end BGW.BranchingRandomWalk.CriticalDaryInverseSpineRealization
