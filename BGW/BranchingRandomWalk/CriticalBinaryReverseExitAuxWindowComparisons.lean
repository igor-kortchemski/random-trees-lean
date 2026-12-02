/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxWindowDefinitions
import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitCoordinates
import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitFiniteExits
import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxWindow

/-!
# Comparison of reverse-window definitions

Pointwise identities for applying the private window analysis to the public definitions.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace BGW.BranchingRandomWalk.CriticalBinaryReverseExitWindow

open BGW.LocallyFinite

private theorem sibling_eq (K : ℕ) (d : CriticalReverseWindowStoppedData)
    (kj : ℕ × ℕ) :
    criticalReverseWindowDataSibling K d kj = legacySibling K d kj := by
  rfl

private theorem increment_eq (K : ℕ) (z : ℝ × (Fin K → ℝ)) (i : Fin K) :
    criticalReverseWindowIncrement K z i = legacyIncrement K z i := by
  classical
  by_cases hi : i.val = 0
  · simp only [criticalReverseWindowIncrement, legacyIncrement, dite_eq_left hi]
  · simp only [criticalReverseWindowIncrement, legacyIncrement, dite_eq_right hi]

private theorem assemble_eq (L : ℝ) (K : ℕ) (z : ℝ × (Fin K → ℝ))
    (litters : Fin K → Reproduction × ℕ) (fields : (ℕ × ℕ) → ReproductionField) :
    criticalReverseWindowAssemble L K z litters fields = legacyAssemble L K z litters fields := by
  classical
  let d := (criticalReverseWindowAssemble L K z litters fields).1
  have he : (legacyAssemble L K z litters fields).1 = d := rfl
  refine Prod.ext he.symm (Prod.ext ?_ ?_)
  · funext kj
    unfold criticalReverseWindowAssemble
    apply ite_cond_congr
    exact sibling_eq K d kj
  · funext kj
    unfold criticalReverseWindowAssemble
    apply dite_congr (sibling_eq K d kj)
    · intro
      rfl
    · intro
      rfl

private theorem product_eq (L : ℝ) (K : ℕ) (z : ℝ × (Fin K → ℝ)) :
    criticalReverseWindowSiblingMarkMeasure L K z = legacyProduct L K z := by
  unfold criticalReverseWindowSiblingMarkMeasure
  have hmarks : (fun i => criticalSelectedIncrementSiblingKernel
      (criticalReverseWindowIncrement K z i)) = fun i =>
        criticalSelectedIncrementSiblingKernel (legacyIncrement K z i) := by
    funext i
    rw [increment_eq]
  rw [hmarks]
  exact congrArg (fun f => Measure.map f _) (funext fun p => assemble_eq L K z p.1 p.2)

private theorem measurable_windowProduct (L : ℝ) (K : ℕ) :
    Measurable (criticalReverseWindowSiblingMarkMeasure L K) := by
  rw [show criticalReverseWindowSiblingMarkMeasure L K = legacyProduct L K from
    funext (product_eq L K)]
  exact measurable_criticalReverseWindowSiblingMarkMeasure L K

private theorem observation_eq (L x : ℝ) (K : ℕ) :
    markedStrictAboveReverseExit L x K = legacyObservation L x K := by
  rfl

private theorem history_eq (L x : ℝ) (K : ℕ) :
    markedStrictAboveHistoryEvent L x K = legacyHistory L x K := by
  rfl

private theorem data_eq (L x : ℝ) : criticalReverseWindowData L x = legacyData L x := by
  rfl

private theorem retain_eq (L : ℝ) (K : ℕ) (z : ℝ × (Fin K → ℝ)) :
    criticalReverseWindowRetain L K z = legacyRetain L K z := by
  funext w
  exact assemble_eq L K z _ _

private theorem cond_eq (L x : ℝ) (hx : 0 ≤ x) (K : ℕ) :
    criticalReverseWindowConditionalKernel L x hx K = legacyCond L x hx K := by
  unfold criticalReverseWindowConditionalKernel
  rw [data_eq, observation_eq]

private theorem goodEdge_eq (κ : ℝ) (K : ℕ) (z : ℝ × (Fin K → ℝ))
    (d : CriticalReverseWindowStoppedData) (j : ℕ) (i : Fin K) :
    criticalReverseWindowGoodEdge κ K z d j i = legacyGoodEdge κ K z d j i := by
  rfl

private theorem goodFrom_eq (κ : ℝ) (K : ℕ) (z : ℝ × (Fin K → ℝ))
    (d : CriticalReverseWindowStoppedData) (i : ℕ) :
    criticalReverseWindowGoodFrom κ K z d i = legacyGoodFrom κ K z d i := by
  unfold criticalReverseWindowGoodFrom
  simp only [goodEdge_eq]

private theorem rootGood_eq (κ : ℝ) (K : ℕ) (z : ℝ × (Fin K → ℝ))
    (d : CriticalReverseWindowStoppedData) :
    criticalReverseWindowRootGood κ K z d = legacyRootGood κ K z d :=
  goodFrom_eq κ K z d 0

private theorem siblingGood_eq (κ : ℝ) (K : ℕ) (z : ℝ × (Fin K → ℝ))
    (d : CriticalReverseWindowStoppedData) (kj : ℕ × ℕ) :
    criticalReverseWindowSiblingGood κ K z d kj = legacySiblingGood κ K z d kj := by
  unfold criticalReverseWindowSiblingGood
  simp only [goodEdge_eq, goodFrom_eq]

private theorem overshootMeasure_eq (L x : ℝ) (w : ReproductionField) :
    nonkilledHighBarrierOvershootMeasure L x w = legacyOvershootMeasure L x w := by
  rfl

private theorem goodOvershootMeasure_eq (κ L x : ℝ) (w : ReproductionField) :
    nonkilledHighBarrierGoodOvershootMeasure κ L x w = legacyGoodOvershootMeasure κ L x w := by
  rfl

private theorem numeratorMass_eq (κ : Option ℝ) (L : ℝ) (K : ℕ) (f : ℝ → ℝ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) :
    criticalReverseWindowNumeratorMass κ L K f z w = legacyNumeratorMass κ L K f z w := by
  cases κ <;> simp only [criticalReverseWindowNumeratorMass, legacyNumeratorMass,
    rootGood_eq, sibling_eq, siblingGood_eq, overshootMeasure_eq, goodOvershootMeasure_eq]

private theorem denominatorMass_eq (L : ℝ) (K : ℕ) (z : ℝ × (Fin K → ℝ))
    (w : CriticalReverseWindowData) :
    criticalReverseWindowDenominatorMass L K z w = legacyDenominatorMass L K z w := by
  simp only [criticalReverseWindowDenominatorMass, legacyDenominatorMass,
    sibling_eq, overshootMeasure_eq]

private theorem correctionMass_eq (L : ℝ) (K : ℕ) (z : ℝ × (Fin K → ℝ))
    (w : CriticalReverseWindowData) :
    criticalReverseWindowCorrectionMass L K z w = legacyCorrectionMass L K z w := by
  simp only [criticalReverseWindowCorrectionMass, legacyCorrectionMass,
    sibling_eq, overshootMeasure_eq]

private theorem dataOK_eq (κ : Option ℝ) (L : ℝ) (K : ℕ) (f : ℝ → ℝ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) :
    criticalReverseWindowDataOK κ L K f z w = legacyDataOK κ L K f z w := by
  unfold criticalReverseWindowDataOK
  simp only [numeratorMass_eq, denominatorMass_eq]

private theorem numerator_eq (κ : Option ℝ) (L : ℝ) (K : ℕ) (f : ℝ → ℝ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) :
    criticalReverseWindowNumerator κ L K f z w = legacyNumerator κ L K f z w := by
  unfold criticalReverseWindowNumerator
  simp only [numeratorMass_eq]

private theorem denominator_eq (L : ℝ) (K : ℕ) (z : ℝ × (Fin K → ℝ))
    (w : CriticalReverseWindowData) :
    criticalReverseWindowDenominator L K z w = legacyDenominator L K z w :=
  congrArg ENNReal.toReal (denominatorMass_eq L K z w)

private theorem correction_eq (L : ℝ) (K : ℕ) (z : ℝ × (Fin K → ℝ))
    (w : CriticalReverseWindowData) :
    criticalReverseWindowCorrection L K z w = legacyCorrection L K z w :=
  congrArg ENNReal.toReal (correctionMass_eq L K z w)

private theorem finiteRatio_eq (κ : Option ℝ) (L : ℝ) (K : ℕ) (f : ℝ → ℝ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) :
    criticalFiniteWindowRatio κ L K f z w = legacyFiniteRatio κ L K f z w := by
  classical
  by_cases h : criticalReverseWindowDataOK κ L K f z w
  · have h' := (dataOK_eq κ L K f z w).mp h
    simp only [criticalFiniteWindowRatio, legacyFiniteRatio, ite_eq_left h, ite_eq_left h',
      numerator_eq, denominator_eq, correction_eq]
  · have h' := fun h' => h ((dataOK_eq κ L K f z w).mpr h')
    simp only [criticalFiniteWindowRatio, legacyFiniteRatio, ite_eq_right h, ite_eq_right h']

private theorem infiniteRatio_eq (κ : Option ℝ) (L : ℝ) (K : ℕ) (f : ℝ → ℝ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) :
    criticalInfiniteWindowRatio κ L K f z w = legacyInfiniteRatio κ L K f z w := by
  classical
  by_cases h : criticalReverseWindowDataOK κ L K f z w
  · have h' := (dataOK_eq κ L K f z w).mp h
    simp only [criticalInfiniteWindowRatio, legacyInfiniteRatio, ite_eq_left h, ite_eq_left h',
      numerator_eq, denominator_eq]
  · have h' := fun h' => h ((dataOK_eq κ L K f z w).mpr h')
    simp only [criticalInfiniteWindowRatio, legacyInfiniteRatio, ite_eq_right h, ite_eq_right h']

private theorem measurable_finiteRatio_uncurry (κ : Option ℝ) (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (hf : Measurable f) :
    Measurable (Function.uncurry (criticalFiniteWindowRatio κ L K f)) := by
  rw [show criticalFiniteWindowRatio κ L K f = legacyFiniteRatio κ L K f from
    funext fun z => funext fun w => finiteRatio_eq κ L K f z w]
  exact binaryReverseExit_measurable_finiteRatio κ L K f hf

private theorem measurable_infiniteRatio_uncurry (κ : Option ℝ) (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (hf : Measurable f) :
    Measurable (Function.uncurry (criticalInfiniteWindowRatio κ L K f)) := by
  rw [show criticalInfiniteWindowRatio κ L K f = legacyInfiniteRatio κ L K f from
    funext fun z => funext fun w => infiniteRatio_eq κ L K f z w]
  exact binaryReverseExit_measurable_infiniteRatio κ L K f hf

private theorem measurable_integral_windowProduct (L : ℝ) (K : ℕ)
    (r : (ℝ × (Fin K → ℝ)) → CriticalReverseWindowData → ℝ)
    (hr : Measurable (Function.uncurry r)) :
    Measurable (fun z => ∫ w, r z w ∂criticalReverseWindowSiblingMarkMeasure L K z) := by
  simpa only [product_eq] using measurable_integral_siblingMarkMeasure L K r hr

end BGW.BranchingRandomWalk.CriticalBinaryReverseExitWindow
