/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.BranchingRandomWalk.AdditiveMartingale
import BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAuxMartingale

/-!
# Unit-intensity comparison with the AHZ generation sum
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace BGWTest.AdditiveMartingaleAHZNarrow

open BGW.BranchingRandomWalk

private abbrev unaryZero : Measure Reproduction := Measure.dirac (ofActive 1 (fun _ => 0))

private theorem unary_intensity (r : ℝ) : exponentialIntensity unaryZero r = 1 := by
  rw [exponentialIntensity, lintegral_intensity _ (by fun_prop), lintegral_dirac]
  change (∑ i : Fin 1, ENNReal.ofReal (Real.exp (r * (ofActive 1 (fun _ => 0)).2 i))) = _
  simp [ofActive]

example (r : ℝ) (n : ℕ) (ω : ReproductionField) :
    additiveMartingale unaryZero r n ω =
      SubcriticalFixedStartAHZAux.additiveMartingale r n ω := by
  rw [additiveMartingale_eq_unit unaryZero (unary_intensity r)]
  rfl

example (L : Measure Reproduction) [IsProbabilityMeasure L] (r : ℝ) (n : ℕ)
    (ω : ReproductionField) (hm : exponentialIntensity L r = 1) :
    additiveMartingale L r n ω = SubcriticalFixedStartAHZAux.additiveMartingale r n ω :=
  (additiveMartingale_eq_unit L hm n ω).trans rfl

end BGWTest.AdditiveMartingaleAHZNarrow
