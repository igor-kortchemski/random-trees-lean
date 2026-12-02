/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.BridgeConvergence.TiltedA2
public import BGW.Probability.RandomWalk.FourierInversion
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fourier inversion for integer measures

Elementary lattice orthogonality and inversion of the characteristic function of an integer
probability measure.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators
open BGW.Probability.RandomWalk

namespace BGW.Probability.BridgeConvergence

/-- The integer-pushed law of a natural-valued step distribution. -/
noncomputable def stepIntegerMeasure (ν : PMF ℕ) : Measure ℤ :=
  Measure.map (fun k : ℕ => (k : ℤ)) ν.toMeasure

/-- Characteristic function of a natural-valued step law. -/
noncomputable def stepCharFun (ν : PMF ℕ) (t : ℝ) : ℂ :=
  integerCharFun (stepIntegerMeasure ν) t

/-- The sum-law characteristic function is the `k`-th power of the step characteristic function. -/
theorem stepCharFun_sumMeasureZ (ν : PMF ℕ) (k : ℕ) (t : ℝ) :
    integerCharFun (sumMeasureZ ν k) t = stepCharFun ν t ^ k := by
  have : IsProbabilityMeasure (stepIntegerMeasure ν) := by
    unfold stepIntegerMeasure
    infer_instance
  exact integerCharFun_intWalk (stepIntegerMeasure ν) k t

/-- Exact Fourier formula for a sum-law atom. -/
theorem sumMeasureZ_atom_eq_integral (ν : PMF ℕ) (k : ℕ) (z : ℤ) :
    ((2 * Real.pi : ℝ) : ℂ) * (sumMeasureZ ν k {z}).toReal =
      ∫ t in -Real.pi..Real.pi, Complex.exp (-(z : ℝ) * t * Complex.I) *
        stepCharFun ν t ^ k := by
  have : IsProbabilityMeasure (sumMeasureZ ν k) := by
    unfold sumMeasureZ
    infer_instance
  rw [atom_eq_intervalIntegral_integerCharFun]
  apply intervalIntegral.integral_congr
  intro t _ht
  change Complex.exp (-(z : ℝ) * t * Complex.I) * integerCharFun (sumMeasureZ ν k) t = _
  rw [stepCharFun_sumMeasureZ]

end BGW.Probability.BridgeConvergence
