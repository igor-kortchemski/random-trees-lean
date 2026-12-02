/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalDaryDerivativeTail

/-!
Narrow consumer of the critical `d`-ary derivative-martingale tail interface. These examples
check the explicit general-`d` arguments and the binary specializations of the tail and
square-root integrability theorems.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

example (d : ℕ) (hd : 2 ≤ d) :
    Tendsto (fun s : ℝ => s * (fieldLaw (sharedShiftCriticalDaryLaw d hd)).real
      {ω | s < criticalDaryDerivativeMartingaleLimit d hd ω}) atTop
      (𝓝 (1 / sharedShiftCriticalTilt d)) :=
  tendsto_mul_criticalDaryDerivativeMartingaleLimit_tail d hd

example (d : ℕ) (hd : 2 ≤ d) :
    Integrable (fun ω => Real.sqrt (criticalDaryDerivativeMartingaleLimit d hd ω))
      (fieldLaw (sharedShiftCriticalDaryLaw d hd)) :=
  integrable_sqrt_criticalDaryDerivativeMartingaleLimit d hd

example : Tendsto (fun s : ℝ => s * (fieldLaw sharedShiftCriticalBinaryLaw).real
      {ω | s < criticalDaryDerivativeMartingaleLimit 2 (by omega) ω}) atTop
      (𝓝 (1 / sharedShiftCriticalTilt 2)) := by
  have h := tendsto_mul_criticalDaryDerivativeMartingaleLimit_tail 2 (by omega)
  simp only [sharedShiftCriticalDaryLaw_two] at h
  exact h

example : Integrable (fun ω => Real.sqrt (criticalDaryDerivativeMartingaleLimit 2 (by omega) ω))
      (fieldLaw sharedShiftCriticalBinaryLaw) := by
  have h := integrable_sqrt_criticalDaryDerivativeMartingaleLimit 2 (by omega)
  simp only [sharedShiftCriticalDaryLaw_two] at h
  exact h

example : Tendsto (fun s : ℝ => s * (fieldLaw (sharedShiftCriticalDaryLaw 3 (by omega))).real
      {ω | s < criticalDaryDerivativeMartingaleLimit 3 (by omega) ω}) atTop
      (𝓝 (1 / sharedShiftCriticalTilt 3)) :=
  tendsto_mul_criticalDaryDerivativeMartingaleLimit_tail 3 (by omega)

example : (sharedShiftCriticalDaryLaw 3 (by omega)) Set.univ = 1 := by
  rw [measure_univ]

example : (fieldLaw (sharedShiftCriticalDaryLaw 3 (by omega))) Set.univ = 1 := by
  rw [measure_univ]

end BGW.BranchingRandomWalk
