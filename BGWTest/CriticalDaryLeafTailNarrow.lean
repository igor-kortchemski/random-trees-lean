/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.BranchingRandomWalk.CriticalDaryLeafTail

/-! Narrow consumer of the two critical `d`-ary leaf-tail exports. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

example : Tendsto (fun n : ℕ => (n * Real.log n ^ 2) *
    (fieldLaw (sharedShiftCriticalDaryLaw 3 (by omega))
      {ω | (n : ℝ≥0∞) < firstNegativeProgeny 0 ω}).toReal)
    atTop (𝓝 ((2 + Real.sqrt 6) * 1 * 1)) := by
  have h := ahzCriticalDaryLeafTail 3 (by omega) (x := (0 : ℝ)) (le_refl 0)
  convert h using 1
  norm_num

example : Tendsto (fun n : ℕ => (n * Real.log n ^ 2) *
    (fieldLaw (sharedShiftCriticalDaryLaw 3 (by omega))
      {ω | (n : ℝ≥0∞) < firstNegativeProgeny 0 ω}).toReal) atTop
    (𝓝 ((2 + Real.sqrt 6) * 1 * 1)) := by
  have htail := tendsto_mul_criticalDaryDerivativeMartingaleLimit_tail 3 (by omega)
  have h := ahzCriticalDaryLeafTail_of_derivativeTail 3 (by omega) htail
    (x := (0 : ℝ)) (le_refl 0)
  convert h using 1
  norm_num

example : Tendsto (fun n : ℕ => (n * Real.log n ^ 2) *
    (fieldLaw (sharedShiftCriticalDaryLaw 3 (by omega))
      {ω | (n : ℝ≥0∞) < firstNegativeProgeny 1 ω}).toReal) atTop
    (𝓝 ((2 + Real.sqrt 6) * (1 + (3 - Real.sqrt 6)) *
      Real.exp (Real.sqrt 6 - 2))) := by
  have h := ahzCriticalDaryLeafTail 3 (by omega) (x := (1 : ℝ)) zero_le_one
  have hρ : sharedShiftCriticalTilt 3 = Real.sqrt 6 - 2 := by
    norm_num [sharedShiftCriticalTilt]
    ring
  convert h using 1
  norm_num
  rw [hρ]
  ring

example : Tendsto (fun n : ℕ => (n * Real.log n ^ 2) *
    (fieldLaw (sharedShiftCriticalDaryLaw 3 (by omega))
      {ω | (n : ℝ≥0∞) < firstNegativeProgeny 1 ω}).toReal) atTop
    (𝓝 ((2 + Real.sqrt 6) * (1 + (3 - Real.sqrt 6)) *
      Real.exp (Real.sqrt 6 - 2))) := by
  have htail := tendsto_mul_criticalDaryDerivativeMartingaleLimit_tail 3 (by omega)
  have h := ahzCriticalDaryLeafTail_of_derivativeTail 3 (by omega) htail
    (x := (1 : ℝ)) zero_le_one
  have hρ : sharedShiftCriticalTilt 3 = Real.sqrt 6 - 2 := by
    norm_num [sharedShiftCriticalTilt]
    ring
  convert h using 1
  norm_num
  rw [hρ]
  ring

example : (sharedShiftCriticalDaryLaw 3 (by omega)) Set.univ = 1 := by rw [measure_univ]
example : (fieldLaw (sharedShiftCriticalDaryLaw 3 (by omega))) Set.univ = 1 := by
  rw [measure_univ]
example : sharedShiftCriticalTilt 3 = Real.sqrt 6 - 2 := by
  norm_num [sharedShiftCriticalTilt]
  ring
example : sharedShiftCriticalRate 3 = 5 - 2 * Real.sqrt 6 := by
  norm_num [sharedShiftCriticalRate]
example : 1 - sharedShiftCriticalTilt 3 = 3 - Real.sqrt 6 := by
  rw [show sharedShiftCriticalTilt 3 = Real.sqrt 6 - 2 by
    norm_num [sharedShiftCriticalTilt]
    ring]
  ring

end BGW.BranchingRandomWalk
