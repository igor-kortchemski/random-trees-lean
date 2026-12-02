/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.CodingStability
public import BGW.MetricMeasure.RootedUnderlyingGH

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# Narrow consumer examples: stability of coded trees

The BGW imports are exactly `BGW.ContinuumTrees.CodingStability` and
`BGW.MetricMeasure.RootedUnderlyingGH`.  For the triangular excursion `g t = min t (1 - t)`, real
scalars converging to one give uniformly convergent coding functions.  Coding stability yields
convergence in rooted measured GHP, and continuity of the forgetful map yields convergence in GH.
-/

@[expose] public section

open Filter Topology
open scoped Topology
open BGW.ContinuumTrees BGW.MetricMeasure

/-- The triangular continuous coding function on the unit interval. -/
noncomputable def triangularExcursion : C(unitInterval, ℝ) :=
  ⟨fun t => min (t : ℝ) (1 - (t : ℝ)), by fun_prop⟩

/-- The triangular excursion starts at zero. -/
@[simp] theorem triangularExcursion_zero : triangularExcursion 0 = 0 := by
  simp [triangularExcursion]

/-- The triangular excursion ends at zero. -/
@[simp] theorem triangularExcursion_one : triangularExcursion 1 = 0 := by
  simp [triangularExcursion]

/-- The triangular coding function is nonnegative. -/
theorem triangularExcursion_nonneg (t : unitInterval) : 0 ≤ triangularExcursion t := by
  exact le_min t.2.1 (sub_nonneg.mpr t.2.2)

private lemma tendsto_triangularExcursion_scalings :
    Tendsto (fun n : ℕ => (1 + 1 / (n + 1 : ℝ)) • triangularExcursion) atTop
      (𝓝 triangularExcursion) := by
  have h : Tendsto (fun n : ℕ => 1 + 1 / (n + 1 : ℝ)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [add_zero] at h
  simpa using h.smul_const triangularExcursion

/-- Scalar dilations tending to one make the coded trees of the triangular excursion converge in
rooted measured Gromov--Hausdorff--Prokhorov space. -/
theorem tendsto_rootedMeasuredGHSpace_triangularExcursion :
    Tendsto (fun n : ℕ => Coding.rootedMeasuredGHSpace
      ((1 + 1 / (n + 1 : ℝ)) • triangularExcursion)) atTop
      (𝓝 (Coding.rootedMeasuredGHSpace triangularExcursion)) := by
  exact (Coding.continuous_rootedMeasuredGHSpace.tendsto _).comp
    tendsto_triangularExcursion_scalings

/-- After forgetting the root and measure, the same dilated triangular coded trees converge in
Gromov--Hausdorff space. -/
theorem tendsto_forgetToGH_triangularExcursion :
    Tendsto (fun n : ℕ => Coding.forgetToGH (Coding.rootedMeasuredGHSpace
      ((1 + 1 / (n + 1 : ℝ)) • triangularExcursion))) atTop
      (𝓝 (Coding.forgetToGH (Coding.rootedMeasuredGHSpace triangularExcursion))) := by
  exact (Coding.continuous_forgetToGH.tendsto _).comp
    tendsto_rootedMeasuredGHSpace_triangularExcursion
