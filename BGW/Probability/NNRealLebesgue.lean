/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Lebesgue measure pulled back to nonnegative real times, with its interval-mass formula. -/

@[expose] public section

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory BigOperators

namespace BGW.Probability

/-- Lebesgue measure on nonnegative reals, pulled back through their coercion to `ℝ`.
This is the single shared time measure used by stable trees and finite cuts. -/
noncomputable def lebNN : Measure ℝ≥0 :=
  Measure.comap ((↑) : ℝ≥0 → ℝ) volume

/-- The shared nonnegative Lebesgue measure of `(a,b]` is the nonnegative length `b - a`. -/
theorem lebNN_Ioc (a b : ℝ≥0) : lebNN (Ioc a b) = ((b - a : ℝ≥0) : ℝ≥0∞) := by
  rw [lebNN]
  let e : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ici
  rw [e.comap_apply]
  have himage : ((↑) : ℝ≥0 → ℝ) '' Ioc a b = Ioc (a : ℝ) (b : ℝ) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨by exact_mod_cast hy.1, by exact_mod_cast hy.2⟩
    · intro hx
      have hx0 : 0 ≤ x := a.coe_nonneg.trans hx.1.le
      refine ⟨⟨x, hx0⟩, ⟨?_, ?_⟩, rfl⟩
      · exact_mod_cast hx.1
      · exact_mod_cast hx.2
  rw [himage, Real.volume_Ioc]
  by_cases hab : a ≤ b
  · rw [← NNReal.coe_sub hab, ENNReal.ofReal_coe_nnreal]
  · have hba : b ≤ a := le_of_not_ge hab
    have hreal : (b : ℝ) - a ≤ 0 := sub_nonpos.mpr (by exact_mod_cast hba)
    rw [tsub_eq_zero_iff_le.mpr hba]
    simpa using ENNReal.ofReal_eq_zero.mpr hreal

end BGW.Probability
