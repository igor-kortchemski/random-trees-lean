/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.TimeChange.LogJumpGeneratorAuxKernel

/-!
# The cutoff generator below the interpolation threshold

Below `log n`, both interpolation indices are below `n²`, so the truncated generator coincides
with the interpolated compound generator.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal NNReal Topology ProbabilityTheory ZeroAtInfty

namespace BGW.Probability.TimeChange

open BGW.Skorokhod BGW.Probability.Feller

/-- For valid data and a smooth compactly supported test, truncation does not change the generator
below `log n`. -/
theorem truncatedGenerator_eq_interpolate (data : LogJumpGeneratorData)
    (hdata : data.Valid) {n : ℕ} (hn : 1 ≤ n) (f : ℝ → ℝ)
    (hf : f ∈ smoothCompactSupportTestSet) {x : ℝ} (hx : x < Real.log n) :
    truncatedGenerator data n f x = interpGenerator data n f x := by
  let _ : IsMarkovKernel data.P := hdata.1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_one.trans_le hn)
  have hexp : Real.exp x < (n : ℝ) := by
    rw [← Real.exp_log hnpos]
    exact Real.exp_lt_exp.mpr hx
  have hprod : (n : ℝ) * Real.exp x < ((n ^ 2 : ℕ) : ℝ) := by
    calc
      (n : ℝ) * Real.exp x < (n : ℝ) * n := mul_lt_mul_of_pos_left hexp hnpos
      _ = ((n ^ 2 : ℕ) : ℝ) := by push_cast; ring
  have hlt : interpFloor n x < n ^ 2 := by
    apply (Nat.floor_lt (by positivity)).2
    exact hprod
  have hfirst : interpFloor n x ≤ n ^ 2 := hlt.le
  have hsecond : interpFloor n x + 1 ≤ n ^ 2 := hlt
  let f₀ : C₀(ℝ, ℝ) := {
    toFun := f
    continuous_toFun := hf.1.continuous
    zero_at_infty' := hf.2.is_zero_at_infty }
  let g : ℝ → ℝ := fun y => f (x + y) - f x
  obtain ⟨C, hC⟩ := ZeroAtInftyContinuousMap.bounded f₀
  have hcont : Continuous g :=
    (hf.1.continuous.comp (continuous_const.add continuous_id)).sub continuous_const
  have hbound (y : ℝ) : ‖g y‖ ≤ max C 0 := by
    change |f (x + y) - f x| ≤ max C 0
    simpa [f₀, Real.dist_eq] using (hC (x + y) x).trans (le_max_left C 0)
  have hfinite (j : ℕ) : IsFiniteMeasure (logRatioJumpLaw data.P j) := by
    by_cases hj : j = 0
    · simp only [logRatioJumpLaw, hj, ↓reduceIte]
      infer_instance
    · simp only [logRatioJumpLaw, hj, ↓reduceIte]
      infer_instance
  have hint (j : ℕ) : Integrable g (logRatioJumpLaw data.P j) := by
    let _ := hfinite j
    apply (integrable_const (max C 0)).mono' hcont.aestronglyMeasurable
    filter_upwards [] with y
    simpa [abs_of_nonneg (le_max_right C 0)] using hbound y
  change (∫ y, g y ∂truncatedJumpKernel data n x) = _
  rw [truncatedJumpKernel]
  simp only [hfirst, hsecond, ite_true]
  rw [integral_add_measure
      ((hint _).smul_measure ENNReal.ofReal_ne_top)
      ((hint _).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure]
  have hnonneg₀ : 0 ≤ (1 - interpFraction n x) * data.a (interpFloor n x) := by
    apply mul_nonneg (sub_nonneg.2 (Nat.self_sub_floor_lt_one _).le)
    exact hdata.2.2.1 _
  have hnonneg₁ : 0 ≤ interpFraction n x * data.a (interpFloor n x + 1) := by
    apply mul_nonneg (Nat.zero_le_self_sub_floor (by positivity))
    exact hdata.2.2.1 _
  rw [ENNReal.toReal_ofReal hnonneg₀, ENNReal.toReal_ofReal hnonneg₁]
  simp only [smul_eq_mul, interpGenerator, compoundGenerator]
  ring

end BGW.Probability.TimeChange
