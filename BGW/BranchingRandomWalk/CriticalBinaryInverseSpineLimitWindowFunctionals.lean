/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitReverseLaw
import all BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitWindowMeasurability
import all BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitJointMeasurability

/-!
# Fixed-window functionals and their error

The finite and infinite window functionals, their conditional averages and the
finite-to-infinite error estimates are owned by `CriticalBinaryReverseExitWindowFunctionals`,
re-exported through this former import path. This module keeps private boundedness,
integrability and measurability lemmas used by the inverse-spine realization.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

private theorem measurable_integral_siblingMarkMeasure (L : ℝ) (K : ℕ)
    (r : (ℝ × (Fin K → ℝ)) → CriticalReverseWindowData → ℝ)
    (hr : Measurable (Function.uncurry r)) :
    Measurable (fun z => ∫ w, r z w ∂criticalReverseWindowSiblingMarkMeasure L K z) := by
  let _ : IsProbabilityMeasure (criticalMarkedTiltedFieldLaw 0) :=
    criticalMarkedTiltedFieldLaw_probability 0
  let _ : IsMarkovKernel criticalSelectedIncrementSiblingKernel := by
    dsimp [criticalSelectedIncrementSiblingKernel]
    infer_instance
  let κ : Kernel (ℝ × (Fin K → ℝ)) CriticalReverseWindowData :=
    ⟨criticalReverseWindowSiblingMarkMeasure L K,
      measurable_criticalReverseWindowSiblingMarkMeasure L K⟩
  let _ : IsMarkovKernel κ := ⟨fun z => by
    show IsProbabilityMeasure (criticalReverseWindowSiblingMarkMeasure L K z)
    rw [criticalReverseWindowSiblingMarkMeasure_def]
    infer_instance⟩
  exact (MeasureTheory.StronglyMeasurable.integral_kernel_prod_right (κ := κ)
    hr.stronglyMeasurable).measurable

private theorem critical_reverseWindowRatioError_le_any (κ : Option ℝ) (L : ℝ)
    (hL : 0 < L) (K : ℕ) (f : ℝ → ℝ) (z : ℝ × (Fin K → ℝ))
    (w : CriticalReverseWindowData) :
    |criticalFiniteWindowRatio κ L K f z w -
      criticalInfiniteWindowRatio κ L K f z w| ≤ 1 / (criticalBinaryTilt * L) := by
  have hρ : 0 < criticalBinaryTilt :=
    sharedShiftCriticalTilt_pos (d := (2 : ℝ≥0∞)) (by norm_num)
  by_cases hw : criticalReverseWindowDataOK κ L K f z w
  · exact criticalReverseWindowRatioError_le κ L hL K f z w hw
  · rw [criticalFiniteWindowRatio_def, criticalInfiniteWindowRatio_def, ite_eq_right hw,
      ite_eq_right hw]
    simpa only [sub_zero, abs_zero] using
      (div_nonneg zero_le_one (mul_nonneg hρ.le hL.le) :
        0 ≤ 1 / (criticalBinaryTilt * L))

private theorem critical_infiniteWindowRatio_norm_le_one (κ : Option ℝ) (L : ℝ)
    (K : ℕ) (f : ℝ → ℝ) (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) :
    ‖criticalInfiniteWindowRatio κ L K f z w‖ ≤ 1 := by
  have hρ : 0 < criticalBinaryTilt :=
    sharedShiftCriticalTilt_pos (d := (2 : ℝ≥0∞)) (by norm_num)
  by_cases hw : criticalReverseWindowDataOK κ L K f z w
  · have hw' := (criticalReverseWindowDataOK_iff κ L K f z w).mp hw
    have hBfin := hw'.2.2.2.2
    have hmark : ENNReal.ofReal (Real.exp (criticalBinaryTilt * z.1)) ≤
        criticalReverseWindowDenominatorMass L K z w := by
      simp only [criticalReverseWindowDenominatorMass_def]
      exact le_add_right le_rfl
    have hBreal := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hBfin).2 hmark
    have hexp : 1 ≤ Real.exp (criticalBinaryTilt * z.1) :=
      Real.one_le_exp (mul_nonneg hρ.le hw'.2.1.le)
    have hBone : 1 ≤ criticalReverseWindowDenominator L K z w := by
      rw [criticalReverseWindowDenominator_def]
      rw [ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hBreal
      exact hexp.trans hBreal
    have hBpos : 0 < criticalReverseWindowDenominator L K z w := zero_lt_one.trans_le hBone
    have hN := criticalReverseWindowNumerator_mem_Icc κ L K f z w
    rw [criticalInfiniteWindowRatio_def, ite_eq_left hw, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hN.1 hBpos.le)]
    exact (div_le_one hBpos).2 (hN.2.trans hBone)
  · simp [criticalInfiniteWindowRatio_def, hw]

private theorem critical_infiniteWindowRatio_integrable (κ : Option ℝ) (L : ℝ)
    (K : ℕ) (f : ℝ → ℝ) (hf : Measurable f) (z : ℝ × (Fin K → ℝ)) :
    Integrable (criticalInfiniteWindowRatio κ L K f z)
      (criticalReverseWindowSiblingMarkMeasure L K z) := by
  let μ := criticalReverseWindowSiblingMarkMeasure L K z
  let _ : IsProbabilityMeasure μ := by
    simp only [μ, criticalReverseWindowSiblingMarkMeasure_def,
      criticalSelectedIncrementSiblingKernel]
    infer_instance
  exact Integrable.of_bound
    (measurable_criticalInfiniteWindowRatio κ L K f hf z).aestronglyMeasurable 1
    (Eventually.of_forall (critical_infiniteWindowRatio_norm_le_one κ L K f z))

private theorem critical_finiteWindowRatio_integrable (κ : Option ℝ) (L : ℝ)
    (hL : 0 < L) (K : ℕ) (f : ℝ → ℝ) (hf : Measurable f)
    (z : ℝ × (Fin K → ℝ)) :
    Integrable (criticalFiniteWindowRatio κ L K f z)
      (criticalReverseWindowSiblingMarkMeasure L K z) := by
  let μ := criticalReverseWindowSiblingMarkMeasure L K z
  let _ : IsProbabilityMeasure μ := by
    simp only [μ, criticalReverseWindowSiblingMarkMeasure_def,
      criticalSelectedIncrementSiblingKernel]
    infer_instance
  apply Integrable.of_bound
    (measurable_criticalFiniteWindowRatio κ L K f hf z).aestronglyMeasurable
    (1 / (criticalBinaryTilt * L) + 1)
  filter_upwards with w
  calc
    ‖criticalFiniteWindowRatio κ L K f z w‖ =
        ‖(criticalFiniteWindowRatio κ L K f z w -
          criticalInfiniteWindowRatio κ L K f z w) +
          criticalInfiniteWindowRatio κ L K f z w‖ := by ring_nf
    _ ≤ ‖criticalFiniteWindowRatio κ L K f z w -
          criticalInfiniteWindowRatio κ L K f z w‖ +
        ‖criticalInfiniteWindowRatio κ L K f z w‖ := norm_add_le _ _
    _ ≤ 1 / (criticalBinaryTilt * L) + 1 := add_le_add
      (by simpa only [Real.norm_eq_abs] using
        critical_reverseWindowRatioError_le_any κ L hL K f z w)
      (critical_infiniteWindowRatio_norm_le_one κ L K f z w)

private theorem critical_reverseWindowFunctionalError_le_any (κ : Option ℝ) (L : ℝ)
    (hL : 0 < L) (K : ℕ) (f : ℝ → ℝ) (hf : Measurable f)
    (z : ℝ × (Fin K → ℝ)) :
    |criticalFiniteWindowFunctional κ L K f z -
      criticalInfiniteWindowFunctional κ L K f z| ≤ 1 / (criticalBinaryTilt * L) := by
  let μ := criticalReverseWindowSiblingMarkMeasure L K z
  let _ : IsProbabilityMeasure μ := by
    simp only [μ, criticalReverseWindowSiblingMarkMeasure_def,
      criticalSelectedIncrementSiblingKernel]
    infer_instance
  have hfin := critical_finiteWindowRatio_integrable κ L hL K f hf z
  have hinf := critical_infiniteWindowRatio_integrable κ L K f hf z
  rw [criticalFiniteWindowFunctional_def, criticalInfiniteWindowFunctional_def,
    ← integral_sub hfin hinf]
  have h := norm_integral_le_of_norm_le_const
    (μ := μ) (f := fun w => criticalFiniteWindowRatio κ L K f z w -
      criticalInfiniteWindowRatio κ L K f z w)
    (C := 1 / (criticalBinaryTilt * L))
    (Eventually.of_forall fun w => by
      simpa only [Real.norm_eq_abs] using
        critical_reverseWindowRatioError_le_any κ L hL K f z w)
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using h

end BGW.BranchingRandomWalk
