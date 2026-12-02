/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalDaryReverseExitWindowFunctionals
import all BGW.BranchingRandomWalk.CriticalDaryReverseExitWindowFunctionals
import BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxWindowMeasurability
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxJointMeasurability
import BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxWindowInterface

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

private theorem measurable_integral_siblingMarkMeasure (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (L : ℝ) (K : ℕ)
    (r : (ℝ × (Fin K → ℝ)) → CriticalReverseWindowData → ℝ)
    (hr : Measurable (Function.uncurry r)) :
    Measurable (fun z => ∫ w, r z w ∂criticalDaryReverseWindowSiblingMarkMeasure _d₀ _hd₀ L K z) :=
      by
  let _ : IsProbabilityMeasure (criticalDaryMarkedTiltedFieldLaw _d₀ _hd₀ 0) :=
    criticalDaryMarkedTiltedFieldLaw_probability _d₀ _hd₀ 0
  let _ : IsMarkovKernel (selectedIncrementSiblingKernel
      (sharedShiftCriticalDaryLaw _d₀ _hd₀) (sharedShiftCriticalTilt _d₀)
      (criticalDaryLaw_isCriticalLaw _d₀ _hd₀).intensity_eq) := by
    dsimp [selectedIncrementSiblingKernel]
    infer_instance
  let κ : Kernel (ℝ × (Fin K → ℝ)) CriticalReverseWindowData :=
    ⟨criticalDaryReverseWindowSiblingMarkMeasure _d₀ _hd₀ L K,
      measurable_criticalDaryReverseWindowSiblingMarkMeasure _d₀ _hd₀ L K⟩
  let _ : IsMarkovKernel κ := ⟨fun z => by
    show IsProbabilityMeasure (criticalDaryReverseWindowSiblingMarkMeasure _d₀ _hd₀ L K z)
    rw [criticalDaryReverseWindowSiblingMarkMeasure_def _d₀ _hd₀]
    infer_instance⟩
  exact (MeasureTheory.StronglyMeasurable.integral_kernel_prod_right (κ := κ)
    hr.stronglyMeasurable).measurable

private theorem critical_reverseWindowRatioError_le_any (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (κ : Option ℝ)
  (L :
  ℝ)
    (hL : 0 < L) (K : ℕ) (f : ℝ → ℝ) (z : ℝ × (Fin K → ℝ))
    (w : CriticalReverseWindowData) :
    |criticalDaryFiniteWindowRatio _d₀ _hd₀ κ L K f z w -
      criticalDaryInfiniteWindowRatio _d₀ _hd₀ κ L K f z w| ≤ 1 / (sharedShiftCriticalTilt _d₀ * L)
        :=
        by
  have hρ : 0 < sharedShiftCriticalTilt _d₀ :=
    (criticalDaryLaw_isCriticalLaw _d₀ _hd₀).params.rho_pos
  by_cases hw : criticalDaryReverseWindowDataOK _d₀ _hd₀ κ L K f z w
  · exact criticalDaryReverseWindowRatioError_le _d₀ _hd₀ κ L hL K f z w hw
  · rw [criticalDaryFiniteWindowRatio_def _d₀ _hd₀, criticalDaryInfiniteWindowRatio_def _d₀ _hd₀,
    ite_eq_right hw,
      ite_eq_right hw]
    simpa only [sub_zero, abs_zero] using
      (div_nonneg zero_le_one (mul_nonneg hρ.le hL.le) :
        0 ≤ 1 / (sharedShiftCriticalTilt _d₀ * L))

private theorem critical_infiniteWindowRatio_norm_le_one (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (κ : Option ℝ)
  (L
  : ℝ)
    (K : ℕ) (f : ℝ → ℝ) (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) :
    ‖criticalDaryInfiniteWindowRatio _d₀ _hd₀ κ L K f z w‖ ≤ 1 := by
  have hρ : 0 < sharedShiftCriticalTilt _d₀ :=
    (criticalDaryLaw_isCriticalLaw _d₀ _hd₀).params.rho_pos
  by_cases hw : criticalDaryReverseWindowDataOK _d₀ _hd₀ κ L K f z w
  · have hw' := (criticalDaryReverseWindowDataOK_iff _d₀ _hd₀ κ L K f z w).mp hw
    have hBfin := hw'.2.2.2.2
    have hmark : ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt _d₀ * z.1)) ≤
        criticalDaryReverseWindowDenominatorMass _d₀ _hd₀ L K z w := by
      simp only [criticalDaryReverseWindowDenominatorMass_def _d₀ _hd₀]
      exact le_add_right le_rfl
    have hBreal := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hBfin).2 hmark
    have hexp : 1 ≤ Real.exp (sharedShiftCriticalTilt _d₀ * z.1) :=
      Real.one_le_exp (mul_nonneg hρ.le hw'.2.1.le)
    have hBone : 1 ≤ criticalDaryReverseWindowDenominator _d₀ _hd₀ L K z w := by
      rw [criticalDaryReverseWindowDenominator_def _d₀ _hd₀]
      rw [ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hBreal
      exact hexp.trans hBreal
    have hBpos : 0 < criticalDaryReverseWindowDenominator _d₀ _hd₀ L K z w := zero_lt_one.trans_le
      hBone
    have hN := criticalDaryReverseWindowNumerator_mem_Icc _d₀ _hd₀ κ L K f z w
    rw [criticalDaryInfiniteWindowRatio_def _d₀ _hd₀, ite_eq_left hw, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hN.1 hBpos.le)]
    exact (div_le_one hBpos).2 (hN.2.trans hBone)
  · simp [criticalDaryInfiniteWindowRatio_def _d₀ _hd₀, hw]

private theorem critical_infiniteWindowRatio_integrable (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (κ : Option ℝ)
  (L :
  ℝ)
    (K : ℕ) (f : ℝ → ℝ) (hf : Measurable f) (z : ℝ × (Fin K → ℝ)) :
    Integrable (criticalDaryInfiniteWindowRatio _d₀ _hd₀ κ L K f z)
      (criticalDaryReverseWindowSiblingMarkMeasure _d₀ _hd₀ L K z) := by
  let μ := criticalDaryReverseWindowSiblingMarkMeasure _d₀ _hd₀ L K z
  let _ : IsProbabilityMeasure μ := by
    simp only [μ, criticalDaryReverseWindowSiblingMarkMeasure_def _d₀ _hd₀,
      selectedIncrementSiblingKernel]
    infer_instance
  exact Integrable.of_bound
    (measurable_criticalDaryInfiniteWindowRatio _d₀ _hd₀ κ L K f hf z).aestronglyMeasurable 1
    (Eventually.of_forall (critical_infiniteWindowRatio_norm_le_one _d₀ _hd₀ κ L K f z))

private theorem critical_finiteWindowRatio_integrable (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (κ : Option ℝ) (L
  : ℝ)
    (hL : 0 < L) (K : ℕ) (f : ℝ → ℝ) (hf : Measurable f)
    (z : ℝ × (Fin K → ℝ)) :
    Integrable (criticalDaryFiniteWindowRatio _d₀ _hd₀ κ L K f z)
      (criticalDaryReverseWindowSiblingMarkMeasure _d₀ _hd₀ L K z) := by
  let μ := criticalDaryReverseWindowSiblingMarkMeasure _d₀ _hd₀ L K z
  let _ : IsProbabilityMeasure μ := by
    simp only [μ, criticalDaryReverseWindowSiblingMarkMeasure_def _d₀ _hd₀,
      selectedIncrementSiblingKernel]
    infer_instance
  apply Integrable.of_bound
    (measurable_criticalDaryFiniteWindowRatio _d₀ _hd₀ κ L K f hf z).aestronglyMeasurable
    (1 / (sharedShiftCriticalTilt _d₀ * L) + 1)
  filter_upwards with w
  calc
    ‖criticalDaryFiniteWindowRatio _d₀ _hd₀ κ L K f z w‖ =
        ‖(criticalDaryFiniteWindowRatio _d₀ _hd₀ κ L K f z w -
          criticalDaryInfiniteWindowRatio _d₀ _hd₀ κ L K f z w) +
          criticalDaryInfiniteWindowRatio _d₀ _hd₀ κ L K f z w‖ := by ring_nf
    _ ≤ ‖criticalDaryFiniteWindowRatio _d₀ _hd₀ κ L K f z w -
          criticalDaryInfiniteWindowRatio _d₀ _hd₀ κ L K f z w‖ +
        ‖criticalDaryInfiniteWindowRatio _d₀ _hd₀ κ L K f z w‖ := norm_add_le _ _
    _ ≤ 1 / (sharedShiftCriticalTilt _d₀ * L) + 1 := add_le_add
      (by simpa only [Real.norm_eq_abs] using
        critical_reverseWindowRatioError_le_any _d₀ _hd₀ κ L hL K f z w)
      (critical_infiniteWindowRatio_norm_le_one _d₀ _hd₀ κ L K f z w)

private theorem critical_reverseWindowFunctionalError_le_any (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (κ : Option
  ℝ)
  (L : ℝ)
    (hL : 0 < L) (K : ℕ) (f : ℝ → ℝ) (hf : Measurable f)
    (z : ℝ × (Fin K → ℝ)) :
    |criticalDaryFiniteWindowFunctional _d₀ _hd₀ κ L K f z -
      criticalDaryInfiniteWindowFunctional _d₀ _hd₀ κ L K f z| ≤ 1 / (sharedShiftCriticalTilt _d₀ *
        L)
        := by
  let μ := criticalDaryReverseWindowSiblingMarkMeasure _d₀ _hd₀ L K z
  let _ : IsProbabilityMeasure μ := by
    simp only [μ, criticalDaryReverseWindowSiblingMarkMeasure_def _d₀ _hd₀,
      selectedIncrementSiblingKernel]
    infer_instance
  have hfin := critical_finiteWindowRatio_integrable _d₀ _hd₀ κ L hL K f hf z
  have hinf := critical_infiniteWindowRatio_integrable _d₀ _hd₀ κ L K f hf z
  rw [criticalDaryFiniteWindowFunctional, criticalDaryInfiniteWindowFunctional,
    ← integral_sub hfin hinf]
  have h := norm_integral_le_of_norm_le_const
    (μ := μ) (f := fun w => criticalDaryFiniteWindowRatio _d₀ _hd₀ κ L K f z w -
      criticalDaryInfiniteWindowRatio _d₀ _hd₀ κ L K f z w)
    (C := 1 / (sharedShiftCriticalTilt _d₀ * L))
    (Eventually.of_forall fun w => by
      simpa only [Real.norm_eq_abs] using
        critical_reverseWindowRatioError_le_any _d₀ _hd₀ κ L hL K f z w)
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using h

end BGW.BranchingRandomWalk
