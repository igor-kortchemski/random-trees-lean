/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import Mathlib.MeasureTheory.Integral.Layercake
import all BGW.Probability.KeyRenewalAuxMeasure

/-! # Renewal equation and residual-tail normalization -/

open MeasureTheory Set Filter
open scoped ENNReal MeasureTheory

namespace BGW.Probability.KeyRenewalAuxEquation

open KeyRenewalAuxMeasure

private theorem sum_convPow_eq_dirac_add_conv (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Measure.sum (convPow ν) = Measure.dirac 0 + Measure.sum (convPow ν) ∗ ν := by
  have hm : Measurable (fun xy : ℝ × ℝ => xy.1 + xy.2) := by fun_prop
  conv_rhs =>
    rw [Measure.conv, Measure.prod_sum_left, Measure.map_sum hm.aemeasurable]
  ext s hs
  simp only [Measure.add_apply, Measure.sum_apply _ hs]
  change (∑' i, convPow ν i s) = Measure.dirac 0 s + ∑' i, (convPow ν i ∗ ν) s
  simp only [← convPow_succ]
  exact tsum_eq_zero_add' ENNReal.summable

private noncomputable def residualTail (ν : Measure ℝ) (a : ℝ) : ℝ≥0∞ :=
  (Ici 0).indicator (fun x => ν (Ioi x)) a

private theorem residualTail_measurable (ν : Measure ℝ) : Measurable (residualTail ν) := by
  have h : Antitone (fun a : ℝ => ν (Ioi a)) := fun _ _ hab =>
    measure_mono (Ioi_subset_Ioi hab)
  exact h.measurable.indicator measurableSet_Ici

private theorem lintegral_residualTail (ν : Measure ℝ) (hν : ν (Ioi 0)ᶜ = 0)
    (hi : Integrable id ν) :
    ∫⁻ x, residualTail ν x = ENNReal.ofReal (∫ x, x ∂ν) := by
  have hn : 0 ≤ᵐ[ν] (id : ℝ → ℝ) := (show ∀ᵐ x ∂ν, 0 < x from hν).mono fun _ h => h.le
  change _ = ENNReal.ofReal (∫ x, id x ∂ν)
  rw [ofReal_integral_eq_lintegral_ofReal hi hn, lintegral_eq_lintegral_meas_lt ν hn
    hi.aemeasurable]
  unfold residualTail
  rw [lintegral_indicator measurableSet_Ici]
  rw [← Measure.restrict_congr_set (Ioi_ae_eq_Ici (μ := volume))]
  rfl

private theorem conv_Iic (μ ν : Measure ℝ) [SFinite ν] (t : ℝ) :
    (μ ∗ ν) (Iic t) = ∫⁻ u, ν (Iic (t - u)) ∂μ := by
  classical
  have hm : Measurable ((Iic t).indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_const.indicator measurableSet_Iic
  rw [← lintegral_indicator_one measurableSet_Iic, Measure.lintegral_conv hm]
  apply lintegral_congr
  intro u
  have hp : (fun x : ℝ => u + x) ⁻¹' Iic t = Iic (t - u) := by
    ext x
    simp only [mem_preimage, mem_Iic]
    constructor <;> intro h <;> linarith
  simp_rw [← indicator_comp_right, hp, Pi.one_comp]
  exact lintegral_indicator_one measurableSet_Iic

private theorem sum_convPow_residualTail_identity (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Ioi 0)ᶜ = 0) (t : ℝ) :
    (∫⁻ u, residualTail ν (t - u) ∂Measure.sum (convPow ν)) =
      if 0 ≤ t then 1 else 0 := by
  let U := Measure.sum (convPow ν)
  have ht : U (Iic t) ≠ ⊤ := (sum_convPow_Iic_lt_top ν hν t).ne
  have hr : U (Iic t) = (if 0 ≤ t then 1 else 0) + (U ∗ ν) (Iic t) := by
    conv_lhs => rw [show U = Measure.dirac 0 + U ∗ ν from sum_convPow_eq_dirac_add_conv ν]
    rw [Measure.add_apply, Measure.dirac_apply' _ measurableSet_Iic]
    rfl
  have hc : (U ∗ ν) (Iic t) ≤ U (Iic t) := by
    calc (U ∗ ν) (Iic t) ≤ (if 0 ≤ t then 1 else 0) + (U ∗ ν) (Iic t) := le_add_self
         _ = U (Iic t) := hr.symm
  have hsum : (∫⁻ u, residualTail ν (t - u) ∂U) + (U ∗ ν) (Iic t) = U (Iic t) := by
    have hm : Measurable (fun u => ν (Iic (t - u))) := by
      apply Measurable.comp (g := fun a => ν (Iic a)) _ (by fun_prop)
      exact (show Monotone fun a : ℝ => ν (Iic a) from fun _ _ hab =>
        measure_mono (Iic_subset_Iic.mpr hab)).measurable
    rw [conv_Iic, ← lintegral_add_right _ hm, ← lintegral_indicator_one measurableSet_Iic]
    apply lintegral_congr
    intro u
    by_cases hu : u ∈ Iic t
    · have hu' : t - u ∈ Ici (0 : ℝ) := sub_nonneg.mpr hu
      rw [residualTail, indicator_of_mem hu', indicator_of_mem hu]
      have hd : Disjoint (Ioi (t - u)) (Iic (t - u)) :=
        Set.disjoint_left.mpr fun _ h₁ h₂ => (not_lt_of_ge h₂) h₁
      rw [← measure_union hd measurableSet_Iic, union_comm, Iic_union_Ioi, measure_univ]
      rfl
    · have hu' : t - u ∉ Ici (0 : ℝ) := fun h => hu (sub_nonneg.mp h)
      have hz : ν (Iic (t - u)) = 0 := measure_mono_null
        (fun x hx => show x ∉ Ioi (0 : ℝ) from by
          have htu : t - u < 0 := lt_of_not_ge hu'
          exact fun h => (not_lt_of_ge hx) (htu.trans h)) hν
      rw [residualTail, indicator_of_notMem hu', indicator_of_notMem hu, hz, add_zero]
  exact (ENNReal.add_left_inj (ne_top_of_le_ne_top ht hc)).1 (hsum.trans hr)

end BGW.Probability.KeyRenewalAuxEquation
