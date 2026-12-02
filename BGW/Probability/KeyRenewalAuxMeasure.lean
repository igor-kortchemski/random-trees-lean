/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.CompoundPoisson.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Measure estimates for the renewal theorem -/

open MeasureTheory Set Filter
open scoped ENNReal MeasureTheory

namespace BGW.Probability.KeyRenewalAuxMeasure

private theorem convPowProbability (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ) :
    IsProbabilityMeasure (convPow ν n) := by
  induction n with
  | zero => rw [convPow_zero]; infer_instance
  | succ n ih => rw [convPow_succ]; infer_instance

attribute [local instance] convPowProbability

private theorem convPow_nonneg (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Ioi 0)ᶜ = 0) (n : ℕ) :
    ∀ᵐ x ∂convPow ν n, 0 ≤ x := by
  have hpos : ∀ᵐ y ∂ν, 0 < y := hν
  induction n with
  | zero => rw [convPow_zero]; simp
  | succ n ih =>
      rw [convPow_succ, Measure.conv, ae_map_iff (by fun_prop) measurableSet_Ici]
      apply (Measure.ae_prod_iff_ae_ae (p := fun z : ℝ × ℝ => 0 ≤ z.1 + z.2)
        (measurableSet_le measurable_const (by fun_prop))).2
      filter_upwards [ih] with x hx
      filter_upwards [hpos] with y hy
      exact add_nonneg hx hy.le

private noncomputable def laplaceWeight (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-x))

private theorem measurable_laplaceWeight : Measurable laplaceWeight :=
  ENNReal.measurable_ofReal.comp (by fun_prop)

private theorem lintegral_laplaceWeight_convPow (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (n : ℕ) :
    ∫⁻ x, laplaceWeight x ∂convPow ν n = (∫⁻ x, laplaceWeight x ∂ν) ^ n := by
  have hmul (x y : ℝ) : laplaceWeight (x + y) = laplaceWeight x * laplaceWeight y := by
    rw [laplaceWeight, neg_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
    rfl
  induction n with
  | zero => simp [convPow_zero, laplaceWeight]
  | succ n ih =>
      rw [convPow_succ, Measure.lintegral_conv measurable_laplaceWeight]
      simp_rw [hmul, lintegral_const_mul _ measurable_laplaceWeight]
      rw [lintegral_mul_const _ measurable_laplaceWeight, ih, pow_succ]

/-- The common exponential moment bounds the convolution series below any finite cutoff. -/
private theorem sum_convPow_Iic_lt_top (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Ioi 0)ᶜ = 0) (a : ℝ) :
    Measure.sum (convPow ν) (Iic a) < ⊤ := by
  have hpos : ∀ᵐ y ∂ν, 0 < y := hν
  have hle : (∫⁻ x, laplaceWeight x ∂ν) ≤ 1 := by
    calc
      _ ≤ ∫⁻ _ : ℝ, 1 ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [hpos] with x hx
        exact (ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx))).le
      _ = _ := by simp
  have hνne : ν ≠ 0 := by
    intro h
    have hp := measure_univ (μ := ν)
    simp [h] at hp
  have hq : (∫⁻ x, laplaceWeight x ∂ν) < 1 := by
    simpa using lintegral_strict_mono (μ := ν) (f := laplaceWeight) (g := fun _ => 1)
      hνne measurable_const.aemeasurable (ne_top_of_le_ne_top (by simp) hle)
      (by
        filter_upwards [hpos] with x hx
        exact ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx)))
  have hw : (∫⁻ x, laplaceWeight x ∂Measure.sum (convPow ν)) < ⊤ := by
    rw [lintegral_sum_measure]
    simp_rw [lintegral_laplaceWeight_convPow ν]
    exact tsum_geometric_lt_top.mpr hq
  have hbound : laplaceWeight a * Measure.sum (convPow ν) (Iic a) ≤
      ∫⁻ x, laplaceWeight x ∂Measure.sum (convPow ν) := by
    rw [← lintegral_indicator_const measurableSet_Iic]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ Iic a
    · rw [indicator_of_mem hx]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg hx))
    · simp [indicator_of_notMem hx]
  by_contra! ha
  have hne : laplaceWeight a ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _))
  rw [top_le_iff.mp ha, ENNReal.mul_top hne] at hbound
  exact (not_le_of_gt hw) hbound

private noncomputable def partialRenewal (ν : Measure ℝ) (n : ℕ) : Measure ℝ :=
  ∑ k ∈ Finset.range n, convPow ν k

private theorem partialRenewalFinite (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ) :
    IsFiniteMeasure (partialRenewal ν n) := by
  induction n with
  | zero => simp [partialRenewal]; infer_instance
  | succ n ih =>
      rw [partialRenewal, Finset.sum_range_succ, ← partialRenewal]
      infer_instance

attribute [local instance] partialRenewalFinite

private theorem partialRenewal_apply (ν : Measure ℝ) (n : ℕ) (s : Set ℝ) :
    partialRenewal ν n s = ∑ k ∈ Finset.range n, convPow ν k s := by
  induction n with
  | zero => simp [partialRenewal]
  | succ n ih => rw [partialRenewal, Finset.sum_range_succ, Measure.add_apply,
      ← partialRenewal, ih, Finset.sum_range_succ]

private theorem partialRenewal_succ (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ) :
    partialRenewal ν (n + 1) = Measure.dirac 0 + ν ∗ partialRenewal ν n := by
  induction n with
  | zero => simp [partialRenewal, convPow_zero]
  | succ n ih =>
      rw [show partialRenewal ν (n + 2) = partialRenewal ν (n + 1) + convPow ν (n + 1) by
        exact Finset.sum_range_succ _ _]
      conv_lhs => rw [ih]
      rw [show partialRenewal ν (n + 1) = partialRenewal ν n + convPow ν n by
        exact Finset.sum_range_succ _ _]
      rw [Measure.conv_add, ← add_assoc, convPow_succ,
        Measure.conv_comm ν (convPow ν n)]

private theorem partialRenewal_Iio_zero (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Ioi 0)ᶜ = 0) (n : ℕ) : partialRenewal ν n (Iio 0) = 0 := by
  rw [partialRenewal_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  have h : (convPow ν k) (Ici 0)ᶜ = 0 := convPow_nonneg ν hν k
  rwa [compl_Ici] at h

private theorem conv_Ioc (μ ν : Measure ℝ) [SFinite ν] (t a : ℝ) :
    (μ ∗ ν) (Ioc t (t + a)) = ∫⁻ x, ν (Ioc (t - x) (t - x + a)) ∂μ := by
  classical
  have hm : Measurable ((Ioc t (t + a)).indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_const.indicator measurableSet_Ioc
  rw [← lintegral_indicator_one measurableSet_Ioc, Measure.lintegral_conv hm]
  apply lintegral_congr
  intro x
  have hp : (fun y : ℝ => x + y) ⁻¹' Ioc t (t + a) = Ioc (t - x) (t - x + a) := by
    ext y
    simp only [mem_preimage, mem_Ioc]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  simp_rw [← indicator_comp_right, hp, Pi.one_comp]
  exact lintegral_indicator_one measurableSet_Ioc

/-- Use positivity for a negative left endpoint and the renewal recursion otherwise. -/
private theorem partialRenewal_Ioc_le (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Ioi 0)ᶜ = 0) (a : ℝ) (n : ℕ) (t : ℝ) :
    partialRenewal ν n (Ioc t (t + a)) ≤ partialRenewal ν n (Icc 0 a) := by
  induction n generalizing t with
  | zero => simp [partialRenewal]
  | succ n ih =>
      by_cases ht : t < 0
      · have hsub : Ioc t (t + a) ⊆ Iio 0 ∪ Icc 0 a := by
          intro x hx
          rcases lt_or_ge x 0 with h | h
          · exact Or.inl h
          · exact Or.inr ⟨h, by linarith [hx.2]⟩
        calc
          _ ≤ partialRenewal ν (n + 1) (Iio 0 ∪ Icc 0 a) := measure_mono hsub
          _ ≤ _ := by
            simpa only [partialRenewal_Iio_zero ν hν, zero_add] using
              measure_union_le (μ := partialRenewal ν (n + 1)) (Iio 0) (Icc 0 a)
      · have hz : (0 : ℝ) ∉ Ioc t (t + a) := fun h => ht h.1
        conv_lhs => rw [partialRenewal_succ ν n, Measure.add_apply,
          Measure.dirac_apply' _ measurableSet_Ioc, indicator_of_notMem hz, zero_add, conv_Ioc]
        calc
          _ ≤ ∫⁻ _ : ℝ, partialRenewal ν n (Icc 0 a) ∂ν :=
            lintegral_mono fun x => ih (t - x)
          _ ≤ _ := by
            rw [lintegral_const, measure_univ, mul_one, partialRenewal_apply,
              partialRenewal_apply, Finset.sum_range_succ]
            exact le_self_add

private theorem sum_convPow_Ioc_le (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Ioi 0)ᶜ = 0) (a t : ℝ) :
    Measure.sum (convPow ν) (Ioc t (t + a)) ≤ Measure.sum (convPow ν) (Icc 0 a) := by
  rw [Measure.sum_apply _ measurableSet_Ioc, Measure.sum_apply _ measurableSet_Icc,
    ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat]
  exact iSup_mono fun n => by
    simpa only [partialRenewal_apply] using partialRenewal_Ioc_le ν hν a n t

private theorem sum_convPow_Ioc_lt_top (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Ioi 0)ᶜ = 0) (a t : ℝ) :
    Measure.sum (convPow ν) (Ioc t (t + a)) < ⊤ :=
  (sum_convPow_Ioc_le ν hν a t).trans_lt <|
    (measure_mono Icc_subset_Iic_self).trans_lt (sum_convPow_Iic_lt_top ν hν a)

end BGW.Probability.KeyRenewalAuxMeasure
