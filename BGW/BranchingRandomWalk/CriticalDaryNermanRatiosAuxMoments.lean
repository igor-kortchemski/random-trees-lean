/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalDaryField
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Elementary moments of exponential laws -/

@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology
namespace BGW.BranchingRandomWalk.CriticalDaryNermanRatiosAux
open BGW.LocallyFinite BGW.BranchingRandomWalk

/-- The `n`th power moment of an exponential law with rate `a`. -/
theorem integral_expMeasure_natPow (a : ℝ) (ha : 0 < a) (n : ℕ) :
    (∫ x : ℝ, x ^ n ∂expMeasure a) = (n.factorial : ℝ) / a ^ n := by
  have hmeas : Measurable (gammaPDF 1 a) :=
    (measurable_gammaPDFReal 1 a).ennreal_ofReal
  have htop : ∀ᵐ x : ℝ ∂volume, gammaPDF 1 a x < ⊤ := by
    filter_upwards [] with x
    exact ENNReal.ofReal_lt_top
  rw [expMeasure, gammaMeasure,
    integral_withDensity_eq_integral_toReal_smul hmeas htop]
  calc
    _ = ∫ x : ℝ in Set.Ici 0, (gammaPDF 1 a x).toReal • x ^ n := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hxneg : x < 0 := lt_of_not_ge hx
      have hzero : gammaPDF 1 a x = 0 := gammaPDF_of_neg hxneg
      simp [hzero]
    _ = ∫ x : ℝ in Set.Ici 0, (a * Real.exp (-(a * x))) * x ^ n := by
      apply setIntegral_congr_fun measurableSet_Ici
      intro x hx
      change (gammaPDF 1 a x).toReal • x ^ n = _
      rw [gammaPDF_of_nonneg hx]
      simp only [Real.Gamma_one, Real.rpow_one, div_one, sub_self, Real.rpow_zero, mul_one]
      rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ a * Real.exp (-(a * x)))]
      simp [mul_comm]
    _ = ∫ x : ℝ in Set.Ioi 0, (a * Real.exp (-(a * x))) * x ^ n := by
      exact setIntegral_congr_set Ioi_ae_eq_Ici.symm
    _ = a * ∫ x : ℝ in Set.Ioi 0, x ^ n * Real.exp (-(a * x)) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      ring
    _ = a * ((1 / a) ^ ((n : ℝ) + 1) * Real.Gamma ((n : ℝ) + 1)) := by
      congr 1
      convert Real.integral_rpow_mul_exp_neg_mul_Ioi
        (a := (n : ℝ) + 1) (by positivity) ha using 1
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      change x ^ n * Real.exp (-(a * x)) =
        x ^ ((n : ℝ) + 1 - 1) * Real.exp (-(a * x))
      rw [show (n : ℝ) + 1 - 1 = (n : ℝ) by ring, Real.rpow_natCast]
    _ = (n.factorial : ℝ) / a ^ n := by
      have hfact : Real.Gamma ((n : ℝ) + 1) = (n.factorial : ℝ) := by
        simpa using Real.Gamma_nat_eq_factorial n
      rw [hfact, show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
      rw [one_div, pow_succ]
      have hmul : a * (a⁻¹ ^ n * a⁻¹) = a⁻¹ ^ n := by
        calc
          _ = (a * a⁻¹) * a⁻¹ ^ n := by ring
          _ = _ := by rw [mul_inv_cancel₀ ha.ne', one_mul]
      calc
        _ = (a * (a⁻¹ ^ n * a⁻¹)) * (n.factorial : ℝ) := by ring
        _ = a⁻¹ ^ n * (n.factorial : ℝ) := by rw [hmul]
        _ = _ := by rw [div_eq_mul_inv, inv_pow]; ring
/-- Every natural power is integrable for an exponential law with positive rate. -/
theorem integrable_expMeasure_natPow (a : ℝ) (ha : 0 < a) (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n) (expMeasure a) := by
  have hmeas : Measurable (gammaPDF 1 a) :=
    (measurable_gammaPDFReal 1 a).ennreal_ofReal
  have htop : ∀ᵐ x : ℝ ∂volume, gammaPDF 1 a x < ⊤ := by
    filter_upwards [] with x
    exact ENNReal.ofReal_lt_top
  have hpdf (x : ℝ) (hx : 0 ≤ x) : (gammaPDF 1 a x).toReal = a * Real.exp (-(a * x)) := by
    rw [gammaPDF_of_nonneg hx]
    simp only [Real.Gamma_one, Real.rpow_one, div_one, sub_self, Real.rpow_zero, mul_one]
    exact ENNReal.toReal_ofReal (by positivity)
  have hbase : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ n) (Set.Ioi 0) := by
    have h := Real.GammaIntegral_convergent (s := (n : ℝ) + 1) (by positivity)
    simp only [show (n : ℝ) + 1 - 1 = (n : ℝ) by ring, Real.rpow_natCast] at h
    exact h
  have hscaled : IntegrableOn (fun x : ℝ => Real.exp (-(a * x)) * (a * x) ^ n)
      (Set.Ioi 0) := by
    have hbase' : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ n)
        (Set.Ioi (a * 0)) := by simpa only [mul_zero] using hbase
    simpa only [mul_zero] using
      (integrableOn_Ioi_comp_mul_left_iff (fun x : ℝ => Real.exp (-x) * x ^ n)
        0 ha).mpr hbase' 
  have hscaled' : IntegrableOn (fun x : ℝ =>
      (a * (a ^ n)⁻¹) * (Real.exp (-(a * x)) * (a * x) ^ n)) (Set.Ioi 0) :=
    hscaled.const_mul _
  have hpoint (x : ℝ) :
      (a * (a ^ n)⁻¹) * (Real.exp (-(a * x)) * (a * x) ^ n) =
        a * (Real.exp (-(a * x)) * x ^ n) := by
    rw [mul_pow]
    have hcancel : a * (a ^ n)⁻¹ * a ^ n = a := by
      field_simp [ha.ne', pow_ne_zero n ha.ne']
    calc
      _ = (a * (a ^ n)⁻¹ * a ^ n) * (Real.exp (-(a * x)) * x ^ n) := by ring
      _ = _ := by rw [hcancel]
  have hIoi : IntegrableOn (fun x : ℝ => a * (Real.exp (-(a * x)) * x ^ n))
      (Set.Ioi 0) := hscaled'.congr (ae_of_all _ fun x => hpoint x)
  have hIci : IntegrableOn (fun x : ℝ => a * (Real.exp (-(a * x)) * x ^ n))
      (Set.Ici 0) := hIoi.congr_set_ae Ioi_ae_eq_Ici.symm
  have hInd : Integrable ((Set.Ici 0).indicator
      (fun x : ℝ => a * (Real.exp (-(a * x)) * x ^ n))) :=
    (integrable_indicator_iff measurableSet_Ici).mpr hIci
  rw [expMeasure, gammaMeasure, integrable_withDensity_iff hmeas htop]
  apply hInd.congr
  filter_upwards [] with x
  by_cases hx : 0 ≤ x
  · simp [Set.indicator, hx, hpdf x hx]
    ring
  · have hxneg : x < 0 := lt_of_not_ge hx
    simp [Set.indicator, hx, gammaPDF_of_neg hxneg]
/-- The exponential moment of an exponential law below its rate. -/
theorem integral_expMeasure_exp (a t : ℝ) (ha : 0 < a) (ht : t < a) :
    (∫ x : ℝ, Real.exp (t * x) ∂expMeasure a) = a / (a - t) := by
  have hmeas : Measurable (gammaPDF 1 a) :=
    (measurable_gammaPDFReal 1 a).ennreal_ofReal
  have htop : ∀ᵐ x : ℝ ∂volume, gammaPDF 1 a x < ⊤ := by
    filter_upwards [] with x
    exact ENNReal.ofReal_lt_top
  have hpdf (x : ℝ) (hx : 0 ≤ x) : (gammaPDF 1 a x).toReal = a * Real.exp (-(a * x)) := by
    rw [gammaPDF_of_nonneg hx]
    simp only [Real.Gamma_one, Real.rpow_one, div_one, sub_self, Real.rpow_zero, mul_one]
    exact ENNReal.toReal_ofReal (by positivity)
  rw [expMeasure, gammaMeasure,
    integral_withDensity_eq_integral_toReal_smul hmeas htop]
  calc
    _ = ∫ x : ℝ in Set.Ici 0, (gammaPDF 1 a x).toReal • Real.exp (t * x) := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hxneg : x < 0 := lt_of_not_ge hx
      have hzero : gammaPDF 1 a x = 0 := gammaPDF_of_neg hxneg
      simp [hzero]
    _ = ∫ x : ℝ in Set.Ici 0, a * Real.exp (-((a - t) * x)) := by
      apply setIntegral_congr_fun measurableSet_Ici
      intro x hx
      change (gammaPDF 1 a x).toReal • Real.exp (t * x) = _
      rw [hpdf x hx]
      simp only [smul_eq_mul]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ = ∫ x : ℝ in Set.Ioi 0, a * Real.exp (-((a - t) * x)) := by
      exact setIntegral_congr_set Ioi_ae_eq_Ici.symm
    _ = a * ∫ x : ℝ in Set.Ioi 0, Real.exp (-((a - t) * x)) := by
      rw [integral_const_mul]
    _ = a / (a - t) := by
      have hInt := Real.integral_rpow_mul_exp_neg_mul_Ioi
        (a := (1 : ℝ)) (by norm_num) (sub_pos.mpr ht)
      simp only [sub_self, Real.rpow_zero, one_mul, Real.Gamma_one, mul_one,
        Real.rpow_one] at hInt
      rw [hInt]
      field_simp [ne_of_gt (sub_pos.mpr ht)]
end BGW.BranchingRandomWalk.CriticalDaryNermanRatiosAux
