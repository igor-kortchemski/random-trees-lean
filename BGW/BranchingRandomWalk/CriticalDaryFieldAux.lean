/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAuxMoments
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Laplace integrations for the critical `d`-ary field

These internal calculations show that the affine renewal weight is harmonic for a symmetric
Laplace law. They are used only by `CriticalDaryField`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace BGW.BranchingRandomWalk.CriticalDaryField

open BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAux

private lemma pdf_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (fun z => a / 2 * Real.exp (-a * |z|)) := by
  have hleft : IntegrableOn (fun z => a / 2 * Real.exp (-a * |z|)) (Set.Iic 0) := by
    apply IntegrableOn.congr_fun ((integrableOn_exp_mul_Iic ha 0).const_mul (a / 2)) _
      measurableSet_Iic
    intro z hz
    simp [abs_of_nonpos hz]
  have hright : IntegrableOn (fun z => a / 2 * Real.exp (-a * |z|)) (Set.Ioi 0) := by
    apply IntegrableOn.congr_fun
      ((integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0).const_mul (a / 2)) _ measurableSet_Ioi
    intro z hz
    simp [abs_of_nonneg hz.le]
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi, integrableOn_union]
  exact ⟨hleft, hright⟩

private lemma density_integral {a : ℝ} (ha : 0 < a) :
    (∫ z, a / 2 * Real.exp (-a * |z|)) = 1 := by
  have hleft : (∫ z in Set.Iic 0, a / 2 * Real.exp (-a * |z|)) = 1 / 2 := by
    calc
      _ = ∫ z in Set.Iic 0, a / 2 * Real.exp (a * z) := by
        apply setIntegral_congr_fun measurableSet_Iic
        intro z hz
        simp [abs_of_nonpos hz]
      _ = a / 2 * ∫ z in Set.Iic 0, Real.exp (a * z) := integral_const_mul _ _
      _ = _ := by
        simp only [integral_exp_mul_Iic ha, mul_zero, Real.exp_zero]
        field_simp
  have hright : (∫ z in Set.Ioi 0, a / 2 * Real.exp (-a * |z|)) = 1 / 2 := by
    calc
      _ = ∫ z in Set.Ioi 0, a / 2 * Real.exp (-a * z) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro z hz
        simp [abs_of_nonneg hz.le]
      _ = a / 2 * ∫ z in Set.Ioi 0, Real.exp (-a * z) := integral_const_mul _ _
      _ = _ := by
        simp only [integral_exp_mul_Ioi (neg_neg_of_pos ha), mul_zero, Real.exp_zero]
        field_simp
  have hsplit := integral_add_compl (μ := volume) (f := fun z => a / 2 * Real.exp (-a * |z|))
    (measurableSet_Iic : MeasurableSet (Set.Iic (0 : ℝ))) (pdf_integrable ha)
  simp only [compl_Iic] at hsplit
  calc
    _ = (∫ z in Set.Iic 0, a / 2 * Real.exp (-a * |z|)) +
        ∫ z in Set.Ioi 0, a / 2 * Real.exp (-a * |z|) := hsplit.symm
    _ = 1 := by rw [hleft, hright]; norm_num

private lemma negative_tail {a y : ℝ} (ha : 0 < a) (hy : 0 ≤ y) :
    (∫ z in Set.Iic (-y), a / 2 * Real.exp (-a * |z|)) =
      (1 / 2) * Real.exp (-a * y) := by
  calc
    _ = ∫ z in Set.Iic (-y), a / 2 * Real.exp (a * z) := by
      apply setIntegral_congr_fun measurableSet_Iic
      intro z hz
      simp [abs_of_nonpos (hz.trans (neg_nonpos.mpr hy))]
    _ = a / 2 * ∫ z in Set.Iic (-y), Real.exp (a * z) := integral_const_mul _ _
    _ = _ := by
      rw [integral_exp_mul_Iic ha, show a * -y = -a * y by ring]
      field_simp [ha.ne']

private lemma positive_moment {a : ℝ} (ha : 0 < a) :
    (∫ z in Set.Ioi 0, z * (a / 2 * Real.exp (-a * |z|))) = 1 / (2 * a) := by
  have hg := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (2 : ℝ)) (r := a) (by norm_num) ha
  have hgamma : Real.Gamma 2 = 1 := by norm_num [Real.Gamma_add_one, Real.Gamma_one]
  calc
    _ = ∫ z in Set.Ioi 0, z * (a / 2 * Real.exp (-a * z)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro z hz
      simp [abs_of_nonneg hz.le]
    _ = a / 2 * ∫ z in Set.Ioi 0, z ^ ((2 : ℝ) - 1) * Real.exp (-(a * z)) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro z _
      norm_num [Real.rpow_one]
      ring
    _ = _ := by
      rw [hg, hgamma, mul_one, one_div, Real.rpow_two]
      field_simp

private lemma negative_moment {a y : ℝ} (ha : 0 < a) (hy : 0 ≤ y) :
    (∫ z in Set.Ioc (-y) 0, z * (a / 2 * Real.exp (-a * |z|))) =
      (1 / (2 * a)) * (Real.exp (-a * y) * (1 + a * y) - 1) := by
  have hd (z : ℝ) : HasDerivAt
      (fun t => (a / 2 * Real.exp (a * t)) * (t / a - 1 / a ^ 2))
      (a / 2 * z * Real.exp (a * z)) z := by
    have he := ((hasDerivAt_id z).const_mul a).exp.const_mul (a / 2)
    have hp := (hasDerivAt_id z).div_const a |>.sub_const (1 / a ^ 2)
    have h := he.mul hp
    convert h using 1 <;>
      first | rfl | (simp only [id_eq]; field_simp [ha.ne']; ring)
  calc
    _ = ∫ z in Set.Ioc (-y) 0, a / 2 * z * Real.exp (a * z) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro z hz
      simp [abs_of_nonpos hz.2]
      ring
    _ = ∫ z in (-y)..0, a / 2 * z * Real.exp (a * z) :=
      (intervalIntegral.integral_of_le (neg_nonpos.mpr hy)).symm
    _ = (a / 2 * Real.exp (a * 0)) * (0 / a - 1 / a ^ 2) -
        (a / 2 * Real.exp (a * (-y))) * ((-y) / a - 1 / a ^ 2) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd z)
      exact Continuous.intervalIntegrable (by fun_prop) _ _
    _ = _ := by
      rw [mul_zero, Real.exp_zero, show a * -y = -a * y by ring]
      field_simp [ha.ne']
      ring

private lemma tail_moment {a y : ℝ} (ha : 0 < a) (hy : 0 ≤ y) :
    (∫ z in Set.Ioi (-y), z * (a / 2 * Real.exp (-a * |z|))) =
      (1 / (2 * a)) * (Real.exp (-a * y) * (1 + a * y)) := by
  have hsplit : Set.Ioc (-y) 0 ∪ Set.Ioi 0 = Set.Ioi (-y) := by
    rw [Set.Ioc_union_Ioi_eq_Ioi (neg_nonpos.mpr hy)]
  rw [← hsplit, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi]
  · rw [negative_moment ha hy, positive_moment ha]
    field_simp [ha.ne']
    ring
  · exact (Continuous.continuousOn (by fun_prop :
      Continuous fun z : ℝ => z * (a / 2 * Real.exp (-a * |z|)))).integrableOn_Icc
        (μ := volume) |>.mono_set Set.Ioc_subset_Icc_self
  · apply Integrable.congr (((integrableOn_rpow_mul_exp_neg_mul_rpow
      (p := 1) (s := 1) (b := a) (by norm_num) (by norm_num) ha).const_mul (a / 2)))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    simp [abs_of_nonneg hz.le, Real.rpow_one]
    ring

private lemma tail_probability {a y : ℝ} (ha : 0 < a) (hy : 0 ≤ y) :
    (∫ z in Set.Ioi (-y), a / 2 * Real.exp (-a * |z|)) =
      1 - (1 / 2) * Real.exp (-a * y) := by
  have hsplit := integral_add_compl (μ := volume) (f := fun z => a / 2 * Real.exp (-a * |z|))
    (measurableSet_Iic : MeasurableSet (Set.Iic (-y))) (pdf_integrable ha)
  simp only [compl_Iic] at hsplit
  rw [negative_tail ha hy, density_integral ha] at hsplit
  linarith

private lemma harmonic_real {a y : ℝ} (ha : 0 < a) (hy : 0 ≤ y) :
    (∫ z, (a / 2 * Real.exp (-a * |z|)) *
      (if 0 ≤ y + z then 1 + a * (y + z) else 0)) = 1 + a * y := by
  have hset (z : ℝ) : (a / 2 * Real.exp (-a * |z|)) *
      (if 0 ≤ y + z then 1 + a * (y + z) else 0) =
        Set.indicator (Set.Ici (-y)) (fun t => (a / 2 * Real.exp (-a * |t|)) *
          (1 + a * (y + t))) z := by
    by_cases hz : -y ≤ z
    · have hz' : 0 ≤ y + z := by linarith
      simp [Set.indicator, hz, hz']
    · have hz' : ¬0 ≤ y + z := by linarith
      simp [Set.indicator, hz, hz']
  simp_rw [hset]
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  have hmom : IntegrableOn (fun z => z * (a / 2 * Real.exp (-a * |z|))) (Set.Ioi (-y)) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (neg_nonpos.mpr hy), integrableOn_union]
    constructor
    · exact (Continuous.continuousOn (by fun_prop : Continuous fun z : ℝ =>
        z * (a / 2 * Real.exp (-a * |z|)))).integrableOn_Icc (μ := volume) |>.mono_set
          Set.Ioc_subset_Icc_self
    · apply Integrable.congr (((integrableOn_rpow_mul_exp_neg_mul_rpow
        (p := 1) (s := 1) (b := a) (by norm_num) (by norm_num) ha).const_mul (a / 2)))
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      simp [abs_of_nonneg hz.le, Real.rpow_one]
      ring
  have hfun : (fun z => (a / 2 * Real.exp (-a * |z|)) * (1 + a * (y + z))) = fun z =>
      (1 + a * y) * (a / 2 * Real.exp (-a * |z|)) +
        a * (z * (a / 2 * Real.exp (-a * |z|))) := by
    funext z
    ring
  rw [hfun, integral_add ((pdf_integrable ha).integrableOn.const_mul _) (hmom.const_mul _),
    integral_const_mul, integral_const_mul, ← integral_const_mul, tail_probability ha hy,
    integral_const_mul, tail_moment ha hy]
  field_simp [ha.ne']
  ring

/-- The affine killed-renewal weight at a nonnegative start is preserved by integration
against the symmetric Laplace law of positive rate `a`. -/
lemma total_integral {a y : ℝ} (ha : 0 < a) (hy : 0 ≤ y) :
    (∫ z, (if 0 ≤ y + z then 1 + a * (y + z) else 0) ∂laplaceLaw a) = 1 + a * y := by
  rw [laplaceLaw, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => by simp)]
  simp only [smul_eq_mul]
  convert harmonic_real ha hy using 1
  apply integral_congr_ae
  filter_upwards with z
  rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (Real.exp_pos _).le)]

/-- The killed affine renewal weight from a nonnegative start is integrable against the
symmetric Laplace law of positive rate `a`. -/
lemma integrable {a y : ℝ} (ha : 0 < a) (hy : 0 ≤ y) :
    Integrable (fun z => if 0 ≤ y + z then 1 + a * (y + z) else 0) (laplaceLaw a) := by
  rw [laplaceLaw]
  apply (integrable_withDensity_iff (by fun_prop) (ae_of_all _ fun _ => by simp)).mpr
  have heq : (fun z => (if 0 ≤ y + z then 1 + a * (y + z) else 0) *
      (ENNReal.ofReal (a / 2 * Real.exp (-a * |z|))).toReal) = fun z =>
        Set.indicator (Set.Ici (-y)) (fun t => (1 + a * y) * (a / 2 * Real.exp (-a * |t|)) +
          a * (t * (a / 2 * Real.exp (-a * |t|)))) z := by
    funext z
    by_cases hz : -y ≤ z
    · have hz' : 0 ≤ y + z := by linarith
      rw [Set.indicator_of_mem (show z ∈ Set.Ici (-y) from hz), ite_eq_left hz']
      rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (Real.exp_pos _).le)]
      ring
    · have hz' : ¬0 ≤ y + z := by linarith
      simp [Set.indicator, hz, hz']
  rw [heq, integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
  apply Integrable.add
  · exact (pdf_integrable ha).integrableOn.const_mul _
  · rw [← Set.Ioc_union_Ioi_eq_Ioi (neg_nonpos.mpr hy)]
    change IntegrableOn _ (_ ∪ _) _
    rw [integrableOn_union]
    constructor
    · exact ((Continuous.continuousOn (by fun_prop : Continuous fun z : ℝ =>
        z * (a / 2 * Real.exp (-a * |z|)))).integrableOn_Icc (μ := volume) |>.mono_set
          Set.Ioc_subset_Icc_self).const_mul a
    · apply Integrable.congr ((((integrableOn_rpow_mul_exp_neg_mul_rpow
        (p := 1) (s := 1) (b := a) (by norm_num) (by norm_num) ha).const_mul
          (a / 2)).const_mul a))
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      simp [abs_of_nonneg hz.le, Real.rpow_one]
      ring
      simp

end BGW.BranchingRandomWalk.CriticalDaryField
