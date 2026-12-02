/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import all BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxWalk

/-!
# Private harmonic calculation for the critical-binary Doob kernel

The explicit tilted step density and affine renewal weight give the harmonic identity by two
exponential integrations. This module contains implementation details only.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace BGW.BranchingRandomWalk

open BGW BGW.Probability BGW.LocallyFinite

private def binarySpinalHarmonicA : ℝ := (1 + sharedShiftCriticalRate 2) / 2
private def binarySpinalHarmonicC : ℝ := sharedShiftCriticalRate 2 / binarySpinalHarmonicA

private theorem binarySpinalHarmonicA_pos : 0 < binarySpinalHarmonicA := by
  have h := sharedShiftCriticalRate_pos (d := 2) (by norm_num [offspringMean])
  dsimp [binarySpinalHarmonicA]
  linarith

private theorem binarySpinalHarmonicC_pos : 0 < binarySpinalHarmonicC :=
  div_pos (sharedShiftCriticalRate_pos (d := 2) (by norm_num [offspringMean]))
    binarySpinalHarmonicA_pos

private theorem binarySpinalHarmonic_sq : binarySpinalHarmonicA ^ 2 = 2 * sharedShiftCriticalRate 2 := by
  have hval : sharedShiftCriticalRate 2 = 3 - 2 * Real.sqrt 2 := by
    norm_num [sharedShiftCriticalRate]
  have hs : (Real.sqrt 2) ^ 2 = 2 := by norm_num
  dsimp [binarySpinalHarmonicA]
  rw [hval]
  nlinarith

private theorem binarySpinalHarmonic_tail_constant : binarySpinalHarmonicC / binarySpinalHarmonicA = 1 / 2 := by
  dsimp [binarySpinalHarmonicC]
  rw [div_div, ← pow_two]
  apply (div_eq_iff (pow_ne_zero 2 binarySpinalHarmonicA_pos.ne')).mpr
  nlinarith [binarySpinalHarmonic_sq]

private theorem binarySpinalHarmonic_weight {z : ℝ} (hz : 0 ≤ z) :
    binarySpinalPositiveWalkWeight z = 1 + binarySpinalHarmonicA * z := by
  rw [binarySpinalPositiveWalkWeight_eq hz]
  dsimp [binarySpinalHarmonicA]
  ring

private theorem binarySpinalHarmonic_density :
    binarySpinalStepLaw = volume.withDensity (fun z => ENNReal.ofReal
      (binarySpinalHarmonicC * Real.exp (-binarySpinalHarmonicA * |z|))) := by
  have hm : 1 < (offspringMean (Measure.dirac (2 : ℕ))).toReal := by
    simp [offspringMean]
  have h : binarySpinalStepLaw = volume.withDensity (fun z => ENNReal.ofReal
      (sharedShiftCriticalRate 2 * 2 / (1 + sharedShiftCriticalRate 2) *
        Real.exp (-(1 + sharedShiftCriticalRate 2) * |z| / 2))) := by
    simpa [binarySpinalStepLaw, sharedShiftCriticalBinaryLaw, offspringMean] using
      (tiltedStepLaw_sharedShiftLaw_critical (Measure.dirac 2) hm)
  rw [h]
  apply congrArg (fun f => volume.withDensity f)
  funext z
  apply congrArg ENNReal.ofReal
  dsimp [binarySpinalHarmonicC, binarySpinalHarmonicA]
  have hden : 1 + sharedShiftCriticalRate 2 ≠ 0 := by
    have := sharedShiftCriticalRate_pos (d := 2) (by norm_num [offspringMean])
    positivity
  field_simp [hden]

private theorem binarySpinalHarmonic_toReal_density (z : ℝ) :
    (ENNReal.ofReal (binarySpinalHarmonicC * Real.exp (-binarySpinalHarmonicA * |z|))).toReal =
      binarySpinalHarmonicC * Real.exp (-binarySpinalHarmonicA * |z|) :=
  ENNReal.toReal_ofReal (mul_nonneg binarySpinalHarmonicC_pos.le (Real.exp_pos _).le)

private theorem binarySpinalHarmonic_toReal_density_neg (z : ℝ) :
    (ENNReal.ofReal (binarySpinalHarmonicC * Real.exp (-(binarySpinalHarmonicA * |z|)))).toReal =
      binarySpinalHarmonicC * Real.exp (-(binarySpinalHarmonicA * |z|)) :=
  ENNReal.toReal_ofReal (mul_nonneg binarySpinalHarmonicC_pos.le (Real.exp_pos _).le)

private theorem binarySpinalHarmonic_pdf_integrable :
    Integrable (fun z => binarySpinalHarmonicC * Real.exp (-binarySpinalHarmonicA * |z|)) := by
  have hm : Measurable (fun z : ℝ => binarySpinalHarmonicC * Real.exp (-binarySpinalHarmonicA * |z|)) := by
    fun_prop
  have hleft : IntegrableOn (fun z => binarySpinalHarmonicC * Real.exp (-binarySpinalHarmonicA * |z|))
      (Set.Iic 0) := by
    apply IntegrableOn.congr_fun
      ((integrableOn_exp_mul_Iic binarySpinalHarmonicA_pos 0).const_mul binarySpinalHarmonicC) _
      measurableSet_Iic
    intro z hz
    simp [abs_of_nonpos hz]
  have hright : IntegrableOn (fun z => binarySpinalHarmonicC * Real.exp (-binarySpinalHarmonicA * |z|))
      (Set.Ioi 0) := by
    apply IntegrableOn.congr_fun
      ((integrableOn_exp_mul_Ioi (neg_neg_of_pos binarySpinalHarmonicA_pos) 0).const_mul
        binarySpinalHarmonicC) _ measurableSet_Ioi
    intro z hz
    simp [abs_of_nonneg hz.le]
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi, integrableOn_union]
  exact ⟨hleft, hright⟩

private theorem binarySpinalHarmonic_density_integral :
    (∫ z, binarySpinalHarmonicC * Real.exp (-binarySpinalHarmonicA * |z|)) = 1 := by
  have hleft : (∫ z in Set.Iic 0, binarySpinalHarmonicC * Real.exp (-binarySpinalHarmonicA * |z|)) =
      binarySpinalHarmonicC / binarySpinalHarmonicA := by
    calc
      _ = ∫ z in Set.Iic 0, binarySpinalHarmonicC * Real.exp (binarySpinalHarmonicA * z) := by
        apply setIntegral_congr_fun measurableSet_Iic
        intro z hz
        simp [abs_of_nonpos hz]
      _ = binarySpinalHarmonicC * ∫ z in Set.Iic 0, Real.exp (binarySpinalHarmonicA * z) :=
        integral_const_mul _ _
      _ = _ := by
        simp only [integral_exp_mul_Iic binarySpinalHarmonicA_pos, mul_zero, Real.exp_zero]
        ring
  have hright : (∫ z in Set.Ioi 0, binarySpinalHarmonicC * Real.exp (-binarySpinalHarmonicA * |z|)) =
      binarySpinalHarmonicC / binarySpinalHarmonicA := by
    calc
      _ = ∫ z in Set.Ioi 0, binarySpinalHarmonicC * Real.exp (-binarySpinalHarmonicA * z) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro z hz
        simp [abs_of_nonneg hz.le]
      _ = binarySpinalHarmonicC * ∫ z in Set.Ioi 0, Real.exp (-binarySpinalHarmonicA * z) :=
        integral_const_mul _ _
      _ = _ := by
        simp only [integral_exp_mul_Ioi (neg_neg_of_pos binarySpinalHarmonicA_pos), mul_zero,
          Real.exp_zero]
        ring
  have hsplit := integral_add_compl (μ := volume)
    (f := fun z => binarySpinalHarmonicC * Real.exp (-binarySpinalHarmonicA * |z|))
    (measurableSet_Iic : MeasurableSet (Set.Iic (0 : ℝ))) binarySpinalHarmonic_pdf_integrable
  simp only [compl_Iic] at hsplit
  calc
    _ = (∫ z in Set.Iic 0, binarySpinalHarmonicC * Real.exp (-binarySpinalHarmonicA * |z|)) +
        ∫ z in Set.Ioi 0, binarySpinalHarmonicC * Real.exp (-binarySpinalHarmonicA * |z|) := hsplit.symm
    _ = binarySpinalHarmonicC / binarySpinalHarmonicA + binarySpinalHarmonicC / binarySpinalHarmonicA := by
      rw [hleft, hright]
    _ = 1 := by rw [binarySpinalHarmonic_tail_constant]; norm_num

private theorem binarySpinalHarmonic_negative_tail {y : ℝ} (hy : 0 ≤ y) :
    (∫ z in Set.Iic (-y), binarySpinalHarmonicC * Real.exp (-binarySpinalHarmonicA * |z|)) =
      (binarySpinalHarmonicC / binarySpinalHarmonicA) * Real.exp (-binarySpinalHarmonicA * y) := by
  calc
    _ = ∫ z in Set.Iic (-y), binarySpinalHarmonicC * Real.exp (binarySpinalHarmonicA * z) := by
      apply setIntegral_congr_fun measurableSet_Iic
      intro z hz
      simp [abs_of_nonpos (hz.trans (neg_nonpos.mpr hy))]
    _ = binarySpinalHarmonicC * ∫ z in Set.Iic (-y), Real.exp (binarySpinalHarmonicA * z) :=
      integral_const_mul _ _
    _ = _ := by
      rw [integral_exp_mul_Iic binarySpinalHarmonicA_pos,
        show binarySpinalHarmonicA * -y = -binarySpinalHarmonicA * y by ring]
      ring

private theorem binarySpinalHarmonic_positive_moment :
    (∫ z in Set.Ioi 0, z * (binarySpinalHarmonicC * Real.exp (-binarySpinalHarmonicA * |z|))) =
      binarySpinalHarmonicC / binarySpinalHarmonicA ^ 2 := by
  have hg := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (2 : ℝ))
    (r := binarySpinalHarmonicA) (by norm_num) binarySpinalHarmonicA_pos
  have hgamma : Real.Gamma 2 = 1 := by norm_num [Real.Gamma_add_one, Real.Gamma_one]
  calc
    _ = ∫ z in Set.Ioi 0, z * (binarySpinalHarmonicC * Real.exp (-binarySpinalHarmonicA * z)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro z hz
      simp [abs_of_nonneg hz.le]
    _ = binarySpinalHarmonicC * ∫ z in Set.Ioi 0,
        z ^ (2 - 1 : ℝ) * Real.exp (-(binarySpinalHarmonicA * z)) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro z _
      norm_num [Real.rpow_one]; ring
    _ = _ := by
      rw [hg, hgamma, mul_one, one_div, Real.rpow_two, div_eq_mul_inv, inv_pow]

private theorem binarySpinalHarmonic_negative_moment {y : ℝ} (hy : 0 ≤ y) :
    (∫ z in Set.Ioc (-y) 0, z * (binarySpinalHarmonicC * Real.exp (-binarySpinalHarmonicA * |z|))) =
      (binarySpinalHarmonicC / binarySpinalHarmonicA ^ 2) *
        (Real.exp (-binarySpinalHarmonicA * y) * (1 + binarySpinalHarmonicA * y) - 1) := by
  have hd (z : ℝ) : HasDerivAt
      (fun t => (binarySpinalHarmonicC * Real.exp (binarySpinalHarmonicA * t)) *
        (t / binarySpinalHarmonicA - 1 / binarySpinalHarmonicA ^ 2))
      (binarySpinalHarmonicC * z * Real.exp (binarySpinalHarmonicA * z)) z := by
    have he := ((hasDerivAt_id z).const_mul binarySpinalHarmonicA).exp.const_mul binarySpinalHarmonicC
    have hp := (hasDerivAt_id z).div_const binarySpinalHarmonicA |>.sub_const
      (1 / binarySpinalHarmonicA ^ 2)
    have h := he.mul hp
    convert h using 1 <;>
      first | rfl | (simp only [id_eq]; field_simp [binarySpinalHarmonicA_pos.ne']; ring)
  calc
    _ = ∫ z in Set.Ioc (-y) 0, binarySpinalHarmonicC * z * Real.exp (binarySpinalHarmonicA * z) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro z hz
      simp [abs_of_nonpos hz.2]
      ring
    _ = ∫ z in (-y)..0, binarySpinalHarmonicC * z * Real.exp (binarySpinalHarmonicA * z) :=
      (intervalIntegral.integral_of_le (neg_nonpos.mpr hy)).symm
    _ = (binarySpinalHarmonicC * Real.exp (binarySpinalHarmonicA * 0)) *
          (0 / binarySpinalHarmonicA - 1 / binarySpinalHarmonicA ^ 2) -
        (binarySpinalHarmonicC * Real.exp (binarySpinalHarmonicA * (-y))) *
          ((-y) / binarySpinalHarmonicA - 1 / binarySpinalHarmonicA ^ 2) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd z)
      exact Continuous.intervalIntegrable (by fun_prop) _ _
    _ = _ := by
      rw [mul_zero, Real.exp_zero, show binarySpinalHarmonicA * -y = -binarySpinalHarmonicA * y by ring]
      field_simp [binarySpinalHarmonicA_pos.ne']
      ring

private theorem binarySpinalHarmonic_tail_moment {y : ℝ} (hy : 0 ≤ y) :
    (∫ z in Set.Ioi (-y), z * (binarySpinalHarmonicC * Real.exp (-binarySpinalHarmonicA * |z|))) =
      (binarySpinalHarmonicC / binarySpinalHarmonicA ^ 2) *
        (Real.exp (-binarySpinalHarmonicA * y) * (1 + binarySpinalHarmonicA * y)) := by
  have hsplit : Set.Ioc (-y) 0 ∪ Set.Ioi 0 = Set.Ioi (-y) := by
    rw [Set.Ioc_union_Ioi_eq_Ioi (neg_nonpos.mpr hy)]
  rw [← hsplit, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi]
  · rw [binarySpinalHarmonic_negative_moment hy, binarySpinalHarmonic_positive_moment]
    ring
  · exact (Continuous.continuousOn (by fun_prop :
      Continuous fun z : ℝ => z * (binarySpinalHarmonicC * Real.exp (-binarySpinalHarmonicA *
        |z|)))).integrableOn_Icc (μ := volume) |>.mono_set Set.Ioc_subset_Icc_self
  · apply IntegrableOn.congr_fun
      (((integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1)
          (b := binarySpinalHarmonicA) (by norm_num) (by norm_num) binarySpinalHarmonicA_pos).const_mul
        binarySpinalHarmonicC)) _ measurableSet_Ioi
    intro z hz
    simp [abs_of_nonneg hz.le, Real.rpow_one]
    ring

private theorem binarySpinalHarmonic_tail_probability {y : ℝ} (hy : 0 ≤ y) :
    (∫ z in Set.Ioi (-y), binarySpinalHarmonicC * Real.exp (-binarySpinalHarmonicA * |z|)) =
      1 - (binarySpinalHarmonicC / binarySpinalHarmonicA) * Real.exp (-binarySpinalHarmonicA * y) := by
  have hsplit := integral_add_compl (μ := volume)
    (f := fun z => binarySpinalHarmonicC * Real.exp (-binarySpinalHarmonicA * |z|))
    (measurableSet_Iic : MeasurableSet (Set.Iic (-y))) binarySpinalHarmonic_pdf_integrable
  simp only [compl_Iic] at hsplit
  rw [binarySpinalHarmonic_negative_tail hy, binarySpinalHarmonic_density_integral] at hsplit
  rw [← hsplit]
  ring

private theorem binarySpinalHarmonic_harmonic_real {y : ℝ} (hy : 0 ≤ y) :
    (∫ z, (binarySpinalHarmonicC * Real.exp (-binarySpinalHarmonicA * |z|)) *
      (if 0 ≤ y + z then 1 + binarySpinalHarmonicA * (y + z) else 0)) = 1 + binarySpinalHarmonicA * y := by
  have hset (z : ℝ) : (binarySpinalHarmonicC * Real.exp (-binarySpinalHarmonicA * |z|)) *
      (if 0 ≤ y + z then 1 + binarySpinalHarmonicA * (y + z) else 0) =
        Set.indicator (Set.Ici (-y)) (fun t => (binarySpinalHarmonicC * Real.exp
          (-binarySpinalHarmonicA * |t|)) * (1 + binarySpinalHarmonicA * (y + t))) z := by
    by_cases hz : -y ≤ z
    · have hz' : 0 ≤ y + z := by linarith
      simp [Set.indicator, hz, hz']
    · have hz' : ¬0 ≤ y + z := by linarith
      simp [Set.indicator, hz, hz']
  simp_rw [hset]
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  have hmom : IntegrableOn (fun z => z * (binarySpinalHarmonicC * Real.exp (-binarySpinalHarmonicA * |z|)))
      (Set.Ioi (-y)) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (neg_nonpos.mpr hy), integrableOn_union]
    constructor
    · exact (Continuous.continuousOn (by fun_prop : Continuous fun z : ℝ =>
        z * (binarySpinalHarmonicC * Real.exp (-binarySpinalHarmonicA * |z|)))).integrableOn_Icc
          (μ := volume) |>.mono_set Set.Ioc_subset_Icc_self
    · apply IntegrableOn.congr_fun
        (((integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1)
          (b := binarySpinalHarmonicA) (by norm_num) (by norm_num) binarySpinalHarmonicA_pos).const_mul
          binarySpinalHarmonicC)) _ measurableSet_Ioi
      intro z hz
      simp [abs_of_nonneg hz.le, Real.rpow_one]; ring
  have hfun : (fun z => (binarySpinalHarmonicC * Real.exp (-binarySpinalHarmonicA * |z|)) *
      (1 + binarySpinalHarmonicA * (y + z))) = fun z =>
        (1 + binarySpinalHarmonicA * y) * (binarySpinalHarmonicC * Real.exp (-binarySpinalHarmonicA * |z|)) +
          binarySpinalHarmonicA * (z * (binarySpinalHarmonicC * Real.exp (-binarySpinalHarmonicA * |z|))) := by
    funext z
    ring
  have hC : binarySpinalHarmonicC = binarySpinalHarmonicA / 2 := by
    have h := (div_eq_iff binarySpinalHarmonicA_pos.ne').mp binarySpinalHarmonic_tail_constant
    rw [h]
    ring
  rw [hfun, integral_add ((binarySpinalHarmonic_pdf_integrable.integrableOn).const_mul _)
    (hmom.const_mul _), integral_const_mul, integral_const_mul,
    ← integral_const_mul, binarySpinalHarmonic_tail_probability hy, integral_const_mul,
    binarySpinalHarmonic_tail_moment hy, hC]
  field_simp [binarySpinalHarmonicA_pos.ne']; ring

private theorem binarySpinalHarmonic_total_integral {y : ℝ} (hy : 0 ≤ y) :
    (∫ z, (if 0 ≤ y + z then binarySpinalPositiveWalkWeight (y + z) else 0) ∂binarySpinalStepLaw) =
      1 + binarySpinalHarmonicA * y := by
  rw [binarySpinalHarmonic_density, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => by simp)]
  simp only [binarySpinalHarmonic_toReal_density, smul_eq_mul]
  have hset (z : ℝ) : (binarySpinalHarmonicC * Real.exp (-binarySpinalHarmonicA * |z|)) *
      (if 0 ≤ y + z then binarySpinalPositiveWalkWeight (y + z) else 0) =
        (binarySpinalHarmonicC * Real.exp (-binarySpinalHarmonicA * |z|)) *
          (if 0 ≤ y + z then 1 + binarySpinalHarmonicA * (y + z) else 0) := by
    by_cases hz : 0 ≤ y + z
    · simp [hz, binarySpinalHarmonic_weight hz]
    · simp [hz]
  rw [integral_congr_ae (ae_of_all _ hset)]
  exact binarySpinalHarmonic_harmonic_real hy

private theorem binarySpinalHarmonic_integrable {y : ℝ} (hy : 0 ≤ y) :
    Integrable (fun z => if 0 ≤ y + z then binarySpinalPositiveWalkWeight (y + z) else 0)
      binarySpinalStepLaw := by
  rw [binarySpinalHarmonic_density]
  apply (integrable_withDensity_iff (by fun_prop) (ae_of_all _ fun _ => by simp)).mpr
  have heq : (fun z => (if 0 ≤ y + z then binarySpinalPositiveWalkWeight (y + z) else 0) *
      (ENNReal.ofReal (binarySpinalHarmonicC * Real.exp (-binarySpinalHarmonicA * |z|))).toReal) = fun z =>
        Set.indicator (Set.Ici (-y)) (fun t => (1 + binarySpinalHarmonicA * y) *
          (binarySpinalHarmonicC * Real.exp (-binarySpinalHarmonicA * |t|)) + binarySpinalHarmonicA *
            (t * (binarySpinalHarmonicC * Real.exp (-binarySpinalHarmonicA * |t|)))) z := by
    funext z
    by_cases hz : -y ≤ z
    · have hz' : 0 ≤ y + z := by linarith
      simp [Set.indicator, hz, hz', binarySpinalHarmonic_weight hz',
        binarySpinalHarmonic_toReal_density_neg]; ring
    · have hz' : ¬0 ≤ y + z := by linarith
      simp [Set.indicator, hz, hz']
  rw [heq, integrable_indicator_iff measurableSet_Ici,
    integrableOn_Ici_iff_integrableOn_Ioi]
  apply Integrable.add
  · exact binarySpinalHarmonic_pdf_integrable.integrableOn.const_mul _
  · rw [← Set.Ioc_union_Ioi_eq_Ioi (neg_nonpos.mpr hy)]
    apply IntegrableOn.union
    · exact ((Continuous.continuousOn (by fun_prop : Continuous fun z : ℝ =>
        z * (binarySpinalHarmonicC * Real.exp (-binarySpinalHarmonicA * |z|)))).integrableOn_Icc
          (μ := volume) |>.mono_set Set.Ioc_subset_Icc_self).const_mul _
    · apply IntegrableOn.congr_fun
        ((integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1)
          (b := binarySpinalHarmonicA) (by norm_num) (by norm_num)
          binarySpinalHarmonicA_pos).const_mul (binarySpinalHarmonicA * binarySpinalHarmonicC)) _
        measurableSet_Ioi
      intro z hz
      simp [abs_of_nonneg hz.le, Real.rpow_one]; ring

/-- The killed Doob increment density has unit real integral at every nonnegative start. -/
private theorem binarySpinalHarmonic_normalized_integral {y : ℝ} (hy : 0 ≤ y) :
    (∫ z, (if 0 ≤ y + z then binarySpinalPositiveWalkWeight (y + z) /
      binarySpinalPositiveWalkWeight y else 0) ∂binarySpinalStepLaw) = 1 := by
  have hw := binarySpinalHarmonic_weight hy
  have hd (z : ℝ) : (if 0 ≤ y + z then binarySpinalPositiveWalkWeight (y + z) /
      binarySpinalPositiveWalkWeight y else 0) =
      (if 0 ≤ y + z then binarySpinalPositiveWalkWeight (y + z) else 0) /
        (1 + binarySpinalHarmonicA * y) := by
    by_cases hz : 0 ≤ y + z <;> simp [hz, hw]
  simp_rw [hd, integral_div, binarySpinalHarmonic_total_integral hy]
  exact div_self (by have := binarySpinalHarmonicA_pos; positivity)

/-- The normalized density is integrable at every nonnegative start. -/
private theorem binarySpinalHarmonic_normalized_integrable {y : ℝ} (hy : 0 ≤ y) :
    Integrable (fun z => if 0 ≤ y + z then binarySpinalPositiveWalkWeight (y + z) /
      binarySpinalPositiveWalkWeight y else 0) binarySpinalStepLaw := by
  have hw := binarySpinalHarmonic_weight hy
  have hd (z : ℝ) : (if 0 ≤ y + z then binarySpinalPositiveWalkWeight (y + z) /
      binarySpinalPositiveWalkWeight y else 0) =
      (if 0 ≤ y + z then binarySpinalPositiveWalkWeight (y + z) else 0) /
        (1 + binarySpinalHarmonicA * y) := by
    by_cases hz : 0 ≤ y + z <;> simp [hz, hw]
  simp_rw [hd]
  exact binarySpinalHarmonic_integrable hy |>.div_const _


open scoped Classical in
private def binarySpinalHarmonicKernel (y : ℝ) : Measure ℝ :=
  if 0 ≤ y then
    binarySpinalStepLaw.withDensity fun z => ENNReal.ofReal
      (if 0 ≤ y + z then binarySpinalPositiveWalkWeight (y + z) /
        binarySpinalPositiveWalkWeight y else 0)
  else 0

private theorem binarySpinalHarmonicKernel_probability {y : ℝ} (hy : 0 ≤ y) :
    IsProbabilityMeasure (binarySpinalHarmonicKernel y) := by
  refine ⟨?_⟩
  simp only [binarySpinalHarmonicKernel, hy, ite_eq_left, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal (binarySpinalHarmonic_normalized_integrable hy)
    (ae_of_all _ fun z => by
      change (0 : ℝ) ≤ if 0 ≤ y + z then binarySpinalPositiveWalkWeight (y + z) /
        binarySpinalPositiveWalkWeight y else 0
      by_cases hz : 0 ≤ y + z
      · simp only [hz, ite_eq_left]
        have hw : 0 ≤ binarySpinalPositiveWalkWeight y := by
          rw [binarySpinalHarmonic_weight hy]
          have := binarySpinalHarmonicA_pos
          positivity
        apply div_nonneg _ hw
        rw [binarySpinalHarmonic_weight hz]
        have := binarySpinalHarmonicA_pos
        positivity
      · simp [hz])]
  rw [binarySpinalHarmonic_normalized_integral hy, ENNReal.ofReal_one]


private theorem binarySpinalStrict_norm {y : ℝ} (hy : 0 < y) :
    (∫⁻ z, ENNReal.ofReal (if 0 < y + -z then binarySpinalPositiveWalkWeight (y + -z) /
      binarySpinalPositiveWalkWeight y else 0) ∂binarySpinalStepLaw) = 1 := by
  let D : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal
    (binarySpinalHarmonicC * Real.exp (-binarySpinalHarmonicA * |z|))
  have hD : Measurable D := by
    dsimp [D]
    fun_prop
  have hneg (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
      (∫⁻ z, F (-z)) = ∫⁻ z, F z := by
    nth_rewrite 2 [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    exact (lintegral_map hF measurable_neg).symm
  have hsymm (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
      (∫⁻ z, F z ∂binarySpinalStepLaw) = ∫⁻ z, F (-z) ∂binarySpinalStepLaw := by
    rw [binarySpinalHarmonic_density]
    change (∫⁻ z, F z ∂volume.withDensity D) =
      ∫⁻ z, (F ∘ Neg.neg) z ∂volume.withDensity D
    rw [lintegral_withDensity_eq_lintegral_mul _ hD hF,
      lintegral_withDensity_eq_lintegral_mul _ hD (hF.comp measurable_neg)]
    have h := hneg (fun z => D (-z) * F (-z)) ((hD.comp measurable_neg).mul
      (hF.comp measurable_neg))
    simpa only [neg_neg, D, abs_neg, Pi.mul_apply, Function.comp_apply] using h
  have hsing : binarySpinalStepLaw {-y} = 0 := by
    rw [binarySpinalHarmonic_density, withDensity_apply _ (measurableSet_singleton (-y))]
    simp
  have hne : ∀ᵐ z ∂binarySpinalStepLaw, z ≠ -y := by
    apply ae_iff.mpr
    simpa using hsing
  have hnon := (binarySpinalHarmonicKernel_probability hy.le).measure_univ
  simp only [binarySpinalHarmonicKernel, hy.le, ite_eq_left, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at hnon
  have heq : (fun z => ENNReal.ofReal (if 0 ≤ y + z then binarySpinalPositiveWalkWeight (y + z) /
      binarySpinalPositiveWalkWeight y else 0)) =ᵐ[binarySpinalStepLaw]
      (fun z => ENNReal.ofReal (if 0 < y + z then binarySpinalPositiveWalkWeight (y + z) /
        binarySpinalPositiveWalkWeight y else 0)) := by
    filter_upwards [hne] with z hz
    by_cases hp : 0 < y + z
    · simp [hp, hp.le]
    · have hn : ¬0 ≤ y + z := by
        intro hn
        have he : y + z = 0 := le_antisymm (le_of_not_gt hp) hn
        apply hz
        linarith
      simp [hp, hn]
  have hstrict : (∫⁻ z, ENNReal.ofReal (if 0 < y + z then
      binarySpinalPositiveWalkWeight (y + z) / binarySpinalPositiveWalkWeight y else 0)
      ∂binarySpinalStepLaw) = 1 := by
    rw [← hnon]
    exact lintegral_congr_ae heq.symm
  let F : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (if 0 < y + z then
    binarySpinalPositiveWalkWeight (y + z) / binarySpinalPositiveWalkWeight y else 0)
  have hF : Measurable F := by
    apply ENNReal.measurable_ofReal.comp
    exact Measurable.ite (measurableSet_lt measurable_const (measurable_const.add measurable_id))
      ((binarySpinal_measurablePositiveWalkWeight.comp (measurable_const.add measurable_id)).div
        measurable_const) measurable_const
  change (∫⁻ z, F (-z) ∂binarySpinalStepLaw) = 1
  rw [← hsymm F hF]
  exact hstrict

end BGW.BranchingRandomWalk
