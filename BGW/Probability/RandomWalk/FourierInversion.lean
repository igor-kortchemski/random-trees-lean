/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.RandomWalk.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fourier inversion for integer measures

Elementary lattice orthogonality and inversion of the characteristic function of an integer
probability measure.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace BGW.Probability.RandomWalk

/-- The character integral on `[-π,π]` selects the zero integer frequency. -/
theorem intervalIntegral_exp_int_sub (x z : ℤ) :
    (∫ t in -Real.pi..Real.pi,
      Complex.exp (((x - z : ℤ) : ℝ) * t * Complex.I)) =
      if x = z then 2 * Real.pi else 0 := by
  split_ifs with hxz
  · subst x
    simp
    ring
  · have hxz' : (x - z : ℤ) ≠ 0 := sub_ne_zero.mpr hxz
    have hc : (((x - z : ℤ) : ℝ) : ℂ) * Complex.I ≠ 0 := by
      exact mul_ne_zero (by exact_mod_cast hxz') Complex.I_ne_zero
    have heq (t : ℝ) : Complex.exp (((x - z : ℤ) : ℝ) * t * Complex.I) =
        Complex.exp (((((x - z : ℤ) : ℝ) : ℂ) * Complex.I) * t) := by
      congr 1
      ring
    simp_rw [heq]
    rw [integral_exp_mul_complex hc]
    have hnum : Complex.exp (((((x - z : ℤ) : ℝ) : ℂ) * Complex.I) * Real.pi) =
        Complex.exp (((((x - z : ℤ) : ℝ) : ℂ) * Complex.I) * (-Real.pi)) := by
      calc
        _ = Complex.exp ((((((x - z : ℤ) : ℝ) : ℂ) * Complex.I) * (-Real.pi)) +
            (x - z : ℤ) * (2 * Real.pi * Complex.I)) := by
          congr 1
          push_cast
          ring
        _ = _ := by rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp only [Complex.ofReal_neg, hnum, sub_self, zero_div]
    norm_num

/-- Characteristic function of an integer measure after the standard embedding in `ℝ`. -/
noncomputable def integerCharFun (ρ : Measure ℤ) (t : ℝ) : ℂ :=
  charFun (Measure.map (fun x : ℤ => (x : ℝ)) ρ) t

/-- The embedded characteristic function is an integral over the original integer measure. -/
theorem integerCharFun_apply (ρ : Measure ℤ) (t : ℝ) :
    integerCharFun ρ t = ∫ x : ℤ, Complex.exp (t * (x : ℝ) * Complex.I) ∂ρ := by
  rw [integerCharFun, charFun_apply_real, integral_map
    (measurable_of_countable _).aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop))]

/-- Fourier inversion at an atom of an integer probability measure. -/
theorem atom_eq_intervalIntegral_integerCharFun (ρ : Measure ℤ) [IsProbabilityMeasure ρ]
    (z : ℤ) :
    ((2 * Real.pi : ℝ) : ℂ) * (ρ {z}).toReal =
      ∫ t in -Real.pi..Real.pi,
        Complex.exp (-(z : ℝ) * t * Complex.I) * integerCharFun ρ t := by
  simp_rw [integerCharFun_apply, ← integral_const_mul]
  have hint : Integrable (Function.uncurry fun (t : ℝ) (x : ℤ) =>
      Complex.exp (-(z : ℝ) * t * Complex.I) *
        Complex.exp (t * (x : ℝ) * Complex.I))
      ((volume.restrict (Set.uIoc (-Real.pi) Real.pi)).prod ρ) := by
    have : IsFiniteMeasure (volume.restrict (Set.uIoc (-Real.pi) Real.pi)) := by
      rw [Set.uIoc_of_le (neg_le_self Real.pi_pos.le)]
      infer_instance
    refine Integrable.of_bound (μ := (volume.restrict
      (Set.uIoc (-Real.pi) Real.pi)).prod ρ) (f := Function.uncurry fun (t : ℝ) (x : ℤ) =>
        Complex.exp (-(z : ℝ) * t * Complex.I) *
          Complex.exp (t * (x : ℝ) * Complex.I)) ?_ 1 ?_
    · apply Measurable.aestronglyMeasurable
      fun_prop
    · filter_upwards with p
      change ‖Complex.exp (-(z : ℝ) * p.1 * Complex.I) *
        Complex.exp (p.1 * (p.2 : ℝ) * Complex.I)‖ ≤ 1
      simp [Complex.norm_exp, Complex.mul_re]
  rw [intervalIntegral_integral_swap hint]
  have hinner (x : ℤ) :
      (∫ t in -Real.pi..Real.pi, Complex.exp (-(z : ℝ) * t * Complex.I) *
        Complex.exp (t * (x : ℝ) * Complex.I)) =
        if x = z then 2 * Real.pi else 0 := by
    convert intervalIntegral_exp_int_sub x z using 1
    · apply intervalIntegral.integral_congr
      intro t _ht
      change Complex.exp (-(z : ℝ) * t * Complex.I) *
        Complex.exp (t * (x : ℝ) * Complex.I) = _
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
  simp_rw [hinner]
  rw [show (fun x : ℤ => ((if x = z then 2 * Real.pi else 0 : ℝ) : ℂ)) =
      Set.indicator {z} (fun _ => ((2 * Real.pi : ℝ) : ℂ)) by
    funext x
    by_cases hx : x = z <;> simp [Set.indicator, hx]]
  rw [integral_indicator (measurableSet_singleton z), integral_singleton]
  simp [mul_comm, measureReal_def]

/-- Characteristic functions commute with convolution powers of an integer probability measure. -/
theorem integerCharFun_intWalk (ρ : Measure ℤ) [IsProbabilityMeasure ρ] (k : ℕ) (t : ℝ) :
    integerCharFun (BGW.Probability.RandomWalk.intWalk ρ k) t =
      integerCharFun ρ t ^ k := by
  induction k with
  | zero =>
      simp [integerCharFun, BGW.Probability.RandomWalk.intWalk]
  | succ k ih =>
      rw [BGW.Probability.RandomWalk.intWalk]
      have hmap : Measure.map (fun x : ℤ => (x : ℝ))
          ((BGW.Probability.RandomWalk.intWalk ρ k).conv ρ) =
          (Measure.map (fun x : ℤ => (x : ℝ))
            (BGW.Probability.RandomWalk.intWalk ρ k)).conv
            (Measure.map (fun x : ℤ => (x : ℝ)) ρ) := by
        exact Measure.map_conv_addMonoidHom (Int.castAddHom ℝ) (by fun_prop)
      rw [integerCharFun, hmap, charFun_conv]
      change integerCharFun (BGW.Probability.RandomWalk.intWalk ρ k) t *
        integerCharFun ρ t = _
      rw [ih, pow_succ]

end BGW.Probability.RandomWalk
