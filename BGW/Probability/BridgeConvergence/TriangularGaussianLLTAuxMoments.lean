/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.BridgeConvergence.TriangularGaussianLLTAuxInversion
public import BGW.Probability.BridgeConvergence.TriangularGaussianLLTAuxTaylor

/-!
# Moments and centered characteristic functions

Third-order estimates for characteristic functions of centered natural-valued step laws.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators
open BGW.Probability.RandomWalk

namespace BGW.Probability.BridgeConvergence

/-- Real pushforward of a natural-valued step law. -/
noncomputable def stepRealMeasure (ν : PMF ℕ) : Measure ℝ :=
  Measure.map (fun k : ℕ => (k : ℝ)) ν.toMeasure

/-- Centered characteristic function of a natural-valued step law. -/
noncomputable def centeredStepCharFun (ν : PMF ℕ) (t : ℝ) : ℂ :=
  ∫ x, Complex.exp (t * (x - stepMean ν) * Complex.I) ∂stepRealMeasure ν

/-- Second central moment of a natural-valued step law. -/
noncomputable def stepCentralVariance (ν : PMF ℕ) : ℝ :=
  ∫ x, (x - stepMean ν) ^ 2 ∂stepRealMeasure ν

/-- Third absolute central moment of a natural-valued step law. -/
noncomputable def stepThirdCentralMoment (ν : PMF ℕ) : ℝ :=
  ∫ x, |x - stepMean ν| ^ 3 ∂stepRealMeasure ν

/-- Centering multiplies the characteristic function by a unit-modulus exponential. -/
theorem centeredStepCharFun_eq (ν : PMF ℕ) (t : ℝ) :
    centeredStepCharFun ν t = Complex.exp (-t * stepMean ν * Complex.I) * stepCharFun ν t := by
  have hmap : Measure.map (fun x : ℤ => (x : ℝ)) (stepIntegerMeasure ν) =
      stepRealMeasure ν := by
    rw [stepIntegerMeasure, stepRealMeasure, Measure.map_map]
    · rfl
    · fun_prop
    · fun_prop
  rw [stepCharFun, integerCharFun, hmap, charFun_apply_real, centeredStepCharFun,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [← Complex.exp_add]
  congr 1
  ring

/-- The centered characteristic function has modulus at most one. -/
theorem norm_centeredStepCharFun_le (ν : PMF ℕ) (t : ℝ) :
    ‖centeredStepCharFun ν t‖ ≤ 1 := by
  have : IsProbabilityMeasure (stepIntegerMeasure ν) := by
    unfold stepIntegerMeasure
    infer_instance
  rw [centeredStepCharFun_eq, norm_mul, Complex.norm_exp]
  simp [stepCharFun, integerCharFun, norm_charFun_le_one]

/-- Third-order centered characteristic-function estimate. -/
theorem norm_centeredStepCharFun_sub (ν : PMF ℕ)
    (hX : Integrable (fun x => x) (stepRealMeasure ν))
    (hmean : (∫ x, x ∂stepRealMeasure ν) = stepMean ν)
    (h1 : Integrable (fun x => x - stepMean ν) (stepRealMeasure ν))
    (h2 : Integrable (fun x => (x - stepMean ν) ^ 2) (stepRealMeasure ν))
    (h3 : Integrable (fun x => |x - stepMean ν| ^ 3) (stepRealMeasure ν)) (t : ℝ) :
    ‖centeredStepCharFun ν t - (1 - stepCentralVariance ν * t ^ 2 / 2)‖ ≤
      |t| ^ 3 * stepThirdCentralMoment ν := by
  have : IsProbabilityMeasure (stepRealMeasure ν) := by
    unfold stepRealMeasure
    infer_instance
  have hY : (∫ x, x - stepMean ν ∂stepRealMeasure ν) = 0 := by
    rw [integral_sub hX (integrable_const _), hmean, integral_const]
    simp
  have hz : Integrable (fun x => ((t * (x - stepMean ν) : ℝ) : ℂ) * Complex.I)
      (stepRealMeasure ν) := by
    convert (h1.ofReal.const_mul (t : ℂ)).mul_const Complex.I using 1
    ext x
    push_cast
    rfl
  have hz2 : Integrable (fun x => (((t * (x - stepMean ν) : ℝ) : ℂ) * Complex.I) ^ 2 / 2)
      (stepRealMeasure ν) := by
    apply Integrable.congr (h2.ofReal.const_mul (((t : ℂ) * Complex.I) ^ 2 / 2))
    filter_upwards with x
    push_cast
    ring_nf
    rfl
  have hP : Integrable (fun x => (1 : ℂ) +
      (((t * (x - stepMean ν) : ℝ) : ℂ) * Complex.I) +
      (((t * (x - stepMean ν) : ℝ) : ℂ) * Complex.I) ^ 2 / 2)
      (stepRealMeasure ν) := (integrable_const _).add hz |>.add hz2
  have hzint : (∫ x, (((t * (x - stepMean ν) : ℝ) : ℂ) * Complex.I)
      ∂stepRealMeasure ν) = 0 := by
    simp only [Complex.ofReal_mul]
    calc
      (∫ x, (t : ℂ) * ((x - stepMean ν : ℝ) : ℂ) * Complex.I
        ∂stepRealMeasure ν) =
          (∫ x, (t : ℂ) * ((x - stepMean ν : ℝ) : ℂ) ∂stepRealMeasure ν) *
            Complex.I := integral_mul_const _ _
      _ = ((t : ℂ) * ∫ x, ((x - stepMean ν : ℝ) : ℂ) ∂stepRealMeasure ν) *
            Complex.I := by rw [integral_const_mul]
      _ = 0 := by rw [integral_complex_ofReal, hY]; simp
  have hz2int : (∫ x, (((t * (x - stepMean ν) : ℝ) : ℂ) * Complex.I) ^ 2 / 2
      ∂stepRealMeasure ν) =
      ((stepCentralVariance ν : ℝ) : ℂ) * ((t : ℂ) * Complex.I) ^ 2 / 2 := by
    rw [show (fun x => (((t * (x - stepMean ν) : ℝ) : ℂ) * Complex.I) ^ 2 / 2) =
        fun x => (((x - stepMean ν) ^ 2 : ℝ) : ℂ) * ((t : ℂ) * Complex.I) ^ 2 / 2 by
      funext x
      push_cast
      ring]
    rw [integral_div, integral_mul_const, integral_complex_ofReal]
    rfl
  have hPint : (∫ x, (1 : ℂ) + (((t * (x - stepMean ν) : ℝ) : ℂ) * Complex.I) +
      (((t * (x - stepMean ν) : ℝ) : ℂ) * Complex.I) ^ 2 / 2 ∂stepRealMeasure ν) =
      1 - (stepCentralVariance ν : ℂ) * (t : ℂ) ^ 2 / 2 := by
    rw [show (fun x => (1 : ℂ) + (((t * (x - stepMean ν) : ℝ) : ℂ) * Complex.I) +
        (((t * (x - stepMean ν) : ℝ) : ℂ) * Complex.I) ^ 2 / 2) =
        fun x => 1 + ((((t * (x - stepMean ν) : ℝ) : ℂ) * Complex.I) +
          (((t * (x - stepMean ν) : ℝ) : ℂ) * Complex.I) ^ 2 / 2) by
      funext x
      ring]
    rw [integral_add (f := fun _ : ℝ => (1 : ℂ))
      (g := fun x => (((t * (x - stepMean ν) : ℝ) : ℂ) * Complex.I) +
        (((t * (x - stepMean ν) : ℝ) : ℂ) * Complex.I) ^ 2 / 2)
      (integrable_const _) (hz.add hz2),
      integral_add (f := fun x => (((t * (x - stepMean ν) : ℝ) : ℂ) * Complex.I))
      (g := fun x => (((t * (x - stepMean ν) : ℝ) : ℂ) * Complex.I) ^ 2 / 2) hz hz2,
      integral_const, hzint, hz2int]
    simp only [probReal_univ, one_smul, zero_add]
    rw [mul_pow, Complex.I_sq]
    ring
  have hExp : Integrable (fun (x : ℝ) => Complex.exp (t * (x - stepMean ν) * Complex.I))
      (stepRealMeasure ν) := by
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards with x
    simp [Complex.norm_exp, Complex.mul_re]
  have hrem : ‖centeredStepCharFun ν t - (1 - stepCentralVariance ν * t ^ 2 / 2)‖ ≤
      ∫ x, |t| ^ 3 * |x - stepMean ν| ^ 3 ∂stepRealMeasure ν := by
    rw [centeredStepCharFun, ← hPint, ← integral_sub hExp hP]
    apply norm_integral_le_of_norm_le (h3.const_mul (|t| ^ 3))
    filter_upwards with x
    calc
      _ = ‖Complex.exp (t * (x - stepMean ν) * Complex.I) - 1 -
          t * (x - stepMean ν) * Complex.I -
          (t * (x - stepMean ν) * Complex.I) ^ 2 / 2‖ := by
        congr 1
        push_cast
        ring
      _ ≤ |t * (x - stepMean ν)| ^ 3 := by
        simpa only [Complex.ofReal_mul, Complex.ofReal_sub] using
          norm_exp_I_sub_two_le (t * (x - stepMean ν))
      _ = |t| ^ 3 * |x - stepMean ν| ^ 3 := by rw [abs_mul, mul_pow]
  apply hrem.trans_eq
  rw [integral_const_mul]
  rfl

end BGW.Probability.BridgeConvergence
