/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.Feller.UniformizationAuxSemigroup
import BGW.Probability.Feller.Basic
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Probability.Kernel.Basic

/-!
# Private kernel operators for uniformization

A pointwise choice of `C₀` representatives for integrals against a Markov kernel is linear and
contractive. The construction isolates that analytic step from the path-space argument.
-/

open MeasureTheory ProbabilityTheory
open scoped ZeroAtInfty

namespace BGW.Probability.Feller.UniformizationAux

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]

private theorem integrable_c0 (K : Kernel E E) [IsMarkovKernel K]
    (f : C₀(E, ℝ)) (x : E) : Integrable (fun y => f y) (K x) := by
  apply Integrable.of_bound (map_continuous f).measurable.aestronglyMeasurable ‖f‖
  filter_upwards [] with y
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact f.toBCF.norm_coe_le_norm y

private noncomputable def integralC0Map (K : Kernel E E) [IsMarkovKernel K]
    (F : C₀(E, ℝ) → C₀(E, ℝ))
    (hF : ∀ f x, F f x = ∫ y, f y ∂K x) : C₀(E, ℝ) →L[ℝ] C₀(E, ℝ) := by
  let law : C₀(E, ℝ) →ₗ[ℝ] C₀(E, ℝ) :=
    { toFun := F
      map_add' := by
        intro f g
        ext x
        rw [hF]
        change (∫ y, (f y + g y) ∂K x) = F f x + F g x
        rw [hF, hF]
        exact integral_add (integrable_c0 K f x) (integrable_c0 K g x)
      map_smul' := by
        intro c f
        ext x
        rw [hF]
        change (∫ y, c * f y ∂K x) = c * F f x
        rw [hF, integral_const_mul]
        }
  exact law.mkContinuous 1 fun f => by
    rw [one_mul]
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    apply BoundedContinuousFunction.norm_le (norm_nonneg _) |>.2
    intro x
    change ‖law f x‖ ≤ ‖f‖
    dsimp only [law]
    change ‖F f x‖ ≤ ‖f‖
    rw [hF]
    calc
      ‖∫ y, f y ∂K x‖ ≤ ‖f.toBCF‖ := f.toBCF.norm_integral_le_norm (K x)
      _ = ‖f‖ := ZeroAtInftyContinuousMap.norm_toBCF_eq_norm

private theorem integralC0Map_apply (K : Kernel E E) [IsMarkovKernel K]
    (F : C₀(E, ℝ) → C₀(E, ℝ)) (hF : ∀ f x, F f x = ∫ y, f y ∂K x)
    (f : C₀(E, ℝ)) (x : E) : integralC0Map K F hF f x = ∫ y, f y ∂K x := by
  exact hF f x

private theorem integralC0Map_norm_le (K : Kernel E E) [IsMarkovKernel K]
    (F : C₀(E, ℝ) → C₀(E, ℝ)) (hF : ∀ f x, F f x = ∫ y, f y ∂K x) :
    ‖integralC0Map K F hF‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul]
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  apply BoundedContinuousFunction.norm_le (norm_nonneg _) |>.2
  intro x
  change ‖integralC0Map K F hF f x‖ ≤ ‖f‖
  rw [integralC0Map_apply]
  calc
    ‖∫ y, f y ∂K x‖ ≤ ‖f.toBCF‖ := f.toBCF.norm_integral_le_norm (K x)
    _ = ‖f‖ := ZeroAtInftyContinuousMap.norm_toBCF_eq_norm

end BGW.Probability.Feller.UniformizationAux
