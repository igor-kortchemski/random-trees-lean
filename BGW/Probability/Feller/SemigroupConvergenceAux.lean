/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.Feller.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Private analytic helpers for Trotter--Kato convergence

This module develops contraction semigroups on a real Banach space and their Laplace resolvents.
-/

open Filter MeasureTheory Set Topology
open scoped NNReal ZeroAtInfty

namespace BGW.Probability.Feller.TrotterKatoConvergence

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A contraction semigroup on a real normed space, with strong continuity at all times. -/
private structure ContractionSemigroup (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  op : ℝ≥0 → X →L[ℝ] X
  op_zero : op 0 = ContinuousLinearMap.id ℝ X
  op_add : ∀ s t f, op (s + t) f = op t (op s f)
  contractive : ∀ t, ‖op t‖ ≤ 1
  stronglyContinuous : ∀ f, Continuous fun t => op t f

private noncomputable def ofC0 {E : Type*} [TopologicalSpace E]
    (S : C0FellerSemigroup E) : ContractionSemigroup C₀(E, ℝ) where
  op := S.op
  op_zero := S.op_zero
  op_add := S.op_add
  contractive := S.contractive
  stronglyContinuous := S.stronglyContinuous

private theorem apply_norm_le (T : ContractionSemigroup X) (t : ℝ≥0) (f : X) :
    ‖T.op t f‖ ≤ ‖f‖ := by
  calc
    ‖T.op t f‖ ≤ ‖T.op t‖ * ‖f‖ := (T.op t).le_opNorm f
    _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right (T.contractive t) (norm_nonneg f)
    _ = ‖f‖ := one_mul _

private theorem op_zero_apply (T : ContractionSemigroup X) (f : X) : T.op 0 f = f := by
  rw [T.op_zero]
  rfl

private noncomputable def orbitReal (T : ContractionSemigroup X) (f : X) (t : ℝ) : X :=
  T.op t.toNNReal f

private theorem continuous_orbitReal (T : ContractionSemigroup X) (f : X) :
    Continuous (orbitReal T f) := by
  exact (T.stronglyContinuous f).comp continuous_real_toNNReal

private noncomputable def resolventIntegrand (T : ContractionSemigroup X) (lam : ℝ) (f : X)
    (t : ℝ) : X :=
  Real.exp (-lam * t) • orbitReal T f t

private theorem continuous_resolventIntegrand (T : ContractionSemigroup X) (lam : ℝ) (f : X) :
    Continuous (resolventIntegrand T lam f) := by
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
    (continuous_orbitReal T f)

private theorem integrable_resolventIntegrand (T : ContractionSemigroup X) {lam : ℝ}
    (hL : 0 < lam) (f : X) : IntegrableOn (resolventIntegrand T lam f) (Ioi 0) := by
  have hexp : IntegrableOn (fun t : ℝ => Real.exp (-lam * t)) (Ioi 0) :=
    exp_neg_integrableOn_Ioi 0 hL
  refine (hexp.mul_const ‖f‖).mono'
    (continuous_resolventIntegrand T lam f).aestronglyMeasurable.restrict ?_
  filter_upwards with t
  rw [resolventIntegrand, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (apply_norm_le T _ f) (Real.exp_pos _).le

private theorem integral_exp_neg (lam : ℝ) (hL : 0 < lam) :
    ∫ t in Ioi 0, Real.exp (-lam * t) = lam⁻¹ := by
  have he : Tendsto (fun t : ℝ => Real.exp (-lam * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_iff_pos.mpr hL))
  have hd : Tendsto (fun t : ℝ => -Real.exp (-lam * t) / lam) atTop (𝓝 0) := by
    simpa using he.neg.div_const lam
  have hderiv (t : ℝ) : HasDerivAt (fun x : ℝ => -Real.exp (-lam * x) / lam)
      (Real.exp (-lam * t)) t := by
    convert ((hasDerivAt_id t).const_mul (-lam)).exp.neg.div_const lam using 1
    · simp only [Pi.neg_apply, id_eq, neg_mul]
    · simp only [id_eq, neg_mul]
      field_simp [hL.ne']
  have hi := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (m := 0)
    (fun t _ => hderiv t) (exp_neg_integrableOn_Ioi 0 hL) hd
  simp only [neg_mul] at hi ⊢
  calc
    _ = -(-1 / lam) := by simpa [neg_mul] using hi
    _ = lam⁻¹ := by field_simp

private noncomputable def resolventLinearMap (T : ContractionSemigroup X) {lam : ℝ}
    (hL : 0 < lam) : X →ₗ[ℝ] X where
  toFun f := ∫ t in Ioi 0, resolventIntegrand T lam f t
  map_add' f g := by
    simpa only [resolventIntegrand, orbitReal, map_add, smul_add] using
      integral_add (integrable_resolventIntegrand T hL f)
        (integrable_resolventIntegrand T hL g)
  map_smul' c f := by
    simp only [resolventIntegrand, orbitReal, map_smul, RingHom.id_apply]
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards with t
    rw [smul_comm]

-- `CompleteSpace X` is kept for the downstream Yosida interface: removing it causes unused
-- section variables in the
-- downstream Yosida statements, which are all stated over complete spaces.
@[nolint unusedArguments]
private noncomputable def resolvent [CompleteSpace X] (T : ContractionSemigroup X) {lam : ℝ}
    (hL : 0 < lam) : X →L[ℝ] X :=
  (resolventLinearMap T hL).mkContinuous lam⁻¹ (by
    intro f
    have hnorm : ‖∫ t in Ioi 0, resolventIntegrand T lam f t‖ ≤
        ∫ t in Ioi 0, ‖resolventIntegrand T lam f t‖ := norm_integral_le_integral_norm _
    calc
      ‖(resolventLinearMap T hL) f‖ ≤
          ∫ t in Ioi 0, ‖resolventIntegrand T lam f t‖ := hnorm
      _ ≤ ∫ t in Ioi 0, Real.exp (-lam * t) * ‖f‖ := by
        refine setIntegral_mono_on (integrable_resolventIntegrand T hL f).norm
          ((exp_neg_integrableOn_Ioi 0 hL).mul_const ‖f‖) measurableSet_Ioi ?_
        intro t _
        rw [resolventIntegrand, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (apply_norm_le T _ f) (Real.exp_pos _).le
      _ = lam⁻¹ * ‖f‖ := by
        rw [integral_mul_const, integral_exp_neg lam hL])

@[simp] private theorem resolvent_apply [CompleteSpace X] (T : ContractionSemigroup X) {lam : ℝ}
    (hL : 0 < lam) (f : X) : resolvent T hL f = ∫ t in Ioi 0, resolventIntegrand T lam f t := rfl

private theorem resolvent_apply_norm_le [CompleteSpace X] (T : ContractionSemigroup X) {lam : ℝ}
    (hL : 0 < lam) (f : X) : ‖resolvent T hL f‖ ≤ lam⁻¹ * ‖f‖ := by
  change ‖resolventLinearMap T hL f‖ ≤ lam⁻¹ * ‖f‖
  calc
    ‖resolventLinearMap T hL f‖ ≤ ∫ t in Ioi 0, ‖resolventIntegrand T lam f t‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi 0, Real.exp (-lam * t) * ‖f‖ := by
      refine setIntegral_mono_on (integrable_resolventIntegrand T hL f).norm
        ((exp_neg_integrableOn_Ioi 0 hL).mul_const ‖f‖) measurableSet_Ioi ?_
      intro t _
      rw [resolventIntegrand, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (apply_norm_le T _ f) (Real.exp_pos _).le
    _ = lam⁻¹ * ‖f‖ := by
      rw [integral_mul_const, integral_exp_neg lam hL]

private theorem resolvent_norm_le [CompleteSpace X] (T : ContractionSemigroup X) {lam : ℝ}
    (hL : 0 < lam) :
    ‖resolvent T hL‖ ≤ lam⁻¹ := by
  exact (resolventLinearMap T hL).mkContinuous_norm_le (C := lam⁻¹)
    (inv_nonneg.mpr hL.le) (resolvent_apply_norm_le T hL)

end BGW.Probability.Feller.TrotterKatoConvergence
