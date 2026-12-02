/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.Feller.Basic
import all BGW.Probability.Feller.SemigroupConvergenceAuxYosida

/-!
# Private operator-exponential semigroups for uniformization

A contraction on a Banach space of continuous functions vanishing at infinity gives the bounded
jump generator `rate • (L - I)`. Its operator exponential is a contraction semigroup whose
everywhere-defined right generator is that bounded operator.
-/

open Filter Topology
open scoped NNReal ZeroAtInfty

namespace BGW.Probability.Feller.UniformizationAux

open BGW.Probability.Feller.TrotterKatoConvergence

variable {E : Type*} [MetricSpace E]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private noncomputable def jumpGenerator (L : X →L[ℝ] X) (rate : ℝ≥0) : X →L[ℝ] X :=
  (rate : ℝ) • (L - ContinuousLinearMap.id ℝ _)

private noncomputable def jumpExp (L : X →L[ℝ] X) (rate : ℝ≥0) (t : ℝ) : X →L[ℝ] X :=
  boundedExp (jumpGenerator L rate) t

private theorem jumpExp_factor (L : X →L[ℝ] X) (rate : ℝ≥0) (t : ℝ) :
    jumpExp L rate t = Real.exp (-(rate : ℝ) * t) •
      NormedSpace.exp (((rate : ℝ) * t) • L) := by
  let +nondep : NormedAlgebra ℚ (X →L[ℝ] X) := .restrictScalars ℚ ℝ _
  rw [jumpExp, boundedExp, show t • jumpGenerator L rate =
    (-(rate : ℝ) * t) • (1 : X →L[ℝ] X) + ((rate : ℝ) * t) • L by
    simp only [jumpGenerator]
    module]
  rw [NormedSpace.exp_add_of_commute]
  · rw [show (-(rate : ℝ) * t) • (1 : X →L[ℝ] X) =
      algebraMap ℝ (X →L[ℝ] X) (-(rate : ℝ) * t) by
      simp [Algebra.algebraMap_eq_smul_one], ← NormedSpace.algebraMap_exp_comm,
      Real.exp_eq_exp_ℝ]
    rfl
  · exact ((Commute.one_left L).smul_left (-(rate : ℝ) * t)).smul_right ((rate : ℝ) * t)

private theorem hasSum_jumpExp_apply {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (L : X →L[ℝ] X) (rate : ℝ≥0) (t : ℝ)
    (f : X) :
    HasSum (fun n : ℕ =>
      (Real.exp (-(rate : ℝ) * t) * ((rate : ℝ) * t) ^ n / (n.factorial : ℝ)) •
        (L ^ n) f) (jumpExp L rate t f) := by
  let +nondep : NormedAlgebra ℚ (X →L[ℝ] X) := .restrictScalars ℚ ℝ _
  have h : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹ •
      (((rate : ℝ) * t) • L) ^ n)) (NormedSpace.exp (((rate : ℝ) * t) • L)) := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    exact (NormedSpace.expSeries_summable' (𝕂 := ℝ) (((rate : ℝ) * t) • L)).hasSum
  have hf := h.map ((ContinuousLinearMap.apply ℝ X) f)
    (ContinuousLinearMap.continuous _)
  have he := hf.const_smul (Real.exp (-(rate : ℝ) * t))
  rw [jumpExp_factor]
  simpa [Function.comp_def, div_eq_mul_inv, smul_pow, smul_smul, mul_comm, mul_left_comm,
    mul_assoc] using he

private theorem jumpExp_norm_le (L : X →L[ℝ] X) (hL : ‖L‖ ≤ 1)
    (rate : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) : ‖jumpExp L rate t‖ ≤ 1 := by
  rw [jumpExp_factor, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hr : ‖((rate : ℝ) * t) • L‖ ≤ (rate : ℝ) * t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (rate : ℝ) * t)]
    exact mul_le_of_le_one_right (by positivity) hL
  calc
    Real.exp (-(rate : ℝ) * t) * ‖NormedSpace.exp (((rate : ℝ) * t) • L)‖ ≤
        Real.exp (-(rate : ℝ) * t) * Real.exp ‖((rate : ℝ) * t) • L‖ := by
      gcongr
      exact norm_exp_le_real_exp_norm ContinuousLinearMap.norm_id_le _
    _ ≤ Real.exp (-(rate : ℝ) * t) * Real.exp ((rate : ℝ) * t) := by gcongr
    _ = 1 := by rw [← Real.exp_add]; simp

private theorem jumpExp_add (L : X →L[ℝ] X) (rate : ℝ≥0)
    (s t : ℝ≥0) (f : X) :
    jumpExp L rate (s + t) f = jumpExp L rate t (jumpExp L rate s f) := by
  let +nondep : NormedAlgebra ℚ (X →L[ℝ] X) := .restrictScalars ℚ ℝ _
  rw [jumpExp, jumpExp, jumpExp, boundedExp, boundedExp, boundedExp]
  rw [show ((s : ℝ) + (t : ℝ)) • jumpGenerator L rate =
    (t : ℝ) • jumpGenerator L rate + (s : ℝ) • jumpGenerator L rate by module]
  rw [NormedSpace.exp_add_of_commute]
  · rfl
  · exact (Commute.refl (jumpGenerator L rate)).smul_left (t : ℝ) |>.smul_right (s : ℝ)

private noncomputable def expSemigroup (L : C₀(E, ℝ) →L[ℝ] C₀(E, ℝ))
    (hL : ‖L‖ ≤ 1) (rate : ℝ≥0) : C0FellerSemigroup E where
  op t := jumpExp L rate t
  op_zero := by
    ext f x
    simp [jumpExp, boundedExp_zero]
  op_add := jumpExp_add L rate
  contractive t := jumpExp_norm_le L hL rate t.2
  stronglyContinuous f := (continuous_boundedExp_apply (jumpGenerator L rate) f).comp
    continuous_subtype_val

private theorem expSemigroup_generator (L : C₀(E, ℝ) →L[ℝ] C₀(E, ℝ))
    (hL : ‖L‖ ≤ 1) (rate : ℝ≥0) :
    IsGeneratorOn (expSemigroup L hL rate) (jumpGenerator L rate) ⊤ := by
  constructor
  intro f hf
  have hd := (hasDerivAt_boundedExp_apply (jumpGenerator L rate) f 0).hasDerivWithinAt
    (s := Set.Ioi 0)
  rw [hasDerivWithinAt_iff_tendsto_slope'
    (show 0 ∉ Set.Ioi (0 : ℝ) from lt_irrefl 0), slope_fun_def] at hd
  rw [boundedExp_zero, ContinuousLinearMap.id_apply] at hd
  apply hd.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  change 0 < h at hh
  simp [expSemigroup, jumpExp, Real.toNNReal_of_nonneg hh.le, boundedExp_zero]

end BGW.Probability.Feller.UniformizationAux
