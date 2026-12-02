/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.Feller.SemigroupConvergenceAuxResolventConvergence

/-!
# Private Yosida exponentials for Trotter--Kato convergence
-/

open Filter MeasureTheory Set Topology
open scoped NNReal ZeroAtInfty

namespace BGW.Probability.Feller.TrotterKatoConvergence

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private theorem norm_exp_le_real_exp_norm {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    (hOne : ‖(1 : B)‖ ≤ 1) (b : B) :
    ‖NormedSpace.exp b‖ ≤ Real.exp ‖b‖ := by
  rw [NormedSpace.exp_eq_tsum ℝ, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  calc
    ‖∑' n : ℕ, ((Nat.factorial n)⁻¹ : ℝ) • b ^ n‖ ≤
        ∑' n : ℕ, ‖((Nat.factorial n)⁻¹ : ℝ) • b ^ n‖ :=
      norm_tsum_le_tsum_norm (NormedSpace.norm_expSeries_summable' b)
    _ ≤ ∑' n : ℕ, ((Nat.factorial n)⁻¹ : ℝ) • ‖b‖ ^ n := by
      exact (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) (𝔸 := B) b).tsum_le_tsum
        (fun n => by
          cases n with
          | zero => simpa using hOne
          | succ n =>
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤
              ((Nat.factorial (n + 1))⁻¹ : ℝ))]
            exact mul_le_mul_of_nonneg_left (norm_pow_le' b (Nat.succ_pos n)) (by positivity))
        (by simpa [div_eq_mul_inv, mul_comm] using Real.summable_pow_div_factorial ‖b‖)

private noncomputable def yosida (T : ContractionSemigroup X) {lam : ℝ} (hL : 0 < lam) :
    X →L[ℝ] X :=
  lam ^ 2 • resolvent T hL - lam • ContinuousLinearMap.id ℝ X

private theorem yosida_apply (T : ContractionSemigroup X) {lam : ℝ} (hL : 0 < lam) (f : X) :
    yosida T hL f = lam ^ 2 • resolvent T hL f - lam • f := rfl

private theorem yosida_apply_generator (T : ContractionSemigroup X) {lam : ℝ} (hL : 0 < lam)
    {f g : X} (h : HasGenerator T f g) : yosida T hL f = lam • resolvent T hL g := by
  rw [yosida_apply, resolvent_generator_commute T hL h]
  module

private noncomputable def yosidaExp (T : ContractionSemigroup X) {lam : ℝ} (hL : 0 < lam)
    (t : ℝ) : X →L[ℝ] X :=
  boundedExp (yosida T hL) t

private theorem yosidaExp_factor (T : ContractionSemigroup X) {lam : ℝ} (hL : 0 < lam)
    (t : ℝ) : yosidaExp T hL t = Real.exp (-lam * t) •
      NormedSpace.exp ((lam ^ 2 * t) • resolvent T hL) := by
  let +nondep : NormedAlgebra ℚ (X →L[ℝ] X) := .restrictScalars ℚ ℝ _
  rw [yosidaExp, boundedExp, show t • yosida T hL =
    (-lam * t) • (1 : X →L[ℝ] X) + (lam ^ 2 * t) • resolvent T hL by
      simp only [yosida]
      module]
  rw [NormedSpace.exp_add_of_commute]
  · rw [show (-lam * t) • (1 : X →L[ℝ] X) = algebraMap ℝ (X →L[ℝ] X) (-lam * t) by
      simp [Algebra.algebraMap_eq_smul_one], ← NormedSpace.algebraMap_exp_comm,
      Real.exp_eq_exp_ℝ]
    rfl
  · exact ((Commute.one_left (resolvent T hL)).smul_left (-lam * t)).smul_right (lam ^ 2 * t)

private theorem yosidaExp_norm_le (T : ContractionSemigroup X) {lam : ℝ} (hL : 0 < lam)
    {t : ℝ} (ht : 0 ≤ t) : ‖yosidaExp T hL t‖ ≤ 1 := by
  rw [yosidaExp_factor, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hr : ‖(lam ^ 2 * t) • resolvent T hL‖ ≤ lam * t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ lam ^ 2 * t)]
    calc
      (lam ^ 2 * t) * ‖resolvent T hL‖ ≤ (lam ^ 2 * t) * lam⁻¹ := by
        gcongr
        exact resolvent_norm_le T hL
      _ = lam * t := by field_simp [hL.ne']
  calc
    Real.exp (-lam * t) * ‖NormedSpace.exp ((lam ^ 2 * t) • resolvent T hL)‖ ≤
        Real.exp (-lam * t) * Real.exp ‖(lam ^ 2 * t) • resolvent T hL‖ := by
      gcongr
      exact norm_exp_le_real_exp_norm ContinuousLinearMap.norm_id_le _
    _ ≤ Real.exp (-lam * t) * Real.exp (lam * t) := by
      gcongr
    _ = 1 := by rw [← Real.exp_add]; simp

private theorem yosidaExp_apply_norm_le (T : ContractionSemigroup X) {lam : ℝ}
    (hL : 0 < lam) {t : ℝ} (ht : 0 ≤ t) (f : X) : ‖yosidaExp T hL t f‖ ≤ ‖f‖ := by
  exact ((yosidaExp T hL t).le_opNorm f).trans
    (by simpa using mul_le_mul_of_nonneg_right (yosidaExp_norm_le T hL ht) (norm_nonneg f))

private theorem yosidaExp_zero (T : ContractionSemigroup X) {lam : ℝ} (hL : 0 < lam) :
    yosidaExp T hL 0 = ContinuousLinearMap.id ℝ X := boundedExp_zero _

private theorem hasDerivAt_yosidaExp_apply (T : ContractionSemigroup X) {lam : ℝ}
    (hL : 0 < lam) (f : X) (t : ℝ) :
    HasDerivAt (fun s => yosidaExp T hL s f) (yosida T hL (yosidaExp T hL t f)) t :=
  hasDerivAt_boundedExp_apply _ _ _

end BGW.Probability.Feller.TrotterKatoConvergence
