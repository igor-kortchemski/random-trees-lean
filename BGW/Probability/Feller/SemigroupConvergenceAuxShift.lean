/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.Feller.SemigroupConvergenceAuxResolvent

/-!
# Private shifted Laplace integrals for Trotter--Kato convergence
-/

open Filter MeasureTheory Set Topology
open scoped NNReal ZeroAtInfty

namespace BGW.Probability.Feller.TrotterKatoConvergence

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private noncomputable def shiftedResolventIntegrand (T : ContractionSemigroup X) (lam : ℝ)
    (f : X) (h : ℝ≥0) (t : ℝ) : X :=
  Real.exp (-lam * t) • T.op (t.toNNReal + h) f

omit [CompleteSpace X] in
private theorem shiftedResolventIntegrand_eq (T : ContractionSemigroup X) (lam : ℝ)
    (f : X) (h : ℝ≥0) (t : ℝ) :
    shiftedResolventIntegrand T lam f h t = T.op h (resolventIntegrand T lam f t) := by
  rw [shiftedResolventIntegrand, resolventIntegrand, ContinuousLinearMap.map_smul]
  congr 1
  exact T.op_add t.toNNReal h f

omit [CompleteSpace X] in
private theorem integrable_shiftedResolventIntegrand (T : ContractionSemigroup X) {lam : ℝ}
    (hL : 0 < lam) (f : X) (h : ℝ≥0) :
    IntegrableOn (shiftedResolventIntegrand T lam f h) (Ioi 0) := by
  apply Integrable.congr
    ((T.op h).integrable_comp (integrable_resolventIntegrand T hL f))
  filter_upwards with t
  exact (shiftedResolventIntegrand_eq T lam f h t).symm

omit [CompleteSpace X] in
private theorem shiftedResolventIntegrand_eq_weighted (T : ContractionSemigroup X) (lam : ℝ)
    (f : X) (h : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    shiftedResolventIntegrand T lam f h t =
      Real.exp (lam * (h : ℝ)) • resolventIntegrand T lam f (t + (h : ℝ)) := by
  rw [shiftedResolventIntegrand, resolventIntegrand, smul_smul]
  congr 1
  · rw [← Real.exp_add]
    congr 1
    ring
  · rw [show t.toNNReal + h = (t + (h : ℝ)).toNNReal from by
      apply NNReal.eq
      simp [Real.toNNReal_add, ht]]
    rfl

private theorem op_resolvent_eq_tail (T : ContractionSemigroup X) {lam : ℝ} (hL : 0 < lam)
    (f : X) (h : ℝ≥0) :
    T.op h (resolvent T hL f) = Real.exp (lam * (h : ℝ)) •
      ∫ t in Ioi (h : ℝ), resolventIntegrand T lam f t := by
  have hiTail : IntegrableOn (resolventIntegrand T lam f) (Ioi (h : ℝ)) :=
    (integrable_resolventIntegrand T hL f).mono_set (Ioi_subset_Ioi h.coe_nonneg)
  have hiLeft := integrable_shiftedResolventIntegrand T hL f h
  have hleft := intervalIntegral_tendsto_integral_Ioi 0 hiLeft tendsto_id
  have hright := intervalIntegral_tendsto_integral_Ioi (h : ℝ) hiTail
    (tendsto_atTop_add_const_right atTop (h : ℝ) tendsto_id)
  have heq (a : ℝ) (ha : 0 ≤ a) :
      (∫ t in (0 : ℝ)..a, shiftedResolventIntegrand T lam f h t) =
        Real.exp (lam * (h : ℝ)) • ∫ t in (h : ℝ)..(a + (h : ℝ)),
          resolventIntegrand T lam f t := by
    calc
      _ = ∫ t in (0 : ℝ)..a, Real.exp (lam * (h : ℝ)) •
          resolventIntegrand T lam f (t + (h : ℝ)) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le ha] at ht
        exact shiftedResolventIntegrand_eq_weighted T lam f h ht.1
      _ = _ := by
        rw [intervalIntegral.integral_smul,
          intervalIntegral.integral_comp_add_right (f := resolventIntegrand T lam f)
            (a := 0) (b := a) (h : ℝ), zero_add]
  have hleft' : Tendsto (fun a : ℝ => ∫ t in (0 : ℝ)..a,
      shiftedResolventIntegrand T lam f h t) atTop
      (𝓝 (T.op h (resolvent T hL f))) := by
    have heq : (∫ t in Ioi 0, shiftedResolventIntegrand T lam f h t) =
        T.op h (resolvent T hL f) := by
      calc
        _ = ∫ t in Ioi 0, T.op h (resolventIntegrand T lam f t) := by
          apply integral_congr_ae
          filter_upwards with t
          exact shiftedResolventIntegrand_eq T lam f h t
        _ = _ := (T.op h).integral_comp_comm (integrable_resolventIntegrand T hL f)
    exact heq ▸ hleft
  have hright' : Tendsto (fun a : ℝ => Real.exp (lam * (h : ℝ)) •
      ∫ t in (h : ℝ)..(a + (h : ℝ)), resolventIntegrand T lam f t) atTop
      (𝓝 (Real.exp (lam * (h : ℝ)) •
        ∫ t in Ioi (h : ℝ), resolventIntegrand T lam f t)) := hright.const_smul _
  apply tendsto_nhds_unique hleft'
  apply hright'.congr'
  filter_upwards [Ioi_mem_atTop 0] with a ha
  exact (heq a ha.le).symm

private theorem tail_eq_resolvent_sub_interval (T : ContractionSemigroup X) {lam : ℝ}
    (hL : 0 < lam) (f : X) {h : ℝ} (hh : 0 ≤ h) :
    (∫ t in Ioi h, resolventIntegrand T lam f t) = resolvent T hL f -
      ∫ t in (0 : ℝ)..h, resolventIntegrand T lam f t := by
  rw [resolvent_apply]
  have hsum := intervalIntegral.integral_interval_add_Ioi
    (integrable_resolventIntegrand T hL f)
    ((integrable_resolventIntegrand T hL f).mono_set (Ioi_subset_Ioi hh))
  rw [add_comm] at hsum
  exact eq_sub_of_add_eq hsum

private theorem op_resolvent (T : ContractionSemigroup X) {lam : ℝ} (hL : 0 < lam)
    (f : X) {h : ℝ≥0} :
    T.op h (resolvent T hL f) = Real.exp (lam * (h : ℝ)) •
      (resolvent T hL f - ∫ t in (0 : ℝ)..(h : ℝ), resolventIntegrand T lam f t) := by
  rw [op_resolvent_eq_tail, tail_eq_resolvent_sub_interval T hL f h.coe_nonneg]

end BGW.Probability.Feller.TrotterKatoConvergence
