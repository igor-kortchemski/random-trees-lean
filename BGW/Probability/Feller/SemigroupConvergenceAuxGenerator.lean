/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.Feller.SemigroupConvergenceAuxShift

/-!
# Private generator-domain density for Trotter--Kato convergence
-/

open Filter MeasureTheory Set Topology
open scoped NNReal ZeroAtInfty

namespace BGW.Probability.Feller.TrotterKatoConvergence

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace X] in
private theorem hasGenerator_of_hasDerivWithinAt {T : ContractionSemigroup X} {f g : X}
    (h : HasDerivWithinAt (orbitReal T f) g (Ioi 0) 0) : HasGenerator T f g := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (show 0 ∉ Ioi (0 : ℝ) from lt_irrefl 0)] at h
  rw [slope_fun_def] at h
  simpa [HasGenerator, orbitReal, op_zero_apply] using h

private theorem hasDerivAt_interval_resolvent (T : ContractionSemigroup X) (lam : ℝ) (f : X) :
    HasDerivAt (fun h : ℝ => ∫ t in (0 : ℝ)..h, resolventIntegrand T lam f t) f 0 := by
  have hc := continuous_resolventIntegrand T lam f
  have hi := intervalIntegral.integral_hasDerivAt_right (a := 0) (b := 0)
    (hc.intervalIntegrable 0 0) hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  simpa [resolventIntegrand, orbitReal, op_zero_apply] using hi

private theorem hasGenerator_resolvent (T : ContractionSemigroup X) {lam : ℝ}
    (hL : 0 < lam) (f : X) : HasGenerator T (resolvent T hL f)
      (lam • resolvent T hL f - f) := by
  apply hasGenerator_of_hasDerivWithinAt
  have he : HasDerivAt (fun h : ℝ => Real.exp (lam * h)) lam 0 := by
    convert ((hasDerivAt_id (0 : ℝ)).const_mul lam).exp using 1 <;> simp
  have hi := hasDerivAt_interval_resolvent T lam f
  have hd := he.smul (hasDerivAt_const (0 : ℝ) (resolvent T hL f) |>.sub hi)
  have hd' : HasDerivWithinAt (fun h : ℝ => Real.exp (lam * h) •
      (resolvent T hL f - ∫ t in (0 : ℝ)..h, resolventIntegrand T lam f t))
      (lam • resolvent T hL f - f) (Ioi 0) 0 := by
    convert hd.hasDerivWithinAt using 1
    simp [resolvent_apply]
    abel
  apply hd'.congr_of_eventuallyEq
  · filter_upwards [self_mem_nhdsWithin] with h hh
    rw [orbitReal, op_resolvent T hL f (h := h.toNNReal)]
    simp [Real.toNNReal_of_nonneg hh.le]
  · simp [orbitReal, op_zero_apply]

omit [CompleteSpace X] in
private theorem hasGenerator_smul (T : ContractionSemigroup X) {f g : X}
    (h : HasGenerator T f g) (c : ℝ) : HasGenerator T (c • f) (c • g) := by
  simpa only [HasGenerator, map_smul, smul_sub, smul_smul, mul_comm] using h.const_smul c

omit [CompleteSpace X] in
private theorem hasGenerator_op (T : ContractionSemigroup X) {f g : X}
    (h : HasGenerator T f g) (t : ℝ≥0) : HasGenerator T (T.op t f) (T.op t g) := by
  have ht := (T.op t).continuous.continuousAt.tendsto.comp h
  unfold HasGenerator at h ht ⊢
  convert ht using 1
  ext s
  simp only [Function.comp_def, map_smul, map_sub]
  rw [← T.op_add t s.toNNReal, ← T.op_add s.toNNReal t, add_comm]

private theorem resolvent_commutes_op (T : ContractionSemigroup X) {lam : ℝ}
    (hL : 0 < lam) (f : X) (t : ℝ≥0) :
    resolvent T hL (T.op t f) = T.op t (resolvent T hL f) := by
  rw [resolvent_apply, resolvent_apply,
    ← (T.op t).integral_comp_comm (integrable_resolventIntegrand T hL f)]
  apply integral_congr_ae
  filter_upwards with s
  rw [resolventIntegrand, resolventIntegrand, map_smul]
  change Real.exp (-lam * s) • (T.op s.toNNReal) ((T.op t) f) =
    Real.exp (-lam * s) • (T.op t) ((T.op s.toNNReal) f)
  rw [← T.op_add t s.toNNReal, ← T.op_add s.toNNReal t, add_comm]

private theorem resolvent_generator_commute (T : ContractionSemigroup X) {lam : ℝ}
    (hL : 0 < lam) {f g : X} (h : HasGenerator T f g) :
    resolvent T hL g = lam • resolvent T hL f - f := by
  have hr := hasGenerator_resolvent T hL f
  have hRg := (resolvent T hL).continuous.continuousAt.tendsto.comp h
  have hg : HasGenerator T (resolvent T hL f) (resolvent T hL g) := by
    unfold HasGenerator
    convert hRg using 1
    ext s
    simp only [Function.comp_def, map_smul, map_sub]
    rw [resolvent_commutes_op T hL f s.toNNReal]
  exact tendsto_nhds_unique hg hr

private theorem resolvent_smul_eq_integral (T : ContractionSemigroup X) {lam : ℝ}
    (hL : 0 < lam) (f : X) :
    lam • resolvent T hL f = ∫ s in Ioi 0, Real.exp (-s) •
      orbitReal T f (s / lam) := by
  let g : ℝ → X := fun s => Real.exp (-s) • orbitReal T f (s / lam)
  have hg : ∀ t, g (lam * t) = resolventIntegrand T lam f t := by
    intro t
    simp only [g, resolventIntegrand, orbitReal, neg_mul]
    rw [mul_div_cancel_left₀ t hL.ne']
  have hi := integral_comp_mul_left_Ioi' g 0 hL
  simp_rw [hg, mul_zero] at hi
  rw [← hi, resolvent_apply]

private theorem resolvent_smul_sub_eq_integral (T : ContractionSemigroup X) {lam : ℝ}
    (hL : 0 < lam) (f : X) :
    lam • resolvent T hL f - f = ∫ s in Ioi 0, Real.exp (-s) •
      (orbitReal T f (s / lam) - f) := by
  have hf : (∫ s in Ioi 0, Real.exp (-s) • f) = f := by
    calc
      _ = (∫ s in Ioi 0, Real.exp (-s)) • f :=
        integral_smul_const (fun s : ℝ => Real.exp (-s)) f
      _ = (1 : ℝ) • f := by
        rw [show (∫ s in Ioi 0, Real.exp (-s)) = 1 by
          simpa only [neg_mul, one_mul, inv_one] using integral_exp_neg 1 zero_lt_one]
      _ = f := one_smul ℝ f
  have hscaled : IntegrableOn (fun s => Real.exp (-s) • orbitReal T f (s / lam))
      (Ioi 0) := by
    refine ((exp_neg_integrableOn_Ioi 0 zero_lt_one).mul_const ‖f‖).mono'
      (((Real.continuous_exp.comp continuous_neg).smul
        ((continuous_orbitReal T f).comp
          (continuous_id.div_const _))).aestronglyMeasurable.restrict) ?_
    filter_upwards with s
    simp only [neg_mul, one_mul]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (apply_norm_le T _ f) (Real.exp_pos _).le
  have hconst : IntegrableOn (fun s => Real.exp (-s) • f) (Ioi 0) := by
    change Integrable (fun s : ℝ => Real.exp (-s) • f) (volume.restrict (Ioi 0))
    simpa using (exp_neg_integrableOn_Ioi 0 zero_lt_one).smul_const f
  calc
    lam • resolvent T hL f - f = (∫ s in Ioi 0, Real.exp (-s) •
        orbitReal T f (s / lam)) - f := by rw [resolvent_smul_eq_integral T hL f]
    _ = (∫ s in Ioi 0, Real.exp (-s) • orbitReal T f (s / lam)) -
        (∫ s in Ioi 0, Real.exp (-s) • f) := congrArg (fun x =>
          (∫ s in Ioi 0, Real.exp (-s) • orbitReal T f (s / lam)) - x) hf.symm
    _ = ∫ s in Ioi 0, Real.exp (-s) • (orbitReal T f (s / lam) - f) := by
      rw [← integral_sub hscaled hconst]
      apply integral_congr_ae
      filter_upwards with s
      rw [smul_sub]


private theorem resolvent_tendsto_smul (T : ContractionSemigroup X) (f : X) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) •
      resolvent T (show 0 < (n : ℝ) + 1 by positivity) f) atTop (𝓝 f) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have heq (n : ℕ) := resolvent_smul_sub_eq_integral T
    (show 0 < (n : ℝ) + 1 by positivity) f
  simp_rw [heq]
  have hmeas (n : ℕ) : AEStronglyMeasurable (fun s : ℝ => Real.exp (-s) •
      (orbitReal T f (s / ((n : ℝ) + 1)) - f)) (volume.restrict (Ioi 0)) := by
    exact ((Real.continuous_exp.comp continuous_neg).smul
      (((continuous_orbitReal T f).comp (continuous_id.div_const ((n : ℝ) + 1))).sub
        continuous_const)).aestronglyMeasurable
  have hboundInt : Integrable (fun s : ℝ => Real.exp (-s) * (2 * ‖f‖))
      (volume.restrict (Ioi 0)) := by
    simpa using (exp_neg_integrableOn_Ioi 0 zero_lt_one).mul_const (2 * ‖f‖)
  have hbound (n : ℕ) : ∀ᵐ s : ℝ ∂volume.restrict (Ioi 0),
      ‖Real.exp (-s) • (orbitReal T f (s / ((n : ℝ) + 1)) - f)‖ ≤
        Real.exp (-s) * (2 * ‖f‖) := by
    filter_upwards with s
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc
      Real.exp (-s) * ‖orbitReal T f (s / ((n : ℝ) + 1)) - f‖ ≤
          Real.exp (-s) * (‖f‖ + ‖f‖) :=
        mul_le_mul_of_nonneg_left
          ((norm_sub_le _ _).trans (add_le_add (apply_norm_le T _ f) le_rfl))
          (Real.exp_pos _).le
      _ = Real.exp (-s) * (2 * ‖f‖) := by ring
  have hlim : ∀ᵐ s : ℝ ∂volume.restrict (Ioi 0),
      Tendsto (fun n : ℕ => Real.exp (-s) •
        (orbitReal T f (s / ((n : ℝ) + 1)) - f)) atTop (𝓝 0) := by
    filter_upwards with s
    have hn : Tendsto (fun n : ℕ => s / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := s) (f := atTop (α := ℕ))).div_atTop
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    have ht : Tendsto (fun n : ℕ => orbitReal T f (s / ((n : ℝ) + 1))) atTop (𝓝 f) := by
      have hn' : Tendsto (fun n : ℕ => (s / ((n : ℝ) + 1)).toNNReal) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.toNNReal_zero] using
          (continuous_real_toNNReal.tendsto 0).comp hn
      have ht := ((T.stronglyContinuous f).tendsto 0).comp hn'
      simpa only [Function.comp_def, orbitReal, op_zero_apply] using ht
    simpa using ht.sub_const f |>.const_smul (Real.exp (-s))
  have hd := tendsto_integral_of_dominated_convergence
    (fun s : ℝ => Real.exp (-s) * (2 * ‖f‖)) hmeas hboundInt hbound hlim
  simpa using hd.norm

end BGW.Probability.Feller.TrotterKatoConvergence
