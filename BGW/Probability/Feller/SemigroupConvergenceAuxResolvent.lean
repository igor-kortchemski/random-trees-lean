/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.Feller.SemigroupConvergenceAuxDeriv

/-!
# Private resolvent identities for Trotter--Kato convergence
-/

open Filter MeasureTheory Set Topology
open scoped NNReal ZeroAtInfty

namespace BGW.Probability.Feller.TrotterKatoConvergence

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private noncomputable def weightedOrbit (T : ContractionSemigroup X) (lam : ℝ) (f : X)
    (t : ℝ) : X :=
  Real.exp (-lam * t) • orbitReal T f t

private noncomputable def weightedOrbitDeriv (T : ContractionSemigroup X) (lam : ℝ) (f g : X)
    (t : ℝ) : X :=
  resolventIntegrand T lam g t - lam • resolventIntegrand T lam f t

omit [CompleteSpace X] in
private theorem hasDerivWithinAt_weightedOrbit {T : ContractionSemigroup X} {f g : X}
    (h : HasGenerator T f g) (lam : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (weightedOrbit T lam f) (weightedOrbitDeriv T lam f g t) (Ioi t) t := by
  have he : HasDerivWithinAt (fun s : ℝ => Real.exp (-lam * s))
      (-lam * Real.exp (-lam * t)) (Ioi t) t := by
    simpa [mul_comm] using (((hasDerivAt_id t).const_mul (-lam)).exp.hasDerivWithinAt)
  change HasDerivWithinAt (fun s => Real.exp (-lam * s) • orbitReal T f s)
    (resolventIntegrand T lam g t - lam • resolventIntegrand T lam f t) (Ioi t) t
  refine (he.smul (hasDerivWithinAt_orbitReal h ht)).congr_deriv ?_
  simp only [resolventIntegrand, orbitReal]
  module

omit [CompleteSpace X] in
private theorem continuous_weightedOrbitDeriv (T : ContractionSemigroup X) (lam : ℝ) (f g : X) :
    Continuous (weightedOrbitDeriv T lam f g) := by
  exact (continuous_resolventIntegrand T lam g).sub
    (continuous_const.smul (continuous_resolventIntegrand T lam f))

omit [CompleteSpace X] in
private theorem integrable_weightedOrbitDeriv (T : ContractionSemigroup X) {lam : ℝ}
    (hL : 0 < lam) (f g : X) : IntegrableOn (weightedOrbitDeriv T lam f g) (Ioi 0) := by
  exact (integrable_resolventIntegrand T hL g).sub
    ((integrable_resolventIntegrand T hL f).smul lam)

omit [CompleteSpace X] in
private theorem weightedOrbit_tendsto_zero (T : ContractionSemigroup X) {lam : ℝ}
    (hL : 0 < lam) (f : X) : Tendsto (weightedOrbit T lam f) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have he : Tendsto (fun t : ℝ => Real.exp (-lam * t)) atTop (𝓝 0) := by
    exact Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_iff_pos.mpr hL))
  have he0 : Tendsto (fun t : ℝ => Real.exp (-lam * t) * ‖f‖) atTop (𝓝 0) := by
    simpa using he.mul_const ‖f‖
  refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) he0
  rw [weightedOrbit, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (apply_norm_le T _ f) (Real.exp_pos _).le

private theorem integral_weightedOrbitDeriv (T : ContractionSemigroup X) {lam : ℝ}
    (hL : 0 < lam) {f g : X} (h : HasGenerator T f g) :
    ∫ t in Ioi 0, weightedOrbitDeriv T lam f g t = -f := by
  have hFTC (a : ℝ) (ha : 0 ≤ a) :
      ∫ t in (0 : ℝ)..a, weightedOrbitDeriv T lam f g t = weightedOrbit T lam f a - f := by
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
        (continuous_orbitReal T f)).continuousOn]
    · congr 1
      simp [orbitReal, op_zero_apply]
    · intro t ht
      simp only [min_eq_left ha, max_eq_right ha] at ht
      exact hasDerivWithinAt_weightedOrbit h lam ht.1.le
    · exact (continuous_weightedOrbitDeriv T lam f g).intervalIntegrable 0 a
  have hi := intervalIntegral_tendsto_integral_Ioi 0
    (integrable_weightedOrbitDeriv T hL f g) tendsto_id
  have hf : Tendsto (fun a : ℝ => ∫ t in (0 : ℝ)..a, weightedOrbitDeriv T lam f g t)
      atTop (𝓝 (-f)) := by
    have ht : Tendsto (fun a => weightedOrbit T lam f a - f) atTop (𝓝 (-f)) := by
      simpa using (weightedOrbit_tendsto_zero T hL f).sub_const f
    apply Tendsto.congr' _ ht
    filter_upwards [Ioi_mem_atTop 0] with a ha
    rw [hFTC a ha.le]
  exact tendsto_nhds_unique hi hf

/-- The Laplace resolvent inverts `lam - A` on the generator domain. -/
private theorem resolvent_generator (T : ContractionSemigroup X) {lam : ℝ} (hL : 0 < lam)
    {f g : X} (h : HasGenerator T f g) :
    lam • resolvent T hL f - resolvent T hL g = f := by
  have hi := integral_weightedOrbitDeriv T hL h
  simp only [weightedOrbitDeriv] at hi
  have hlam : IntegrableOn (fun t => lam • resolventIntegrand T lam f t) (Ioi 0) :=
    (integrable_resolventIntegrand T hL f).smul lam
  rw [integral_sub (integrable_resolventIntegrand T hL g) hlam, integral_smul] at hi
  rw [← resolvent_apply T hL g, ← resolvent_apply T hL f] at hi
  simpa [neg_sub] using congrArg Neg.neg hi

end BGW.Probability.Feller.TrotterKatoConvergence
