/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.Levy.FellerCoreAuxSemigroup
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! # Smooth convolution on the space of functions vanishing at infinity -/

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff Convolution ENNReal NNReal Topology ZeroAtInfty

namespace BGW.Probability.Levy.LevyFellerConstruction

open BGW.Probability.Feller

private noncomputable def mollifierLaw (k : ContDiffBump (0 : ℝ)) : ProbabilityMeasure ℝ := by
  let ρ : Measure ℝ := volume.withDensity (fun y => ENNReal.ofReal (k.normed volume y))
  refine ⟨ρ, ⟨?_⟩⟩
  unfold ρ
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal k.integrable_normed
      (ae_of_all _ k.nonneg_normed), k.integral_normed, ENNReal.ofReal_one]

private noncomputable def mollify (k : ContDiffBump (0 : ℝ)) :
    C₀(ℝ, ℝ) →L[ℝ] C₀(ℝ, ℝ) :=
  smearCLM (mollifierLaw k : Measure ℝ)

local notation "mult" => ContinuousLinearMap.lsmul ℝ ℝ

private theorem mollify_apply (k : ContDiffBump (0 : ℝ)) (f : C₀(ℝ, ℝ)) (x : ℝ) :
    mollify k f x = ((k.normed volume) ⋆[mult, volume] (f : ℝ → ℝ)) x := by
  rw [mollify, smearCLM_apply]
  change (∫ y, f (x + y) ∂volume.withDensity (fun y => ENNReal.ofReal (k.normed volume y))) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    k.continuous_normed.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  calc
    _ = ∫ y, (ENNReal.ofReal (k.normed volume (-y))).toReal • f (x + -y) :=
      (integral_neg_eq_self (f := fun y => (ENNReal.ofReal (k.normed volume y)).toReal •
        f (x + y)) volume).symm
    _ = _ := by
      rw [convolution_def]
      apply integral_congr_ae
      filter_upwards [] with y
      rw [ENNReal.toReal_ofReal (k.nonneg_normed (-y)), k.normed_neg, sub_eq_add_neg]
      rfl

private theorem mollify_coe (k : ContDiffBump (0 : ℝ)) (f : C₀(ℝ, ℝ)) :
    (mollify k f : ℝ → ℝ) = ((k.normed volume) ⋆[mult, volume] (f : ℝ → ℝ)) :=
  funext (mollify_apply k f)

private theorem mollify_smooth (k : ContDiffBump (0 : ℝ)) (f : C₀(ℝ, ℝ)) :
    ContDiff ℝ ∞ (mollify k f : ℝ → ℝ) := by
  rw [mollify_coe]
  exact k.hasCompactSupport_normed.contDiff_convolution_left mult k.contDiff_normed
    f.continuous.locallyIntegrable

private theorem mollify_compact (k : ContDiffBump (0 : ℝ)) {f : C₀(ℝ, ℝ)}
    (hf : HasCompactSupport f) : HasCompactSupport (mollify k f) := by
  rw [mollify_coe]
  exact k.hasCompactSupport_normed.convolution mult hf

private theorem deriv_mollify (k : ContDiffBump (0 : ℝ)) (f : C₀(ℝ, ℝ)) :
    deriv (mollify k f : ℝ → ℝ) = (deriv (k.normed volume) ⋆[mult, volume] (f : ℝ → ℝ)) := by
  funext x
  rw [mollify_coe]
  exact (k.hasCompactSupport_normed.hasDerivAt_convolution_left mult
    k.contDiff_normed f.continuous.locallyIntegrable x).deriv

private theorem secondDeriv_mollify (k : ContDiffBump (0 : ℝ)) (f : C₀(ℝ, ℝ)) :
    deriv (deriv (mollify k f : ℝ → ℝ)) =
      (deriv (deriv (k.normed volume)) ⋆[mult, volume] (f : ℝ → ℝ)) := by
  rw [deriv_mollify]
  funext x
  have h : ContDiff ℝ 1 (deriv (k.normed volume)) :=
    (contDiff_succ_iff_deriv.mp (k.contDiff_normed (n := 2))).2.2
  exact (k.hasCompactSupport_normed.deriv.hasDerivAt_convolution_left mult
    h f.continuous.locallyIntegrable x).deriv

private theorem convolution_norm_le {a : ℝ → ℝ} (ha : Integrable a) (f : C₀(ℝ, ℝ))
    (x : ℝ) :
    ‖(a ⋆[mult, volume] (f : ℝ → ℝ)) x‖ ≤ (∫ y, ‖a y‖) * ‖f‖ := by
  rw [convolution_def, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (ha.norm.mul_const _) (ae_of_all _ fun y => ?_)
  change ‖a y * f (x - y)‖ ≤ ‖a y‖ * ‖f‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (f.toBCF.norm_coe_le_norm _) (norm_nonneg _)

private theorem mollify_approx (f g : C₀(ℝ, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ContDiffBump (0 : ℝ), dist (mollify k f) f < ε ∧ dist (mollify k g) g < ε := by
  obtain ⟨δf, hδf, hf⟩ := Metric.uniformContinuous_iff.mp
    (ZeroAtInftyContinuousMap.uniformContinuous f) (ε / 2) (by positivity)
  obtain ⟨δg, hδg, hg⟩ := Metric.uniformContinuous_iff.mp
    (ZeroAtInftyContinuousMap.uniformContinuous g) (ε / 2) (by positivity)
  let δ := min δf δg
  have hδ : 0 < δ := lt_min hδf hδg
  let k : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, by positivity, by linarith⟩
  have bound (v : C₀(ℝ, ℝ)) (hv : ∀ ⦃x y : ℝ⦄, dist x y < δ →
      dist (v x) (v y) < ε / 2) : dist (mollify k v) v < ε := by
    apply lt_of_le_of_lt _ (by linarith : ε / 2 < ε)
    rw [dist_eq_norm, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    apply (BoundedContinuousFunction.norm_le (by positivity)).2
    intro x
    change ‖mollify k v x - v x‖ ≤ ε / 2
    rw [← dist_eq_norm, mollify_apply]
    refine dist_convolution_le (by positivity) ?_ k.nonneg_normed k.integral_normed
      v.continuous.aestronglyMeasurable fun y hy => (hv hy).le
    rw [k.support_normed_eq]
  refine ⟨k, ?_, ?_⟩
  · exact bound f fun {_ _} h => hf (h.trans_le (min_le_left _ _))
  · exact bound g fun {_ _} h => hg (h.trans_le (min_le_right _ _))

private theorem mollify_comm (k : ContDiffBump (0 : ℝ)) (S : C0FellerSemigroup ℝ)
    (ν : ℝ≥0 → ProbabilityMeasure ℝ)
    (hop : ∀ t f x, S.op t f x = ∫ y, f (x + y) ∂(ν t : Measure ℝ))
    (t : ℝ≥0) (f : C₀(ℝ, ℝ)) :
    S.op t (mollify k f) = mollify k (S.op t f) := by
  have heq (g : C₀(ℝ, ℝ)) : S.op t g = smearCLM (ν t : Measure ℝ) g := by
    ext x
    rw [hop, smearCLM_apply]
  simp only [mollify, heq]
  ext x
  rw [← smearCLM_conv, ← smearCLM_conv, smearCLM_apply, smearCLM_apply, Measure.conv_comm]

end BGW.Probability.Levy.LevyFellerConstruction
