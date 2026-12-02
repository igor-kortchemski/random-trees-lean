/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.Feller.SemigroupConvergenceAuxGenerator
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Private resolvent convergence for Trotter--Kato convergence
-/

open Filter MeasureTheory Set Topology
open scoped NNReal ZeroAtInfty

namespace BGW.Probability.Feller.TrotterKatoConvergence

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private def GeneratorCoreRange (A : X → X) (C : Submodule ℝ X) (lam : ℝ) : Set X :=
  {y | ∃ f, f ∈ C ∧ y = lam • f - A f}

private theorem generatorCoreRange_dense (T : ContractionSemigroup X) (A : X → X)
    (C : Submodule ℝ X)
    (hcore : ∀ f g, HasGenerator T f g → ∃ u : ℕ → X, (∀ k, u k ∈ C) ∧
      Tendsto u atTop (𝓝 f) ∧ Tendsto (fun k => A (u k)) atTop (𝓝 g))
    {lam : ℝ} (hL : 0 < lam) : Dense (GeneratorCoreRange A C lam) := by
  intro x
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hgen : HasGenerator T (resolvent T hL x) (lam • resolvent T hL x - x) :=
    hasGenerator_resolvent T hL x
  obtain ⟨u, huC, hu, hAu⟩ := hcore _ _ hgen
  have hz : Tendsto (fun k => lam • u k - A (u k)) atTop (𝓝 x) := by
    have h : Tendsto (fun k => lam • u k - A (u k)) atTop
        (𝓝 (lam • resolvent T hL x - (lam • resolvent T hL x - x))) :=
      ((tendsto_const_nhds (x := lam) (f := atTop (α := ℕ))).smul hu).sub hAu
    rw [show lam • resolvent T hL x - (lam • resolvent T hL x - x) = x by abel] at h
    exact h
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hz) ε hε
  refine ⟨lam • u K - A (u K), ⟨u K, huC K, rfl⟩, ?_⟩
  simpa only [dist_comm] using hK K le_rfl

private theorem resolvent_tendsto_coreRange (T : ℕ → ContractionSemigroup X)
    (Tlimit : ContractionSemigroup X) (A : ℕ → X → X) (Alimit : X → X)
    (C : Submodule ℝ X) (hC : ∀ n, ∀ f ∈ C, HasGenerator (T n) f (A n f))
    (hClimit : ∀ f ∈ C, HasGenerator Tlimit f (Alimit f))
    (hgen : ∀ f ∈ C, Tendsto (fun n => ‖A n f - Alimit f‖) atTop (𝓝 0))
    {lam : ℝ} (hL : 0 < lam) {y : X} (hy : y ∈ GeneratorCoreRange Alimit C lam) :
    Tendsto (fun n => resolvent (T n) hL y) atTop (𝓝 (resolvent Tlimit hL y)) := by
  obtain ⟨f, hfC, rfl⟩ := hy
  have heq (n : ℕ) :
      resolvent (T n) hL (lam • f - Alimit f) - resolvent Tlimit hL (lam • f - Alimit f) =
        resolvent (T n) hL (A n f - Alimit f) := by
    calc
      _ = (lam • resolvent (T n) hL f - resolvent (T n) hL (A n f)) -
          (lam • resolvent Tlimit hL f - resolvent Tlimit hL (Alimit f)) +
          resolvent (T n) hL (A n f - Alimit f) := by
        rw [map_sub, map_sub, map_smul, map_sub, map_smul]
        abel
      _ = _ := by
        rw [resolvent_generator (T n) hL (hC n f hfC),
          resolvent_generator Tlimit hL (hClimit f hfC)]
        simp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [heq]
  have hlim : Tendsto (fun n => lam⁻¹ * ‖A n f - Alimit f‖) atTop (𝓝 0) := by
    simpa using (hgen f hfC).const_mul lam⁻¹
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim
  exact resolvent_apply_norm_le (T n) hL (A n f - Alimit f)

private theorem resolvent_tendsto_of_graph_core (T : ℕ → ContractionSemigroup X)
    (Tlimit : ContractionSemigroup X) (A : ℕ → X → X) (Alimit : X → X)
    (C : Submodule ℝ X) (hC : ∀ n, ∀ f ∈ C, HasGenerator (T n) f (A n f))
    (hClimit : ∀ f ∈ C, HasGenerator Tlimit f (Alimit f))
    (hcore : ∀ f g, HasGenerator Tlimit f g → ∃ u : ℕ → X, (∀ k, u k ∈ C) ∧
      Tendsto u atTop (𝓝 f) ∧ Tendsto (fun k => Alimit (u k)) atTop (𝓝 g))
    (hgen : ∀ f ∈ C, Tendsto (fun n => ‖A n f - Alimit f‖) atTop (𝓝 0))
    {lam : ℝ} (hL : 0 < lam) (x : X) :
    Tendsto (fun n => resolvent (T n) hL x) atTop (𝓝 (resolvent Tlimit hL x)) := by
  let K : ℝ≥0 := ⟨lam⁻¹, inv_nonneg.mpr hL.le⟩
  have heq : Equicontinuous fun n y => resolvent (T n) hL y := by
    apply (LipschitzWith.uniformEquicontinuous _ K fun n => ?_).equicontinuous
    exact ContinuousLinearMap.lipschitzWith_of_opNorm_le (resolvent_norm_le (T n) hL)
  apply (heq x).tendsto_of_mem_closure
    ((resolvent Tlimit hL).continuous.continuousAt.mono_left inf_le_left)
    (fun y hy => resolvent_tendsto_coreRange T Tlimit A Alimit C hC hClimit hgen hL hy)
  exact generatorCoreRange_dense Tlimit Alimit C hcore hL x

end BGW.Probability.Feller.TrotterKatoConvergence
