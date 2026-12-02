/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.Feller.SemigroupConvergenceAuxYosidaConvergence

/-!
# Private diagonal convergence argument for Trotter--Kato convergence
-/

open Filter MeasureTheory Set Topology
open scoped NNReal ZeroAtInfty

namespace BGW.Probability.Feller.TrotterKatoConvergence

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private theorem resolvent_tendsto_moving (T : ℕ → ContractionSemigroup X)
    (Tlimit : ContractionSemigroup X) (A : ℕ → X → X) (Alimit : X → X)
    (C : Submodule ℝ X) (hC : ∀ n, ∀ f ∈ C, HasGenerator (T n) f (A n f))
    (hClimit : ∀ f ∈ C, HasGenerator Tlimit f (Alimit f))
    (hcore : ∀ f g, HasGenerator Tlimit f g → ∃ u : ℕ → X, (∀ k, u k ∈ C) ∧
      Tendsto u atTop (𝓝 f) ∧ Tendsto (fun k => Alimit (u k)) atTop (𝓝 g))
    (hgen : ∀ f ∈ C, Tendsto (fun n => ‖A n f - Alimit f‖) atTop (𝓝 0))
    {lam : ℝ} (hL : 0 < lam) {x : ℕ → X} {y : X} (hx : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun n => resolvent (T n) hL (x n)) atTop (𝓝 (resolvent Tlimit hL y)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have he : Tendsto (fun n => ‖resolvent (T n) hL y - resolvent Tlimit hL y‖)
      atTop (𝓝 0) := by
    have h := (resolvent_tendsto_of_graph_core T Tlimit A Alimit C hC hClimit hcore hgen hL
      y).sub_const (resolvent Tlimit hL y)
    simpa using h.norm
  have hb : Tendsto (fun n => lam⁻¹ * ‖x n - y‖) atTop (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hx).norm.const_mul lam⁻¹
  have hsum := hb.add he
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (by simpa using hsum)
  calc
    ‖resolvent (T n) hL (x n) - resolvent Tlimit hL y‖ ≤
        ‖resolvent (T n) hL (x n - y)‖ +
          ‖resolvent (T n) hL y - resolvent Tlimit hL y‖ := by
      rw [map_sub, ← sub_add_sub_cancel]
      exact norm_add_le _ _
    _ ≤ lam⁻¹ * ‖x n - y‖ + ‖resolvent (T n) hL y - resolvent Tlimit hL y‖ :=
      add_le_add (resolvent_apply_norm_le (T n) hL (x n - y)) le_rfl

private noncomputable def selfMajorant (T : ContractionSemigroup X) {lam μ : ℝ}
    (hL : 0 < lam) (hμ : 0 < μ) (f : X) (u : ℝ) : ℝ :=
  2 * ‖f - μ • resolvent T hμ f‖ + u *
    ‖μ • (μ • resolvent T hμ f - f) - yosida T hL (μ • resolvent T hμ f)‖

private theorem selfMajorant_tendsto (T : ℕ → ContractionSemigroup X)
    (Tlimit : ContractionSemigroup X) (A : ℕ → X → X) (Alimit : X → X)
    (C : Submodule ℝ X) (hC : ∀ n, ∀ f ∈ C, HasGenerator (T n) f (A n f))
    (hClimit : ∀ f ∈ C, HasGenerator Tlimit f (Alimit f))
    (hcore : ∀ f g, HasGenerator Tlimit f g → ∃ u : ℕ → X, (∀ k, u k ∈ C) ∧
      Tendsto u atTop (𝓝 f) ∧ Tendsto (fun k => Alimit (u k)) atTop (𝓝 g))
    (hgen : ∀ f ∈ C, Tendsto (fun n => ‖A n f - Alimit f‖) atTop (𝓝 0))
    {lam μ : ℝ} (hL : 0 < lam) (hμ : 0 < μ) (f : X) (u : ℝ) :
    Tendsto (fun n => selfMajorant (T n) hL hμ f u) atTop
      (𝓝 (selfMajorant Tlimit hL hμ f u)) := by
  let y := fun n => μ • resolvent (T n) hμ f
  let g := fun n => μ • (y n - f)
  have hy : Tendsto y atTop (𝓝 (μ • resolvent Tlimit hμ f)) :=
    (resolvent_tendsto_of_graph_core T Tlimit A Alimit C hC hClimit hcore hgen hμ f).const_smul μ
  have hg : Tendsto g atTop (𝓝 (μ • (μ • resolvent Tlimit hμ f - f))) :=
    (hy.sub_const f).const_smul μ
  have hRy := resolvent_tendsto_moving T Tlimit A Alimit C hC hClimit hcore hgen hL hg
  have hBy : Tendsto (fun n => yosida (T n) hL (y n)) atTop
      (𝓝 (yosida Tlimit hL (μ • resolvent Tlimit hμ f))) := by
    have hgens (n : ℕ) : HasGenerator (T n) (y n) (g n) :=
      hasGenerator_smul (T n) (hasGenerator_resolvent (T n) hμ f) μ
    simp_rw [yosida_apply_generator _ _ (hgens _), yosida_apply_generator _ _
      (hasGenerator_smul Tlimit (hasGenerator_resolvent Tlimit hμ f) μ)]
    exact hRy.const_smul lam
  exact ((hy.const_sub f).norm.const_mul 2).add ((hg.sub hBy).norm.const_mul u)


private theorem contractionSemigroup_tendstoUniformlyOn (T : ℕ → ContractionSemigroup X)
    (Tlimit : ContractionSemigroup X) (A : ℕ → X → X) (Alimit : X → X)
    (C : Submodule ℝ X) (hC : ∀ n, ∀ f ∈ C, HasGenerator (T n) f (A n f))
    (hClimit : ∀ f ∈ C, HasGenerator Tlimit f (Alimit f))
    (hcore : ∀ f g, HasGenerator Tlimit f g → ∃ u : ℕ → X, (∀ k, u k ∈ C) ∧
      Tendsto u atTop (𝓝 f) ∧ Tendsto (fun k => Alimit (u k)) atTop (𝓝 g))
    (hgen : ∀ f ∈ C, Tendsto (fun n => ‖A n f - Alimit f‖) atTop (𝓝 0))
    (f : X) (u : ℝ≥0) :
    TendstoUniformlyOn (fun n t => (T n).op t f) (fun t => Tlimit.op t f) atTop (Icc 0 u) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let outer : ℕ → ℝ := fun n => 2 * ‖f - (((n : ℝ) + 1) •
    resolvent Tlimit (show 0 < (n : ℝ) + 1 by positivity) f)‖
  have houter : Tendsto outer atTop (𝓝 0) := by
    simpa [outer] using
      ((resolvent_tendsto_smul Tlimit f).const_sub f).norm.const_mul 2
  obtain ⟨μ, hμ⟩ := (houter.eventually (gt_mem_nhds (show 0 < ε / 6 by positivity))).exists
  let μr : ℝ := (μ : ℝ) + 1
  have hμr : 0 < μr := by positivity
  let y := μr • resolvent Tlimit hμr f
  let g := μr • (y - f)
  have hy : HasGenerator Tlimit y g :=
    hasGenerator_smul Tlimit (hasGenerator_resolvent Tlimit hμr f) μr
  have hselfL : Tendsto (fun ν : ℕ => selfMajorant Tlimit
      (show 0 < (ν : ℝ) + 1 by positivity) hμr f (u : ℝ)) atTop (𝓝 (outer μ)) := by
    have hg := (yosida_tendsto_generator Tlimit hy).const_sub g
    have hz : Tendsto (fun ν : ℕ => (u : ℝ) * ‖g -
        yosida Tlimit (show 0 < (ν : ℝ) + 1 by positivity) y‖) atTop (𝓝 0) := by
      simpa using hg.norm.const_mul (u : ℝ)
    simpa only [selfMajorant, outer, y, g, μr, add_zero] using hz.const_add (outer μ)
  obtain ⟨ν, hν⟩ := (Metric.tendsto_atTop.mp hselfL) (ε / 3 - outer μ)
    (by dsimp [outer] at hμ ⊢; linarith)
  have hν' := hν ν le_rfl
  rw [Real.dist_eq] at hν'
  have hsmall : selfMajorant Tlimit (show 0 < (ν : ℝ) + 1 by positivity) hμr f
      (u : ℝ) < ε / 3 := by
    have := le_abs_self (selfMajorant Tlimit (show 0 < (ν : ℝ) + 1 by positivity)
      hμr f (u : ℝ) - outer μ)
    linarith
  let lr : ℝ := (ν : ℝ) + 1
  have hLr : 0 < lr := by positivity
  have hmajor := selfMajorant_tendsto T Tlimit A Alimit C hC hClimit hcore hgen hLr hμr f u
  have hcomp := yosidaExp_tendsto_uniform T Tlimit A Alimit C hC hClimit hcore hgen hLr f u
  rw [Metric.tendstoUniformlyOn_iff] at hcomp
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hmajor)
    (ε / 3 - selfMajorant Tlimit hLr hμr f (u : ℝ)) (by linarith)
  filter_upwards [eventually_ge_atTop N, hcomp (ε / 3) (by positivity)] with n hn hcn t ht
  have hn' := hN n hn
  rw [Real.dist_eq] at hn'
  have hself (V : ContractionSemigroup X) :
      dist (V.op t f) (yosidaExp V hLr (t : ℝ) f) ≤ selfMajorant V hLr hμr f (u : ℝ) := by
    rw [dist_eq_norm]
    calc
      ‖V.op t f - yosidaExp V hLr (t : ℝ) f‖ ≤
          2 * ‖f - μr • resolvent V hμr f‖ + (t : ℝ) *
            ‖μr • (μr • resolvent V hμr f - f) -
              yosida V hLr (μr • resolvent V hμr f)‖ :=
        by simpa only [orbitReal, Real.toNNReal_coe] using
          norm_orbit_sub_yosidaExp_le_of_resolvent V hLr hμr f t.coe_nonneg
      _ ≤ selfMajorant V hLr hμr f (u : ℝ) := by
        unfold selfMajorant
        gcongr
        exact_mod_cast ht.2
  calc
    dist (Tlimit.op t f) ((T n).op t f) ≤ dist (Tlimit.op t f)
        (yosidaExp Tlimit hLr (t : ℝ) f) + dist (yosidaExp Tlimit hLr (t : ℝ) f)
        ((T n).op t f) := dist_triangle _ _ _
    _ ≤ (dist (Tlimit.op t f) (yosidaExp Tlimit hLr (t : ℝ) f) +
        dist (yosidaExp Tlimit hLr (t : ℝ) f) (yosidaExp (T n) hLr (t : ℝ) f)) +
        dist (yosidaExp (T n) hLr (t : ℝ) f) ((T n).op t f) := by
      linarith [dist_triangle (yosidaExp Tlimit hLr (t : ℝ) f)
        (yosidaExp (T n) hLr (t : ℝ) f) ((T n).op t f)]
    _ < ε := by
      have hmajor_lt : selfMajorant (T n) hLr hμr f (u : ℝ) < ε / 3 := by
        have := le_abs_self (selfMajorant (T n) hLr hμr f (u : ℝ) -
          selfMajorant Tlimit hLr hμr f (u : ℝ))
        linarith
      have hlast := hself (T n)
      rw [dist_comm] at hlast
      have hfirst := hself Tlimit
      have hmid := hcn t ht
      linarith

end BGW.Probability.Feller.TrotterKatoConvergence
