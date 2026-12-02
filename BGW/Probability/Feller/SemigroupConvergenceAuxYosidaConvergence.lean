/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.Feller.SemigroupConvergenceAuxYosidaEstimate

/-!
# Private convergence of Yosida exponentials for Trotter--Kato convergence
-/

open Filter MeasureTheory Set Topology
open scoped NNReal ZeroAtInfty

namespace BGW.Probability.Feller.TrotterKatoConvergence

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private theorem yosida_tendsto (T : ℕ → ContractionSemigroup X)
    (Tlimit : ContractionSemigroup X) (A : ℕ → X → X) (Alimit : X → X)
    (C : Submodule ℝ X) (hC : ∀ n, ∀ f ∈ C, HasGenerator (T n) f (A n f))
    (hClimit : ∀ f ∈ C, HasGenerator Tlimit f (Alimit f))
    (hcore : ∀ f g, HasGenerator Tlimit f g → ∃ u : ℕ → X, (∀ k, u k ∈ C) ∧
      Tendsto u atTop (𝓝 f) ∧ Tendsto (fun k => Alimit (u k)) atTop (𝓝 g))
    (hgen : ∀ f ∈ C, Tendsto (fun n => ‖A n f - Alimit f‖) atTop (𝓝 0))
    {lam : ℝ} (hL : 0 < lam) (f : X) :
    Tendsto (fun n => yosida (T n) hL f) atTop (𝓝 (yosida Tlimit hL f)) := by
  simp_rw [yosida_apply]
  exact ((resolvent_tendsto_of_graph_core T Tlimit A Alimit C hC hClimit hcore hgen hL f).const_smul
    (lam ^ 2)).sub_const (lam • f)

private theorem yosida_norm_le (T : ContractionSemigroup X) {lam : ℝ} (hL : 0 < lam) :
    ‖yosida T hL‖ ≤ 2 * lam := by
  calc
    ‖yosida T hL‖ ≤ ‖lam ^ 2 • resolvent T hL‖ +
        ‖lam • ContinuousLinearMap.id ℝ X‖ :=
      norm_sub_le _ _
    _ = lam ^ 2 * ‖resolvent T hL‖ + lam * ‖ContinuousLinearMap.id ℝ X‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hL, abs_of_pos (pow_pos hL 2)]
    _ ≤ lam ^ 2 * lam⁻¹ + lam * 1 := by
      gcongr
      · exact resolvent_norm_le T hL
      · exact ContinuousLinearMap.norm_id_le
    _ = 2 * lam := by field_simp [hL.ne']; ring

private noncomputable def yosidaComparison (T U : ContractionSemigroup X) {lam : ℝ}
    (hL : 0 < lam) (f : X) (t s : ℝ) : X :=
  yosidaExp T hL (t - s) (yosida U hL (yosidaExp U hL s f) -
    yosida T hL (yosidaExp U hL s f))

private theorem norm_yosidaExp_sub_le_integral (T U : ContractionSemigroup X) {lam : ℝ}
    (hL : 0 < lam) (f : X) {t : ℝ} (ht : 0 ≤ t) :
    ‖yosidaExp T hL t f - yosidaExp U hL t f‖ ≤
      ∫ s in (0 : ℝ)..t, ‖yosida U hL (yosidaExp U hL s f) -
        yosida T hL (yosidaExp U hL s f)‖ := by
  let F : ℝ → X := fun s => yosidaExp T hL (t - s) (yosidaExp U hL s f)
  let D : ℝ → X := fun s => yosidaComparison T U hL f t s
  have hderiv (s : ℝ) : HasDerivWithinAt F (D s) (Ioi s) s := by
    have heT : HasDerivAt (fun r => yosidaExp T hL (t - r))
        (-(yosida T hL * yosidaExp T hL (t - s))) s := by
      have hinner := (hasDerivAt_id s).const_sub t
      convert (hasDerivAt_boundedExp (yosida T hL) (t - s)).scomp s hinner using 1 <;>
        simp [yosidaExp, Function.comp_def]
    have heU : HasDerivWithinAt (fun r => yosidaExp U hL r f)
        (yosida U hL (yosidaExp U hL s f)) (Ioi s) s :=
      (hasDerivAt_yosidaExp_apply U hL f s).hasDerivWithinAt
    have hd := heT.hasDerivWithinAt.clm_apply heU
    refine hd.congr_deriv ?_
    have hcomm : yosida T hL * yosidaExp T hL (t - s) =
        yosidaExp T hL (t - s) * yosida T hL := (commute_boundedExp _ _).eq
    rw [hcomm]
    simp only [D, yosidaComparison, map_sub, neg_apply, mul_apply_eq_comp]
    abel
  have hcontD : Continuous D := by
    apply Continuous.clm_apply
      (continuous_boundedExp _ |>.comp (continuous_const.sub continuous_id))
    exact ((yosida U hL).continuous.comp
      (continuous_boundedExp_apply (yosida U hL) f)).sub
      ((yosida T hL).continuous.comp (continuous_boundedExp_apply (yosida U hL) f))
  have hcontF : Continuous F := by
    exact (continuous_boundedExp _ |>.comp (continuous_const.sub continuous_id)).clm_apply
      (continuous_boundedExp_apply _ _)
  have heq : ∫ s in (0 : ℝ)..t, D s = F t - F 0 := by
    exact intervalIntegral.integral_eq_sub_of_hasDeriv_right hcontF.continuousOn
      (fun s _ => hderiv s) (hcontD.intervalIntegrable 0 t)
  have hmono : (∫ s in (0 : ℝ)..t, ‖D s‖) ≤
      ∫ s in (0 : ℝ)..t, ‖yosida U hL (yosidaExp U hL s f) -
        yosida T hL (yosidaExp U hL s f)‖ := by
    apply intervalIntegral.integral_mono_on ht (hcontD.norm.intervalIntegrable 0 t)
      (((yosida U hL).continuous.sub (yosida T hL).continuous).comp
        (continuous_boundedExp_apply (yosida U hL) f) |>.norm.intervalIntegrable 0 t)
    intro s hs
    calc
      ‖D s‖ ≤ ‖yosidaExp T hL (t - s)‖ * ‖yosida U hL (yosidaExp U hL s f) -
        yosida T hL (yosidaExp U hL s f)‖ := (yosidaExp T hL (t - s)).le_opNorm _
      _ ≤ 1 * ‖yosida U hL (yosidaExp U hL s f) -
        yosida T hL (yosidaExp U hL s f)‖ := by
        gcongr
        exact yosidaExp_norm_le T hL (sub_nonneg.mpr hs.2)
      _ = _ := one_mul _
  calc
    ‖yosidaExp T hL t f - yosidaExp U hL t f‖ = ‖∫ s in (0 : ℝ)..t, D s‖ := by
      rw [heq]
      simp [F, yosidaExp_zero, norm_sub_rev]
    _ ≤ ∫ s in (0 : ℝ)..t, ‖D s‖ := intervalIntegral.norm_integral_le_integral_norm ht
    _ ≤ _ := hmono

private theorem yosidaExp_tendsto_uniform (T : ℕ → ContractionSemigroup X)
    (Tlimit : ContractionSemigroup X) (A : ℕ → X → X) (Alimit : X → X)
    (C : Submodule ℝ X) (hC : ∀ n, ∀ f ∈ C, HasGenerator (T n) f (A n f))
    (hClimit : ∀ f ∈ C, HasGenerator Tlimit f (Alimit f))
    (hcore : ∀ f g, HasGenerator Tlimit f g → ∃ u : ℕ → X, (∀ k, u k ∈ C) ∧
      Tendsto u atTop (𝓝 f) ∧ Tendsto (fun k => Alimit (u k)) atTop (𝓝 g))
    (hgen : ∀ f ∈ C, Tendsto (fun n => ‖A n f - Alimit f‖) atTop (𝓝 0))
    {lam : ℝ} (hL : 0 < lam) (f : X) (u : ℝ≥0) :
    TendstoUniformlyOn (fun n t => yosidaExp (T n) hL (t : ℝ) f)
      (fun t => yosidaExp Tlimit hL (t : ℝ) f) atTop (Icc 0 u) := by
  let e : ℕ → ℝ → ℝ := fun n s => ‖yosida Tlimit hL (yosidaExp Tlimit hL s f) -
    yosida (T n) hL (yosidaExp Tlimit hL s f)‖
  have he_cont (n : ℕ) : Continuous (e n) := by
    exact (((yosida Tlimit hL).continuous.comp
      (continuous_boundedExp_apply (yosida Tlimit hL) f)).sub
      ((yosida (T n) hL).continuous.comp
        (continuous_boundedExp_apply (yosida Tlimit hL) f))).norm
  have he_tendsto (s : ℝ) : Tendsto (fun n => e n s) atTop (𝓝 0) := by
    have h := (yosida_tendsto T Tlimit A Alimit C hC hClimit hcore hgen hL
      (yosidaExp Tlimit hL s f)).const_sub (yosida Tlimit hL (yosidaExp Tlimit hL s f))
    simpa [e] using h.norm
  have he_bound (n : ℕ) {s : ℝ} (hs : 0 ≤ s) : e n s ≤ 4 * lam * ‖f‖ := by
    calc
      e n s ≤ ‖yosida Tlimit hL‖ * ‖yosidaExp Tlimit hL s f‖ +
          ‖yosida (T n) hL‖ * ‖yosidaExp Tlimit hL s f‖ := by
        exact (norm_sub_le _ _).trans (add_le_add
          ((yosida Tlimit hL).le_opNorm _) ((yosida (T n) hL).le_opNorm _))
      _ ≤ 2 * lam * ‖f‖ + 2 * lam * ‖f‖ := by
        gcongr
        · exact yosida_norm_le Tlimit hL
        · exact yosidaExp_apply_norm_le Tlimit hL hs f
        · exact yosida_norm_le (T n) hL
        · exact yosidaExp_apply_norm_le Tlimit hL hs f
      _ = 4 * lam * ‖f‖ := by ring
  have hint : Tendsto (fun n => ∫ s in (0 : ℝ)..(u : ℝ), e n s) atTop (𝓝 0) := by
    have hDCT := tendsto_integral_of_dominated_convergence
      (μ := volume.restrict (Ioc (0 : ℝ) (u : ℝ))) (F := e) (f := fun _ => 0)
      (bound := fun _ => 4 * lam * ‖f‖) (fun n => (he_cont n).aestronglyMeasurable)
      (integrableOn_const (by simp)) (fun n => by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have he0 : 0 ≤ e n s := norm_nonneg _
        simpa only [Real.norm_eq_abs, abs_of_nonneg he0] using he_bound n hs.1.le)
      (Eventually.of_forall he_tendsto)
    simpa only [integral_zero, intervalIntegral.integral_of_le u.coe_nonneg] using hDCT
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hint.eventually (gt_mem_nhds hε)] with n hn t ht
  rw [dist_eq_norm]
  calc
    ‖yosidaExp Tlimit hL (t : ℝ) f - yosidaExp (T n) hL (t : ℝ) f‖ ≤
        ∫ s in (0 : ℝ)..(t : ℝ), e n s := by
      rw [norm_sub_rev]
      exact norm_yosidaExp_sub_le_integral (T n) Tlimit hL f ht.1
    _ ≤ ∫ s in (0 : ℝ)..(u : ℝ), e n s := by
      exact intervalIntegral.integral_mono_interval (le_refl 0) ht.1 ht.2
        (Eventually.of_forall fun _ => norm_nonneg _)
        ((he_cont n).intervalIntegrable 0 (u : ℝ))
    _ < ε := hn

end BGW.Probability.Feller.TrotterKatoConvergence
