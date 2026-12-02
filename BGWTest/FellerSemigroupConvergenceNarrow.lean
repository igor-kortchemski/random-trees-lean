/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.Feller.SemigroupConvergence

/-! Narrow outside-consumer tests for strong convergence of Feller semigroups. -/

open Filter Set Topology
open scoped NNReal ZeroAtInfty

namespace BGW.Probability.Feller

private noncomputable def scalarSemigroup {E : Type*} [TopologicalSpace E]
    (lam : ℝ) (hL : 0 ≤ lam) : C0FellerSemigroup E where
  op t := Real.exp (-lam * (t : ℝ)) • ContinuousLinearMap.id ℝ C₀(E, ℝ)
  op_zero := by
    ext f
    simp
  op_add s t f := by
    simp only [smul_apply, ContinuousLinearMap.id_apply, NNReal.coe_add]
    rw [show -lam * ((s : ℝ) + (t : ℝ)) = -lam * (t : ℝ) + -lam * (s : ℝ) by ring,
      Real.exp_add]
    module
  contractive t := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
    simp only [smul_apply, ContinuousLinearMap.id_apply, norm_smul,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul]
    have ht : 0 ≤ (t : ℝ) := t.coe_nonneg
    have he : Real.exp (-lam * (t : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith [Real.exp_pos (-lam * (t : ℝ)), norm_nonneg f]
  stronglyContinuous f := by
    exact (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).smul
      continuous_const

private noncomputable def scalarGenerator {E : Type*} [TopologicalSpace E]
    (lam : ℝ) (f : C₀(E, ℝ)) : C₀(E, ℝ) := -lam • f

private theorem scalarSemigroup_generator {E : Type*} [MetricSpace E]
    {lam : ℝ} (hL : 0 ≤ lam) :
    IsGeneratorOn (scalarSemigroup (E := E) lam hL) (scalarGenerator (E := E) lam) ⊤ := by
  refine ⟨?_⟩
  intro f _
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnhd : Tendsto (fun h : ℝ => -lam * h) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0)).const_mul (-lam)
    simpa using h.mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ h in 𝓝[>] (0 : ℝ), |(-lam * h)| < 1 := by
    simpa [Real.dist_eq] using (Metric.tendsto_nhds.1 hnhd) 1 zero_lt_one
  have hb : Tendsto (fun h : ℝ => (lam ^ 2 * ‖f‖) * h) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0)).const_mul
      (lam ^ 2 * ‖f‖)
    simpa using h.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hb
  filter_upwards [self_mem_nhdsWithin, hsmall] with h hh hs
  have hp : 0 < h := hh
  change ‖h⁻¹ • (Real.exp (-lam * (h.toNNReal : ℝ)) • f - f) - (-lam • f)‖ ≤ _
  rw [Real.coe_toNNReal h hp.le]
  have hcoef : h⁻¹ * Real.exp (-lam * h) - h⁻¹ - (-lam) =
      h⁻¹ * (Real.exp (-lam * h) - 1 - (-lam * h)) := by
    field_simp [hp.ne']
  have heq : h⁻¹ • (Real.exp (-lam * h) • f - f) - (-lam • f) =
      (h⁻¹ * (Real.exp (-lam * h) - 1 - (-lam * h))) • f := by
    rw [← hcoef]
    module
  rw [heq, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr hp.le)]
  calc
    _ ≤ h⁻¹ * (-lam * h) ^ 2 * ‖f‖ := by
      gcongr
      exact Real.abs_exp_sub_one_sub_id_le hs.le
    _ = _ := by field_simp [hp.ne']

private noncomputable def varyingRate (n : ℕ) : ℝ := 1 + 1 / (n + 1 : ℝ)

private noncomputable def varyingSemigroup (n : ℕ) : C0FellerSemigroup PUnit :=
  scalarSemigroup (varyingRate n) (by unfold varyingRate; positivity)

private noncomputable def limitSemigroup : C0FellerSemigroup PUnit := scalarSemigroup 1 zero_le_one

private noncomputable def varyingGenerator (n : ℕ) (f : C₀(PUnit, ℝ)) : C₀(PUnit, ℝ) :=
  scalarGenerator (varyingRate n) f

private noncomputable def limitGenerator (f : C₀(PUnit, ℝ)) : C₀(PUnit, ℝ) :=
  scalarGenerator 1 f

private theorem varying_generator_error (n : ℕ) (f : C₀(PUnit, ℝ)) :
    ‖varyingGenerator n f - limitGenerator f‖ = ‖f‖ / (n + 1 : ℝ) := by
  have hn : 0 ≤ (n + 1 : ℝ) := by positivity
  simp only [varyingGenerator, limitGenerator, scalarGenerator, varyingRate]
  calc
    _ = ‖-(1 / (n + 1 : ℝ)) • f‖ := congrArg norm (by module)
    _ = _ := by
      rw [norm_smul, norm_neg, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg zero_le_one hn)]
      ring

private theorem varying_generator_tendsto (f : C₀(PUnit, ℝ)) :
    Tendsto (fun n => ‖varyingGenerator n f - limitGenerator f‖) atTop (𝓝 0) := by
  simp_rw [varying_generator_error]
  simpa [div_eq_mul_inv, mul_comm] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ‖f‖

private theorem varying_limit_core : IsGeneratorCoreOn limitSemigroup limitGenerator ⊤ := by
  refine ⟨(scalarSemigroup_generator zero_le_one).semigroup_derivative, ?_⟩
  intro f g hg
  refine ⟨fun _ => f, fun _ => Submodule.mem_top, tendsto_const_nhds, ?_⟩
  rw [← show limitGenerator f = g from tendsto_nhds_unique
    ((scalarSemigroup_generator (E := PUnit) zero_le_one).semigroup_derivative
      f Submodule.mem_top) hg]
  exact tendsto_const_nhds

private theorem varying_convergence :
    StrongC0ConvergenceOnCompactTime varyingSemigroup limitSemigroup := by
  exact strongC0ConvergenceOnCompactTime_of_generator_convergence
    varyingSemigroup limitSemigroup varyingGenerator limitGenerator ⊤
    (fun n => scalarSemigroup_generator
      (show 0 ≤ varyingRate n by unfold varyingRate; positivity)) varying_limit_core
    (fun f _ => varying_generator_tendsto f)

private noncomputable def punitOne : C₀(PUnit, ℝ) :=
  { toFun := fun _ => 1
    continuous_toFun := continuous_const
    zero_at_infty' := by simp }

private theorem punitOne_ne_zero : punitOne ≠ 0 := by
  intro h
  have := congrFun (congrArg (fun f : C₀(PUnit, ℝ) => (f : PUnit → ℝ)) h) PUnit.unit
  simp [punitOne] at this

private theorem varying_convergence_used_at_positive_time :
    TendstoUniformlyOn (fun n t => (varyingSemigroup n).op t punitOne)
      (fun t => limitSemigroup.op t punitOne) atTop (Icc 0 1) := by
  exact varying_convergence punitOne 1

private theorem varying_fixture_nonzero : (0 : ℝ) < 1 ∧ punitOne ≠ 0 :=
  ⟨zero_lt_one, punitOne_ne_zero⟩

private theorem varying_fixture_varies : varyingSemigroup 0 ≠ varyingSemigroup 1 := by
  intro h
  have hop := congrArg (fun S : C0FellerSemigroup PUnit => S.op 1 punitOne PUnit.unit) h
  norm_num [varyingSemigroup, scalarSemigroup, varyingRate, punitOne] at hop

private theorem identity_convergence {E : Type*} [MetricSpace E] :
    StrongC0ConvergenceOnCompactTime (fun _ => scalarSemigroup (E := E) 0 (le_refl 0))
      (scalarSemigroup (E := E) 0 (le_refl 0)) := by
  exact strongC0ConvergenceOnCompactTime_of_generator_convergence
    (fun _ => scalarSemigroup (E := E) 0 (le_refl 0)) (scalarSemigroup 0 (le_refl 0))
    (fun _ => scalarGenerator (E := E) 0) (scalarGenerator (E := E) 0) ⊤
    (fun _ => scalarSemigroup_generator (le_refl 0))
    ⟨(scalarSemigroup_generator (le_refl 0)).semigroup_derivative, by
      intro f g hg
      refine ⟨fun _ => f, fun _ => Submodule.mem_top, tendsto_const_nhds, ?_⟩
      rw [← show scalarGenerator 0 f = g from tendsto_nhds_unique
        ((scalarSemigroup_generator (E := E) (le_refl 0)).semigroup_derivative
          f Submodule.mem_top) hg]
      exact tendsto_const_nhds⟩
    (by simp [scalarGenerator])

private theorem constant_nonconstant_convergence :
    StrongC0ConvergenceOnCompactTime (fun _ => limitSemigroup) limitSemigroup := by
  exact strongC0ConvergenceOnCompactTime_of_generator_convergence
    (fun _ => limitSemigroup) limitSemigroup (fun _ => limitGenerator) limitGenerator ⊤
    (fun _ => scalarSemigroup_generator (E := PUnit) zero_le_one) varying_limit_core
    (by simp)

private noncomputable def translationCocompact (t : ℝ≥0) : CocompactMap ℝ ℝ :=
  (Homeomorph.addRight (t : ℝ)).toCocompactMap

private noncomputable def translationOp (t : ℝ≥0) : C₀(ℝ, ℝ) →L[ℝ] C₀(ℝ, ℝ) :=
  (ZeroAtInftyContinuousMap.compLinearMap (R := ℝ) (translationCocompact t)).mkContinuous 1
    (fun f => by
      change ‖f.toBCF.compContinuous (translationCocompact t).toContinuousMap‖ ≤
        1 * ‖f.toBCF‖
      simpa using BoundedContinuousFunction.norm_compContinuous_le
        f.toBCF (translationCocompact t).toContinuousMap)

private noncomputable def translationSemigroup : C0FellerSemigroup ℝ where
  op := translationOp
  op_zero := by
    ext f x
    change f (x + (0 : ℝ)) = f x
    simp
  op_add s t f := by
    ext x
    change f (x + ((s + t : ℝ≥0) : ℝ)) = f ((x + (t : ℝ)) + (s : ℝ))
    simp only [NNReal.coe_add]
    congr 1
    ring
  contractive t := by
    unfold translationOp
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  stronglyContinuous f := by
    rw [Metric.continuous_iff]
    intro s ε hε
    obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.1
      (ZeroAtInftyContinuousMap.uniformContinuous f) (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun t ht => ?_⟩
    change dist ((f.comp (translationCocompact t)).toBCF)
      ((f.comp (translationCocompact s)).toBCF) < ε
    refine ((BoundedContinuousFunction.dist_le (by positivity)).2 (fun x => ?_)).trans_lt
      (half_lt_self hε)
    apply (hmod ?_).le
    change dist (x + (t : ℝ)) (x + (s : ℝ)) < δ
    have heq : |(x + (t : ℝ)) - (x + (s : ℝ))| = |(t : ℝ) - (s : ℝ)| := by
      congr 1
      ring
    rw [Real.dist_eq, heq]
    exact_mod_cast ht

private theorem translation_apply (f : C₀(ℝ, ℝ)) (t : ℝ≥0) (x : ℝ) :
    translationSemigroup.op t f x = f (x + (t : ℝ)) := rfl

private theorem translation_convergence :
    StrongC0ConvergenceOnCompactTime (fun _ => translationSemigroup) translationSemigroup := by
  intro f u
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  exact Filter.Eventually.of_forall (fun _ _ _ => by simpa using hε)

end BGW.Probability.Feller
