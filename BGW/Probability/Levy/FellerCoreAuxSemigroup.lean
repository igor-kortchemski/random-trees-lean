/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.Feller.Basic
public import BGW.Probability.Levy.Convolution

import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Private convolution actions for the Lévy Feller core. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal Topology ProbabilityTheory ZeroAtInfty

namespace BGW.Probability.Levy

open BGW.Probability.Feller

private noncomputable def shiftedBCF (f : C₀(ℝ, ℝ)) (x : ℝ) : ℝ →ᵇ ℝ :=
  f.toBCF.compContinuous ⟨fun y => x + y, continuous_const.add continuous_id⟩

private theorem integrable_shifted (μ : Measure ℝ) [IsFiniteMeasure μ]
    (f : C₀(ℝ, ℝ)) (x : ℝ) : Integrable (fun y => f (x + y)) μ := by
  change Integrable (shiftedBCF f x) μ
  exact (shiftedBCF f x).integrable μ

private theorem continuous_smear (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : C₀(ℝ, ℝ)) : Continuous (fun x => ∫ y, f (x + y) ∂μ) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply tendsto_integral_filter_of_norm_le_const
  · filter_upwards [] with z
    exact (f.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable
  · refine ⟨‖f‖, ?_⟩
    filter_upwards [] with z
    exact Eventually.of_forall fun y => by
      exact f.toBCF.norm_coe_le_norm (z + y)
  · filter_upwards [] with y
    exact (f.continuous.tendsto (x + y)).comp
      ((continuous_id.add continuous_const).tendsto x)

private theorem zeroAtInfty_smear (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : C₀(ℝ, ℝ)) :
    Tendsto (fun x => ∫ y, f (x + y) ∂μ) (cocompact ℝ) (𝓝 0) := by
  have hdc (l : Filter ℝ) [l.IsCountablyGenerated]
      (hf : Tendsto f l (𝓝 0))
      (hs : ∀ y, Tendsto (fun x => x + y) l l) :
      Tendsto (fun x => ∫ y, f (x + y) ∂μ) l (𝓝 0) := by
    have hlim : Tendsto (fun x => ∫ y, f (x + y) ∂μ) l
        (𝓝 (∫ _y, (0 : ℝ) ∂μ)) := by
      apply tendsto_integral_filter_of_norm_le_const
      · filter_upwards [] with z
        exact (f.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable
      · refine ⟨‖f‖, ?_⟩
        filter_upwards [] with z
        exact Eventually.of_forall fun y => f.toBCF.norm_coe_le_norm (z + y)
      · filter_upwards [] with y
        exact hf.comp (hs y)
    simpa using hlim
  rw [cocompact_eq_atBot_atTop]
  have hf : Tendsto f (atBot ⊔ atTop) (𝓝 0) := by
    rw [← cocompact_eq_atBot_atTop]
    exact zero_at_infty f
  apply Tendsto.sup
  · exact hdc atBot (hf.mono_left le_sup_left) fun y =>
      tendsto_atBot_add_const_right _ y tendsto_id
  · exact hdc atTop (hf.mono_left le_sup_right) fun y =>
      tendsto_atTop_add_const_right _ y tendsto_id

private noncomputable def smearC0 (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : C₀(ℝ, ℝ)) : C₀(ℝ, ℝ) :=
  ⟨⟨fun x => ∫ y, f (x + y) ∂μ, continuous_smear μ f⟩, zeroAtInfty_smear μ f⟩

@[simp] private theorem smearC0_apply (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : C₀(ℝ, ℝ)) (x : ℝ) : smearC0 μ f x = ∫ y, f (x + y) ∂μ := rfl

private theorem smearC0_norm_apply (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : C₀(ℝ, ℝ)) (x : ℝ) : ‖smearC0 μ f x‖ ≤ ‖f‖ := by
  change ‖∫ y, shiftedBCF f x y ∂μ‖ ≤ ‖f‖
  calc
    ‖∫ y, shiftedBCF f x y ∂μ‖ ≤ ‖shiftedBCF f x‖ :=
      BoundedContinuousFunction.norm_integral_le_norm μ (shiftedBCF f x)
    _ ≤ ‖f.toBCF‖ := BoundedContinuousFunction.norm_compContinuous_le _ _
    _ = ‖f‖ := ZeroAtInftyContinuousMap.norm_toBCF_eq_norm

private noncomputable def smearCLM (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    C₀(ℝ, ℝ) →L[ℝ] C₀(ℝ, ℝ) :=
  LinearMap.mkContinuous
    { toFun := smearC0 μ
      map_add' := by
        intro f g
        ext x
        change (∫ y, (f (x + y) + g (x + y)) ∂μ) = _
        exact integral_add (integrable_shifted μ f x) (integrable_shifted μ g x)
      map_smul' := by
        intro c f
        ext x
        change (∫ y, c * f (x + y) ∂μ) = c * ∫ y, f (x + y) ∂μ
        exact integral_smul c _ }
    1 fun f => by
      rw [one_mul]
      change ‖smearC0 μ f‖ ≤ ‖f‖
      exact BoundedContinuousFunction.norm_le (norm_nonneg _) |>.2 fun x =>
        smearC0_norm_apply μ f x

@[simp] private theorem smearCLM_apply (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : C₀(ℝ, ℝ)) (x : ℝ) : smearCLM μ f x = ∫ y, f (x + y) ∂μ := rfl

private theorem smearCLM_norm_le (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ‖smearCLM μ‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul]
  change ‖smearC0 μ f‖ ≤ ‖f‖
  exact BoundedContinuousFunction.norm_le (norm_nonneg _) |>.2 fun x =>
    smearC0_norm_apply μ f x

private theorem smearCLM_conv (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (f : C₀(ℝ, ℝ)) (x : ℝ) :
    smearCLM (μ.conv ν) f x = smearCLM μ (smearCLM ν f) x := by
  change (∫ y, f (x + y) ∂(μ.conv ν)) = ∫ a, ∫ b, f (x + a + b) ∂ν ∂μ
  rw [Measure.conv, integral_map (by fun_prop) (by fun_prop)]
  have hInt : Integrable (fun p : ℝ × ℝ => f (x + (p.1 + p.2))) (μ.prod ν) :=
    Integrable.of_bound (by fun_prop) ‖f‖ (Eventually.of_forall fun p =>
      f.toBCF.norm_coe_le_norm (x + (p.1 + p.2)))
  rw [integral_prod _ hInt]
  congr 1
  funext a
  congr 1
  funext b
  rw [add_assoc]

private theorem smearCLM_zero (ν : ℝ≥0 → ProbabilityMeasure ℝ)
    (hzero : (ν 0 : Measure ℝ) = Measure.dirac 0) (f : C₀(ℝ, ℝ)) :
    smearCLM (ν 0) f = f := by
  ext x
  rw [smearCLM_apply, hzero]
  simp

private theorem tendsto_smearCLM_zero (ν : ℝ≥0 → ProbabilityMeasure ℝ)
    (hsg : IsContinuousConvolutionSemigroup ν) (f : C₀(ℝ, ℝ)) :
    Tendsto (fun t => smearCLM (ν t) f) (𝓝 0) (𝓝 f) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, huniform⟩ := Metric.uniformContinuous_iff.mp
    (ZeroAtInftyContinuousMap.uniformContinuous f) (ε / 2) (half_pos hε)
  let qraw : ℝ → ℝ := fun y => min 1 (|y| / δ)
  let q : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup qraw
    (by dsimp [qraw]; fun_prop) 1 fun y => by
      have hy : 0 ≤ qraw y := by
        exact le_min zero_le_one (div_nonneg (abs_nonneg y) hδ.le)
      rw [Real.norm_eq_abs, abs_of_nonneg hy]
      exact min_le_left _ _
  have hq0 : q 0 = 0 := by simp [q, qraw]
  have hq_nonneg (y : ℝ) : 0 ≤ q y :=
    le_min zero_le_one (div_nonneg (abs_nonneg y) hδ.le)
  have hq_one {y : ℝ} (hy : δ ≤ |y|) : q y = 1 := by
    change min 1 (|y| / δ) = 1
    exact min_eq_left ((le_div_iff₀ hδ).2 (by simpa using hy))
  have hI : Tendsto (fun t => ∫ y, q y ∂(ν t : Measure ℝ)) (𝓝 0) (𝓝 0) := by
    have hc := (ProbabilityMeasure.continuous_iff_forall_continuous_integral.mp
      hsg.2.2 q).continuousAt (x := 0)
    have hzero : (∫ y, q y ∂(ν 0 : Measure ℝ)) = 0 := by
      rw [hsg.1]
      simp [hq0]
    change Tendsto (fun t => ∫ y, q y ∂(ν t : Measure ℝ)) (𝓝 0)
      (𝓝 (∫ y, q y ∂(ν 0 : Measure ℝ))) at hc
    rwa [hzero] at hc
  have hsmall := Metric.tendsto_nhds.mp hI (ε / (4 * (‖f‖ + 1)))
    (div_pos hε (by positivity))
  filter_upwards [hsmall] with t ht
  have hInonneg : 0 ≤ ∫ y, q y ∂(ν t : Measure ℝ) :=
    integral_nonneg fun y => hq_nonneg y
  have htI : (∫ y, q y ∂(ν t : Measure ℝ)) < ε / (4 * (‖f‖ + 1)) := by
    simpa [Real.dist_eq, abs_of_nonneg hInonneg] using ht
  have hbound : ‖smearCLM (ν t) f - f‖ ≤
      ε / 2 + 2 * ‖f‖ * ∫ y, q y ∂(ν t : Measure ℝ) := by
    apply (BoundedContinuousFunction.norm_le (by positivity)).2
    intro x
    change ‖(∫ y, f (x + y) ∂(ν t : Measure ℝ)) - f x‖ ≤ _
    have hpoint (y : ℝ) : ‖f (x + y) - f x‖ ≤ ε / 2 + 2 * ‖f‖ * q y := by
      by_cases hy : |y| < δ
      · have hdist : dist (f (x + y)) (f x) < ε / 2 := by
          apply huniform
          simpa [Real.dist_eq] using hy
        rw [Real.dist_eq] at hdist
        exact hdist.le.trans (by have := hq_nonneg y; nlinarith [norm_nonneg f])
      · have hy' : δ ≤ |y| := le_of_not_gt hy
        calc
          ‖f (x + y) - f x‖ ≤ |f (x + y)| + |f x| := abs_sub _ _
          _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.toBCF.norm_coe_le_norm _)
            (f.toBCF.norm_coe_le_norm _)
          _ ≤ ε / 2 + 2 * ‖f‖ * q y := by rw [hq_one hy']; nlinarith
    calc
      ‖(∫ y, f (x + y) ∂(ν t : Measure ℝ)) - f x‖ =
          ‖∫ y, (f (x + y) - f x) ∂(ν t : Measure ℝ)‖ := by
            rw [integral_sub (integrable_shifted _ f x) (integrable_const _), integral_const]
            simp
      _ ≤ ∫ y, ‖f (x + y) - f x‖ ∂(ν t : Measure ℝ) :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ y, (ε / 2 + 2 * ‖f‖ * q y) ∂(ν t : Measure ℝ) := by
        exact integral_mono (((integrable_shifted _ f x).sub (integrable_const _)).norm)
          ((integrable_const _).add ((q.integrable _).const_mul (2 * ‖f‖))) hpoint
      _ = ε / 2 + 2 * ‖f‖ * ∫ y, q y ∂(ν t : Measure ℝ) := by
        rw [integral_add (integrable_const _) ((q.integrable _).const_mul (2 * ‖f‖)),
          integral_const, integral_const_mul]
        simp
  rw [dist_eq_norm]
  have hmul := mul_le_mul_of_nonneg_left htI.le (show 0 ≤ 2 * ‖f‖ by positivity)
  have hden : 0 < 4 * (‖f‖ + 1) := by positivity
  have hcoef : 2 * ‖f‖ * (ε / (4 * (‖f‖ + 1))) < ε / 2 := by
    rw [show 2 * ‖f‖ * (ε / (4 * (‖f‖ + 1))) =
      (2 * ‖f‖ * ε) / (4 * (‖f‖ + 1)) by ring]
    apply (div_lt_iff₀ hden).2
    nlinarith [norm_nonneg f]
  have hhalf : 2 * ‖f‖ * (∫ y, q y ∂(ν t : Measure ℝ)) < ε / 2 :=
    hmul.trans_lt hcoef
  exact hbound.trans_lt (by linarith)

private theorem smearCLM_add (ν : ℝ≥0 → ProbabilityMeasure ℝ)
    (hsg : IsContinuousConvolutionSemigroup ν) (s t : ℝ≥0) (f : C₀(ℝ, ℝ)) :
    smearCLM (ν (s + t)) f = smearCLM (ν t) (smearCLM (ν s) f) := by
  ext x
  simp only [smearCLM_apply]
  rw [hsg.2.1 s t, Measure.conv_comm]
  simpa only [smearCLM_apply, add_assoc] using
    smearCLM_conv (ν t : Measure ℝ) (ν s : Measure ℝ) f x

private theorem continuous_smearCLM (ν : ℝ≥0 → ProbabilityMeasure ℝ)
    (hsg : IsContinuousConvolutionSemigroup ν) (f : C₀(ℝ, ℝ)) :
    Continuous (fun t => smearCLM (ν t) f) := by
  rw [continuous_iff_continuousAt]
  intro t
  rw [continuousAt_iff_continuous_left_right]
  constructor
  · change Tendsto (fun u => smearCLM (ν u) f) (𝓝[Iic t] t)
      (𝓝 (smearCLM (ν t) f))
    have hh : Tendsto (fun u : ℝ≥0 => t - u) (𝓝[Iic t] t) (𝓝 0) := by
      have hc : ContinuousAt (fun u : ℝ≥0 => t - u) t := by fun_prop
      simpa using hc.mono_left nhdsWithin_le_nhds
    have hz := (tendsto_smearCLM_zero ν hsg f).comp hh
    have hn := tendsto_iff_norm_sub_tendsto_zero.mp hz
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (g := fun u => ‖f - smearCLM (ν (t - u)) f‖)
      (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
    swap
    · simpa only [Function.comp_apply, norm_sub_rev] using hn
    filter_upwards [self_mem_nhdsWithin] with u hu
    change u ≤ t at hu
    have hleft : smearCLM (ν u) (smearCLM (ν (t - u)) f) = smearCLM (ν t) f := by
      simpa [tsub_add_cancel_of_le hu] using (smearCLM_add ν hsg (t - u) u f).symm
    have hright : smearCLM (ν (t - u)) (smearCLM (ν u) f) = smearCLM (ν t) f := by
      simpa [add_tsub_cancel_of_le hu] using (smearCLM_add ν hsg u (t - u) f).symm
    calc
      ‖smearCLM (ν u) f - smearCLM (ν t) f‖ =
          ‖smearCLM (ν u) f - smearCLM (ν (t - u)) (smearCLM (ν u) f)‖ := by
        rw [hright]
      _ = ‖smearCLM (ν u) (f - smearCLM (ν (t - u)) f)‖ := by
        rw [ContinuousLinearMap.map_sub, hleft, hright]
      _ ≤
          ‖smearCLM (ν u)‖ * ‖f - smearCLM (ν (t - u)) f‖ :=
        (smearCLM (ν u)).le_opNorm _
      _ ≤ 1 * ‖f - smearCLM (ν (t - u)) f‖ :=
        mul_le_mul_of_nonneg_right (smearCLM_norm_le _) (norm_nonneg _)
      _ = ‖f - smearCLM (ν (t - u)) f‖ := one_mul _
  · change Tendsto (fun u => smearCLM (ν u) f) (𝓝[Ici t] t)
      (𝓝 (smearCLM (ν t) f))
    have hh : Tendsto (fun u : ℝ≥0 => u - t) (𝓝[Ici t] t) (𝓝 0) := by
      have hc : ContinuousAt (fun u : ℝ≥0 => u - t) t := by fun_prop
      simpa using hc.mono_left nhdsWithin_le_nhds
    have hz := (tendsto_smearCLM_zero ν hsg (smearCLM (ν t) f)).comp hh
    apply hz.congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    change t ≤ u at hu
    simpa [add_tsub_cancel_of_le hu] using (smearCLM_add ν hsg t (u - t) f).symm

private noncomputable def convolutionC0Semigroup (ν : ℝ≥0 → ProbabilityMeasure ℝ)
    (hsg : IsContinuousConvolutionSemigroup ν) : C0FellerSemigroup ℝ where
  op t := smearCLM (ν t)
  op_zero := by
    ext f x
    rw [smearCLM_apply, hsg.1]
    simp
  op_add := smearCLM_add ν hsg
  contractive t := smearCLM_norm_le (ν t)
  stronglyContinuous := continuous_smearCLM ν hsg

@[simp] private theorem convolutionC0Semigroup_apply (ν : ℝ≥0 → ProbabilityMeasure ℝ)
    (hsg : IsContinuousConvolutionSemigroup ν) (t : ℝ≥0) (f : C₀(ℝ, ℝ)) (x : ℝ) :
    (convolutionC0Semigroup ν hsg).op t f x = ∫ y, f (x + y) ∂(ν t : Measure ℝ) := rfl

end BGW.Probability.Levy
