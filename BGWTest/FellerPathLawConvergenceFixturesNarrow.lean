/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.Feller.PathLawConvergence
import BGW.Probability.Levy.FellerCore

import all BGW.Probability.Feller.Uniformization
import all BGW.Probability.Feller.PathLawConvergenceAuxKilling
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.Tactic.NormNum

/-!
# Supplier-dependent fixtures for fixed-horizon Feller path-law convergence

The checks cover positive-drift laws, the full right-derivative drift graph and the rate-one
killing example on `ℕ`. The uniformization and private-killing edges are proof-only `import all`
dependencies under ; the public test interface is the public interface.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal NNReal Topology ProbabilityTheory ZeroAtInfty

namespace BGW.Probability.Feller

open BGW.Skorokhod UniformizationAux

private noncomputable def narrowBump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, by norm_num, by norm_num⟩

private noncomputable def narrowBumpC0 : C₀(ℝ, ℝ) where
  toFun := narrowBump
  continuous_toFun := narrowBump.continuous
  zero_at_infty' := narrowBump.hasCompactSupport.is_zero_at_infty

private theorem narrowBumpC0_ne_zero : narrowBumpC0 ≠ 0 := by
  intro h
  have hvalue := congrArg (fun f : C₀(ℝ, ℝ) => f 0) h
  have hone : narrowBumpC0 0 = 1 := narrowBump.one_of_mem_closedBall (by
    simp [narrowBump])
  rw [hone] at hvalue
  norm_num at hvalue

private theorem constant_convergence {E : Type*} [MetricSpace E] (S : C0FellerSemigroup E) :
    StrongC0ConvergenceOnCompactTime (fun _ => S) S := by
  intro f T
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  exact Filter.Eventually.of_forall (fun _ _ _ => by simpa using hε)

private noncomputable def driftMap (c : ℝ) (t : ℝ≥0) : CocompactMap ℝ ℝ :=
  (Homeomorph.addRight (c * (t : ℝ))).toCocompactMap

private noncomputable def driftOp (c : ℝ) (t : ℝ≥0) : C₀(ℝ, ℝ) →L[ℝ] C₀(ℝ, ℝ) :=
  (ZeroAtInftyContinuousMap.compLinearMap (R := ℝ) (driftMap c t)).mkContinuous 1
    (fun f => by
      change ‖f.toBCF.compContinuous (driftMap c t).toContinuousMap‖ ≤ 1 * ‖f.toBCF‖
      simpa using BoundedContinuousFunction.norm_compContinuous_le
        f.toBCF (driftMap c t).toContinuousMap)

private noncomputable def driftSemigroup (c : ℝ) : C0FellerSemigroup ℝ where
  op := driftOp c
  op_zero := by
    ext f x
    change f (x + c * (0 : ℝ)) = f x
    simp
  op_add s t f := by
    ext x
    change f (x + c * ((s + t : ℝ≥0) : ℝ)) =
      f ((x + c * (t : ℝ)) + c * (s : ℝ))
    simp only [NNReal.coe_add]
    congr 1
    ring
  contractive t := by
    unfold driftOp
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  stronglyContinuous f := by
    rw [Metric.continuous_iff]
    intro s ε hε
    obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.1
      (ZeroAtInftyContinuousMap.uniformContinuous f) (ε / 2) (half_pos hε)
    refine ⟨δ / (|c| + 1), div_pos hδ (by positivity), fun t ht => ?_⟩
    change dist ((f.comp (driftMap c t)).toBCF) ((f.comp (driftMap c s)).toBCF) < ε
    refine ((BoundedContinuousFunction.dist_le (by positivity)).2 (fun x => ?_)).trans_lt
      (half_lt_self hε)
    apply (hmod ?_).le
    change dist (x + c * (t : ℝ)) (x + c * (s : ℝ)) < δ
    have heq : dist (x + c * (t : ℝ)) (x + c * (s : ℝ)) =
        |c| * dist (t : ℝ) (s : ℝ) := by
      simp only [Real.dist_eq]
      rw [show (x + c * (t : ℝ)) - (x + c * (s : ℝ)) =
        c * ((t : ℝ) - (s : ℝ)) by ring, abs_mul]
    rw [heq]
    calc
      |c| * dist (t : ℝ) (s : ℝ) ≤ (|c| + 1) * dist (t : ℝ) (s : ℝ) := by
        nlinarith [(dist_nonneg : (0 : ℝ) ≤ dist (t : ℝ) (s : ℝ)), abs_nonneg c]
      _ < (|c| + 1) * (δ / (|c| + 1)) := by
        apply mul_lt_mul_of_pos_left _ (by positivity)
        exact_mod_cast ht
      _ = δ := mul_div_cancel₀ δ (by positivity)

private theorem driftSemigroup_zero_apply (x : ℝ) (f : C₀(ℝ, ℝ)) (t : ℝ≥0) :
    (driftSemigroup 0).op t f x = f x := by
  change f (x + 0 * (t : ℝ)) = f x
  simp

private theorem driftSemigroup_apply (c x : ℝ) (f : C₀(ℝ, ℝ)) (t : ℝ≥0) :
    (driftSemigroup c).op t f x = f (x + c * (t : ℝ)) := rfl

private noncomputable def driftQuotient (c : ℝ) (f : C₀(ℝ, ℝ)) (h : ℝ) : C₀(ℝ, ℝ) :=
  h⁻¹ • ((driftSemigroup c).op h.toNNReal f - f)

private noncomputable def driftDomain : Submodule ℝ C₀(ℝ, ℝ) where
  carrier := {f | ∃ g, Tendsto (driftQuotient 1 f) (𝓝[>] 0) (𝓝 g)}
  zero_mem' := by
    refine ⟨0, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [] with h
    change 0 = h⁻¹ • ((driftSemigroup 1).op h.toNNReal 0 - 0)
    simp
  add_mem' := by
    rintro f g ⟨f', hf⟩ ⟨g', hg⟩
    refine ⟨f' + g', (hf.add hg).congr' ?_⟩
    filter_upwards [] with h
    simp only [driftQuotient, map_add]
    module
  smul_mem' := by
    rintro c f ⟨g, hg⟩
    refine ⟨c • g, (hg.const_smul c).congr' ?_⟩
    filter_upwards [] with h
    simp only [driftQuotient, map_smul, smul_smul]
    module

private noncomputable def driftGenerator (f : C₀(ℝ, ℝ)) : C₀(ℝ, ℝ) := by
  classical
  exact if hf : f ∈ driftDomain then Classical.choose hf else 0

private theorem driftGenerator_spec {f : C₀(ℝ, ℝ)} (hf : f ∈ driftDomain) :
    Tendsto (driftQuotient 1 f) (𝓝[>] 0) (𝓝 (driftGenerator f)) := by
  rw [driftGenerator, dite_eq_left hf]
  exact Classical.choose_spec hf

private theorem driftQuotient_eval_tendsto (c : ℝ) (f g : C₀(ℝ, ℝ))
    (h : Tendsto (driftQuotient c f) (𝓝[>] 0) (𝓝 g)) (x : ℝ) :
    Tendsto (fun h => driftQuotient c f h x) (𝓝[>] 0) (𝓝 (g x)) := by
  have heval : LipschitzWith 1 (fun q : C₀(ℝ, ℝ) => q x) := by
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    rw [← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist]
    change dist (u.toBCF x) (v.toBCF x) ≤ (1 : ℝ≥0) * dist u.toBCF v.toBCF
    simpa only [NNReal.coe_one, one_mul] using
      BoundedContinuousFunction.dist_coe_le_dist (f := u.toBCF) (g := v.toBCF) x
  exact heval.continuous.continuousAt.tendsto.comp h

private theorem hasDerivWithinAt_of_driftQuotient_Ioi {c : ℝ} (hc : 0 < c)
    (f g : C₀(ℝ, ℝ)) (h : Tendsto (driftQuotient c f) (𝓝[>] 0) (𝓝 g)) (x : ℝ) :
    HasDerivWithinAt (f : ℝ → ℝ) (g x / c) (Set.Ioi x) x := by
  refine (hasDerivWithinAt_iff_tendsto_slope' (f := (f : ℝ → ℝ)) (f' := g x / c)
    (s := Set.Ioi x) (x := x) (lt_irrefl x)).2 ?_
  have hmap : Tendsto (fun y : ℝ => (y - x) / c) (𝓝[>] x) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hlim : Tendsto (fun y : ℝ => (y - x) / c) (𝓝 x) (𝓝 ((x - x) / c)) :=
        (continuous_id.sub continuous_const).div_const c |>.tendsto x
      simpa using hlim.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact div_pos (sub_pos.mpr hy) hc
  have heval := (driftQuotient_eval_tendsto c f g h x).const_smul c⁻¹
  have hlim : Tendsto (fun y : ℝ => c⁻¹ * driftQuotient c f ((y - x) / c) x)
      (𝓝[>] x) (𝓝 (g x / c)) := by
    simpa only [Function.comp_def, div_eq_mul_inv, mul_comm, smul_eq_mul] using
      heval.comp hmap
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy0 : y - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt hy)
  have hyc : 0 ≤ (y - x) / c := (div_pos (sub_pos.mpr hy) hc).le
  simp only [slope, driftQuotient, Real.coe_toNNReal _ hyc,
    ZeroAtInftyContinuousMap.smul_apply, ZeroAtInftyContinuousMap.sub_apply,
    smul_eq_mul, driftSemigroup_apply]
  change c⁻¹ * (((y - x) / c)⁻¹ * (f (x + c * ((y - x) / c)) - f x)) =
    (y - x)⁻¹ * (f y - f x)
  rw [show x + c * ((y - x) / c) = y by
    field_simp [ne_of_gt hc]
    ring]
  have hinv : c⁻¹ * ((y - x) / c)⁻¹ = (y - x)⁻¹ := by
    field_simp [ne_of_gt hc, hy0]
  calc
    c⁻¹ * (((y - x) / c)⁻¹ * (f y - f x)) =
        (c⁻¹ * ((y - x) / c)⁻¹) * (f y - f x) := by ring
    _ = (y - x)⁻¹ * (f y - f x) := by rw [hinv]

private theorem contDiff_one_of_driftQuotient {c : ℝ} (hc : 0 < c) (f g : C₀(ℝ, ℝ))
    (h : Tendsto (driftQuotient c f) (𝓝[>] 0) (𝓝 g)) :
    ContDiff ℝ 1 (f : ℝ → ℝ) ∧ ∀ x, g x = c * deriv f x := by
  have hright (x : ℝ) : HasDerivWithinAt (f : ℝ → ℝ) (g x / c) (Set.Ici x) x :=
    (hasDerivWithinAt_of_driftQuotient_Ioi hc f g h x).Ici_of_Ioi
  have hq : Continuous (fun x => g x / c) := g.continuous.div_const c
  let F : ℝ → ℝ := fun y => ∫ t in (0 : ℝ)..y, g t / c
  have hFderiv (x : ℝ) : HasDerivAt F (g x / c) x :=
    intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable 0 x)
      hq.aestronglyMeasurable.stronglyMeasurableAtFilter hq.continuousAt
  have heq (x y : ℝ) : f y = f x + (F y - F x) := by
    wlog hxy : x ≤ y generalizing x y with H
    · have hyx : y ≤ x := le_of_not_ge hxy
      have h := H y x hyx
      linarith
    let G : ℝ → ℝ := fun z => f x + (F z - F x)
    have hEq := eq_of_has_deriv_right_eq (a := x) (b := y) (f := (f : ℝ → ℝ))
      (g := G) (f' := fun z => g z / c) (fun z _ => hright z)
      (fun z _ => by
        simpa only [G, add_sub_assoc] using
          (((hFderiv z).const_add (f x)).sub_const (F x)).hasDerivWithinAt)
      f.continuous.continuousOn (by fun_prop) (by simp [G]) y (Set.mem_Icc.mpr ⟨hxy, le_rfl⟩)
    exact hEq
  have hfun : (f : ℝ → ℝ) = fun y => f 0 + (F y - F 0) := by
    funext y
    simpa using heq 0 y
  have hFone : ContDiff ℝ 1 F := by
    rw [contDiff_one_iff_deriv]
    refine ⟨intervalIntegral.differentiable_integral_of_continuous hq, ?_⟩
    have hderivF : deriv F = fun x => g x / c := by
      funext x
      exact (hFderiv x).deriv
    rw [hderivF]
    exact hq
  constructor
  · rw [hfun]
    exact contDiff_const.add (hFone.sub contDiff_const)
  · intro x
    have hderiv : HasDerivAt (f : ℝ → ℝ) (g x / c) x := by
      rw [hfun]
      convert ((hFderiv x).const_add (f 0)).sub_const (F 0) using 1
      simp [sub_eq_add_neg, add_assoc]
    rw [hderiv.deriv]
    field_simp

private theorem tendsto_driftQuotient_of_contDiff_one {c : ℝ} (hc : 0 < c)
    (f g : C₀(ℝ, ℝ)) (hf : ContDiff ℝ 1 (f : ℝ → ℝ))
    (hg : ∀ x, g x = c * deriv f x) :
    Tendsto (driftQuotient c f) (𝓝[>] 0) (𝓝 g) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have herr : 0 < c * (ε / (2 * c)) := mul_pos hc (by positivity)
  have hce : c * (ε / (2 * c)) = ε / 2 := by
    field_simp [ne_of_gt hc]
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.1
    (ZeroAtInftyContinuousMap.uniformContinuous g) (c * (ε / (2 * c))) herr
  have hsmall : ∀ᶠ h : ℝ in 𝓝[>] 0, c * h < δ := by
    have hc : Continuous (fun h : ℝ => c * h) := by fun_prop
    have hlim : Tendsto (fun h : ℝ => c * h) (𝓝 0) (𝓝 0) := by
      simpa using hc.tendsto (0 : ℝ)
    exact (hlim.eventually (Iio_mem_nhds hδ)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hsmall] with h hh hch
  rw [← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist]
  apply ((BoundedContinuousFunction.dist_le (half_pos hε).le).2 fun x => ?_).trans_lt
    (half_lt_self hε)
  let F : ℝ → ℝ := fun s => f (x + c * h * s) - s * (c * h * deriv f x)
  have hFderiv (s : ℝ) :
      HasDerivAt F (c * h * (deriv f (x + c * h * s) - deriv f x)) s := by
    have hout := (hf.differentiable (by norm_num) (x + c * h * s)).hasDerivAt
    have hin : HasDerivAt (fun s : ℝ => x + c * h * s) (c * h) s := by
      simpa using (hasDerivAt_const_mul (c * h) (x := s)).const_add x
    have hlin : HasDerivAt (fun s : ℝ => s * (c * h * deriv f x))
        (c * h * deriv f x) s := by
      convert (hasDerivAt_id s).mul_const (c * h * deriv f x) using 1 <;> simp
    convert hout.comp s hin |>.sub hlin using 1
    all_goals first | (funext u; rfl) | ring
  have hbound (s : ℝ) (hs : s ∈ Set.Ico (0 : ℝ) 1) :
      ‖c * h * (deriv f (x + c * h * s) - deriv f x)‖ ≤ h * (ε / 2) := by
    have hdist : dist (x + c * h * s) x < δ := by
      calc
        dist (x + c * h * s) x = c * h * s := by
          rw [Real.dist_eq, show x + c * h * s - x = c * h * s by ring,
            abs_of_nonneg (mul_nonneg (mul_pos hc hh).le hs.1)]
        _ ≤ c * h := by simpa using
          mul_le_mul_of_nonneg_left hs.2.le (mul_pos hc hh).le
        _ < δ := hch
    have hrew : c * h * (deriv f (x + c * h * s) - deriv f x) =
        h * (g (x + c * h * s) - g x) := by
      rw [hg, hg]
      ring
    calc
      ‖c * h * (deriv f (x + c * h * s) - deriv f x)‖ =
          ‖h * (g (x + c * h * s) - g x)‖ := congrArg norm hrew
      _ = h * dist (g (x + c * h * s)) (g x) := by
        simp only [norm_mul, Real.norm_eq_abs, abs_of_pos hh, Real.dist_eq]
      _ ≤ h * (c * (ε / (2 * c))) := mul_le_mul_of_nonneg_left (hclose hdist).le hh.le
      _ = h * (ε / 2) := by rw [hce]
  have hmv : ‖F 1 - F 0‖ ≤ h * (ε / 2) := by
    have H := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f := F) (f' := fun s => c * h * (deriv f (x + c * h * s) - deriv f x))
      (fun s _ => (hFderiv s).hasDerivWithinAt) hbound
    simpa using H
  calc
    dist (driftQuotient c f h x) (g x) = h⁻¹ * ‖F 1 - F 0‖ := by
      rw [Real.dist_eq, hg]
      simp only [driftQuotient, Real.coe_toNNReal h hh.le,
        ZeroAtInftyContinuousMap.smul_apply, ZeroAtInftyContinuousMap.sub_apply,
    smul_eq_mul, driftSemigroup_apply]
      change |h⁻¹ * (f (x + c * h) - f x) - c * deriv f x| =
        h⁻¹ * ‖F 1 - F 0‖
      have harg : h⁻¹ * (f (x + c * h) - f x) - c * deriv f x =
          h⁻¹ * (F 1 - F 0) := by
        norm_num [F]
        field_simp [ne_of_gt hh]
        ring
      rw [Real.norm_eq_abs, harg, abs_mul, abs_of_pos (inv_pos.mpr hh)]
    _ ≤ h⁻¹ * (h * (ε / 2)) := mul_le_mul_of_nonneg_left hmv (inv_nonneg.mpr hh.le)
    _ = ε / 2 := by field_simp [ne_of_gt hh]

/-- The full right-derivative graph of positive-speed drift is the `C¹` graph with `C₀`
derivative, not merely its smooth compactly supported core. -/
private theorem drift_full_right_derivative_graph {c : ℝ} (hc : 0 < c) (f g : C₀(ℝ, ℝ)) :
    Tendsto (driftQuotient c f) (𝓝[>] 0) (𝓝 g) ↔
      ContDiff ℝ 1 (f : ℝ → ℝ) ∧ ∀ x, g x = c * deriv f x := by
  constructor
  · exact contDiff_one_of_driftQuotient hc f g
  · rintro ⟨hf, hg⟩
    exact tendsto_driftQuotient_of_contDiff_one hc f g hf hg

private noncomputable def driftUnitTriple : BGW.Probability.Levy.RealLevyTriple :=
  ⟨1, 0, 0⟩

private noncomputable def driftUnitLaw : ℝ≥0 → ProbabilityMeasure ℝ :=
  fun t => diracProba t

private theorem driftUnitLaw_hsg :
    BGW.Probability.Levy.IsContinuousConvolutionSemigroup driftUnitLaw := by
  refine ⟨rfl, ?_, continuous_diracProba.comp NNReal.continuous_coe⟩
  intro s t
  change Measure.dirac ((s + t : ℝ≥0) : ℝ) =
    (Measure.dirac (s : ℝ)).conv (Measure.dirac t)
  rw [Measure.dirac_conv_dirac, NNReal.coe_add]

private theorem driftUnitLaw_hexp :
    BGW.Probability.Levy.HasLevyExponent driftUnitTriple driftUnitLaw := by
  intro t u
  change charFun (Measure.dirac (t : ℝ)) u = _
  rw [charFun_dirac]
  simp [driftUnitTriple, BGW.Probability.Levy.levyExponent]
  ring_nf

private theorem driftUnitLaw_integral (f : C₀(ℝ, ℝ)) (t : ℝ≥0) (x : ℝ) :
    (∫ y, f (x + y) ∂(driftUnitLaw t : Measure ℝ)) = f (x + (t : ℝ)) := by
  change (∫ y, f (x + y) ∂(Measure.dirac (t : ℝ))) = _
  rw [integral_dirac]

private theorem drift_smooth_core :
    IsGeneratorCoreOn (driftSemigroup 1) driftGenerator driftDomain ∧
      (∀ f g, Tendsto (driftQuotient 1 f) (𝓝[>] 0) (𝓝 g) →
        ∃ u : ℕ → C₀(ℝ, ℝ),
          (∀ k, u k ∈ BGW.Probability.Levy.levyCore) ∧ Tendsto u atTop (𝓝 f) ∧
            Tendsto (fun k => driftGenerator (u k)) atTop (𝓝 g)) ∧
      (∀ f, f ∈ BGW.Probability.Levy.levyCore → ∀ x, driftGenerator f x = deriv f x) ∧
      ∀ f, f ∈ BGW.Probability.Levy.levyCore → f ∈ driftDomain := by
  obtain ⟨S, A, μ, P, hμ, hop, hcore, hA, hP⟩ :=
    BGW.Probability.Levy.exists_levyFellerCore driftUnitTriple
      (by simp [driftUnitTriple, BGW.Probability.Levy.IsValidRealLevyTriple])
      driftUnitLaw driftUnitLaw_hsg driftUnitLaw_hexp
  have hSeq : S = driftSemigroup 1 := by
    cases S with
    | mk op op_zero op_add contractive stronglyContinuous =>
      congr 1
      funext t
      apply ContinuousLinearMap.ext
      intro f
      ext x
      rw [hop t f x, driftUnitLaw_integral]
      change f (x + (t : ℝ)) = f (x + (1 : ℝ) * (t : ℝ))
      simp
  subst S
  have hmem (f : C₀(ℝ, ℝ)) (hf : f ∈ BGW.Probability.Levy.levyCore) :
      f ∈ driftDomain := ⟨A f, hcore.semigroup_derivative f hf⟩
  have hAgen (f : C₀(ℝ, ℝ)) (hf : f ∈ BGW.Probability.Levy.levyCore) :
      A f = driftGenerator f :=
    tendsto_nhds_unique (hcore.semigroup_derivative f hf)
      (driftGenerator_spec (hmem f hf))
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun f hf => driftGenerator_spec hf, ?_⟩
    intro f g hfg
    obtain ⟨u, hu, huf, huA⟩ := hcore.graph_dense f g hfg
    refine ⟨u, fun k => hmem (u k) (hu k), huf, ?_⟩
    apply huA.congr'
    filter_upwards [] with k
    exact hAgen (u k) (hu k)
  · intro f g hfg
    obtain ⟨u, hu, huf, huA⟩ := hcore.graph_dense f g hfg
    refine ⟨u, hu, huf, ?_⟩
    apply huA.congr'
    filter_upwards [] with k
    exact hAgen (u k) (hu k)
  · intro f hf x
    rw [← hAgen f hf]
    simpa [BGW.Probability.Levy.levyGenerator, driftUnitTriple] using hA f hf x
  · exact hmem

private theorem drift_levyCore_limit : IsGeneratorCoreOn (driftSemigroup 1) driftGenerator
    BGW.Probability.Levy.levyCore := by
  constructor
  · intro f hf
    exact driftGenerator_spec (drift_smooth_core.2.2.2 f hf)
  · intro f g hfg
    exact drift_smooth_core.2.1 f g hfg

private theorem drift_generator_apply (f : C₀(ℝ, ℝ))
    (hf : f ∈ BGW.Probability.Levy.levyCore) (x : ℝ) :
    driftGenerator f x = deriv f x := drift_smooth_core.2.2.1 f hf x

private theorem drift_mem_domain (f : C₀(ℝ, ℝ))
    (hf : f ∈ BGW.Probability.Levy.levyCore) :
    ContDiff ℝ ∞ (f : ℝ → ℝ) ∧ HasCompactSupport f :=
  BGW.Probability.Levy.mem_levyTestSet_of_mem_levyCore f hf

private theorem drift_generator_scaled_levyCore (c : ℝ) (hc : 0 < c) :
    IsGeneratorOn (driftSemigroup c) (fun g => c • driftGenerator g)
      BGW.Probability.Levy.levyCore := by
  constructor
  intro f hf
  apply (drift_full_right_derivative_graph hc f (c • driftGenerator f)).2
  refine ⟨(drift_mem_domain f hf).1.of_le (by simp), fun x => ?_⟩
  simp [drift_generator_apply f hf]

private theorem drift_scaled_levyCore_limit (c : ℝ) (hc : 0 < c) :
    IsGeneratorCoreOn (driftSemigroup c) (fun g => c • driftGenerator g)
      BGW.Probability.Levy.levyCore := by
  constructor
  · exact (drift_generator_scaled_levyCore c hc).semigroup_derivative
  · intro f g hfg
    have hgraph := (drift_full_right_derivative_graph hc f g).1 hfg
    have hunit : Tendsto (driftQuotient 1 f) (𝓝[>] 0) (𝓝 (c⁻¹ • g)) :=
      (drift_full_right_derivative_graph zero_lt_one f (c⁻¹ • g)).2 <|
        ⟨hgraph.1, fun x => by
          simp only [ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul, one_mul]
          rw [hgraph.2 x, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]⟩
    obtain ⟨u, hu, huf, huA⟩ := drift_levyCore_limit.graph_dense f (c⁻¹ • g) hunit
    refine ⟨u, hu, huf, ?_⟩
    simpa [smul_smul, hc.ne'] using huA.const_smul c

private noncomputable def driftSpeed (n : ℕ) : ℝ := 1 + 1 / (n + 1 : ℝ)

private theorem driftSpeed_pos (n : ℕ) : 0 < driftSpeed n := by
  unfold driftSpeed
  positivity

private theorem driftSpeed_tendsto : Tendsto driftSpeed atTop (𝓝 1) := by
  change Tendsto (fun n : ℕ => (1 : ℝ) + 1 / (n + 1 : ℝ)) atTop (𝓝 1)
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

private theorem drift_convergence :
    StrongC0ConvergenceOnCompactTime (fun n => driftSemigroup (driftSpeed n))
      (driftSemigroup 1) := by
  apply strongC0ConvergenceOnCompactTime_of_generator_convergence
    (fun n => driftSemigroup (driftSpeed n)) (driftSemigroup 1)
    (fun n f => driftSpeed n • driftGenerator f) driftGenerator BGW.Probability.Levy.levyCore
    (fun n => drift_generator_scaled_levyCore (driftSpeed n) (driftSpeed_pos n))
    (by simpa using drift_scaled_levyCore_limit 1 zero_lt_one)
  intro f hf
  have heq (n : ℕ) : driftSpeed n • driftGenerator f - driftGenerator f =
      (driftSpeed n - 1) • driftGenerator f := by module
  simp_rw [heq, norm_smul]
  have hz : Tendsto (fun n => driftSpeed n - 1) atTop (𝓝 0) := by
    simpa using driftSpeed_tendsto.sub (tendsto_const_nhds (x := (1 : ℝ)))
  simpa using hz.norm.mul_const ‖driftGenerator f‖

private noncomputable def driftContinuous (c x : ℝ) {T : ℝ} :
    C(Set.Icc (0 : ℝ) T, ℝ) :=
  ⟨fun t => x + c * (t : ℝ), by fun_prop⟩

private theorem continuous_driftContinuous (c : ℝ) {T : ℝ} :
    Continuous (driftContinuous c (T := T)) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε, hε, fun y hy => ?_⟩
  apply lt_of_le_of_lt _ hy
  apply (ContinuousMap.dist_le dist_nonneg).2
  intro t
  change dist (y + c * (t : ℝ)) (x + c * (t : ℝ)) ≤ dist y x
  have heq : dist (y + c * (t : ℝ)) (x + c * (t : ℝ)) = dist y x := by
    simp [Real.dist_eq]
  exact heq.le

private noncomputable def driftPath (c x : ℝ) {T : ℝ} : D T ℝ :=
  ⟨driftContinuous c x, (driftContinuous c x).continuous.isCadlag⟩

private theorem driftPath_apply (c x : ℝ) {T : ℝ} (t : Set.Icc (0 : ℝ) T) :
    driftPath c x t = x + c * (t : ℝ) := rfl

private theorem drift_op_apply (c x : ℝ) (f : C₀(ℝ, ℝ)) (t : ℝ≥0) :
    (driftSemigroup c).op t f x = f (x + c * (t : ℝ)) := rfl

private theorem driftPath_zero_apply {T : ℝ} (x : ℝ) (t : Set.Icc (0 : ℝ) T) :
    driftPath 0 x t = x := by simp [driftPath_apply]

private theorem continuous_driftPath (c : ℝ) {T : ℝ} :
    Continuous (driftPath c (T := T)) := by
  apply LipschitzWith.continuous
  apply LipschitzWith.mk_one
  intro x y
  by_cases hT : 0 ≤ T
  · let t₀ : Set.Icc (0 : ℝ) T := ⟨0, le_rfl, hT⟩
    let _ : Nonempty (Set.Icc (0 : ℝ) T) := ⟨t₀⟩
    calc
      dist (driftPath c x) (driftPath c y) ≤ ⨆ t, dist (driftPath c x t) (driftPath c y t) :=
        dist_le_iSup_dist _ _
      _ = dist x y := by simp [driftPath, driftContinuous, Real.dist_eq]
  · have heq : driftPath c x (T := T) = driftPath c y (T := T) := by
      ext t
      exact (hT (t.2.1.trans t.2.2)).elim
    simp [heq]

private noncomputable def driftCylinderStep (c : ℝ) (q : ℝ≥0 × C₀(ℝ, ℝ))
    (acc : Option (ℝ≥0 × C₀(ℝ, ℝ))) : Option (ℝ≥0 × C₀(ℝ, ℝ)) :=
  some (q.1, match acc with
    | none => q.2
    | some r => q.2 * (driftSemigroup c).op (r.1 - q.1) r.2)

private theorem drift_cylinder_pairs (c : ℝ) {T : ℝ} (x : ℝ)
    (pairs : List (Set.Icc (0 : ℝ) T × C₀(ℝ, ℝ)))
    (hordered : pairs.Pairwise fun q r => q.1 ≤ r.1) :
    (pairs.map fun q => q.2 (driftPath c x q.1)).prod =
      match List.foldr (driftCylinderStep c) none
          (pairs.map fun q => ((q.1 : ℝ).toNNReal, q.2)) with
      | none => 1
      | some q => (driftSemigroup c).op q.1 q.2 x := by
  induction pairs with
  | nil => rfl
  | cons q pairs ih =>
      cases pairs with
      | nil =>
          simp [driftCylinderStep, driftPath_apply, drift_op_apply,
            Real.coe_toNNReal (q.1 : ℝ) q.1.2.1]
      | cons r pairs =>
          have hqr : q.1 ≤ r.1 := (List.pairwise_cons.1 hordered).1 r (by simp)
          have hqrNN : (q.1 : ℝ).toNNReal ≤ (r.1 : ℝ).toNNReal :=
            Real.toNNReal_mono (by exact_mod_cast hqr)
          have htail := ih (List.pairwise_cons.1 hordered).2
          let S := driftSemigroup c
          let t := (q.1 : ℝ).toNNReal
          let u := (r.1 : ℝ).toNNReal
          have hstep (g : C₀(ℝ, ℝ)) :
              q.2 (driftPath c x q.1) * S.op u g x =
                S.op t (q.2 * S.op (u - t) g) x := by
            have hcomp := S.op_add (u - t) t g
            rw [tsub_add_cancel_of_le hqrNN] at hcomp
            rw [hcomp]
            simp only [S, t, drift_op_apply, driftPath_apply, ZeroAtInftyContinuousMap.mul_apply,
              Real.coe_toNNReal (q.1 : ℝ) q.1.2.1]
          simp only [List.map_cons, List.prod_cons, List.foldr_cons] at htail ⊢
          cases hfold : List.foldr (driftCylinderStep c) none
              (pairs.map fun q => ((q.1 : ℝ).toNNReal, q.2)) <;>
            simp only [hfold, driftCylinderStep] at htail ⊢ <;>
            rw [htail] <;> exact hstep _

private theorem pairwise_driftZip {T : ℝ} (times : List (Set.Icc (0 : ℝ) T))
    (functions : List C₀(ℝ, ℝ)) (hlength : times.length = functions.length)
    (hordered : times.Pairwise (· ≤ ·)) :
    (times.zip functions).Pairwise fun q r => q.1 ≤ r.1 := by
  induction times generalizing functions with
  | nil => simp
  | cons q times ih =>
      cases functions with
      | nil => cases hlength
      | cons f functions =>
          rw [List.zip_cons_cons, List.pairwise_cons]
          refine ⟨?_, ih functions (by simpa using hlength) (List.pairwise_cons.1 hordered).2⟩
          intro r hr
          exact (List.pairwise_cons.1 hordered).1 r.1 (List.of_mem_zip hr).1

private noncomputable def driftProbability (c x : ℝ) {T : ℝ} :
    ProbabilityMeasure (D T ℝ) := diracProba (driftPath c x)

private theorem driftProbability_toMeasure (c x : ℝ) {T : ℝ} :
    (driftProbability (T := T) c x : Measure (D T ℝ)) = Measure.dirac (driftPath c x) := rfl

private noncomputable def driftPathLaw (c : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    HasFellerPathLaw (driftSemigroup c) (T := T) where
  horizon_nonneg := hT
  pathLaw x := (driftProbability (T := T) c x : ProbabilityMeasure (D T ℝ))
  measurable_pathLaw :=
    (Measure.measurable_dirac.comp (continuous_driftPath c).measurable).subtype_mk
  start_law x := by
    change (Measure.dirac (driftPath c x)).map
      (fun p => p ⟨0, le_rfl, hT⟩) = Measure.dirac x
    rw [Measure.map_dirac' (measurable_eval _)]
    simp [driftPath, driftContinuous]
  markov := by
    apply (fellerMarkovCompatible_iff_cylinders (driftSemigroup c)
      (driftProbability (T := T) c)).2
    intro x times functions hlength hordered
    rw [driftProbability_toMeasure (T := T), integral_dirac]
    have h := drift_cylinder_pairs c x (times.zip functions)
      (pairwise_driftZip times functions hlength hordered)
    conv_rhs =>
      pattern List.foldr _ _ _
      arg 1
      equals driftCylinderStep c =>
        funext q acc
        cases acc <;> rfl
    generalize List.foldr (driftCylinderStep c) none
      ((times.zip functions).map fun q => ((q.1 : ℝ).toNNReal, q.2)) = result at h ⊢
    cases result <;> exact h

private noncomputable def driftStart (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

private theorem driftStart_tendsto : Tendsto driftStart atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) atTop (𝓝 0)
  simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

private theorem drift_pathLaw_convergence :
    Tendsto (fun n => (driftPathLaw (driftSpeed n) (show 0 ≤ (1 : ℝ) by norm_num)).pathLaw
      (driftStart n)) atTop
      (𝓝 ((driftPathLaw 1 (show 0 ≤ (1 : ℝ) by norm_num)).pathLaw 0)) := by
  exact tendsto_pathLaw_of_strongC0ConvergenceOnCompactTime
    (fun n => driftSemigroup (driftSpeed n)) (driftSemigroup 1)
    (fun n => driftPathLaw (driftSpeed n) (show 0 ≤ (1 : ℝ) by norm_num))
    (driftPathLaw 1 (show 0 ≤ (1 : ℝ) by norm_num)) drift_convergence driftStart_tendsto

private theorem drift_pathLaws_pairwiseDistinct :
    Pairwise fun m n => (driftPathLaw (driftSpeed m) (show 0 ≤ (1 : ℝ) by norm_num)).pathLaw
      (driftStart m) ≠
      (driftPathLaw (driftSpeed n) (show 0 ≤ (1 : ℝ) by norm_num)).pathLaw (driftStart n) := by
  intro m n hmn heq
  have hp : driftPath (driftSpeed m) (driftStart m) = driftPath (driftSpeed n) (driftStart n) :=
    injective_diracProba (show driftProbability (T := 1) (driftSpeed m) (driftStart m) =
      driftProbability (T := 1) (driftSpeed n) (driftStart n) from heq)
  have hstart := congrArg (fun p : D 1 ℝ => p ⟨0, by norm_num⟩) hp
  have hreal : (m + 1 : ℝ) = (n + 1 : ℝ) := by
    simp only [driftPath_apply, mul_zero, add_zero] at hstart
    change driftStart m = driftStart n at hstart
    change (1 / (m + 1 : ℝ)) = (1 / (n + 1 : ℝ)) at hstart
    exact inv_injective (by simpa only [one_div] using hstart)
  have hn1 : m + 1 = n + 1 := by exact_mod_cast hreal
  have : m = n := by omega
  exact hmn this

private theorem drift_two_time_cylinder (c x : ℝ) :
    (∫ p, (([⟨0, by norm_num⟩, ⟨1, by norm_num⟩].zip [narrowBumpC0, narrowBumpC0]).map
      fun q : Set.Icc (0 : ℝ) 1 × C₀(ℝ, ℝ) => q.2 (p q.1)).prod
      ∂((driftPathLaw c (show 0 ≤ (1 : ℝ) by norm_num)).pathLaw x : Measure (D 1 ℝ))) =
      narrowBumpC0 x * narrowBumpC0 (x + c) := by
  rw [show (driftPathLaw c (show 0 ≤ (1 : ℝ) by norm_num)).pathLaw x =
    driftProbability (T := 1) c x from rfl, driftProbability_toMeasure (T := 1)]
  change (∫ p, (([⟨0, by norm_num⟩, ⟨1, by norm_num⟩].zip
    [narrowBumpC0, narrowBumpC0]).map fun q : Set.Icc (0 : ℝ) 1 × C₀(ℝ, ℝ) =>
    q.2 (p q.1)).prod ∂(Measure.dirac (driftPath c x) : Measure (D 1 ℝ))) = _
  rw [integral_dirac]
  simp [driftPath_apply]

private theorem drift_limit_terminal_bump_ne_zero :
    (∫ p, narrowBumpC0 (p ⟨1, by norm_num⟩)
      ∂((driftPathLaw 1 (show 0 ≤ (1 : ℝ) by norm_num)).pathLaw 0 : Measure (D 1 ℝ))) ≠ 0 := by
  rw [show (driftPathLaw 1 (show 0 ≤ (1 : ℝ) by norm_num)).pathLaw 0 =
    driftProbability (T := 1) 1 0 from rfl, driftProbability_toMeasure (T := 1)]
  change (∫ p, narrowBumpC0 (p ⟨1, by norm_num⟩)
    ∂(Measure.dirac (driftPath 1 0) : Measure (D 1 ℝ))) ≠ 0
  rw [integral_dirac]
  have hone : narrowBumpC0 (1 : ℝ) = 1 := narrowBump.one_of_mem_closedBall (by
    simp [narrowBump])
  rw [show driftPath 1 0 ⟨1, by norm_num⟩ = 1 by simp [driftPath_apply], hone]
  norm_num

private theorem positive_constant_drift_pathLaw_convergence :
    Tendsto (fun _ : ℕ => (driftPathLaw 1 (show 0 ≤ (1 : ℝ) by norm_num)).pathLaw 0) atTop
      (𝓝 ((driftPathLaw 1 (show 0 ≤ (1 : ℝ) by norm_num)).pathLaw 0)) := by
  exact tendsto_pathLaw_of_strongC0ConvergenceOnCompactTime
    (fun _ => driftSemigroup 1) (driftSemigroup 1)
    (fun _ => driftPathLaw 1 (show 0 ≤ (1 : ℝ) by norm_num))
    (driftPathLaw 1 (show 0 ≤ (1 : ℝ) by norm_num))
    (constant_convergence (driftSemigroup 1)) tendsto_const_nhds

private theorem not_jumpProcess_containment :
    ¬ PathLawCompactContainment (fun n => (jumpPathLaw n).pathLaw 0) := by
  have hexp : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  let _ : IsProbabilityMeasure uniformizedClockLaw := isProbabilityMeasure_uniformizedClockLaw
  intro hcont
  have hraw : PathLawCompactContainment jumpProcessProbability := by
    simpa only [jumpPathLaw_zero_start] using hcont
  obtain ⟨K, hK, hbound⟩ := hraw ((1 - Real.exp (-1)) / 2) (half_pos hexp)
  have hKfin : K.Finite := hK.finite_of_discrete
  obtain ⟨M, hM⟩ := hKfin.bddAbove
  obtain ⟨n, hnM, hn⟩ := (eventually_ge_atTop (M + 1)).and hbound |>.exists
  have hcount_zero :
      (Measure.map (fun clock => clockCount clock 1) uniformizedClockLaw).real {0} =
        Real.exp (-1) := by
    simpa [UniformizationAux.clockLaw, uniformizedClockLaw] using
      (UniformizationAux.count_real_singleton_zero (a := (1 : ℝ)) zero_le_one)
  let _ : IsProbabilityMeasure (Measure.map (fun clock => clockCount clock 1)
      uniformizedClockLaw) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_clockCount 1).aemeasurable).2
      isProbabilityMeasure_uniformizedClockLaw
  have hcount_nonzero :
      (Measure.map (fun clock => clockCount clock 1) uniformizedClockLaw).real ({0}ᶜ) =
        1 - Real.exp (-1) := by
    rw [measureReal_compl (measurableSet_singleton 0), hcount_zero, probReal_univ]
  have hsubset : {clock | clockCount clock 1 ≠ 0} ≤ᵐ[uniformizedClockLaw]
      (jumpProcessPath n) ⁻¹' {p : D 1 ℕ | ∃ t, p t ∉ K} := by
    filter_upwards [ae_goodClock] with clock hclock hcount
    refine ⟨⟨1, by norm_num⟩, ?_⟩
    rw [jumpProcess_terminal n hclock]
    intro hmem
    have hle : clockCount clock 1 * n ≤ M := hM hmem
    have hone : 1 ≤ clockCount clock 1 := Nat.one_le_iff_ne_zero.mpr hcount
    have hmul : n ≤ clockCount clock 1 * n := by
      simpa using Nat.mul_le_mul_right n hone
    omega
  have hlarge : 1 - Real.exp (-1) ≤
      ((jumpProcessProbability n : ProbabilityMeasure (D 1 ℕ)) : Measure (D 1 ℕ)).real
        {p | ∃ t, p t ∉ K} := by
    calc
      _ = (Measure.map (fun clock => clockCount clock 1) uniformizedClockLaw).real ({0}ᶜ) :=
        hcount_nonzero.symm
      _ = uniformizedClockLaw.real {clock | clockCount clock 1 ≠ 0} := by
        rw [map_measureReal_apply (measurable_clockCount 1) (measurableSet_singleton 0).compl]
        rfl
      _ ≤ uniformizedClockLaw.real ((jumpProcessPath n) ⁻¹' {p : D 1 ℕ | ∃ t, p t ∉ K}) := by
        have hle : uniformizedClockLaw {clock | clockCount clock 1 ≠ 0} ≤
            uniformizedClockLaw ((jumpProcessPath n) ⁻¹' {p : D 1 ℕ | ∃ t, p t ∉ K}) :=
          measure_mono_ae hsubset
        have htop : uniformizedClockLaw ((jumpProcessPath n) ⁻¹'
            {p : D 1 ℕ | ∃ t, p t ∉ K}) ≠ (∞ : ℝ≥0∞) := measure_ne_top _ _
        exact ENNReal.toReal_mono htop hle
      _ ≤ _ := measureReal_le_map_apply (measurable_jumpProcessPath n) _
  have hnreal :
      ((jumpProcessProbability n : ProbabilityMeasure (D 1 ℕ)) : Measure (D 1 ℕ)).real
        {p | ∃ t, p t ∉ K} ≤ (1 - Real.exp (-1)) / 2 := by
    have H := ENNReal.toReal_mono ENNReal.ofReal_ne_top hn
    simpa only [measureReal_def, ENNReal.toReal_ofReal (half_pos hexp).le] using H
  exact (not_le_of_gt (half_lt_self hexp)) (hlarge.trans hnreal)

end BGW.Probability.Feller
