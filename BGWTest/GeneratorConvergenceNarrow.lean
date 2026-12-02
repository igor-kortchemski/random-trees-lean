/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.TimeChange.LogJumpGenerator
public import Mathlib.Probability.Distributions.Gaussian.Real

import BGW.Probability.Levy.FellerCore
import BGW.Probability.NNReal
import Mathlib.Data.NNRat.Encodable
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.Measure.DiracProba

/-!
# Narrow consumer for generator convergence

This consumer exercises the public generic and [BertoinKortchemski2016] interfaces without importing
their combined interface, including a nonzero smooth compactly supported test function and
nonconstant starts.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal NNReal Topology ProbabilityTheory ZeroAtInfty

open BGW.Skorokhod BGW.Probability BGW.Analysis.RegularVariation
open BGW.Probability.Feller BGW.Probability.TimeChange

private noncomputable def narrowBumpData : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, by norm_num, by norm_num⟩

/-- A smooth compactly supported real test, with its construction hidden. -/
@[no_expose] noncomputable def narrowBumpC0 : C₀(ℝ, ℝ) where
  toFun := narrowBumpData
  continuous_toFun := narrowBumpData.continuous
  zero_at_infty' := narrowBumpData.hasCompactSupport.is_zero_at_infty

/-- The smooth compactly supported consumer test is nonzero. -/
theorem narrowBumpC0_ne_zero : narrowBumpC0 ≠ 0 := by
  intro h
  have hvalue := congrArg (fun f : C₀(ℝ, ℝ) => f 0) h
  have hone : narrowBumpC0 0 = 1 := narrowBumpData.one_of_mem_closedBall (by
    simp [narrowBumpData])
  rw [hone] at hvalue
  norm_num at hvalue

/-- The same nonzero test belongs to the public [BertoinKortchemski2016] core. -/
theorem narrowBump_mem_smoothCompactSupportCore : narrowBumpC0 ∈ smoothCompactSupportCore := by
  apply mem_smoothCompactSupportCore_of_mem_smoothCompactSupportTestSet
  exact ⟨narrowBumpData.contDiff, narrowBumpData.hasCompactSupport⟩

/-- The public zero-jump and zero-generator conventions are available from the
[BertoinKortchemski2016] module. -/
theorem generatorConvergenceNarrow_zero (data : LogJumpGeneratorData) (P : Kernel ℕ ℕ) :
    logRatioJumpLaw P 0 = 0 ∧ compoundGenerator data 0 (fun _ => 0) 0 = 0 := by
  exact ⟨logRatioJumpLaw_zero P, compoundGenerator_zero data _ _⟩

/-- Integer interpolation has zero fractional weight and no successor contribution. -/
theorem generatorConvergenceNarrow_integer (data : LogJumpGeneratorData) (f : ℝ → ℝ) :
    interpFraction 1 (Real.log 2) = 0 ∧
      interpGenerator data 1 f (Real.log 2) =
        compoundGenerator data (interpFloor 1 (Real.log 2)) f (Real.log 2) := by
  have h : ∃ j : ℕ, ((1 : ℕ) : ℝ) * Real.exp (Real.log 2) = (j : ℝ) := by
    refine ⟨2, ?_⟩
    norm_num only [Nat.cast_one, one_mul]
    exact Real.exp_log (by norm_num)
  exact ⟨interpFraction_of_integer 1 _ h, interpGenerator_of_integer data 1 f _ h⟩

/-- Invalid Lévy data with a forbidden atom at zero. -/
@[no_expose] noncomputable def narrowInvalidData (P : Kernel ℕ ℕ) : LogJumpGeneratorData where
  P := P
  a := 0
  Pi := Measure.dirac 0
  b := 0
  σ := 0

private theorem narrowInvalidData_not_valid (P : Kernel ℕ ℕ) :
    ¬validLevyData (narrowInvalidData P) := by
  intro h
  have hzero := h.1
  simp [narrowInvalidData] at hzero

/-- The invalid-Lévy branch is the zero-path Dirac law. -/
theorem generatorConvergenceNarrow_invalid (P : Kernel ℕ ℕ) (x : ℝ) :
    levyLocalLaw (narrowInvalidData P) x = ⟨Measure.dirac DLoc.zero, inferInstance⟩ :=
  levyLocalLaw_of_not_valid _ _ (narrowInvalidData_not_valid P)

private noncomputable def driftMap (c : ℝ) (t : ℝ≥0) : CocompactMap ℝ ℝ :=
  (Homeomorph.addRight (c * (t : ℝ))).toCocompactMap

private noncomputable def driftOp (c : ℝ) (t : ℝ≥0) :
    C₀(ℝ, ℝ) →L[ℝ] C₀(ℝ, ℝ) :=
  (ZeroAtInftyContinuousMap.compLinearMap (R := ℝ) (driftMap c t)).mkContinuous 1
    (fun f => by
      change ‖f.toBCF.compContinuous (driftMap c t).toContinuousMap‖ ≤ 1 * ‖f.toBCF‖
      simpa using BoundedContinuousFunction.norm_compContinuous_le
        f.toBCF (driftMap c t).toContinuousMap)

/-- The translation semigroup at a fixed speed, with its implementation hidden. -/
@[no_expose] noncomputable def driftSemigroup (c : ℝ) : C0FellerSemigroup ℝ where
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

/-- The chosen full right derivative of a drift semigroup. -/
@[no_expose] noncomputable def driftGenerator (f : C₀(ℝ, ℝ)) : C₀(ℝ, ℝ) := by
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

/-- The varying speeds `1 + 1 / (n + 1)`. -/
@[no_expose] noncomputable def driftSpeed (n : ℕ) : ℝ := 1 + 1 / (n + 1 : ℝ)
private theorem driftSpeed_pos (n : ℕ) : 0 < driftSpeed n := by
  unfold driftSpeed
  positivity

private theorem driftSpeed_tendsto : Tendsto driftSpeed atTop (𝓝 1) := by
  change Tendsto (fun n : ℕ => (1 : ℝ) + 1 / (n + 1 : ℝ)) atTop (𝓝 1)
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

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

/-- Deterministic path laws for translations at a fixed speed. -/
@[no_expose] noncomputable def driftPathLaw (c : ℝ) {T : ℝ} (hT : 0 ≤ T) :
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


/-- The varying starts `1 / (n + 1)`. -/
@[no_expose] noncomputable def driftStart (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

private theorem driftStart_tendsto : Tendsto driftStart atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) atTop (𝓝 0)
  simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)


private theorem narrowBumpC0_mem_levyCore :
    narrowBumpC0 ∈ BGW.Probability.Levy.levyCore := by
  apply BGW.Probability.Levy.mem_levyCore_of_mem_levyTestSet
  exact ⟨narrowBumpData.contDiff, narrowBumpData.hasCompactSupport⟩

private theorem narrowDriftGenerator_ne_zero : driftGenerator narrowBumpC0 ≠ 0 := by
  intro hzero
  have hderiv (x : ℝ) : deriv (narrowBumpC0 : ℝ → ℝ) x = 0 := by
    rw [← drift_generator_apply narrowBumpC0 narrowBumpC0_mem_levyCore x, hzero]
    rfl
  have hdiff : Differentiable ℝ (narrowBumpC0 : ℝ → ℝ) :=
    narrowBumpData.contDiff.differentiable (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hconst : narrowBumpC0 0 = narrowBumpC0 3 :=
    is_const_of_deriv_eq_zero hdiff hderiv 0 3
  have hone : narrowBumpC0 0 = 1 := narrowBumpData.one_of_mem_closedBall (by
    simp [narrowBumpData])
  have hout : narrowBumpC0 3 = 0 := by
    by_contra hne
    have hne' : narrowBumpData 3 ≠ 0 := hne
    have hmem : (3 : ℝ) ∈ Function.support narrowBumpData :=
      Function.mem_support.mpr hne'
    rw [narrowBumpData.support_eq] at hmem
    norm_num [narrowBumpData, Real.dist_eq] at hmem
  change narrowBumpC0 0 = narrowBumpC0 3 at hconst
  rw [hone, hout] at hconst
  norm_num at hconst

private theorem narrowDrift_generator_convergence :
    ∀ f, f ∈ BGW.Probability.Levy.levyCore →
      Tendsto (fun n => ‖driftSpeed n • driftGenerator f - driftGenerator f‖)
        atTop (𝓝 0) := by
  intro f hf
  have heq (n : ℕ) : driftSpeed n • driftGenerator f - driftGenerator f =
      (driftSpeed n - 1) • driftGenerator f := by module
  simp_rw [heq, norm_smul]
  have hs := driftSpeed_tendsto
  have hz : Tendsto (fun n => driftSpeed n - 1) atTop (𝓝 0) := by
    simpa using hs.sub (tendsto_const_nhds (x := (1 : ℝ)))
  simpa using hz.norm.mul_const ‖driftGenerator f‖

private theorem narrowDrift_error_ne_zero :
    ‖driftSpeed 0 • driftGenerator narrowBumpC0 - driftGenerator narrowBumpC0‖ ≠ 0 := by
  have heq : driftSpeed 0 • driftGenerator narrowBumpC0 - driftGenerator narrowBumpC0 =
      driftGenerator narrowBumpC0 := by
    norm_num [driftSpeed]
    module
  rw [heq]
  exact norm_ne_zero_iff.mpr narrowDriftGenerator_ne_zero

/-- Translation semigroups with speeds `1 + 1 / (n + 1)` exercise a genuinely changing
generator on the common smooth core, while the deterministic starts `1 / (n + 1)` converge. The
index-zero error on the nonzero bump is nonzero, so this is not a constant-generator fixture. -/
theorem generatorConvergenceNarrow_generic :
    Tendsto (fun n => (driftPathLaw (driftSpeed n)
      (show 0 ≤ (1 : ℝ) by norm_num)).pathLaw (driftStart n)) atTop
      (𝓝 ((driftPathLaw 1 (show 0 ≤ (1 : ℝ) by norm_num)).pathLaw 0)) ∧
    ‖driftSpeed 0 • driftGenerator narrowBumpC0 - driftGenerator narrowBumpC0‖ ≠ 0 := by
  constructor
  · exact tendsto_pathLaw_of_generator_convergence
      (fun n => driftSemigroup (driftSpeed n)) (driftSemigroup 1)
      (fun n => driftPathLaw (driftSpeed n) (show 0 ≤ (1 : ℝ) by norm_num))
      (driftPathLaw 1 (show 0 ≤ (1 : ℝ) by norm_num))
      (fun n f => driftSpeed n • driftGenerator f) driftGenerator
      BGW.Probability.Levy.levyCore
      (fun n => drift_generator_scaled_levyCore (driftSpeed n) (driftSpeed_pos n))
      (by simpa using drift_scaled_levyCore_limit 1 zero_lt_one)
      driftStart_tendsto narrowDrift_generator_convergence
  · exact narrowDrift_error_ne_zero

/-- Every selected total [BertoinKortchemski2016] path remains a regular absorbed path, even for the
accumulating-hold
input whose pre-regularized value is the cemetery fallback. -/
theorem generatorConvergenceNarrow_accumulatingHolds_regular
    (data : LogJumpGeneratorData) (hdata : data.Valid) (n : ℕ) (x : ℝ) (T : ℝ≥0) :
    IsCadlag ((minimalCemeteryProcess data hdata n x).path T
      ((fun k : ℕ => if k % 2 = 0 then (0 : WithTop ℝ) else 1), fun _ => 0)).1 ∧
      ∀ s t, ((minimalCemeteryProcess data hdata n x).path T
        ((fun k : ℕ => if k % 2 = 0 then (0 : WithTop ℝ) else 1), fun _ => 0)).1 s = ⊤ →
        s ≤ t → ((minimalCemeteryProcess data hdata n x).path T
          ((fun k : ℕ => if k % 2 = 0 then (0 : WithTop ℝ) else 1), fun _ => 0)).1 t = ⊤ := by
  exact (minimalCemeteryProcess data hdata n x).path T
      ((fun k : ℕ => if k % 2 = 0 then (0 : WithTop ℝ) else 1), fun _ => 0) |>.2

/-- A direct external application of the ordinary cemetery Dynkin identity. -/
theorem generatorConvergenceNarrow_cemeteryDynkin_apply
    (data : LogJumpGeneratorData) (n : ℕ) (x : ℝ) (T : ℝ≥0)
    (μ : ProbabilityMeasure (CemeteryPath (T : ℝ)))
    (hDynkin : CemeteryDynkin data n x T μ) (f : ℝ → ℝ) (hf : f ∈ smoothCompactSupportTestSet)
    (t : Set.Icc (0 : ℝ) (T : ℝ))
    (hvalue : Integrable (fun p : CemeteryPath (T : ℝ) => ((p.1 t).recTopCoe 0 f : ℝ))
      (μ : Measure (CemeteryPath (T : ℝ))))
    (hgenerator : Integrable (fun q : ℝ × CemeteryPath (T : ℝ) =>
      ((q.2.1 ⟨max 0 (min q.1 T), le_max_left _ _,
        max_le T.coe_nonneg (min_le_right _ _)⟩).recTopCoe 0
          (interpGenerator data n f) : ℝ))
      ((volume.restrict (Icc 0 t.1)).prod
        (μ : Measure (CemeteryPath (T : ℝ))))) :
    (∫ p, (p.1 t).recTopCoe 0 f ∂(μ : Measure (CemeteryPath (T : ℝ)))) - f x =
      ∫ r in Icc 0 t.1, ∫ p, (p.1 ⟨max 0 (min r T), le_max_left _ _,
        max_le T.coe_nonneg (min_le_right _ _)⟩).recTopCoe 0 (interpGenerator data n f)
        ∂(μ : Measure (CemeteryPath (T : ℝ))) := by
  exact cemeteryDynkin_apply data n x T μ hDynkin f hf t hvalue hgenerator

/-- A direct external application of the ordinary real-path Dynkin identity. -/
theorem generatorConvergenceNarrow_realDynkin_apply
    (data : LogJumpGeneratorData) (n : ℕ) (x : ℝ) (T : ℝ≥0)
    (μ : ProbabilityMeasure (D (T : ℝ) ℝ)) (hDynkin : RealDynkin data n x T μ)
    (f : ℝ → ℝ) (hf : f ∈ smoothCompactSupportTestSet) (t : Set.Icc (0 : ℝ) (T : ℝ))
    (hvalue : Integrable (fun p : D (T : ℝ) ℝ => f (p t)) (μ : Measure (D (T : ℝ) ℝ)))
    (hgenerator : Integrable (fun q : ℝ × D (T : ℝ) ℝ =>
      interpGenerator data n f
        (q.2 ⟨max 0 (min q.1 T), le_max_left _ _,
          max_le T.coe_nonneg (min_le_right _ _)⟩))
      ((volume.restrict (Icc 0 t.1)).prod (μ : Measure (D (T : ℝ) ℝ)))) :
    (∫ p, f (p t) ∂(μ : Measure (D (T : ℝ) ℝ))) - f x =
      ∫ r in Icc 0 t.1, ∫ p, interpGenerator data n f
        (p ⟨max 0 (min r T), le_max_left _ _, max_le T.coe_nonneg (min_le_right _ _)⟩)
        ∂(μ : Measure (D (T : ℝ) ℝ)) := by
  exact realDynkin_apply data n x T μ hDynkin f hf t hvalue hgenerator

/-- The actual theorem at `M = K = 1`, with both [BertoinKortchemski2016] adapters supplying its
interfaces. -/
theorem generatorConvergenceNarrow_lamperti_M1_K1
    (data : LogJumpGeneratorData) [IsMarkovKernel data.P]
    (hdata : data.Valid) (hA1 : scaledJumpRatioVagueConvergence data) (hA2 : scaledTruncatedLogJumpMomentsConverge data)
    (hpos : ∀ j, 1 ≤ j → 0 < data.a j) {β γ δ H p c : ℝ}
    (hrv : RegularlyVaryingSeq γ data.a) (hmono : Monotone data.a)
    (hγ : 0 < γ) (hH : 0 ≤ H) (hδ : 0 < δ) (hδγ : δ < γ)
    (hpβ : IsFosterExponentPair p β) (hc : 0 < c)
    (hintegrable : ∀ j, 1 < j → Integrable (fun k => data.a k ^ p) (data.P j))
    (hdrift : ∀ j, 1 < j →
      (∫ k, data.a k ^ p ∂data.P j) - data.a j ^ p ≤ -c * data.a j ^ (p - 1))
    (haccess : ∀ j, 1 < j → j ≤ 1 → ∃ r : ℕ, 0 <
      (canonicalChainMeasure data.P j).real {x | ∃ k ≤ r, x k ∈ Iic 1})
    {Ω₀ : Type} [MeasurableSpace Ω₀] (ν : ProbabilityMeasure Ω₀) {x₀ : Ω₀ → DLoc}
    (hx₀ : Measurable x₀) (hdecay₀ : ∀ (w : Ω₀), Tendsto (x₀ w).1 atTop atBot)
    (hfin₀ : ∀ᵐ w ∂(ν : Measure Ω₀), exponentialClockLifetime γ (x₀ w).1 ≠ ⊤)
    (hlimit : ν.map x₀ = levyLocalLaw data 0)
    (hendpoint : ∀ T : ℝ≥0, ∀ᵐ w ∂(ν : Measure Ω₀),
      0 < H → H < exponentialClock γ (x₀ w).1 T →
        ContinuousAt (x₀ w).1 (boundedExponentialClockInverse γ (x₀ w).1 T H))
    (hcap : ∀ T : ℝ≥0, ∀ᵐ w ∂(ν : Measure Ω₀),
      0 < H → H = exponentialClock γ (x₀ w).1 T →
        ContinuousWithinAt (x₀ w).1 (Iio T) T) :
    ∃ (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n))
      (C : (n : ℕ) → LampertiCoupling (Ω n) data.P data.a n),
        Tendsto (fun n => (C n).law.map (fun w => ((C n).floorPath 1 H w,
          (extendedAbsorptionTime (fun k (x : ℕ → ℕ) => x k) 1 ((C n).chain w)).toReal /
            data.a n))) atTop
          (𝓝 (ν.map (fun w => (absorbedExpPath (x₀ w) γ (hdecay₀ w) H,
            (exponentialClockLifetime γ (x₀ w).1).toReal)))) := by
  classical
  have hnonexplosive := orbitwise_nonsummable_inv_rates data hdata hA1 hA2 hpos
  let hExist (n : ℕ) := exists_lampertiCoupling (a := data.a) hpos hnonexplosive n
  let Ω (n : ℕ) := Classical.choose (hExist n)
  let _ (n : ℕ) : MeasurableSpace (Ω n) := Classical.choose (Classical.choose_spec (hExist n))
  let C : (n : ℕ) → LampertiCoupling (Ω n) data.P data.a n := fun n =>
    Classical.choice (Classical.choose_spec (Classical.choose_spec (hExist n)))
  have hrl := logPath_restrict_tendsto_of_canonical data hdata hA1 hA2 hpos C 1
    ν hx₀ hlimit
  refine ⟨Ω, inferInstance, C, ?_⟩
  exact tendsto_lamperti_path_and_absorptionTime C (K := 1) (M := 1) le_rfl
    hrv hmono hpos hγ hH hδ hδγ hpβ hc hdata.2.2.1 hintegrable hdrift haccess
    ν hx₀ hdecay₀ hfin₀ hrl hendpoint hcap

/-- A direct external application of the stopped cemetery Dynkin identity. -/
theorem generatorConvergenceNarrow_stoppedDynkin_apply
    (data : LogJumpGeneratorData) (n : ℕ) (x : ℝ) (T : ℝ≥0)
    (μ : ProbabilityMeasure (CemeteryPath (T : ℝ)))
    (hDynkin : CemeteryStoppedDynkin data n x T μ)
    (τ : CemeteryPath (T : ℝ) → Set.Icc (0 : ℝ) (T : ℝ)) (hτ : Measurable τ)
    (hstop : IsStoppingTime (cemeteryFiltration (T : ℝ))
      (fun p => (τ p : WithTop (Set.Icc (0 : ℝ) (T : ℝ)))))
    (f : ℝ → ℝ) (hf : f ∈ smoothCompactSupportTestSet)
    (hvalue : Integrable (fun p : CemeteryPath (T : ℝ) =>
      ((p.1 (τ p)).recTopCoe 0 f : ℝ))
      (μ : Measure (CemeteryPath (T : ℝ))))
    (hgenerator : Integrable (fun p : CemeteryPath (T : ℝ) => ∫ r in Icc 0 (τ p).1,
      ((p.1 ⟨max 0 (min r T), le_max_left _ _,
        max_le T.coe_nonneg (min_le_right _ _)⟩).recTopCoe 0 (interpGenerator data n f) : ℝ))
      (μ : Measure (CemeteryPath (T : ℝ)))) :
    (∫ p, (p.1 (τ p)).recTopCoe 0 f ∂(μ : Measure (CemeteryPath (T : ℝ)))) - f x =
      ∫ p, (∫ r in Icc 0 (τ p).1, (p.1 ⟨max 0 (min r T), le_max_left _ _,
        max_le T.coe_nonneg (min_le_right _ _)⟩).recTopCoe 0 (interpGenerator data n f))
        ∂(μ : Measure (CemeteryPath (T : ℝ))) := by
  exact cemeteryStoppedDynkin_apply data n x T μ hDynkin τ hτ hstop f hf hvalue hgenerator

private def narrowGridOne : Icc (0 : ℝ) 2 := ⟨1, by norm_num, by norm_num⟩

private def narrowGridTwo : Icc (0 : ℝ) 2 := ⟨2, by norm_num, le_rfl⟩

private def narrowCappedCemeteryPath : CemeteryPath 2 :=
  ⟨fun t => ((min (t : ℝ) 1 : ℝ) : WithTop ℝ),
    (WithTop.continuous_coe.comp (continuous_subtype_val.min continuous_const)).isCadlag,
    by simp⟩

private def narrowLinearCemeteryPath : CemeteryPath 2 :=
  ⟨fun t => ((t : ℝ) : WithTop ℝ),
    (WithTop.continuous_coe.comp continuous_subtype_val).isCadlag,
    by simp⟩

/-- The concrete exit time on the two-point grid. -/
@[no_expose] noncomputable def narrowTwoPointExit (p : CemeteryPath 2) :
    Icc (0 : ℝ) 2 :=
  if p.1 narrowGridOne ∉ Icc ((-1 : ℝ) : WithTop ℝ) ((1 : ℝ) : WithTop ℝ) then
    narrowGridOne else narrowGridTwo

private theorem narrowTwoPointExit_measurable : Measurable narrowTwoPointExit := by
  classical
  let s : Set (CemeteryPath 2) :=
    {p | p.1 narrowGridOne ∉ Icc ((-1 : ℝ) : WithTop ℝ) ((1 : ℝ) : WithTop ℝ)}
  have hm : Measurable (fun p : CemeteryPath 2 => p.1 narrowGridOne) :=
    (measurable_pi_apply narrowGridOne).comp measurable_subtype_coe
  have hs : MeasurableSet s := (measurableSet_Icc.compl).preimage hm
  change Measurable (fun p => if p ∈ s then narrowGridOne else narrowGridTwo)
  exact Measurable.ite hs measurable_const measurable_const

/-- The two-point grid exit is a raw stopping time. At time one both paths remain inside the
closed interval, so their grid exit times are both two. -/
private theorem generatorConvergenceNarrow_finiteGridExit :
    (IsStoppingTime (cemeteryFiltration 2)
        (fun p => (narrowTwoPointExit p : WithTop (Icc (0 : ℝ) 2)))) ∧
      narrowTwoPointExit narrowCappedCemeteryPath = narrowGridTwo ∧
      narrowTwoPointExit narrowLinearCemeteryPath = narrowGridTwo := by
  let s : Set (CemeteryPath 2) :=
    {p | p.1 narrowGridOne ∉ Icc ((-1 : ℝ) : WithTop ℝ) ((1 : ℝ) : WithTop ℝ)}
  have hs : MeasurableSet[(cemeteryFiltration 2) narrowGridOne] s := by
    have hcomp : MeasurableSpace.comap
        (fun p : CemeteryPath 2 => p.1 narrowGridOne) inferInstance ≤
        (cemeteryFiltration 2) narrowGridOne := by
      change _ ≤ ⨆ t ≤ narrowGridOne,
        MeasurableSpace.comap (fun p : CemeteryPath 2 => p.1 t) inferInstance
      exact le_iSup_of_le narrowGridOne (le_iSup_of_le (le_refl narrowGridOne) le_rfl)
    apply hcomp s
    exact ⟨(Icc ((-1 : ℝ) : WithTop ℝ) ((1 : ℝ) : WithTop ℝ))ᶜ,
      measurableSet_Icc.compl, rfl⟩
  have h12 : narrowGridOne ≤ narrowGridTwo := by
    change (1 : ℝ) ≤ 2
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · classical
    convert isStoppingTime_piecewise_const (𝒢 := cemeteryFiltration 2) h12 hs using 1
    funext p
    change ((if p ∈ s then narrowGridOne else narrowGridTwo : Icc (0 : ℝ) 2) :
      WithTop (Icc (0 : ℝ) 2)) = if p ∈ s then ↑narrowGridOne else ↑narrowGridTwo
    split <;> rfl
  · have hp : narrowCappedCemeteryPath.1 narrowGridOne ∈
        Icc ((-1 : ℝ) : WithTop ℝ) ((1 : ℝ) : WithTop ℝ) := by
      change (((min (1 : ℝ) 1 : ℝ) : WithTop ℝ)) ∈ _
      rw [min_self]
      exact ⟨WithTop.coe_le_coe.mpr (by norm_num), le_rfl⟩
    unfold narrowTwoPointExit
    exact ite_eq_right (not_not_intro hp)
  · have hp : narrowLinearCemeteryPath.1 narrowGridOne ∈
        Icc ((-1 : ℝ) : WithTop ℝ) ((1 : ℝ) : WithTop ℝ) := by
      change ((1 : ℝ) : WithTop ℝ) ∈ _
      exact ⟨WithTop.coe_le_coe.mpr (by norm_num), le_rfl⟩
    unfold narrowTwoPointExit
    exact ite_eq_right (not_not_intro hp)

/-- The stopped Dynkin identity applies to the concrete two-point grid exit. -/
theorem generatorConvergenceNarrow_stoppedDynkin_twoPointGrid
    (data : LogJumpGeneratorData) (n : ℕ) (x : ℝ)
    (μ : ProbabilityMeasure (CemeteryPath 2))
    (hDynkin : CemeteryStoppedDynkin data n x 2 μ) (f : ℝ → ℝ) (hf : f ∈ smoothCompactSupportTestSet)
    (hvalue : Integrable (fun p : CemeteryPath 2 =>
      ((p.1 (narrowTwoPointExit p)).recTopCoe 0 f : ℝ))
      (μ : Measure (CemeteryPath 2)))
    (hgenerator : Integrable (fun p : CemeteryPath 2 =>
      ∫ r in Icc 0 (narrowTwoPointExit p).1,
      ((p.1 ⟨max 0 (min r 2), le_max_left _ _, max_le (by norm_num)
        (min_le_right _ _)⟩).recTopCoe 0 (interpGenerator data n f) : ℝ))
      (μ : Measure (CemeteryPath 2))) :
    (∫ p, (p.1 (narrowTwoPointExit p)).recTopCoe 0 f
      ∂(μ : Measure (CemeteryPath 2))) - f x =
      ∫ p, (∫ r in Icc 0 (narrowTwoPointExit p).1,
        (p.1 ⟨max 0 (min r 2), le_max_left _ _, max_le (by norm_num)
          (min_le_right _ _)⟩).recTopCoe 0 (interpGenerator data n f))
        ∂(μ : Measure (CemeteryPath 2)) := by
  exact cemeteryStoppedDynkin_apply data n x 2 μ hDynkin narrowTwoPointExit
    narrowTwoPointExit_measurable generatorConvergenceNarrow_finiteGridExit.1 f hf hvalue hgenerator

private noncomputable def narrowAnticipativeTime (p : CemeteryPath 2) :
    WithTop (Icc (0 : ℝ) 2) :=
  if ((1 : ℝ) : WithTop ℝ) < p.1 narrowGridTwo then narrowGridOne else narrowGridTwo

/-- A time that chooses one using the terminal state is excluded by the raw filtration. -/
private theorem generatorConvergenceNarrow_terminalState_not_stoppingTime :
    ¬ IsStoppingTime (cemeteryFiltration 2) narrowAnticipativeTime := by
  let past (p : CemeteryPath 2) (s : Iic narrowGridOne) := p.1 s.1
  have hfil :
      (cemeteryFiltration 2) narrowGridOne ≤ MeasurableSpace.comap past inferInstance := by
    apply iSup₂_le
    intro s hs
    have hm : Measurable[MeasurableSpace.comap past inferInstance]
        (fun p : CemeteryPath 2 => p.1 s) :=
      (measurable_pi_apply (⟨s, hs⟩ : Iic narrowGridOne)).comp
        (Measurable.of_comap_le (f := past) le_rfl)
    exact hm.comap_le
  intro h
  obtain ⟨U, _, hU⟩ := MeasurableSpace.measurableSet_comap.mp
    (hfil _ (h narrowGridOne))
  have hpast : past narrowCappedCemeteryPath = past narrowLinearCemeteryPath := by
    funext s
    change ((min ((s.1 : Icc (0 : ℝ) 2) : ℝ) 1 : ℝ) : WithTop ℝ) = _
    rw [min_eq_left (show ((s.1 : Icc (0 : ℝ) 2) : ℝ) ≤ 1 from s.2)]
    rfl
  have hq : narrowLinearCemeteryPath ∈ {p | narrowAnticipativeTime p ≤ narrowGridOne} := by
    change ((if ((1 : ℝ) : WithTop ℝ) < (2 : ℝ) then
      (narrowGridOne : WithTop (Icc (0 : ℝ) 2)) else narrowGridTwo) ≤ narrowGridOne)
    rw [ite_eq_left (WithTop.coe_lt_coe.mpr (by norm_num : (1 : ℝ) < 2))]
  have hp : narrowCappedCemeteryPath ∈ {p | narrowAnticipativeTime p ≤ narrowGridOne} := by
    rw [← hU] at hq ⊢
    change past narrowCappedCemeteryPath ∈ U
    rwa [hpast]
  have h21 : ¬ narrowGridTwo ≤ narrowGridOne := by
    change ¬ (2 : ℝ) ≤ 1
    norm_num
  exact h21 (by simpa [narrowAnticipativeTime, narrowCappedCemeteryPath, narrowGridTwo] using hp)
