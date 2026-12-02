/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Analysis.StableKernel.Power
public import BGW.Probability.CompoundPoisson.Transforms
public import BGW.Probability.LaplaceContinuity
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Spectrally positive stable laws, `1 < θ ≤ 2`: analytic construction

The stable law with Laplace transform `E e^{-sX} = e^{s^θ}` (`s > 0`) is constructed without any
offspring law or tree, as the weak limit of shifted compound Poisson laws for `1 < θ < 2` and as
`N(0, 2)` at `θ = 2`.

## Main definitions

* `levyConst θ = Γ(-θ)⁻¹`, the constant of the Lévy measure `c_θ x^{-1-θ} dx`.
* `levyPowTrunc θ n`: the Lévy measure truncated to `x > 1/(n+1)` (a finite measure), and
  `levyPowShift θ n`, the shift removing its mean.

## Main results

* `integral_exp_neg_mul_compoundPoissonShift_levyPow`: the exact Laplace transform of the shifted
  compound Poisson approximants, and `tendsto_integral_exp_neg_mul_compoundPoissonShift_levyPow`
  its limit `e^{s^θ}`.
* `exists_tendsto_compoundPoissonShift_levyPow`: the approximants converge weakly to a law with
  Laplace transform `e^{s^θ}`.
* `exists_laplace_eq_exp_rpow` and `existsUnique_laplace_eq_exp_rpow`: for every `1 < θ ≤ 2`, a
  unique probability law on `ℝ` has `E e^{-sX} = e^{s^θ}` for all `s > 0`.
* `integral_exp_neg_mul_gaussianReal_two`: `E e^{-sX} = e^{s²}` for `X ∼ N(0, 2)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal MeasureTheory

namespace BGW.Probability.Stable

noncomputable section

/-- The Lévy constant `c_θ = 1/Γ(-θ)` normalizing `E e^{-sX} = e^{s^θ}`.
Outside `1 < θ < 2` this may be a junk value: it is zero at `θ = 1, 2` and negative on `(0, 1)`.
Positivity on the intended range is `levyConst_pos`. -/
noncomputable def levyConst (θ : ℝ) : ℝ := (Real.Gamma (-θ))⁻¹

/-- `c_θ > 0` on `1 < θ < 2`. -/
theorem levyConst_pos {θ : ℝ} (hθ₁ : 1 < θ) (hθ₂ : θ < 2) : 0 < levyConst θ := by
  exact inv_pos.mpr (BGW.Analysis.StableKernel.Gamma_neg_pos hθ₁ hθ₂)

/-- The textbook form `c_θ = θ(θ-1)/Γ(2-θ)`. -/
theorem levyConst_eq {θ : ℝ} (hθ₁ : 1 < θ) (hθ₂ : θ < 2) :
    levyConst θ = θ * (θ - 1) / Real.Gamma (2 - θ) := by
  have hneg : Real.Gamma (-θ) ≠ 0 := (BGW.Analysis.StableKernel.Gamma_neg_pos hθ₁ hθ₂).ne'
  have hfactor : θ * (θ - 1) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
  rw [levyConst, BGW.Analysis.StableKernel.Gamma_two_sub_eq hθ₁ hθ₂]
  field_simp

/-- The sequential cutoff `ε_n = 1/((n : ℝ) + 1)`, hence `ε₀ = 1`. -/
noncomputable def truncLevel (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private lemma truncLevel_pos (n : ℕ) : 0 < truncLevel n := by
  exact Nat.one_div_pos_of_nat

/-- For `θ > 0`, the truncated density `c_θ x^{-1-θ}` has finite integral on
`(ε_n, ∞)`. -/
theorem hasFiniteIntegral_levyPowDensity {θ : ℝ} (hθ : 0 < θ) (n : ℕ) :
    HasFiniteIntegral (fun x : ℝ => levyConst θ * x ^ (-1 - θ))
      (volume.restrict (Ioi (truncLevel n))) := by
  exact ((integrableOn_Ioi_rpow_of_lt (by linarith) (truncLevel_pos n)).const_mul
    (levyConst θ)).hasFiniteIntegral

/-- The truncated Lévy measure `1_{x > ε_n} c_θ x^{-1-θ} dx`, packaged with its
finiteness proof; zero outside the open stable range `1 < θ < 2`. -/
noncomputable def levyPowTrunc (θ : ℝ) (n : ℕ) : FiniteMeasure ℝ :=
  if hθ : 1 < θ ∧ θ < 2 then
    ⟨(volume.restrict (Ioi (truncLevel n))).withDensity
        (fun x : ℝ => ENNReal.ofReal (levyConst θ * x ^ (-1 - θ))),
      isFiniteMeasure_withDensity_ofReal
        (hasFiniteIntegral_levyPowDensity (lt_trans zero_lt_one hθ.1) n)⟩
  else 0

/-- For `1 < θ < 2`, the mean-removing shift
`d_n = -c_θ ε_n^{1-θ}/(θ-1) = -∫ x ν_n(dx)`; outside this range this definition is a
junk value. -/
noncomputable def levyPowShift (θ : ℝ) (n : ℕ) : ℝ :=
  -(levyConst θ * truncLevel n ^ (1 - θ) / (θ - 1))

/-- The underlying measure on the open stable range. -/
theorem coe_levyPowTrunc {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) (n : ℕ) :
    (levyPowTrunc θ n : Measure ℝ) =
      (volume.restrict (Ioi (truncLevel n))).withDensity
        (fun x : ℝ => ENNReal.ofReal (levyConst θ * x ^ (-1 - θ))) := by
  simp [levyPowTrunc, hθ]

/-- No negative jumps, for every `θ`. -/
theorem levyPowTrunc_Iio_zero (θ : ℝ) (n : ℕ) :
    (levyPowTrunc θ n : Measure ℝ) (Iio 0) = 0 := by
  by_cases hθ : 1 < θ ∧ θ < 2
  · rw [coe_levyPowTrunc hθ, withDensity_apply _ measurableSet_Iio]
    apply setLIntegral_measure_zero
    rw [Measure.restrict_apply measurableSet_Iio]
    have hempty : Iio (0 : ℝ) ∩ Ioi (truncLevel n) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hx0 : x < 0 := hx.1
      have hxε : truncLevel n < x := hx.2
      linarith [truncLevel_pos n]
    rw [hempty, measure_empty]
  · simp [levyPowTrunc, hθ]

private lemma levyPowDensity_nonneg {θ : ℝ} (hθ₁ : 1 < θ) (hθ₂ : θ < 2)
    {x : ℝ} (hx : 0 < x) : 0 ≤ levyConst θ * x ^ (-1 - θ) := by
  exact mul_nonneg (levyConst_pos hθ₁ hθ₂).le (Real.rpow_nonneg hx.le _)

private lemma integral_const_levyPowDensity {θ : ℝ} (hθ₁ : 1 < θ) (hθ₂ : θ < 2)
    (n : ℕ) :
    ∫ x in Ioi (truncLevel n),
        (ENNReal.ofReal (levyConst θ * x ^ (-1 - θ))).toReal • (1 : ℝ) =
      levyConst θ * truncLevel n ^ (-θ) / θ := by
  have hdensity : (∫ x in Ioi (truncLevel n),
      (ENNReal.ofReal (levyConst θ * x ^ (-1 - θ))).toReal • (1 : ℝ)) =
      ∫ x in Ioi (truncLevel n), levyConst θ * x ^ (-1 - θ) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only
    rw [ENNReal.toReal_ofReal
      (levyPowDensity_nonneg hθ₁ hθ₂ ((truncLevel_pos n).trans hx))]
    simp
  rw [hdensity, integral_const_mul,
    integral_Ioi_rpow_of_lt (by linarith) (truncLevel_pos n)]
  ring_nf

/-- The real intensity is `c_θ ε_n^{-θ}/θ`. -/
theorem mass_levyPowTrunc {θ : ℝ} (hθ₁ : 1 < θ) (hθ₂ : θ < 2) (n : ℕ) :
    ((levyPowTrunc θ n).mass : ℝ) = levyConst θ * truncLevel n ^ (-θ) / θ := by
  have hmass : ((levyPowTrunc θ n).mass : ℝ) =
      ∫ _ : ℝ, (1 : ℝ) ∂(levyPowTrunc θ n : Measure ℝ) := by
    rw [integral_const, smul_eq_mul, mul_one]
    rfl
  rw [hmass, coe_levyPowTrunc ⟨hθ₁, hθ₂⟩,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_const_levyPowDensity hθ₁ hθ₂ n

private lemma integrableOn_id_mul_levyPowDensity {θ : ℝ} (hθ₁ : 1 < θ) (n : ℕ) :
    IntegrableOn (fun x : ℝ => x * (levyConst θ * x ^ (-1 - θ)))
      (Ioi (truncLevel n)) := by
  have hpow : IntegrableOn (fun x : ℝ => levyConst θ * x ^ (-θ))
      (Ioi (truncLevel n)) :=
    (integrableOn_Ioi_rpow_of_lt (a := -θ) (by linarith)
      (truncLevel_pos n)).const_mul (levyConst θ)
  apply hpow.congr_fun
  · intro x hx
    have hxpos : 0 < x := (truncLevel_pos n).trans hx
    calc
      levyConst θ * x ^ (-θ) = levyConst θ * x ^ ((-1 - θ) + 1) := by
        ring_nf
      _ = levyConst θ * (x ^ (-1 - θ) * x) := by
        rw [Real.rpow_add_one hxpos.ne']
      _ = x * (levyConst θ * x ^ (-1 - θ)) := by ring
  · exact measurableSet_Ioi

private lemma integral_id_mul_levyPowDensity {θ : ℝ} (hθ₁ : 1 < θ) (n : ℕ) :
    (∫ x in Ioi (truncLevel n), x * (levyConst θ * x ^ (-1 - θ))) =
      levyConst θ * truncLevel n ^ (1 - θ) / (θ - 1) := by
  have hfun : (fun x : ℝ => x * (levyConst θ * x ^ (-1 - θ))) =ᵐ[
      volume.restrict (Ioi (truncLevel n))]
      (fun x : ℝ => levyConst θ * x ^ (-θ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hxpos : 0 < x := (truncLevel_pos n).trans hx
    calc
      x * (levyConst θ * x ^ (-1 - θ)) =
          levyConst θ * (x ^ (-1 - θ) * x) := by ring
      _ = levyConst θ * x ^ ((-1 - θ) + 1) := by
        rw [Real.rpow_add_one hxpos.ne']
      _ = levyConst θ * x ^ (-θ) := by ring_nf
  rw [integral_congr_ae hfun, integral_const_mul,
    integral_Ioi_rpow_of_lt (a := -θ) (by linarith) (truncLevel_pos n)]
  rw [show -θ + 1 = 1 - θ by ring, show 1 - θ = -(θ - 1) by ring]
  simp only [neg_div, div_neg, neg_neg]
  ring

/-- The jumps have a finite mean, and the shift removes it: `∫ x ν_n(dx) = -d_n`. -/
theorem integral_id_levyPowTrunc {θ : ℝ} (hθ₁ : 1 < θ) (hθ₂ : θ < 2) (n : ℕ) :
    Integrable (fun x : ℝ => x) (levyPowTrunc θ n : Measure ℝ) ∧
    ∫ x, x ∂(levyPowTrunc θ n : Measure ℝ) = -levyPowShift θ n := by
  have hdensity : ∀ x ∈ Ioi (truncLevel n),
      (ENNReal.ofReal (levyConst θ * x ^ (-1 - θ))).toReal = levyConst θ * x ^ (-1 - θ) := by
    intro x hx
    exact ENNReal.toReal_ofReal
      (levyPowDensity_nonneg hθ₁ hθ₂ ((truncLevel_pos n).trans hx))
  constructor
  · rw [coe_levyPowTrunc ⟨hθ₁, hθ₂⟩,
      integrable_withDensity_iff_integrable_smul' (by fun_prop)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply (integrableOn_id_mul_levyPowDensity hθ₁ n).congr_fun
    · intro x hx
      dsimp only
      rw [hdensity x hx]
      simp [mul_comm]
    · exact measurableSet_Ioi
  · rw [coe_levyPowTrunc ⟨hθ₁, hθ₂⟩,
      integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have hint : (∫ x in Ioi (truncLevel n),
        (ENNReal.ofReal (levyConst θ * x ^ (-1 - θ))).toReal • x) =
        levyConst θ * truncLevel n ^ (1 - θ) / (θ - 1) := by
      rw [← integral_id_mul_levyPowDensity hθ₁ n]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      dsimp only
      rw [hdensity x hx]
      simp [mul_comm]
    rw [hint, levyPowShift]
    ring

/-- The endpoint law `N(0, 2)` is exponentially integrable for every real `s`. -/
theorem integrable_exp_neg_mul_gaussianReal_two (s : ℝ) :
    Integrable (fun x : ℝ => Real.exp (-s * x)) (gaussianReal 0 2) := by
  simpa only [neg_mul] using
    (integrable_exp_mul_gaussianReal (μ := 0) (v := 2) (-s))

/-- `E e^{-sX} = e^{s²}` for `X ∼ N(0, 2)`, every real `s`. -/
theorem integral_exp_neg_mul_gaussianReal_two (s : ℝ) :
    ∫ x, Real.exp (-s * x) ∂(gaussianReal 0 2) = Real.exp (s ^ 2) := by
  have hmgf := congrFun (mgf_id_gaussianReal (μ := 0) (v := 2)) (-s)
  norm_num [mgf] at hmgf
  simpa only [neg_mul] using hmgf

private lemma integral_exp_sub_one_levyPowTrunc {θ : ℝ} (hθ₁ : 1 < θ)
    (hθ₂ : θ < 2) (n : ℕ) (s : ℝ) :
    (∫ x, (Real.exp (-(s * x)) - 1) ∂(levyPowTrunc θ n : Measure ℝ)) =
      levyConst θ *
        ∫ x in Ioi (truncLevel n), (Real.exp (-(s * x)) - 1) * x ^ (-1 - θ) := by
  rw [coe_levyPowTrunc ⟨hθ₁, hθ₂⟩,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only
  rw [ENNReal.toReal_ofReal
    (levyPowDensity_nonneg hθ₁ hθ₂ ((truncLevel_pos n).trans hx))]
  simp only [smul_eq_mul]
  ring

/-- Exact Laplace transform of the approximants: the shift cancels the truncated
mean, leaving `c_θ` times the truncated mean-compensated kernel integral. Includes `s = 0`. -/
theorem integral_exp_neg_mul_compoundPoissonShift_levyPow {θ : ℝ} (hθ₁ : 1 < θ)
    (hθ₂ : θ < 2) (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ∫ x, Real.exp (-(s * x))
        ∂(compoundPoissonShift (levyPowTrunc θ n) (levyPowShift θ n) : Measure ℝ) =
      Real.exp (levyConst θ *
        ∫ x in Ioi (truncLevel n), (Real.exp (-(s * x)) - 1 + s * x) * x ^ (-1 - θ)) := by
  rw [integral_exp_neg_mul_compoundPoissonShift _ (levyPowTrunc_Iio_zero θ n) _ hs,
    integral_exp_sub_one_levyPowTrunc hθ₁ hθ₂ n s,
    (BGW.Analysis.StableKernel.integral_exp_sub_one_rpow_Ioi_eq hθ₁
      (truncLevel_pos n) hs).2.2]
  congr 1
  simp only [levyPowShift]
  ring

/-- The approximants' Laplace transforms converge to `e^{s^θ}`. -/
theorem tendsto_integral_exp_neg_mul_compoundPoissonShift_levyPow {θ : ℝ} (hθ₁ : 1 < θ)
    (hθ₂ : θ < 2) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun n : ℕ => ∫ x, Real.exp (-(s * x))
      ∂(compoundPoissonShift (levyPowTrunc θ n) (levyPowShift θ n) : Measure ℝ)) atTop
      (𝓝 (Real.exp (s ^ θ))) := by
  have hcut : Tendsto truncLevel atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact tendsto_one_div_add_atTop_nhds_zero_nat
    · exact Eventually.of_forall truncLevel_pos
  have hlim := (BGW.Analysis.StableKernel.tendsto_integral_powKernel_Ioi hθ₁ hθ₂ hs).comp hcut
  have hval : levyConst θ * (Real.Gamma (-θ) * s ^ θ) = s ^ θ := by
    rw [← mul_assoc, levyConst, inv_mul_cancel₀
      (BGW.Analysis.StableKernel.Gamma_neg_pos hθ₁ hθ₂).ne', one_mul]
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp (hlim.const_mul (levyConst θ))
  rw [hval] at hexp
  apply hexp.congr'
  filter_upwards [Eventually.of_forall
    (fun n : ℕ => integral_exp_neg_mul_compoundPoissonShift_levyPow hθ₁ hθ₂ n hs)] with n hn
  exact hn.symm

/-- Analytic existence for `1 < θ < 2`: the shifted compound-Poisson approximants
converge weakly to a probability law `Q` with `E e^{-sX} = e^{s^θ}` for every `s > 0`,
exponential integrability included. No offspring, tree or attraction premise. -/
theorem exists_tendsto_compoundPoissonShift_levyPow {θ : ℝ} (hθ₁ : 1 < θ) (hθ₂ : θ < 2) :
    ∃ Q : ProbabilityMeasure ℝ,
      Tendsto (fun n : ℕ => compoundPoissonShift (levyPowTrunc θ n) (levyPowShift θ n))
        atTop (𝓝 Q) ∧
      ∀ s : ℝ, 0 < s →
        Integrable (fun x : ℝ => Real.exp (-s * x)) (Q : Measure ℝ) ∧
        ∫ x, Real.exp (-s * x) ∂(Q : Measure ℝ) = Real.exp (s ^ θ) := by
  refine exists_tendsto_of_exponential_laplace_limit
    (fun s : ℝ => s ^ θ) (by simp [Real.zero_rpow (by linarith : θ ≠ 0)]) ?_
    (fun n => compoundPoissonShift (levyPowTrunc θ n) (levyPowShift θ n)) ?_
  · exact (Real.continuous_exp.comp
      (Real.continuous_rpow_const (q := θ) (by linarith))).continuousAt.continuousWithinAt
  · intro s hs
    simpa only [neg_mul] using
      tendsto_integral_exp_neg_mul_compoundPoissonShift_levyPow hθ₁ hθ₂ hs.le

/-- For every `1 < θ ≤ 2` some probability law on `ℝ` is
exponentially integrable with `E e^{-sX} = e^{s^θ}` for all `s > 0` (compound-Poisson limit
for `θ < 2`, `N(0, 2)` at `θ = 2`). -/
theorem exists_laplace_eq_exp_rpow {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    ∃ Q : ProbabilityMeasure ℝ, ∀ s : ℝ, 0 < s →
      Integrable (fun x : ℝ => Real.exp (-s * x)) (Q : Measure ℝ) ∧
      ∫ x, Real.exp (-s * x) ∂(Q : Measure ℝ) = Real.exp (s ^ θ) := by
  rcases eq_or_lt_of_le hθ.2 with hθ₂ | hθ₂
  · subst θ
    refine ⟨⟨gaussianReal 0 2, inferInstance⟩, fun s _ => ?_⟩
    change Integrable (fun x : ℝ => Real.exp (-s * x)) (gaussianReal 0 2) ∧
      ∫ x, Real.exp (-s * x) ∂(gaussianReal 0 2) = Real.exp (s ^ (2 : ℝ))
    exact ⟨integrable_exp_neg_mul_gaussianReal_two s, by
      simpa only [Real.rpow_two] using integral_exp_neg_mul_gaussianReal_two s⟩
  · obtain ⟨Q, -, hQ⟩ := exists_tendsto_compoundPoissonShift_levyPow hθ.1 hθ₂
    exact ⟨Q, hQ⟩

/-- The law of `exists_laplace_eq_exp_rpow` is unique. -/
theorem existsUnique_laplace_eq_exp_rpow {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    ∃! Q : ProbabilityMeasure ℝ, ∀ s : ℝ, 0 < s →
      Integrable (fun x : ℝ => Real.exp (-s * x)) (Q : Measure ℝ) ∧
      ∫ x, Real.exp (-s * x) ∂(Q : Measure ℝ) = Real.exp (s ^ θ) := by
  obtain ⟨Q, hQ⟩ := exists_laplace_eq_exp_rpow hθ
  refine ⟨Q, hQ, fun R hR => ProbabilityMeasure.toMeasure_injective ?_⟩
  exact measure_eq_of_laplace_eq_Ioi
    (fun s hs => (hR s hs).1) (fun s hs => (hQ s hs).1)
    (fun s hs => (hR s hs).2.trans (hQ s hs).2.symm)

end
end BGW.Probability.Stable
