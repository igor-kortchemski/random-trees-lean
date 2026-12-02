/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.ManyToOne
public import Mathlib.Probability.Distributions.Exponential
import BGW.Probability.ExponentialResidual

/-!
# Exponential moments of a branching random walk

The one-generation exponential intensity is the Laplace transform of the displacement intensity.
For the shared-shift reproduction of [Kortchemski2013], §2.1, the shared clock has rate one, the
sibling clocks have a positive rate `λ`, and a child displacement is their difference. On
`-λ < t < 1`, independence
gives the factor `λ / ((1 - t) * (λ + t))`, multiplied by the extended offspring mean.

The boundary statements use the left neighbourhood of `1` and the right neighbourhood of `-λ`.
Expectations remain extended-nonnegative lintegrals, as in `ManyToOne`, and the generation formula
starts the walk at zero.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

/-- The exponential moment at `t` of the one-generation displacement intensity, retaining zero
and infinite moments in `ℝ≥0∞`. The probability instance is the domain guard inherited from
`intensity`. No finiteness assertion is made for arbitrary `t`. -/
noncomputable def exponentialIntensity (L : Measure Reproduction) [IsProbabilityMeasure L]
    (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (Real.exp (t * y)) ∂intensity L

/-- At zero tilt, exponential intensity is the total one-generation intensity mass. -/
@[simp]
theorem exponentialIntensity_zero (L : Measure Reproduction) [IsProbabilityMeasure L] :
    exponentialIntensity L 0 = intensity L Set.univ := by
  simp [exponentialIntensity]

/-- The shared-shift exponential intensity factors as offspring mean times the exponential moment
of one displacement `e - z` under the product law. This is the Laplace-transform form of
`intensity_sharedShiftLaw`; no independence between siblings is used. -/
private theorem exponentialIntensity_sharedShiftLaw (μ : Measure ℕ) (η ξ : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η] [IsProbabilityMeasure ξ] (t : ℝ) :
    exponentialIntensity (sharedShiftLaw μ η ξ) t = offspringMean μ *
      ∫⁻ p, ENNReal.ofReal (Real.exp (t * (p.1 - p.2))) ∂η.prod ξ := by
  rw [exponentialIntensity, intensity_sharedShiftLaw, lintegral_smul_measure,
    lintegral_map (by fun_prop) (by fun_prop), smul_eq_mul]


private theorem lintegral_expMeasure_exp {r t : ℝ} (hr : 0 < r) (ht : t < r) :
    (∫⁻ y, ENNReal.ofReal (Real.exp (t * y)) ∂expMeasure r) =
      ENNReal.ofReal (r / (r - t)) := by
  let _ : IsProbabilityMeasure (expMeasure (r - t)) :=
    isProbabilityMeasure_expMeasure (by linarith)
  have h := congrArg (fun ν : Measure ℝ => ν Set.univ)
    (BGW.Probability.exponential_weighted_law (a := r) (b := -t) hr (by linarith))
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    Measure.smul_apply, measure_univ, smul_eq_mul, mul_one] at h
  simpa only [neg_mul, neg_neg, sub_eq_add_neg] using h

private theorem lintegral_prod_expMeasure_exp {lam t : ℝ} (hlam : 0 < lam)
    (ht : -lam < t ∧ t < 1) :
    (∫⁻ p, ENNReal.ofReal (Real.exp (t * (p.1 - p.2)))
      ∂(expMeasure 1).prod (expMeasure lam)) =
        ENNReal.ofReal (lam / ((1 - t) * (lam + t))) := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have hmeas (u : ℝ) : Measurable (fun y : ℝ => ENNReal.ofReal (Real.exp (u * y))) := by
    fun_prop
  simp_rw [show ∀ p : ℝ × ℝ, t * (p.1 - p.2) = t * p.1 + (-t) * p.2 by
    intro p; ring, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rw [lintegral_prod _ (by fun_prop)]
  simp only [lintegral_const_mul _ (hmeas (-t))]
  simp_rw [lintegral_expMeasure_exp hlam (by linarith [ht.1] : -t < lam)]
  rw [lintegral_mul_const _ (hmeas t), lintegral_expMeasure_exp zero_lt_one ht.2]
  simp only [sub_neg_eq_add]
  rw [← ENNReal.ofReal_mul (div_nonneg zero_le_one (sub_nonneg.mpr ht.2.le))]
  congr 1
  have h₁ : 1 - t ≠ 0 := sub_ne_zero.mpr ht.2.ne'
  have h₂ : lam + t ≠ 0 := by linarith [ht.1]
  field_simp [h₁, h₂]


private theorem tendsto_one_sub_nhdsGT_zero :
    Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have ht : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hc : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[<] 1) (𝓝 1) := tendsto_const_nhds
    simpa using hc.sub ht
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact sub_pos.mpr ht

private theorem tendsto_add_left_nhdsGT_zero {lam : ℝ} :
    Tendsto (fun t : ℝ => lam + t) (𝓝[>] (-lam)) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have ht : Tendsto (fun t : ℝ => t) (𝓝[>] (-lam)) (𝓝 (-lam)) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using ht.const_add lam
  · filter_upwards [self_mem_nhdsWithin] with t ht
    change -lam < t at ht
    show 0 < lam + t
    linarith

private theorem tendsto_sharedShiftFactor_one_left {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun t : ℝ => lam / ((1 - t) * (lam + t))) (𝓝[<] 1) atTop := by
  have hc : Tendsto (fun t : ℝ => lam / (lam + t)) (𝓝[<] 1)
      (𝓝 (lam / (lam + 1))) := by
    apply tendsto_const_nhds.div
    · have ht : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using ht.const_add lam
    · positivity
  have hi := tendsto_inv_nhdsGT_zero.comp tendsto_one_sub_nhdsGT_zero
  have hm := hc.pos_mul_atTop (div_pos hlam (by linarith)) hi
  simpa only [Function.comp_apply, div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm,
    mul_left_comm] using hm

private theorem tendsto_sharedShiftFactor_neg_lambda_right {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun t : ℝ => lam / ((1 - t) * (lam + t))) (𝓝[>] (-lam)) atTop := by
  have hc : Tendsto (fun t : ℝ => lam / (1 - t)) (𝓝[>] (-lam))
      (𝓝 (lam / (1 + lam))) := by
    have ht : Tendsto (fun t : ℝ => 1 - t) (𝓝[>] (-lam)) (𝓝 (1 + lam)) := by
      have ht0 : Tendsto (fun t : ℝ => 1 - t) (𝓝[>] (-lam)) (𝓝 (1 - (-lam))) :=
        tendsto_const_nhds.sub (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
      rwa [sub_neg_eq_add] at ht0
    change Tendsto ((fun _ : ℝ => lam) / (fun t : ℝ => 1 - t)) (𝓝[>] (-lam))
      (𝓝 (lam / (1 + lam)))
    exact tendsto_const_nhds.div ht (by linarith : 1 + lam ≠ 0)
  have hi := tendsto_inv_nhdsGT_zero.comp (tendsto_add_left_nhdsGT_zero (lam := lam))
  have hm := hc.pos_mul_atTop (div_pos hlam (by linarith)) hi
  simpa only [Function.comp_apply, div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm,
    mul_left_comm] using hm


section ExponentialSharedShift

variable (μ : Measure ℕ) [IsProbabilityMeasure μ]
variable {lam : ℝ} (hlam : 0 < lam)

/-- For the shared shift of [Kortchemski2013], §2.1, with a rate-one common clock and
rate-`λ` sibling clocks, the one-generation exponential intensity is the offspring mean times
`λ / ((1 - t) * (λ + t))`, for `-λ < t < 1`. Zero and infinite offspring means are retained.
The total formula outside these hypotheses is not given a probabilistic interpretation. -/
theorem exponentialIntensity_sharedShiftLaw_exp {t : ℝ} (ht : -lam < t ∧ t < 1) :
    letI : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
      isProbabilityMeasure_expMeasure zero_lt_one
    letI : IsProbabilityMeasure (expMeasure lam) :=
      isProbabilityMeasure_expMeasure hlam
    exponentialIntensity (sharedShiftLaw μ (expMeasure 1) (expMeasure lam)) t =
      offspringMean μ * ENNReal.ofReal (lam / ((1 - t) * (lam + t))) := by
  rw [exponentialIntensity_sharedShiftLaw, lintegral_prod_expMeasure_exp hlam ht]

/-- The logarithmic exponential intensity of [Kortchemski2013], with the extended mean read
through `toReal`. Its moment interpretation requires `0 < d`, `d ≠ ⊤`, `0 < λ`, and `-λ < t < 1`.
The source allows every positive finite `d`; its stronger `1 < d` is only a standing application
hypothesis. At
`d = 0` and `d = ⊤`, only the `Real.log d.toReal` summand vanishes. For example, at `λ = 2` and
`t = 1 / 2`, either mean gives `Real.log (8 / 5)`. The quotient is zero at `λ = 0`, `t = 1`,
or `t = -λ`, so `Real.log 0 = 0` leaves `Real.log d.toReal`. For a negative quotient, `Real.log`
uses its absolute value. Equality with `Real.log d.toReal` is the zero-tilt identity below.
Outside the guarded domain this is only a total algebraic value. -/
noncomputable def sharedShiftPsi (d : ℝ≥0∞) (lam t : ℝ) : ℝ :=
  Real.log d.toReal + Real.log (lam / ((1 - t) * (lam + t)))

include hlam

/-- At zero tilt and positive rate, the `ψ` of [Kortchemski2013] is the logarithm of the finite
real reading of the offspring mean. Both `0 < d` and `d ≠ ⊤` fence the real logarithm's
probabilistic domain,
although the total algebraic identity does not use them. -/
@[nolint unusedArguments]
theorem sharedShiftPsi_zero {d : ℝ≥0∞} (_hd : 0 < d) (_hdfin : d ≠ ⊤) :
    sharedShiftPsi d lam 0 = Real.log d.toReal := by
  simp [sharedShiftPsi, hlam.ne']

/-- On the domain of [Kortchemski2013], `sharedShiftPsi (offspringMean μ) λ t` is the real
logarithm of the shared-shift exponential intensity. Here `toReal` sends `⊤` to zero. Positive
finite mean excludes
that collapse and guards the corresponding real logarithm at zero; positivity of the quotient
guards the other logarithm on the stated domain. -/
theorem sharedShiftPsi_eq_log_exponentialIntensity
    (hm : 0 < offspringMean μ) (hmfin : offspringMean μ ≠ ⊤) {t : ℝ}
    (ht : -lam < t ∧ t < 1) :
    letI : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
      isProbabilityMeasure_expMeasure zero_lt_one
    letI : IsProbabilityMeasure (expMeasure lam) :=
      isProbabilityMeasure_expMeasure hlam
    sharedShiftPsi (offspringMean μ) lam t =
      Real.log (exponentialIntensity
        (sharedShiftLaw μ (expMeasure 1) (expMeasure lam)) t).toReal := by
  have hq : 0 < lam / ((1 - t) * (lam + t)) := by
    exact div_pos hlam (mul_pos (sub_pos.mpr ht.2) (by linarith [ht.1]))
  rw [exponentialIntensity_sharedShiftLaw_exp μ hlam ht, sharedShiftPsi,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hq.le,
    Real.log_mul (ENNReal.toReal_pos hm.ne' hmfin).ne' hq.ne']

/-- Exponentiating the `ψ` of [Kortchemski2013] recovers the finite positive one-generation
exponential intensity. The hypotheses `0 < offspringMean μ` and `offspringMean μ ≠ ⊤` are
essential for
conversion of the extended mean to a real logarithm. -/
theorem exponentialIntensity_sharedShiftLaw_exp_eq_exp_psi
    (hm : 0 < offspringMean μ) (hmfin : offspringMean μ ≠ ⊤) {t : ℝ}
    (ht : -lam < t ∧ t < 1) :
    letI : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
      isProbabilityMeasure_expMeasure zero_lt_one
    letI : IsProbabilityMeasure (expMeasure lam) :=
      isProbabilityMeasure_expMeasure hlam
    exponentialIntensity (sharedShiftLaw μ (expMeasure 1) (expMeasure lam)) t =
      ENNReal.ofReal (Real.exp (sharedShiftPsi (offspringMean μ) lam t)) := by
  have hq : 0 < lam / ((1 - t) * (lam + t)) := by
    exact div_pos hlam (mul_pos (sub_pos.mpr ht.2) (by linarith [ht.1]))
  rw [exponentialIntensity_sharedShiftLaw_exp μ hlam ht, sharedShiftPsi,
    Real.exp_add, Real.exp_log (ENNReal.toReal_pos hm.ne' hmfin), Real.exp_log hq,
    ENNReal.ofReal_mul (ENNReal.toReal_nonneg), ENNReal.ofReal_toReal hmfin]

/-- With positive offspring mean, the shared-shift exponential intensity converges to `⊤` in its
neighbourhood filter as `t` approaches one from below. Infinite mean is also allowed, since the
resulting limit remains `⊤`; only `1` is a left-sided endpoint of the closed-form domain. -/
theorem tendsto_exponentialIntensity_sharedShiftLaw_exp_one_left
    (hm : 0 < offspringMean μ) :
    letI : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
      isProbabilityMeasure_expMeasure zero_lt_one
    letI : IsProbabilityMeasure (expMeasure lam) :=
      isProbabilityMeasure_expMeasure hlam
    Tendsto (fun t : ℝ => exponentialIntensity
      (sharedShiftLaw μ (expMeasure 1) (expMeasure lam)) t) (𝓝[<] 1)
        (𝓝 (⊤ : ℝ≥0∞)) := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have hev : (fun t : ℝ => exponentialIntensity
      (sharedShiftLaw μ (expMeasure 1) (expMeasure lam)) t) =ᶠ[𝓝[<] 1]
      (fun t : ℝ => offspringMean μ *
        ENNReal.ofReal (lam / ((1 - t) * (lam + t)))) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Ioi_mem_nhds (show -lam < (1 : ℝ) by linarith))] with t ht htl
    exact exponentialIntensity_sharedShiftLaw_exp μ hlam ⟨htl, ht⟩
  rw [tendsto_congr' hev]
  have hfac := ENNReal.tendsto_ofReal_nhds_top.mpr
    (tendsto_sharedShiftFactor_one_left hlam)
  simpa [ENNReal.mul_top hm.ne'] using
    ENNReal.Tendsto.const_mul (a := offspringMean μ) hfac (Or.inl (by simp : (⊤ : ℝ≥0∞) ≠ 0))

/-- With positive offspring mean, the shared-shift exponential intensity converges to `⊤` in its
neighbourhood filter as `t` approaches `-λ` from the right. Infinite mean is also allowed. -/
theorem tendsto_exponentialIntensity_sharedShiftLaw_exp_neg_lambda_right
    (hm : 0 < offspringMean μ) :
    letI : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
      isProbabilityMeasure_expMeasure zero_lt_one
    letI : IsProbabilityMeasure (expMeasure lam) :=
      isProbabilityMeasure_expMeasure hlam
    Tendsto (fun t : ℝ => exponentialIntensity
      (sharedShiftLaw μ (expMeasure 1) (expMeasure lam)) t) (𝓝[>] (-lam))
        (𝓝 (⊤ : ℝ≥0∞)) := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have hev : (fun t : ℝ => exponentialIntensity
      (sharedShiftLaw μ (expMeasure 1) (expMeasure lam)) t) =ᶠ[𝓝[>] (-lam)]
      (fun t : ℝ => offspringMean μ *
        ENNReal.ofReal (lam / ((1 - t) * (lam + t)))) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (show -lam < (0 : ℝ) by linarith))] with t ht htu
    exact exponentialIntensity_sharedShiftLaw_exp μ hlam ⟨ht, htu.trans zero_lt_one⟩
  rw [tendsto_congr' hev]
  have hfac := ENNReal.tendsto_ofReal_nhds_top.mpr
    (tendsto_sharedShiftFactor_neg_lambda_right hlam)
  simpa [ENNReal.mul_top hm.ne'] using
    ENNReal.Tendsto.const_mul (a := offspringMean μ) hfac (Or.inl (by simp : (⊤ : ℝ≥0∞) ≠ 0))

/-- The fixed-generation expectation of [Kortchemski2013] is `exp (n * ψ(t))`: the generation sum of
`exp (t * V(u))` under the shared-shift field has this extended-nonnegative lintegral. The first
argument of `position` is the starting position zero. Positive finite mean and `-λ < t < 1` fence
every use of `toReal` and the closed form. -/
theorem lintegral_sum_generation_exp_sharedShiftLaw
    (hm : 0 < offspringMean μ) (hmfin : offspringMean μ ≠ ⊤) {t : ℝ}
    (ht : -lam < t ∧ t < 1) (n : ℕ) :
    letI : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
      isProbabilityMeasure_expMeasure zero_lt_one
    letI : IsProbabilityMeasure (expMeasure lam) :=
      isProbabilityMeasure_expMeasure hlam
    (∫⁻ ω, (generation (tree ω) n).attach.sum (fun u =>
        ENNReal.ofReal (Real.exp (t * position 0 ω u.val)))
      ∂fieldLaw (sharedShiftLaw μ (expMeasure 1) (expMeasure lam))) =
        ENNReal.ofReal (Real.exp ((n : ℝ) * sharedShiftPsi (offspringMean μ) lam t)) := by
  rw [lintegral_sum_generation_exp, mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul,
    ← exponentialIntensity, exponentialIntensity_sharedShiftLaw_exp_eq_exp_psi μ hlam hm hmfin ht,
    ← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_nat_mul]

end ExponentialSharedShift

/-- For positive finite `d` and positive `λ`, the `ψ` of [Kortchemski2013] tends to real `atTop`
as `t` approaches one from below. The mean guards fix the probabilistic domain but are unused by
the algebraic limit;
only positivity of the rate is needed. -/
@[nolint unusedArguments]
theorem tendsto_sharedShiftPsi_one_left {d : ℝ≥0∞} (_hd : 0 < d) (_hdfin : d ≠ ⊤)
    {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (sharedShiftPsi d lam) (𝓝[<] 1) atTop := by
  unfold sharedShiftPsi
  exact tendsto_const_nhds.add_atTop
    (Real.tendsto_log_atTop.comp (tendsto_sharedShiftFactor_one_left hlam))

/-- For positive finite `d` and positive `λ`, the `ψ` of [Kortchemski2013] tends to real `atTop`
as `t` approaches `-λ` from the right. The mean guards fix the probabilistic domain but are
unused by the algebraic
limit; only positivity of the rate is needed. -/
@[nolint unusedArguments]
theorem tendsto_sharedShiftPsi_neg_lambda_right {d : ℝ≥0∞} (_hd : 0 < d) (_hdfin : d ≠ ⊤)
    {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (sharedShiftPsi d lam) (𝓝[>] (-lam)) atTop := by
  unfold sharedShiftPsi
  exact tendsto_const_nhds.add_atTop
    (Real.tendsto_log_atTop.comp (tendsto_sharedShiftFactor_neg_lambda_right hlam))

end BGW.BranchingRandomWalk
