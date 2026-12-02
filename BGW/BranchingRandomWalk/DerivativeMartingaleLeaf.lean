/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinaryDerivativeMartingale
import BGW.BranchingRandomWalk.AddressedNermanRatio
public import BGW.BranchingRandomWalk.CriticalUndershoot
import all BGW.BranchingRandomWalk.DerivativeMartingaleLeafAux
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Support

/-!
# The high-start derivative-martingale limit of critical binary leaves

For the critical binary shared-shift branching random walk, the derivative martingale uses the
actual critical tilt, without rescaling the positions to tilt one. The number of first strict
lower exits from a high start, normalized by `ρ * t * exp (-ρ * t)`, converges in distribution
to the derivative-martingale limit times the explicit undershoot constant.
-/



@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

/-! ## The high-start derivative-martingale leaf limit -/

/-- The real-valued high-start leaf statistic of [AidekonHuZindy2013], normalized for the original
critical tilt. The leading factor `ρ` tracks the rescaling to tilt one. The convention
`.toReal ⊤ = 0` occurs only on a null set under the binary field law. At `t = 0` the external
factor makes the statistic zero; for `t < 0` the count is one, so the statistic is
`criticalBinaryTilt * t * exp (-criticalBinaryTilt * t)`. Only the asymptotic as `t → ∞` has
probabilistic content. -/
def criticalHighStartLeaf (t : ℝ) (ω : ReproductionField) : ℝ :=
  criticalBinaryTilt * t * Real.exp (-criticalBinaryTilt * t) *
    (firstNegativeProgeny t ω).toReal

/-- The high-start statistic is jointly measurable in its starting point and the field. -/
theorem measurable_criticalHighStartLeaf :
    Measurable (fun p : ℝ × ReproductionField => criticalHighStartLeaf p.1 p.2) := by
  exact ((measurable_const.mul measurable_fst).mul
    (Real.measurable_exp.comp (measurable_const.mul measurable_fst))).mul
      measurable_firstNegativeProgeny.ennreal_toReal

private theorem criticalBinaryUndershootRate_pos : 0 < (1 + criticalBinaryRate) / 2 := by
  have hlam : 0 < criticalBinaryRate := sharedShiftCriticalRate_pos (by norm_num)
  positivity

private theorem criticalBinaryTilt_lt_undershootRate :
    criticalBinaryTilt < (1 + criticalBinaryRate) / 2 := by
  have hlam : 0 < criticalBinaryRate := sharedShiftCriticalRate_pos (by norm_num)
  rw [show criticalBinaryTilt = (1 - criticalBinaryRate) / 2 from sharedShiftCriticalTilt_eq _]
  linarith

/-- The original-position constant of [AidekonHuZindy2013]: the exponential-undershoot excess
divided by the mean strict undershoot. Both integrals use the infinite iid product of
`criticalBinaryStepLaw`. The probability, integrability and positive-denominator theorems above
fence the junk values of the product measure, Bochner integrals and division. -/
def criticalHighStartConstant : ℝ :=
  ((∫ ξ, Real.exp (criticalBinaryTilt *
      firstNegativeUndershoot (walkPositions 0 ξ))
      ∂Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw)) - 1) /
    ∫ ξ, firstNegativeUndershoot (walkPositions 0 ξ)
      ∂Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw)

/-- In the critical binary model, the original-position high-start constant is `sqrt 2`. -/
theorem criticalHighStartConstant_eq_sqrt_two :
    criticalHighStartConstant = Real.sqrt 2 := by
  have hmean : (∫ ξ : ℕ → ℝ, firstNegativeUndershoot (walkPositions 0 ξ)
      ∂Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw)) =
        1 / ((1 + criticalBinaryRate) / 2) := by
    calc
      _ = ∫ x, x ∂(Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw)).map
          (fun ξ : ℕ → ℝ => firstNegativeUndershoot (walkPositions 0 ξ)) :=
        (integral_map (measurable_firstNegativeUndershoot_walkPositions 0).aemeasurable
          aestronglyMeasurable_id).symm
      _ = ∫ x, x ∂expMeasure ((1 + criticalBinaryRate) / 2) := by
        rw [criticalBinaryStepLaw_map_undershoot]
      _ = _ := derivativeMartingaleLeaf_integral_id_expMeasure criticalBinaryUndershootRate_pos
  have hexp : (∫ ξ : ℕ → ℝ, Real.exp (criticalBinaryTilt *
      firstNegativeUndershoot (walkPositions 0 ξ))
      ∂Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw)) =
        ((1 + criticalBinaryRate) / 2) / ((1 + criticalBinaryRate) / 2 - criticalBinaryTilt) := by
    calc
      _ = ∫ x, Real.exp (criticalBinaryTilt * x)
          ∂(Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw)).map
            (fun ξ : ℕ → ℝ => firstNegativeUndershoot (walkPositions 0 ξ)) := by
        symm
        apply integral_map (measurable_firstNegativeUndershoot_walkPositions 0).aemeasurable
        fun_prop
      _ = _ := by
        rw [criticalBinaryStepLaw_map_undershoot]
        exact (BGW.Probability.integral_exp_mul_expMeasure criticalBinaryUndershootRate_pos
          criticalBinaryTilt_lt_undershootRate).2
  have hsub : (1 + criticalBinaryRate) / 2 - criticalBinaryTilt = criticalBinaryRate := by
    rw [show criticalBinaryTilt = (1 - criticalBinaryRate) / 2 from sharedShiftCriticalTilt_eq _]
    ring
  rw [criticalHighStartConstant, hmean, hexp, hsub, criticalBinaryRate_eq]
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hne : 3 - 2 * Real.sqrt 2 ≠ 0 := by nlinarith
  field_simp [hne]
  nlinarith

private theorem criticalBinary_summable_stoppedLine_indicator {S : Set Address}
    (hS : S.Finite) (f : Address → ℝ) : Summable (S.indicator f) := by
  apply summable_of_hasFiniteSupport
  exact hS.subset Set.support_indicator_subset

private theorem criticalBinary_count_ne_top_of_finite (t : ℝ) (ω : ReproductionField)
    (hfin : (criticalStoppedLine t ω).Finite) : criticalStoppedLineCount t ω ≠ ⊤ := by
  have hcount : criticalStoppedLineCount t ω =
      ((criticalStoppedLine t ω).encard : ℝ≥0∞) := by
    rw [criticalStoppedLineCount, ← tsum_subtype]
    exact ENNReal.tsum_set_one _
  rw [hcount]
  exact_mod_cast hfin.encard_lt_top.ne

/-- AHZ (7.10), with `s = ρ t`, before dividing by the stopped-line count. -/
private theorem criticalBinary_stoppedDerivative_eq_components (t : ℝ) (ω : ReproductionField)
    (ht : t ≠ 0) (hfin : (criticalStoppedLine t ω).Finite) :
    criticalStoppedDerivativeMartingale t ω =
      (criticalBinaryTilt * t * Real.exp (-criticalBinaryTilt * t) /
        criticalBinaryTilt) *
      ((∑' u : Address, (criticalStoppedLine t ω).indicator (fun u =>
          Real.exp (criticalBinaryTilt * position 0 ω u + criticalBinaryTilt * t)) u) +
        (∑' u : Address, (criticalStoppedLine t ω).indicator (fun u =>
          -(criticalBinaryTilt * position 0 ω u + criticalBinaryTilt * t) *
            Real.exp (criticalBinaryTilt * position 0 ω u + criticalBinaryTilt * t)) u) /
          (criticalBinaryTilt * t)) := by
  classical
  have hrho : 0 < criticalBinaryTilt := sharedShiftCriticalTilt_pos (by norm_num)
  have hs : criticalBinaryTilt * t ≠ 0 := mul_ne_zero hrho.ne' ht
  let e : Address → ℝ := (criticalStoppedLine t ω).indicator (fun u =>
    Real.exp (criticalBinaryTilt * position 0 ω u + criticalBinaryTilt * t))
  let r : Address → ℝ := (criticalStoppedLine t ω).indicator (fun u =>
    -(criticalBinaryTilt * position 0 ω u + criticalBinaryTilt * t) *
      Real.exp (criticalBinaryTilt * position 0 ω u + criticalBinaryTilt * t))
  have he : Summable e := criticalBinary_summable_stoppedLine_indicator hfin _
  have hr : Summable r := criticalBinary_summable_stoppedLine_indicator hfin _
  change -(∑' u : Address, (criticalStoppedLine t ω).indicator (fun u =>
      position 0 ω u * Real.exp (criticalBinaryTilt * position 0 ω u)) u) =
    (criticalBinaryTilt * t * Real.exp (-criticalBinaryTilt * t) /
      criticalBinaryTilt) * ((∑' u, e u) + (∑' u, r u) / (criticalBinaryTilt * t))
  rw [← tsum_div_const, ← he.tsum_add (hr.div_const _), ← tsum_mul_left, ← tsum_neg]
  apply tsum_congr
  intro u
  by_cases hu : u ∈ criticalStoppedLine t ω
  · simp only [e, r, Set.indicator_of_mem hu]
    have hexp : Real.exp (-(criticalBinaryTilt * t)) *
        Real.exp (criticalBinaryTilt * position 0 ω u + criticalBinaryTilt * t) =
          Real.exp (criticalBinaryTilt * position 0 ω u) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      -(position 0 ω u * Real.exp (criticalBinaryTilt * position 0 ω u)) =
          -(position 0 ω u * (Real.exp (-(criticalBinaryTilt * t)) *
            Real.exp (criticalBinaryTilt * position 0 ω u + criticalBinaryTilt * t))) := by
              rw [hexp]
      _ = (criticalBinaryTilt * t * Real.exp (-criticalBinaryTilt * t) /
          criticalBinaryTilt) *
          (Real.exp (criticalBinaryTilt * position 0 ω u + criticalBinaryTilt * t) +
            (-(criticalBinaryTilt * position 0 ω u + criticalBinaryTilt * t) *
              Real.exp (criticalBinaryTilt * position 0 ω u + criticalBinaryTilt * t)) /
              (criticalBinaryTilt * t)) := by
          field_simp [hrho.ne', hs]
          ring
  · simp [e, r, Set.indicator_of_notMem hu]

/-- The normalized high-start count is the stopped martingale divided by the two Nerman
terms. This is the algebraic division step at the end of AHZ Lemma 15. -/
private theorem criticalBinary_highStartLeaf_eq_components (t : ℝ) (ω : ReproductionField)
    (ht : 0 < t) (hfin : (criticalStoppedLine t ω).Finite)
    (hcount : 0 < (criticalStoppedLineCount t ω).toReal)
    (hden :
      (∑' u : Address, (criticalStoppedLine t ω).indicator (fun u =>
        Real.exp (criticalBinaryTilt * position 0 ω u + criticalBinaryTilt * t)) u) /
        (criticalStoppedLineCount t ω).toReal +
      ((∑' u : Address, (criticalStoppedLine t ω).indicator (fun u =>
        -(criticalBinaryTilt * position 0 ω u + criticalBinaryTilt * t) *
          Real.exp (criticalBinaryTilt * position 0 ω u + criticalBinaryTilt * t)) u) /
        (criticalStoppedLineCount t ω).toReal) / (criticalBinaryTilt * t) ≠ 0) :
    criticalHighStartLeaf t ω =
      criticalBinaryTilt * criticalStoppedDerivativeMartingale t ω /
        ((∑' u : Address, (criticalStoppedLine t ω).indicator (fun u =>
          Real.exp (criticalBinaryTilt * position 0 ω u + criticalBinaryTilt * t)) u) /
          (criticalStoppedLineCount t ω).toReal +
        ((∑' u : Address, (criticalStoppedLine t ω).indicator (fun u =>
          -(criticalBinaryTilt * position 0 ω u + criticalBinaryTilt * t) *
            Real.exp (criticalBinaryTilt * position 0 ω u + criticalBinaryTilt * t)) u) /
          (criticalStoppedLineCount t ω).toReal) / (criticalBinaryTilt * t)) := by
  classical
  have hrho : 0 < criticalBinaryTilt := sharedShiftCriticalTilt_pos (by norm_num)
  have hs : criticalBinaryTilt * t ≠ 0 := mul_ne_zero hrho.ne' ht.ne'
  apply (eq_div_iff hden).2
  rw [criticalHighStartLeaf, ← criticalStoppedLineCount_eq_firstNegativeProgeny,
    criticalBinary_stoppedDerivative_eq_components t ω ht.ne' hfin]
  field_simp [hcount.ne', hs, hrho.ne']

/-- Lemma 15 of [AidekonHuZindy2013], restored from tilt one to the actual binary critical
tilt. The number of first strict lower exits from start `t`, multiplied by
`ρ * t * exp (-ρ * t)`, converges in distribution to `c* ∂W∞`. The results of [Nerman1981] and
[BigginsKyprianou2004] are proof obligations, not premises. -/
theorem tendstoInDistribution_criticalHighStartLeaf :
    TendstoInDistribution
      criticalHighStartLeaf atTop
      (fun ω => criticalHighStartConstant * criticalDerivativeMartingaleLimit ω)
      (fun _ => fieldLaw sharedShiftCriticalBinaryLaw)
      (fieldLaw sharedShiftCriticalBinaryLaw) := by
  have hrho : 0 < criticalBinaryTilt := sharedShiftCriticalTilt_pos (by norm_num)
  apply tendstoInDistribution_of_ae_tendsto
    (fun t => (measurable_criticalHighStartLeaf.comp
      (measurable_const.prodMk measurable_id)).aemeasurable)
    (measurable_const.mul measurable_criticalDerivativeMartingaleLimit).aemeasurable
  filter_upwards [ae_tendsto_criticalStoppedDerivativeMartingale,
    AddressedNermanRatio.ae_addressedCritical_exponential_ratio_bridge,
    AddressedNermanRatio.ae_addressedCritical_remainder_ratio_bridge,
    ae_criticalStoppedLine_finite,
    AddressedNermanRatio.ae_addressedCritical_joint_acceptance_bridge]
      with ω hD hE hR hfin hjoint
  have htime : Tendsto (fun t : ℝ => criticalBinaryTilt * t) atTop atTop :=
    tendsto_id.const_mul_atTop hrho
  have hEt : Tendsto (fun t : ℝ =>
      (∑' u : Address, (criticalStoppedLine t ω).indicator (fun u =>
        Real.exp (criticalBinaryTilt * position 0 ω u + criticalBinaryTilt * t)) u) /
        (criticalStoppedLineCount t ω).toReal) atTop
      (𝓝 ((Real.sqrt 2 - 1) / Real.sqrt 2)) := by
    simpa only [Function.comp_def, mul_div_cancel_left₀ _ hrho.ne'] using hE.comp htime
  have hRs : Tendsto (fun s : ℝ =>
      ((∑' u : Address, (criticalStoppedLine (s / criticalBinaryTilt) ω).indicator (fun u =>
        -(criticalBinaryTilt * position 0 ω u + s) *
          Real.exp (criticalBinaryTilt * position 0 ω u + s)) u) /
        (criticalStoppedLineCount (s / criticalBinaryTilt) ω).toReal) / s) atTop
      (𝓝 0) := hR.div_atTop tendsto_id
  have hRt : Tendsto (fun t : ℝ =>
      ((∑' u : Address, (criticalStoppedLine t ω).indicator (fun u =>
        -(criticalBinaryTilt * position 0 ω u + criticalBinaryTilt * t) *
          Real.exp (criticalBinaryTilt * position 0 ω u + criticalBinaryTilt * t)) u) /
        (criticalStoppedLineCount t ω).toReal) / (criticalBinaryTilt * t)) atTop
      (𝓝 0) := by
    simpa only [Function.comp_def, mul_div_cancel_left₀ _ hrho.ne'] using hRs.comp htime
  have hden := hEt.add hRt
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hlimpos : 0 < (Real.sqrt 2 - 1) / Real.sqrt 2 + 0 := by
    have := Real.one_lt_sqrt_two
    positivity
  have hden_event : ∀ᶠ x in 𝓝 ((Real.sqrt 2 - 1) / Real.sqrt 2 + 0), 0 < x :=
    eventually_gt_nhds hlimpos
  have hquot : Tendsto (fun t : ℝ =>
      criticalBinaryTilt * criticalStoppedDerivativeMartingale t ω /
        ((∑' u : Address, (criticalStoppedLine t ω).indicator (fun u =>
          Real.exp (criticalBinaryTilt * position 0 ω u + criticalBinaryTilt * t)) u) /
          (criticalStoppedLineCount t ω).toReal +
        ((∑' u : Address, (criticalStoppedLine t ω).indicator (fun u =>
          -(criticalBinaryTilt * position 0 ω u + criticalBinaryTilt * t) *
            Real.exp (criticalBinaryTilt * position 0 ω u + criticalBinaryTilt * t)) u) /
          (criticalStoppedLineCount t ω).toReal) / (criticalBinaryTilt * t))) atTop
      (𝓝 (criticalBinaryTilt * criticalDerivativeMartingaleLimit ω /
        ((Real.sqrt 2 - 1) / Real.sqrt 2 + 0))) := by
    apply (hD.const_mul criticalBinaryTilt).div hden
    exact ne_of_gt hlimpos
  have hmain : Tendsto (fun t : ℝ => criticalHighStartLeaf t ω) atTop
      (𝓝 (criticalBinaryTilt * criticalDerivativeMartingaleLimit ω /
        ((Real.sqrt 2 - 1) / Real.sqrt 2 + 0))) := by
    apply hquot.congr'
    filter_upwards [eventually_gt_atTop 0,
      hden.eventually hden_event] with t ht hd
    have hc : 0 < criticalStoppedLineCount t ω := by
      have hc' := hjoint.2.2.2.1 (criticalBinaryTilt * t) (mul_nonneg hrho.le ht.le)
      simpa only [mul_div_cancel_left₀ _ hrho.ne'] using hc'.2
    exact (criticalBinary_highStartLeaf_eq_components t ω ht (hfin t)
      (ENNReal.toReal_pos hc.ne' (criticalBinary_count_ne_top_of_finite t ω (hfin t))) hd.ne').symm
  have hvalue : criticalBinaryTilt * criticalDerivativeMartingaleLimit ω /
      ((Real.sqrt 2 - 1) / Real.sqrt 2 + 0) =
        Real.sqrt 2 * criticalDerivativeMartingaleLimit ω := by
    rw [criticalBinaryTilt_eq]
    have hsub : Real.sqrt 2 - 1 ≠ 0 := by
      rw [← criticalBinaryTilt_eq]
      exact hrho.ne'
    field_simp [hsub, hsqrt.ne']
    ring
  simpa only [Function.comp_def, id_eq, Pi.mul_apply,
    criticalHighStartConstant_eq_sqrt_two, hvalue] using hmain

end BGW.BranchingRandomWalk
