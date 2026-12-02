/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalDaryDerivativeMartingale
public import BGW.BranchingRandomWalk.CriticalDaryField
import BGW.BranchingRandomWalk.CriticalDaryNermanRatios
import BGW.BranchingRandomWalk.CriticalDaryStoppedLine
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# The high-start derivative-martingale limit of critical `d`-ary leaves

For the critical deterministic `d`-ary shared-shift branching random walk, the number of first
strict lower exits from a high start, normalized by `ρ * t * exp (-ρ * t)`, converges in
distribution to the derivative-martingale limit times `√(d(d-1))`. Positions and the critical
tilt retain their original scaling.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

/-! ## The high-start derivative-martingale leaf limit -/

/-- The real-valued high-start leaf statistic of [AidekonHuZindy2013], normalized at the actual
critical `d`-ary tilt. The leading factor `rho` tracks the rescaling to tilt one. An empty exit
line gives zero. The convention `.toReal ⊤ = 0` also sends an infinite exit line to zero; this
case is null under `fieldLaw (sharedShiftCriticalDaryLaw d hd)`. At `t = 0` the statistic is
zero; for `t < 0` it is `rho*t*exp(-rho*t)`. Only the limit as `t → ∞` has
probabilistic content.
The `_hd` binder fixes the probabilistic domain although the finite expression does not
mention it. -/
@[nolint unusedArguments]
def criticalDaryHighStartLeaf (d : ℕ) (_hd : 2 ≤ d) (t : ℝ) (ω : ReproductionField) : ℝ :=
  sharedShiftCriticalTilt d * t * Real.exp (-sharedShiftCriticalTilt d * t) *
    (firstNegativeProgeny t ω).toReal

/-- The critical `d`-ary high-start statistic is jointly measurable in its starting point and
the field. -/
theorem measurable_criticalDaryHighStartLeaf (d : ℕ) (hd : 2 ≤ d) :
    Measurable (fun p : ℝ × ReproductionField => criticalDaryHighStartLeaf d hd p.1 p.2) := by
  exact ((measurable_const.mul measurable_fst).mul
    (Real.measurable_exp.comp (measurable_const.mul measurable_fst))).mul
      measurable_firstNegativeProgeny.ennreal_toReal

/-- The original-position high-start constant of [AidekonHuZindy2013]: the exponential-undershoot
excess divided by the mean strict undershoot. Both integrals use the infinite iid product of the
critical `d`-ary step law. Field's probability, integrability and positive-denominator theorems
fence the junk values of the product measure, Bochner integrals and division. -/
def criticalDaryHighStartConstant (d : ℕ) (hd : 2 ≤ d) : ℝ :=
  ((∫ ξ : ℕ → ℝ, Real.exp (sharedShiftCriticalTilt d *
      firstNegativeUndershoot (walkPositions 0 ξ))
      ∂Measure.infinitePi (fun _ : ℕ => criticalDaryStepLaw d hd)) - 1) /
    ∫ ξ : ℕ → ℝ, firstNegativeUndershoot (walkPositions 0 ξ)
      ∂Measure.infinitePi (fun _ : ℕ => criticalDaryStepLaw d hd)

/-- The critical `d`-ary high-start constant is `√(d(d-1))`. This recovers `√2` in the binary
case and `√6` in the ternary case. -/
theorem criticalDaryHighStartConstant_eq_sqrt (d : ℕ) (hd : 2 ≤ d) :
    criticalDaryHighStartConstant d hd = Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)) := by
  have hrho : 0 < sharedShiftCriticalTilt d :=
    sharedShiftCriticalTilt_pos (by
      rw [ENNReal.toReal_natCast]
      exact_mod_cast (show 1 < d by omega))
  have ha : 0 < 1 - sharedShiftCriticalTilt d :=
    sub_pos.mpr (sharedShiftCriticalTilt_lt_one (by
      rw [ENNReal.toReal_natCast]
      exact_mod_cast (show 1 < d by omega)))
  have hrate : 0 < sharedShiftCriticalRate d :=
    sharedShiftCriticalRate_pos (by
      rw [ENNReal.toReal_natCast]
      exact_mod_cast (show 1 < d by omega))
  have hmean : (∫ ξ : ℕ → ℝ, firstNegativeUndershoot (walkPositions 0 ξ)
      ∂Measure.infinitePi (fun _ : ℕ => criticalDaryStepLaw d hd)) =
        1 / (1 - sharedShiftCriticalTilt d) := by
    apply mul_left_cancel₀ hrho.ne'
    calc
      sharedShiftCriticalTilt d * (∫ ξ : ℕ → ℝ,
          firstNegativeUndershoot (walkPositions 0 ξ)
          ∂Measure.infinitePi (fun _ : ℕ => criticalDaryStepLaw d hd)) =
          criticalDaryNermanNumerator d hd := rfl
      _ = sharedShiftCriticalTilt d / (1 - sharedShiftCriticalTilt d) :=
        criticalDaryNermanNumerator_eq d hd
      _ = sharedShiftCriticalTilt d * (1 / (1 - sharedShiftCriticalTilt d)) := by ring
  have hconst : sharedShiftCriticalTilt d * (1 - sharedShiftCriticalTilt d) /
      sharedShiftCriticalRate d = Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)) := by
    rw [show sharedShiftCriticalRate d =
      (1 - sharedShiftCriticalTilt d) - sharedShiftCriticalTilt d by
        rw [sharedShiftCriticalTilt_eq]; ring]
    exact criticalDary_criticalConstant_eq_sqrt d
  rw [criticalDaryHighStartConstant, show
    (∫ ξ : ℕ → ℝ, Real.exp (sharedShiftCriticalTilt d *
      firstNegativeUndershoot (walkPositions 0 ξ))
      ∂Measure.infinitePi (fun _ : ℕ => criticalDaryStepLaw d hd)) - 1 =
      criticalDaryNermanDenominator d hd from rfl,
    criticalDaryNermanDenominator_eq, hmean]
  calc
    sharedShiftCriticalTilt d / sharedShiftCriticalRate d /
        (1 / (1 - sharedShiftCriticalTilt d)) =
      sharedShiftCriticalTilt d * (1 - sharedShiftCriticalTilt d) /
        sharedShiftCriticalRate d := by
          field_simp [ha.ne', hrate.ne']
    _ = _ := hconst

private theorem daryDerivativeLeaf_summable_stoppedLine_indicator {S : Set Address}
    (hS : S.Finite) (f : Address → ℝ) : Summable (S.indicator f) := by
  apply summable_of_hasFiniteSupport
  exact hS.subset Set.support_indicator_subset

private theorem daryDerivativeLeaf_count_ne_top_of_finite (t : ℝ) (ω : ReproductionField)
    (hfin : (criticalStoppedLine t ω).Finite) : criticalStoppedLineCount t ω ≠ ⊤ := by
  have hcount : criticalStoppedLineCount t ω =
      ((criticalStoppedLine t ω).encard : ℝ≥0∞) := by
    rw [criticalStoppedLineCount, ← tsum_subtype]
    exact ENNReal.tsum_set_one _
  rw [hcount]
  exact_mod_cast hfin.encard_lt_top.ne

/-- AHZ (7.10), with `s = ρ t`, before dividing by the stopped-line count. -/
private theorem daryDerivativeLeaf_stoppedDerivative_eq_components (d : ℕ) (hd : 2 ≤ d)
    (t : ℝ) (ω : ReproductionField) (ht : t ≠ 0)
    (hfin : (criticalStoppedLine t ω).Finite) :
    criticalDaryStoppedDerivativeMartingale d hd t ω =
      (sharedShiftCriticalTilt d * t * Real.exp (-sharedShiftCriticalTilt d * t) /
        sharedShiftCriticalTilt d) *
      (criticalDaryTiltOneStoppedLineExponentialSum d (sharedShiftCriticalTilt d * t) ω +
        criticalDaryTiltOneStoppedLineRemainder d (sharedShiftCriticalTilt d * t) ω /
          (sharedShiftCriticalTilt d * t)) := by
  classical
  have hrho : 0 < sharedShiftCriticalTilt d :=
    sharedShiftCriticalTilt_pos (by
      rw [ENNReal.toReal_natCast]
      exact_mod_cast (show 1 < d by omega))
  have hs : sharedShiftCriticalTilt d * t ≠ 0 := mul_ne_zero hrho.ne' ht
  let e : Address → ℝ := (criticalStoppedLine t ω).indicator (fun u =>
    Real.exp (sharedShiftCriticalTilt d * position 0 ω u + sharedShiftCriticalTilt d * t))
  let r : Address → ℝ := (criticalStoppedLine t ω).indicator (fun u =>
    -(sharedShiftCriticalTilt d * position 0 ω u + sharedShiftCriticalTilt d * t) *
      Real.exp (sharedShiftCriticalTilt d * position 0 ω u + sharedShiftCriticalTilt d * t))
  have he : Summable e := daryDerivativeLeaf_summable_stoppedLine_indicator hfin _
  have hr : Summable r := daryDerivativeLeaf_summable_stoppedLine_indicator hfin _
  simp only [criticalDaryTiltOneStoppedLineExponentialSum,
    criticalDaryTiltOneStoppedLineRemainder, criticalDaryTiltOneStoppedLine,
    mul_div_cancel_left₀ _ hrho.ne']
  have hrem : -(∑' u : Address, (criticalStoppedLine t ω).indicator (fun u =>
      (sharedShiftCriticalTilt d * position 0 ω u + sharedShiftCriticalTilt d * t) *
        Real.exp (sharedShiftCriticalTilt d * position 0 ω u +
          sharedShiftCriticalTilt d * t)) u) = ∑' u, r u := by
    rw [← tsum_neg]
    apply tsum_congr
    intro u
    by_cases hu : u ∈ criticalStoppedLine t ω
    · simp only [r, Set.indicator_of_mem hu]
      ring
    · simp [r, Set.indicator_of_notMem hu]
  rw [hrem]
  change -(∑' u : Address, (criticalStoppedLine t ω).indicator (fun u =>
      position 0 ω u * Real.exp (sharedShiftCriticalTilt d * position 0 ω u)) u) =
    (sharedShiftCriticalTilt d * t * Real.exp (-sharedShiftCriticalTilt d * t) /
      sharedShiftCriticalTilt d) *
      ((∑' u, e u) + (∑' u, r u) / (sharedShiftCriticalTilt d * t))
  rw [← tsum_div_const, ← he.tsum_add (hr.div_const _), ← tsum_mul_left, ← tsum_neg]
  apply tsum_congr
  intro u
  by_cases hu : u ∈ criticalStoppedLine t ω
  · simp only [e, r, Set.indicator_of_mem hu]
    have hexp : Real.exp (-(sharedShiftCriticalTilt d * t)) *
        Real.exp (sharedShiftCriticalTilt d * position 0 ω u + sharedShiftCriticalTilt d * t) =
          Real.exp (sharedShiftCriticalTilt d * position 0 ω u) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      -(position 0 ω u * Real.exp (sharedShiftCriticalTilt d * position 0 ω u)) =
          -(position 0 ω u * (Real.exp (-(sharedShiftCriticalTilt d * t)) *
            Real.exp (sharedShiftCriticalTilt d * position 0 ω u +
              sharedShiftCriticalTilt d * t))) := by rw [hexp]
      _ = (sharedShiftCriticalTilt d * t * Real.exp (-sharedShiftCriticalTilt d * t) /
          sharedShiftCriticalTilt d) *
          (Real.exp (sharedShiftCriticalTilt d * position 0 ω u +
            sharedShiftCriticalTilt d * t) +
            (-(sharedShiftCriticalTilt d * position 0 ω u + sharedShiftCriticalTilt d * t) *
              Real.exp (sharedShiftCriticalTilt d * position 0 ω u +
                sharedShiftCriticalTilt d * t)) / (sharedShiftCriticalTilt d * t)) := by
          field_simp [hrho.ne', hs]
          ring
  · simp [e, r, Set.indicator_of_notMem hu]

/-- The normalized high-start count is the stopped martingale divided by the two Nerman
terms. This is the algebraic division step at the end of AHZ Lemma 15. -/
private theorem daryDerivativeLeaf_highStartLeaf_eq_components (d : ℕ) (hd : 2 ≤ d)
    (t : ℝ) (ω : ReproductionField) (ht : 0 < t)
    (hfin : (criticalStoppedLine t ω).Finite)
    (hcount : 0 < (criticalStoppedLineCount t ω).toReal)
    (hden : criticalDaryTiltOneStoppedLineExponentialAverage d
        (sharedShiftCriticalTilt d * t) ω +
      criticalDaryTiltOneStoppedLineRemainderAverage d (sharedShiftCriticalTilt d * t) ω /
        (sharedShiftCriticalTilt d * t) ≠ 0) :
    criticalDaryHighStartLeaf d hd t ω =
      sharedShiftCriticalTilt d * criticalDaryStoppedDerivativeMartingale d hd t ω /
        (criticalDaryTiltOneStoppedLineExponentialAverage d
          (sharedShiftCriticalTilt d * t) ω +
        criticalDaryTiltOneStoppedLineRemainderAverage d (sharedShiftCriticalTilt d * t) ω /
          (sharedShiftCriticalTilt d * t)) := by
  classical
  have hrho : 0 < sharedShiftCriticalTilt d :=
    sharedShiftCriticalTilt_pos (by
      rw [ENNReal.toReal_natCast]
      exact_mod_cast (show 1 < d by omega))
  have hs : sharedShiftCriticalTilt d * t ≠ 0 := mul_ne_zero hrho.ne' ht.ne'
  apply (eq_div_iff hden).2
  rw [criticalDaryHighStartLeaf, ← criticalStoppedLineCount_eq_firstNegativeProgeny,
    daryDerivativeLeaf_stoppedDerivative_eq_components d hd t ω ht.ne' hfin,
    criticalDaryTiltOneStoppedLineExponentialAverage,
    criticalDaryTiltOneStoppedLineRemainderAverage,
    criticalDaryTiltOneStoppedLineCount]
  simp only [mul_div_cancel_left₀ _ hrho.ne']
  field_simp [hcount.ne', hs, hrho.ne']

/-- Lemma 15 of [AidekonHuZindy2013], at the actual critical `d`-ary tilt. The number of first
strict lower exits from start `t`, multiplied by `rho*t*exp(-rho*t)`, converges in distribution
to `√(d(d-1))` times the derivative-martingale limit. Nerman and Biggins--Kyprianou are proof
obligations, not premises. -/
theorem tendstoInDistribution_criticalDaryHighStartLeaf (d : ℕ) (hd : 2 ≤ d) :
    TendstoInDistribution
      (criticalDaryHighStartLeaf d hd) atTop
      (fun ω => criticalDaryHighStartConstant d hd *
        criticalDaryDerivativeMartingaleLimit d hd ω)
      (fun _ => fieldLaw (sharedShiftCriticalDaryLaw d hd))
      (fieldLaw (sharedShiftCriticalDaryLaw d hd)) := by
  have hrho : 0 < sharedShiftCriticalTilt d :=
    sharedShiftCriticalTilt_pos (by
      rw [ENNReal.toReal_natCast]
      exact_mod_cast (show 1 < d by omega))
  have ha : 0 < 1 - sharedShiftCriticalTilt d :=
    sub_pos.mpr (sharedShiftCriticalTilt_lt_one (by
      rw [ENNReal.toReal_natCast]
      exact_mod_cast (show 1 < d by omega)))
  have hrate : 0 < sharedShiftCriticalRate d :=
    sharedShiftCriticalRate_pos (by
      rw [ENNReal.toReal_natCast]
      exact_mod_cast (show 1 < d by omega))
  apply tendstoInDistribution_of_ae_tendsto
    (fun t => ((measurable_criticalDaryHighStartLeaf d hd).comp
      (measurable_const.prodMk measurable_id)).aemeasurable)
    (measurable_const.mul (measurable_criticalDaryDerivativeMartingaleLimit d hd)).aemeasurable
  filter_upwards [ae_tendsto_criticalDaryStoppedDerivativeMartingale d hd,
    ae_tendsto_criticalDaryTiltOneStoppedLineExponentialAverage d hd,
    ae_tendsto_criticalDaryTiltOneStoppedLineRemainderAverage d hd,
    ae_criticalDaryStoppedLine_finite d hd,
    ae_criticalDaryTiltOneStoppedLineCount_finite_and_pos d hd]
      with ω hD hE hR hfin hjoint
  have htime : Tendsto (fun t : ℝ => sharedShiftCriticalTilt d * t) atTop atTop :=
    tendsto_id.const_mul_atTop hrho
  have hEt : Tendsto (fun t : ℝ =>
      criticalDaryTiltOneStoppedLineExponentialAverage d (sharedShiftCriticalTilt d * t) ω)
      atTop (𝓝 (criticalDaryNermanRatioLimit d hd)) := hE.comp htime
  have hRs : Tendsto (fun s : ℝ =>
      criticalDaryTiltOneStoppedLineRemainderAverage d s ω / s) atTop (𝓝 0) :=
    hR.div_atTop tendsto_id
  have hRt : Tendsto (fun t : ℝ =>
      criticalDaryTiltOneStoppedLineRemainderAverage d (sharedShiftCriticalTilt d * t) ω /
        (sharedShiftCriticalTilt d * t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def] using hRs.comp htime
  have hden := hEt.add hRt
  have hlimpos : 0 < criticalDaryNermanRatioLimit d hd + 0 := by
    rw [criticalDaryNermanRatioLimit_eq]
    positivity
  have hden_event : ∀ᶠ x in 𝓝 (criticalDaryNermanRatioLimit d hd + 0), 0 < x :=
    eventually_gt_nhds hlimpos
  have hquot : Tendsto (fun t : ℝ =>
      sharedShiftCriticalTilt d * criticalDaryStoppedDerivativeMartingale d hd t ω /
        (criticalDaryTiltOneStoppedLineExponentialAverage d
          (sharedShiftCriticalTilt d * t) ω +
        criticalDaryTiltOneStoppedLineRemainderAverage d (sharedShiftCriticalTilt d * t) ω /
          (sharedShiftCriticalTilt d * t))) atTop
      (𝓝 (sharedShiftCriticalTilt d * criticalDaryDerivativeMartingaleLimit d hd ω /
        (criticalDaryNermanRatioLimit d hd + 0))) := by
    apply (hD.const_mul (sharedShiftCriticalTilt d)).div hden
    exact ne_of_gt hlimpos
  have hmain : Tendsto (fun t : ℝ => criticalDaryHighStartLeaf d hd t ω) atTop
      (𝓝 (sharedShiftCriticalTilt d * criticalDaryDerivativeMartingaleLimit d hd ω /
        (criticalDaryNermanRatioLimit d hd + 0))) := by
    apply hquot.congr'
    filter_upwards [eventually_gt_atTop 0, hden.eventually hden_event] with t ht hdenom
    have hc : 0 < criticalStoppedLineCount t ω := by
      have hc' := hjoint.2 (sharedShiftCriticalTilt d * t) (mul_nonneg hrho.le ht.le)
      simpa only [criticalDaryTiltOneStoppedLineCount,
        mul_div_cancel_left₀ _ hrho.ne'] using hc'
    exact (daryDerivativeLeaf_highStartLeaf_eq_components d hd t ω ht (hfin t)
      (ENNReal.toReal_pos hc.ne' (daryDerivativeLeaf_count_ne_top_of_finite t ω (hfin t)))
      hdenom.ne').symm
  have hconst : sharedShiftCriticalTilt d * (1 - sharedShiftCriticalTilt d) /
      sharedShiftCriticalRate d = Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)) := by
    rw [show sharedShiftCriticalRate d =
      (1 - sharedShiftCriticalTilt d) - sharedShiftCriticalTilt d by
        rw [sharedShiftCriticalTilt_eq]; ring]
    exact criticalDary_criticalConstant_eq_sqrt d
  have hvalue : sharedShiftCriticalTilt d * criticalDaryDerivativeMartingaleLimit d hd ω /
      (criticalDaryNermanRatioLimit d hd + 0) =
        Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)) *
          criticalDaryDerivativeMartingaleLimit d hd ω := by
    rw [criticalDaryNermanRatioLimit_eq]
    calc
      sharedShiftCriticalTilt d * criticalDaryDerivativeMartingaleLimit d hd ω /
          (sharedShiftCriticalRate d / (1 - sharedShiftCriticalTilt d) + 0) =
        (sharedShiftCriticalTilt d * (1 - sharedShiftCriticalTilt d) /
          sharedShiftCriticalRate d) * criticalDaryDerivativeMartingaleLimit d hd ω := by
            field_simp [ha.ne', hrate.ne']
            ring
      _ = _ := by rw [hconst]
  simpa only [Function.comp_def, id_eq, Pi.mul_apply,
    criticalDaryHighStartConstant_eq_sqrt, hvalue] using hmain

end BGW.BranchingRandomWalk
