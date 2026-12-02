/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.CompoundPoisson
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Lévy triples and convolution semigroups

A real Lévy triple consists of a drift, a nonnegative Gaussian standard deviation, and a Lévy
jump measure. Its validity conditions include integrability of `min 1 (y ^ 2)` and exclude atoms
at zero and at the endpoints of the compensating interval. In the convention of
[BertoinKortchemski2016], compensation by `Complex.I * u * y` is active on the closed interval
`[-1,1]`, and the Gaussian contribution is `-((σ : ℝ) ^ 2 * (u : ℂ) ^ 2) / 2`.

A continuous convolution semigroup is a weakly continuous family of real probability measures,
starting at the zero Dirac law and satisfying `ν (s + t) = ν s ⊛ ν t`, expressed below with
`Measure.conv`. A valid triple determines such a semigroup whose characteristic function at time
`t` and frequency `u` is `Complex.exp (t * levyExponent triple u)`. The weak-continuity reference
is [Billingsley1999].
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace BGW.Probability.Levy

/-- A real Lévy triple. The jump measure `Pi` is arbitrary; validity, rather than its type,
supplies the required finiteness and integrability conditions. -/
structure RealLevyTriple where
  /-- The drift in the closed-unit-interval compensation convention. -/
  b : ℝ
  /-- The nonnegative Gaussian standard deviation. -/
  σ : ℝ≥0
  /-- The Lévy jump measure in the [BertoinKortchemski2016] naming convention. -/
  Pi : Measure ℝ

/-- A real triple is valid when its jump measure has no atoms at `0`, `-1`, and `1` and
integrates `min 1 (y ^ 2)`. The endpoint exclusions retain the boundary convention of
[BertoinKortchemski2016]. -/
def IsValidRealLevyTriple (triple : RealLevyTriple) : Prop :=
  triple.Pi {0} = 0 ∧ triple.Pi {-1} = 0 ∧ triple.Pi {1} = 0 ∧
    Integrable (fun y => min 1 (y ^ 2)) triple.Pi

/-- The Lévy--Khintchine characteristic exponent, with compensation by `i u y` on the closed
unit interval and Gaussian quadratic term `-σ²u²/2`. For nonintegrable jump data the Bochner
integral uses Lean's zero convention; `IsValidRealLevyTriple` gives the integrability needed for
the Lévy--Khintchine interpretation. -/
noncomputable def levyExponent (triple : RealLevyTriple) (u : ℝ) : ℂ :=
  -((1 / 2 : ℂ) * (triple.σ : ℝ) ^ 2 * (u : ℂ) ^ 2) +
    Complex.I * triple.b * u +
    ∫ y, (Complex.exp (Complex.I * u * y) - 1 -
      Set.indicator (Icc (-1 : ℝ) (1 : ℝ)) (fun z => Complex.I * u * z) y) ∂triple.Pi

/-- A weakly continuous real convolution semigroup consists of probability laws starting at the
zero Dirac law and satisfying the `Measure.conv` convolution equation at all times. -/
def IsContinuousConvolutionSemigroup (ν : ℝ≥0 → ProbabilityMeasure ℝ) : Prop :=
  (ν 0 : Measure ℝ) = Measure.dirac 0 ∧
    (∀ s t, (ν (s + t) : Measure ℝ) =
      (ν s : Measure ℝ).conv (ν t : Measure ℝ)) ∧
    Continuous ν

/-- A semigroup has a triple's exponent when the characteristic function at every time `t` and
frequency `u` is exactly `exp (t * ψ(u))`, with no rescaling or time-one premise. The
Lévy--Khintchine interpretation assumes `IsValidRealLevyTriple triple`; this specification
predicate does not itself add that premise. -/
def HasLevyExponent (triple : RealLevyTriple)
    (ν : ℝ≥0 → ProbabilityMeasure ℝ) : Prop :=
  ∀ t u, charFun (ν t : Measure ℝ) u =
    Complex.exp ((t : ℝ) * levyExponent triple u)

private noncomputable def jumpTerm (u y : ℝ) : ℂ :=
  Complex.exp (Complex.I * u * y) - 1 -
    Set.indicator (Icc (-1 : ℝ) 1) (fun z => Complex.I * u * z) y

private theorem measurable_jumpTerm (u : ℝ) : Measurable (jumpTerm u) := by
  unfold jumpTerm
  exact (by fun_prop : Measurable (fun y : ℝ => Complex.exp (Complex.I * u * y) - 1)).sub
    (Measurable.indicator (by fun_prop) measurableSet_Icc)

private theorem norm_jumpTerm_le (u y M : ℝ) (hu : |u| ≤ M) :
    ‖jumpTerm u y‖ ≤ (2 + 3 * M ^ 2) * min 1 (y ^ 2) := by
  have hM : 0 ≤ M := (abs_nonneg u).trans hu
  have hexp : ‖Complex.exp (Complex.I * u * y)‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  have hsub : ‖Complex.exp (Complex.I * u * y) - 1‖ ≤ 2 := by
    simpa [hexp, one_add_one_eq_two] using norm_sub_le (Complex.exp (Complex.I * u * y)) (1 : ℂ)
  have hz : ‖Complex.I * (u : ℂ) * (y : ℂ)‖ = |u| * |y| := by
    simp
  by_cases hy : y ∈ Icc (-1 : ℝ) 1
  · have hys : y ^ 2 ≤ 1 := by
      nlinarith [hy.1, hy.2, mul_nonneg (show 0 ≤ y + 1 by linarith [hy.1])
        (show 0 ≤ 1 - y by linarith [hy.2])]
    have hnormsq : ‖Complex.I * (u : ℂ) * y‖ ^ 2 ≤ M ^ 2 * y ^ 2 := by
      rw [hz, mul_pow, sq_abs y]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg u) hu 2) (sq_nonneg y)
    rw [jumpTerm, indicator_of_mem hy, min_eq_right hys]
    by_cases hsmall : ‖Complex.I * (u : ℂ) * y‖ ≤ 1
    · exact (Complex.norm_exp_sub_one_sub_id_le hsmall).trans (hnormsq.trans (by nlinarith))
    · have hlarge : 1 ≤ ‖Complex.I * (u : ℂ) * y‖ := (le_of_not_ge hsmall)
      calc
        _ ≤ ‖Complex.exp (Complex.I * u * y) - 1‖ + ‖Complex.I * (u : ℂ) * y‖ :=
          norm_sub_le _ _
        _ ≤ 3 * ‖Complex.I * (u : ℂ) * y‖ ^ 2 := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hlarge) (norm_nonneg
            (Complex.I * (u : ℂ) * (y : ℂ)))]
        _ ≤ _ := by nlinarith
  · have hyabs : 1 ≤ |y| := by
      by_contra! h
      exact hy ⟨by linarith [(abs_lt.mp h).1], (abs_lt.mp h).2.le⟩
    have hys : 1 ≤ y ^ 2 := by nlinarith [sq_abs y]
    rw [jumpTerm, indicator_of_notMem hy, sub_zero, min_eq_left hys, mul_one]
    exact hsub.trans (by nlinarith [sq_nonneg M])

private theorem integrable_jumpTerm {πμ : Measure ℝ}
    (hπμ : Integrable (fun y : ℝ => min 1 (y ^ 2)) πμ) (u : ℝ) :
    Integrable (jumpTerm u) πμ :=
  (hπμ.const_mul (2 + 3 * |u| ^ 2)).mono' (measurable_jumpTerm u).aestronglyMeasurable
    (ae_of_all _ fun y => norm_jumpTerm_le u y |u| le_rfl)

private theorem continuousAt_exponent_zero (triple : RealLevyTriple)
    (hπμ : Integrable (fun y : ℝ => min 1 (y ^ 2)) triple.Pi) :
    ContinuousAt (levyExponent triple) 0 := by
  have hj : ContinuousAt (fun u => ∫ y, jumpTerm u y ∂triple.Pi) 0 := by
    apply tendsto_integral_filter_of_dominated_convergence
      (bound := fun y : ℝ => (2 + 3 * (1 : ℝ) ^ 2) * min 1 (y ^ 2))
    · exact Eventually.of_forall fun u => (measurable_jumpTerm u).aestronglyMeasurable
    · have hnear : ∀ᶠ u : ℝ in 𝓝 0, |u| < 1 := by
        change {u : ℝ | |u| < 1} ∈ 𝓝 0
        simpa [Metric.ball, Real.dist_eq] using (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
      exact hnear.mono fun u hu => ae_of_all _ fun y => norm_jumpTerm_le u y 1 hu.le
    · exact hπμ.const_mul _
    · refine ae_of_all _ fun y => ?_
      have hi : Continuous (fun u : ℝ =>
          Set.indicator (Icc (-1 : ℝ) 1) (fun z => Complex.I * u * z) y) := by
        by_cases hy : y ∈ Icc (-1 : ℝ) 1
        · simp only [indicator_of_mem hy]
          fun_prop
        · simp only [indicator_of_notMem hy]
          exact continuous_const
      exact ((by fun_prop : Continuous (fun u : ℝ => Complex.exp (Complex.I * u * y) - 1)).sub
        hi).continuousAt
  change ContinuousAt (fun u : ℝ => -((1 / 2 : ℂ) * (triple.σ : ℝ) ^ 2 * (u : ℂ) ^ 2) +
    Complex.I * triple.b * u + ∫ y, jumpTerm u y ∂triple.Pi) 0
  exact ContinuousAt.add (by fun_prop) hj

private def cutoff (n : ℕ) : Set ℝ :=
  {y | ((n : ℝ) + 1)⁻¹ < min 1 (y ^ 2)}

private theorem measurableSet_cutoff (n : ℕ) : MeasurableSet (cutoff n) :=
  measurableSet_lt measurable_const (by fun_prop)

private theorem finite_cutoff {πμ : Measure ℝ}
    (hπμ : Integrable (fun y : ℝ => min 1 (y ^ 2)) πμ) (n : ℕ) :
    IsFiniteMeasure (πμ.restrict (cutoff n)) :=
  ⟨by
    rw [Measure.restrict_apply_univ]
    exact hπμ.measure_gt_lt_top (by positivity)⟩

private theorem tendsto_cutoff_integral {πμ : Measure ℝ}
    (hπμ : Integrable (fun y : ℝ => min 1 (y ^ 2)) πμ) (u : ℝ) :
    Tendsto (fun n => ∫ y in cutoff n, jumpTerm u y ∂πμ) atTop
      (𝓝 (∫ y, jumpTerm u y ∂πμ)) := by
  have hj := integrable_jumpTerm hπμ u
  simp_rw [← integral_indicator (measurableSet_cutoff _)]
  refine tendsto_integral_of_dominated_convergence (fun y => ‖jumpTerm u y‖)
    (fun n => (hj.indicator (measurableSet_cutoff n)).aestronglyMeasurable) hj.norm ?_ ?_
  · intro n
    refine ae_of_all _ fun y => ?_
    by_cases hy : y ∈ cutoff n
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy, norm_zero]
      exact norm_nonneg _
  · refine ae_of_all _ fun y => ?_
    by_cases hy : y = 0
    · subst y
      have h0 : jumpTerm u 0 = 0 := by simp [jumpTerm]
      have hcut (n : ℕ) : (cutoff n).indicator (jumpTerm u) 0 = 0 := by
        by_cases hn : (0 : ℝ) ∈ cutoff n
        · rw [indicator_of_mem hn, h0]
        · exact indicator_of_notMem hn _
      simp only [hcut, h0]
      exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))
    · have hpos : 0 < min 1 (y ^ 2) := lt_min zero_lt_one (sq_pos_of_ne_zero hy)
      have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
            (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop))
      exact tendsto_const_nhds.congr' <| (hinv.eventually (eventually_lt_nhds hpos)).mono
        fun n hn => (indicator_of_mem (show y ∈ cutoff n from hn) _).symm

private theorem charFun_eq_integral (μ : Measure ℝ) (u : ℝ) :
    charFun μ u = ∫ y, Complex.exp (Complex.I * u * y) ∂μ := by
  rw [charFun_apply_real]
  congr 1
  funext y
  congr 1
  ring

private theorem integrable_jumpExp (μ : Measure ℝ) [IsFiniteMeasure μ] (u : ℝ) :
    Integrable (fun y : ℝ => Complex.exp (Complex.I * u * y)) μ := by
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun y => ?_)
  simp [Complex.norm_exp]

private theorem finite_convPow (μ : Measure ℝ) [IsFiniteMeasure μ] (k : ℕ) :
    IsFiniteMeasure (convPow μ k) := by
  induction k with
  | zero => rw [convPow_zero]; infer_instance
  | succ k ih => rw [convPow_succ]; infer_instance

private theorem charFun_convPow (μ : Measure ℝ) [IsFiniteMeasure μ] (u : ℝ) (k : ℕ) :
    charFun (convPow μ k) u = charFun μ u ^ k := by
  induction k with
  | zero => simp [convPow_zero]
  | succ k ih =>
    have := finite_convPow μ k
    rw [convPow_succ, charFun_conv, ih, pow_succ]

private theorem charFun_compoundPoisson (J : FiniteMeasure ℝ) (u : ℝ) :
    charFun (compoundPoisson J : Measure ℝ) u =
      Complex.exp (∫ y, (Complex.exp (Complex.I * u * y) - 1) ∂(J : Measure ℝ)) := by
  have hi := integrable_jumpExp (compoundPoisson J : Measure ℝ) u
  rw [coe_compoundPoisson_eq_sum_convPow] at hi
  rw [charFun_eq_integral, coe_compoundPoisson_eq_sum_convPow, integral_sum_measure hi]
  have hterm (k : ℕ) :
      (∫ y, Complex.exp (Complex.I * u * y) ∂
        (ENNReal.ofReal (Real.exp (-(J.mass : ℝ)) / (k.factorial : ℝ)) •
          convPow (J : Measure ℝ) k)) =
        Complex.exp (-(J.mass : ℂ)) *
          (charFun (J : Measure ℝ) u ^ k / (k.factorial : ℂ)) := by
    rw [integral_smul_measure, ← charFun_eq_integral, charFun_convPow,
      ENNReal.toReal_ofReal (by positivity)]
    simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_exp, Complex.ofReal_neg,
      Complex.ofReal_natCast]
    ring
  rw [tsum_congr hterm, tsum_mul_left,
    (NormedSpace.expSeries_div_hasSum_exp (charFun (J : Measure ℝ) u)).tsum_eq,
    ← Complex.exp_eq_exp_ℂ, ← Complex.exp_add,
    integral_sub (integrable_jumpExp _ _) (integrable_const 1)]
  have hmass : (∫ _ : ℝ, (1 : ℂ) ∂(J : Measure ℝ)) = (J.mass : ℂ) := by
    rw [integral_const]
    simp [measureReal_def, ← FiniteMeasure.ennreal_mass, Complex.real_smul]
  rw [hmass, ← charFun_eq_integral]
  congr 1
  ring

private noncomputable def compensation (y : ℝ) : ℝ :=
  Set.indicator (Icc (-1 : ℝ) 1) id y

private theorem compensation_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable compensation μ := by
  refine (integrable_const (1 : ℝ)).mono'
    ((measurable_id.indicator measurableSet_Icc).aestronglyMeasurable) (ae_of_all _ fun y => ?_)
  by_cases hy : y ∈ Icc (-1 : ℝ) 1
  · simpa [compensation, indicator_of_mem hy, abs_le] using hy
  · simp [compensation, indicator_of_notMem hy]

private theorem integral_jumpTerm_finite (μ : Measure ℝ) [IsFiniteMeasure μ] (u : ℝ) :
    (∫ y, jumpTerm u y ∂μ) =
      (∫ y, (Complex.exp (Complex.I * u * y) - 1) ∂μ) -
        Complex.I * u * (↑(∫ y, compensation y ∂μ) : ℂ) := by
  have hcomp (y : ℝ) :
      Set.indicator (Icc (-1 : ℝ) 1) (fun z => Complex.I * u * z) y =
        Complex.I * u * (compensation y : ℂ) := by
    by_cases hy : y ∈ Icc (-1 : ℝ) 1
    · simp [compensation, indicator_of_mem hy]
    · simp [compensation, indicator_of_notMem hy]
  simp only [jumpTerm, hcomp]
  have h₁ : Integrable (fun y : ℝ => Complex.exp (Complex.I * u * y) - 1) μ :=
    (integrable_jumpExp μ u).sub (integrable_const 1)
  have h₂ : Integrable (fun y : ℝ => Complex.I * u * (compensation y : ℂ)) μ :=
    (compensation_integrable μ).ofReal.const_mul _
  rw [integral_sub h₁ h₂, integral_const_mul, integral_complex_ofReal]

private noncomputable def approximant (triple : RealLevyTriple)
    (hπ : Integrable (fun y : ℝ => min 1 (y ^ 2)) triple.Pi) (t : ℝ≥0) (n : ℕ) :
    ProbabilityMeasure ℝ :=
  haveI := finite_cutoff hπ n
  let μ := triple.Pi.restrict (cutoff n)
  let J : FiniteMeasure ℝ := ⟨t • μ, inferInstance⟩
  let G := gaussianReal (t * triple.b) (t * triple.σ ^ 2)
  let P := compoundPoissonShift J (-(t * ∫ y, compensation y ∂μ))
  ⟨G.conv (P : Measure ℝ), inferInstance⟩

private theorem charFun_approximant (triple : RealLevyTriple)
    (hπ : Integrable (fun y : ℝ => min 1 (y ^ 2)) triple.Pi) (t : ℝ≥0) (n : ℕ) (u : ℝ) :
    charFun (approximant triple hπ t n : Measure ℝ) u =
      Complex.exp ((t : ℝ) * (-((1 / 2 : ℂ) * (triple.σ : ℝ) ^ 2 * (u : ℂ) ^ 2) +
        Complex.I * triple.b * u + ∫ y in cutoff n, jumpTerm u y ∂triple.Pi)) := by
  have := finite_cutoff hπ n
  let μ := triple.Pi.restrict (cutoff n)
  let J : FiniteMeasure ℝ := ⟨t • μ, inferInstance⟩
  have hJ : (J : Measure ℝ) = t • μ := rfl
  change charFun ((gaussianReal (t * triple.b) (t * triple.σ ^ 2)).conv
    (compoundPoissonShift J (-(t * ∫ y, compensation y ∂μ)) : Measure ℝ)) u = _
  rw [charFun_conv, charFun_gaussianReal, coe_compoundPoissonShift, charFun_map_add_const,
    charFun_compoundPoisson, hJ, ← Measure.coe_nnreal_smul, integral_smul_measure,
    ENNReal.coe_toReal, integral_jumpTerm_finite]
  simp only [← Complex.exp_add, Complex.real_smul, Real.inner_apply, Complex.ofReal_mul,
    Complex.ofReal_neg, NNReal.coe_mul, NNReal.coe_pow]
  congr 1
  dsimp only [μ]
  push_cast
  ring

private theorem exists_timeLaw (triple : RealLevyTriple)
    (hπ : Integrable (fun y : ℝ => min 1 (y ^ 2)) triple.Pi) (t : ℝ≥0) :
    ∃ ν : ProbabilityMeasure ℝ, ∀ u,
      charFun (ν : Measure ℝ) u = Complex.exp ((t : ℝ) * levyExponent triple u) := by
  let approx := approximant triple hπ t
  have hlim (u : ℝ) : Tendsto (fun n => charFun (approx n : Measure ℝ) u) atTop
      (𝓝 (Complex.exp ((t : ℝ) * levyExponent triple u))) := by
    simp only [approx, charFun_approximant]
    exact Complex.continuous_exp.continuousAt.tendsto.comp
      ((tendsto_const_nhds.add (tendsto_cutoff_integral hπ u)).const_mul _)
  have htight := isTightMeasureSet_of_tendsto_charFun
    (μ := fun n => (approx n : Measure ℝ))
    (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul
      (continuousAt_exponent_zero triple hπ))) hlim
  have hcompact : IsCompact (closure (range approx)) := by
    apply isCompact_closure_of_isTightMeasureSet
    convert htight using 1
    ext μ
    simp [Set.mem_range, eq_comm]
  obtain ⟨ν, -, φ, hφ, hν⟩ := hcompact.isSeqCompact
    (fun n => subset_closure (mem_range_self n))
  refine ⟨ν, fun u => tendsto_nhds_unique ?_ ((hlim u).comp hφ.tendsto_atTop)⟩
  exact ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hν u

/-- A valid real Lévy triple determines a weakly continuous convolution semigroup with its
characteristic exponent. -/
theorem exists_levy_convolution_semigroup (triple : RealLevyTriple)
    (hvalid : IsValidRealLevyTriple triple) :
    ∃ ν, IsContinuousConvolutionSemigroup ν ∧ HasLevyExponent triple ν := by
  classical
  choose ν hν using fun t => exists_timeLaw triple hvalid.2.2.2 t
  refine ⟨ν, ⟨?_, ?_, ?_⟩, hν⟩
  · apply Measure.ext_of_charFun
    funext u
    simp [hν]
  · intro s t
    apply Measure.ext_of_charFun
    funext u
    rw [charFun_conv, hν, hν, hν, ← Complex.exp_add]
    push_cast
    ring_nf
  · apply continuous_iff_seqContinuous.mpr
    intro x seq hseq
    apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
    intro u
    simp only [Function.comp_apply, hν]
    exact (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp NNReal.continuous_coe).mul
        continuous_const)).continuousAt.tendsto.comp hseq

end BGW.Probability.Levy
