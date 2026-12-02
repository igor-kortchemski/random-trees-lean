/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Uniqueness of probability laws from negative Laplace transforms

This module proves `measure_eq_of_laplace_eq_Ioi`: probability laws on `ℝ` with finite and
equal negative Laplace transforms on `(0, ∞)` coincide. The proof uses analytic continuation of
the complex moment-generating function and passage to the imaginary boundary.

Ported from the formalization of arXiv:2503.07530 (Kortchemski–Vetter), module CauchyOneUnique,
with namespace and import changes. Helpers that are `private` in the source are public here for
reuse in later nodes.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Complex
open scoped Topology

namespace BGW.Probability

noncomputable section

/-- The negative real half-line lies in the interior of the exponential-integrability domain. -/
lemma Iio_subset_interior_integrableExpSet_of_laplace {ν : Measure ℝ}
    (hint : ∀ s : ℝ, 0 < s → Integrable (fun x => Real.exp (-s * x)) ν) :
    Set.Iio (0 : ℝ) ⊆ interior (integrableExpSet id ν) := by
  apply interior_maximal _ isOpen_Iio
  intro t ht
  have h := hint (-t) (by simpa using ht)
  simpa [integrableExpSet] using h

/-- On the open left half-plane, equal negative Laplace transforms give equal complex MGFs. -/
lemma complexMGF_eq_of_laplace {μ ν : Measure ℝ}
    (hintμ : ∀ s : ℝ, 0 < s → Integrable (fun x => Real.exp (-s * x)) μ)
    (hintν : ∀ s : ℝ, 0 < s → Integrable (fun x => Real.exp (-s * x)) ν)
    (hL : ∀ s : ℝ, 0 < s →
      (∫ x, Real.exp (-s * x) ∂μ) = ∫ x, Real.exp (-s * x) ∂ν)
    {z : ℂ} (hz : z.re < 0) :
    complexMGF id μ z = complexMGF id ν z := by
  let U : Set ℂ := {z | z.re < 0}
  have hU : IsPreconnected U := (convex_halfSpace_re_lt 0).isPreconnected
  have hf : AnalyticOnNhd ℂ (complexMGF id μ) U := by
    intro w hw
    exact analyticAt_complexMGF (Iio_subset_interior_integrableExpSet_of_laplace hintμ hw)
  have hg : AnalyticOnNhd ℂ (complexMGF id ν) U := by
    intro w hw
    exact analyticAt_complexMGF (Iio_subset_interior_integrableExpSet_of_laplace hintν hw)
  have hmem : (-1 : ℂ) ∈ U := by simp [U]
  have hfreq : ∃ᶠ w in 𝓝[≠] (-1 : ℂ), complexMGF id μ w = complexMGF id ν w := by
    have ht : Tendsto (fun n : ℕ => ((-1 + 1 / ((n : ℝ) + 2) : ℝ) : ℂ)) atTop
        (𝓝[≠] (-1 : ℂ)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have h : Tendsto (fun n : ℕ => (-1 + 1 / ((n : ℝ) + 2) : ℝ)) atTop
            (𝓝 (-1 + 0)) := by
          apply Tendsto.add tendsto_const_nhds
          apply Tendsto.div_atTop tendsto_const_nhds
          exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
        rw [add_zero] at h
        simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp h
      · refine Eventually.of_forall fun n => ?_
        simp only [mem_compl_iff, mem_singleton_iff]
        intro h
        have h2 : (-1 + 1 / ((n : ℝ) + 2) : ℝ) = -1 := by exact_mod_cast h
        have h3 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        linarith
    apply ht.frequently
    refine Frequently.of_forall fun n => ?_
    let t : ℝ := -1 + 1 / ((n : ℝ) + 2)
    have htneg : t < 0 := by
      have h : 1 / ((n : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith [n.cast_nonneg (α := ℝ)]
      dsimp [t]
      linarith
    rw [complexMGF_ofReal, complexMGF_ofReal]
    apply congrArg Complex.ofReal
    simpa only [mgf, id_eq, t, neg_mul, neg_neg] using hL (-t) (by linarith)
  exact AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hf hg hU hmem hfreq hz

/-- For a probability law with finite negative Laplace transforms, the complex MGF along
`-(ε : ℂ) + t * I` converges as `ε ↓ 0` to its value at `t * I`. -/
lemma tendsto_complexMGF_boundary_of_laplace {ν : Measure ℝ}
    [IsProbabilityMeasure ν]
    (hint : ∀ s : ℝ, 0 < s → Integrable (fun x => Real.exp (-s * x)) ν) (t : ℝ) :
    Tendsto (fun ε : ℝ => complexMGF id ν (-(ε : ℂ) + t * I)) (𝓝[>] 0)
      (𝓝 (complexMGF id ν (t * I))) := by
  unfold complexMGF
  apply tendsto_integral_filter_of_dominated_convergence (fun y => 1 + Real.exp (-y))
  · exact Eventually.of_forall fun ε => (by fun_prop : Continuous fun y : ℝ =>
      Complex.exp ((-(ε : ℂ) + t * I) * (id y : ℂ))).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with ε hε
    refine Eventually.of_forall fun y => ?_
    rw [Complex.norm_exp]
    have hre : ((-(ε : ℂ) + t * I) * ((id y : ℝ) : ℂ)).re = -ε * y := by
      simp [mul_re]
    rw [hre]
    rcases le_or_gt 0 y with hy | hy
    · have h : Real.exp (-ε * y) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hε.1])
      linarith [Real.exp_pos (-y)]
    · have h : Real.exp (-ε * y) ≤ Real.exp (-y) :=
        Real.exp_le_exp.mpr (by nlinarith [hε.2])
      linarith
  · exact (integrable_const 1).add (by simpa using hint 1 one_pos)
  · refine Eventually.of_forall fun y => ?_
    apply tendsto_nhdsWithin_of_tendsto_nhds
    have h : Continuous fun ε : ℝ =>
        Complex.exp ((-(ε : ℂ) + t * I) * ((id y : ℝ) : ℂ)) := by
      fun_prop
    simpa using h.tendsto 0

/-- Probability laws with equal finite negative Laplace transforms on `(0,∞)` coincide. -/
theorem measure_eq_of_laplace_eq_Ioi {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hintμ : ∀ s : ℝ, 0 < s → Integrable (fun x => Real.exp (-s * x)) μ)
    (hintν : ∀ s : ℝ, 0 < s → Integrable (fun x => Real.exp (-s * x)) ν)
    (hL : ∀ s : ℝ, 0 < s →
      (∫ x, Real.exp (-s * x) ∂μ) = ∫ x, Real.exp (-s * x) ∂ν) : μ = ν := by
  apply Measure.ext_of_charFun
  funext t
  rw [← complexMGF_id_mul_I, ← complexMGF_id_mul_I]
  have hμ := tendsto_complexMGF_boundary_of_laplace hintμ t
  have hν := tendsto_complexMGF_boundary_of_laplace hintν t
  apply tendsto_nhds_unique hμ
  apply Tendsto.congr' _ hν
  filter_upwards [self_mem_nhdsWithin] with ε hε
  symm
  apply complexMGF_eq_of_laplace hintμ hintν hL
  simp only [add_re, neg_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
    mul_one, sub_self, add_zero]
  simpa using hε
end
end BGW.Probability
