/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.IndexOne.LawDefs
public import BGW.Probability.LaplaceUniqueness
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Characteristic function and uniqueness of the index-one stable law

Analytic continuation of the Laplace identity identifies the characteristic function of any
`IsStableOneLaw`; the existing Laplace-uniqueness theorem then shows that this law is unique.

Adapted from the formalization of arXiv:2503.07530 (Kortchemski–Vetter), module
`SubcriticalCauchy/CauchyOneUnique.lean` (lines 137–260).
The two private helpers use index-one stable-law names, and the uniqueness result is
`IsStableOneLaw.unique`. The four helpers from the first 135 lines are imported from
`BGW.Probability.LaplaceUniqueness`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Complex
open scoped Topology
open BGW.Probability

namespace BGW.StableTrees.IndexOne

noncomputable section

private lemma complexMGF_stableOne_of_re_neg {ρ : Measure ℝ} (hρ : IsStableOneLaw ρ)
    {z : ℂ} (hz : z.re < 0) :
    complexMGF id ρ z = Complex.exp ((-z) * Complex.log (-z)) := by
  have hprob : IsProbabilityMeasure ρ := hρ.1
  let U : Set ℂ := {z | z.re < 0}
  have hU : IsPreconnected U := (convex_halfSpace_re_lt 0).isPreconnected
  have hint : ∀ s : ℝ, 0 < s → Integrable (fun x => Real.exp (-s * x)) ρ :=
    fun s hs => by simpa only [neg_mul] using (hρ.2 s hs).1
  have hf : AnalyticOnNhd ℂ (complexMGF id ρ) U := by
    intro w hw
    exact analyticAt_complexMGF (Iio_subset_interior_integrableExpSet_of_laplace hint hw)
  have hg : AnalyticOnNhd ℂ (fun w : ℂ => Complex.exp ((-w) * Complex.log (-w))) U := by
    intro w hw
    apply AnalyticAt.cexp
    apply AnalyticAt.mul (analyticAt_id.neg)
    apply AnalyticAt.clog analyticAt_id.neg
    rw [mem_slitPlane_iff]
    left
    change 0 < (-w).re
    simpa only [neg_re] using neg_pos.mpr hw
  have hmem : (-1 : ℂ) ∈ U := by simp [U]
  have hfreq : ∃ᶠ w in 𝓝[≠] (-1 : ℂ),
      complexMGF id ρ w = Complex.exp ((-w) * Complex.log (-w)) := by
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
    rw [complexMGF_ofReal]
    have hL : mgf id ρ t = Real.exp ((-t) * Real.log (-t)) := by
      simpa only [mgf, id_eq, neg_mul, neg_neg] using (hρ.2 (-t) (by linarith)).2
    rw [hL, Complex.ofReal_exp]
    apply congrArg Complex.exp
    rw [show -(t : ℂ) = ((-t : ℝ) : ℂ) by push_cast; rfl]
    rw [← Complex.ofReal_log (by linarith : (0 : ℝ) ≤ -t)]
    push_cast
    ring
  exact AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hf hg hU hmem hfreq hz

private lemma stableOne_exponent (t : ℝ) (ht : t ≠ 0) :
    (-((t : ℂ) * Complex.I)) * Complex.log (-((t : ℂ) * Complex.I)) =
      -((Real.pi / 2 * |t| : ℝ) : ℂ) - (t * Real.log |t| : ℝ) * Complex.I := by
  rcases lt_or_gt_of_ne ht with ht | ht
  · have hpos : 0 < -t := by linarith
    rw [show -((t : ℂ) * Complex.I) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring]
    rw [show ((-t : ℝ) : ℂ) * Complex.I = ((-t : ℝ) : ℂ) * Complex.I by rfl]
    rw [Complex.log_ofReal_mul hpos Complex.I_ne_zero, Complex.log_I]
    simp only [abs_of_neg ht]
    push_cast
    ring_nf
    simp [Complex.I_sq]
    ring
  · rw [show -((t : ℂ) * Complex.I) = (t : ℂ) * (-Complex.I) by ring]
    rw [Complex.log_ofReal_mul ht (neg_ne_zero.mpr Complex.I_ne_zero), Complex.log_neg_I]
    simp only [abs_of_pos ht]
    push_cast
    ring_nf
    simp [Complex.I_sq]
    ring

/-- The characteristic function determined by the index-one Laplace identity. -/
theorem charFun_of_isStableOneLaw {ρ : Measure ℝ} (hρ : IsStableOneLaw ρ) (t : ℝ) :
    charFun ρ t = stableOneCF t := by
  have hprob : IsProbabilityMeasure ρ := hρ.1
  rw [← complexMGF_id_mul_I]
  have hboundary := tendsto_complexMGF_boundary_of_laplace
    (fun s hs => by simpa only [neg_mul] using (hρ.2 s hs).1) t
  rcases eq_or_ne t 0 with rfl | ht
  · simp [stableOneCF, complexMGF]
  have hformula : Tendsto (fun ε : ℝ => complexMGF id ρ (-(ε : ℂ) + t * I)) (𝓝[>] 0)
      (𝓝 (stableOneCF t)) := by
    have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, complexMGF id ρ (-(ε : ℂ) + t * I) =
        Complex.exp ((-(-(ε : ℂ) + t * I)) * Complex.log (-(-(ε : ℂ) + t * I))) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      apply complexMGF_stableOne_of_re_neg hρ
      simp only [add_re, neg_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero]
      simpa using hε
    apply Tendsto.congr' (hev.mono fun ε h => h.symm)
    have hc : ContinuousAt (fun w : ℂ => Complex.exp ((-w) * Complex.log (-w))) (t * I) := by
      apply ContinuousAt.cexp
      apply ContinuousAt.mul continuousAt_neg
      apply ContinuousAt.clog continuousAt_neg
      rw [mem_slitPlane_iff]
      right
      simp [ht]
    have hz : Tendsto (fun ε : ℝ => -(ε : ℂ) + t * I) (𝓝[>] 0) (𝓝 (t * I)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      have h : Continuous fun ε : ℝ => -(ε : ℂ) + t * I := by fun_prop
      simpa using h.tendsto 0
    have hlim := hc.tendsto.comp hz
    simpa only [Function.comp_def, neg_zero, ofReal_zero, zero_add, stableOne_exponent t ht,
      stableOneCF] using hlim
  exact tendsto_nhds_unique hboundary hformula

/-- Uniqueness of the law of `𝒞₁`. -/
theorem IsStableOneLaw.unique {ρ₁ ρ₂ : Measure ℝ}
    (h₁ : IsStableOneLaw ρ₁) (h₂ : IsStableOneLaw ρ₂) : ρ₁ = ρ₂ := by
  have hprob₁ : IsProbabilityMeasure ρ₁ := h₁.1
  have hprob₂ : IsProbabilityMeasure ρ₂ := h₂.1
  exact measure_eq_of_laplace_eq_Ioi
    (fun s hs => by simpa only [neg_mul] using (h₁.2 s hs).1)
    (fun s hs => by simpa only [neg_mul] using (h₂.2 s hs).1)
    (fun s hs => by simpa only [neg_mul] using (h₁.2 s hs).2.trans (h₂.2 s hs).2.symm)

end
end BGW.StableTrees.IndexOne
