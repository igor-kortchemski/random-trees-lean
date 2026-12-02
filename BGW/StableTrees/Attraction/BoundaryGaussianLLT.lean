/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.BridgeConvergence.ArbitraryWeights
public import BGW.StableTrees.Attraction.GeneratingFunctionSource
import all BGW.StableTrees.Attraction.BoundaryGaussianLLTAuxSeries
import all BGW.StableTrees.Attraction.BoundaryGaussianLLTAuxDensity
import all BGW.StableTrees.Attraction.BoundaryGaussianLLTAuxRegime
import all BGW.StableTrees.Attraction.BoundaryGaussianLLTAuxLLT

/-!
# Gaussian local limits at the left boundary of the stable regime

The boundary scale is `sqrt ((α - 1) * |λ n| / ε n)`. Its square is compared with `n` times
the variance of the mean-matched moving tilt. At span one, that tilt satisfies a uniform lattice
Gaussian local limit theorem at the boundary scale, in both variance cases. The canonical
attraction norming measures the left displacement `λ n`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Asymptotics Topology ENNReal NNReal BigOperators

namespace BGW.Probability.BridgeConvergence

open BGW.Analysis.RegularVariation BGW.Probability.RandomWalk BGW.StableTrees.Attraction

/-- The source Gaussian scale `sqrt ((α - 1) * |λ n| / ε n)` at the left stable boundary.
The intended domain is `1 < α` and `0 < eps n`. Totalization is determined by the radicand
`(α - 1) * |lam n| / eps n`: the value is `0` when the denominator is zero or the radicand is
nonpositive. In particular `α = 1` gives a zero radicand; outside the intended domain, `eps n < 0`
or `α < 1` alone does not determine its sign. The main theorem hypotheses make it positive
eventually. -/
noncomputable def boundaryScale (α : ℝ) (lam eps : ℕ → ℝ) (n : ℕ) : ℝ :=
  Real.sqrt ((α - 1) * |lam n| / eps n)

/-- The square of the printed boundary scale is asymptotic to `n` times the variance of the
mean-matched moving tilt, with one statement covering finite and infinite variance. The `_hspan`
hypothesis restricts the statement to span one but is not used in the variance
asymptotic itself. Source: [KortchemskiMarzouk2021],
Theorem 2.5. -/
@[nolint unusedArguments]
theorem boundaryScale_asymp (μ : PMF ℕ) (α : ℝ) (L : ℝ → ℝ)
    (b lam : ℕ → ℝ) (x : ℕ → ℕ)
    (hθ : ∀ n, Summable (fun k : ℕ =>
      Real.exp (Real.log (b n) * (k : ℝ)) * (μ k).toReal))
    (hgf : IsGeneratingFunctionStable (stepIntegerMeasure μ) α L) (hα : 1 < α)
    (_hspan : HasSpan (stepIntegerMeasure μ) 1)
    (hlr : Tendsto (fun n => lam n / norming (stepIntegerMeasure μ) α n) atTop atBot)
    (hln : Tendsto (fun n => lam n / (n : ℝ)) atTop (𝓝 0))
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < 1)
    (hmatch : ∀ᶠ n in atTop,
      stepMean (movingStepLaw μ (fun n => Real.log (b n)) hθ n) = (x n : ℝ) / (n : ℝ))
    (hx : ∀ᶠ n in atTop,
      (x n : ℝ) = (n : ℝ) * mean (stepIntegerMeasure μ) + lam n) :
    Asymptotics.IsEquivalent atTop
      (fun n => boundaryScale α lam (fun n => 1 - b n) n ^ 2)
      (fun n => (n : ℝ) * stepVariance (movingStepLaw μ (fun n => Real.log (b n)) hθ n)) := by
  have hP := bd_isProb μ
  have hm1 := bd_summable_mom1 μ (hgf.integrable (bd_hnat μ) hα)
  obtain ⟨j, k, hjk, hj, hk⟩ := bd_two_atoms μ hθ hlr hb hm1 hmatch hx
  have hε := bd_eps_tendsto μ hgf hα hm1 hjk hj hk hθ hb hln hmatch hx
  exact bd_scale_equiv μ hgf hα hm1 hjk hj hk hθ hb hε hmatch hx

/-- At span one, the mean-matched moving tilt has the uniform Gaussian lattice LLT of
[KortchemskiMarzouk2021], Theorem 2.5, at `boundaryScale`, across both variance cases, for
`λ_n/r_n → -∞` and `λ_n/n → 0`. -/
theorem boundaryGaussianLLT (μ : PMF ℕ) (α : ℝ) (L : ℝ → ℝ)
    (b lam : ℕ → ℝ) (x : ℕ → ℕ)
    (hθ : ∀ n, Summable (fun k : ℕ =>
      Real.exp (Real.log (b n) * (k : ℝ)) * (μ k).toReal))
    (hgf : IsGeneratingFunctionStable (stepIntegerMeasure μ) α L) (hα : 1 < α)
    (hspan : HasSpan (stepIntegerMeasure μ) 1)
    (hlr : Tendsto (fun n => lam n / norming (stepIntegerMeasure μ) α n) atTop atBot)
    (hln : Tendsto (fun n => lam n / (n : ℝ)) atTop (𝓝 0))
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < 1)
    (hmatch : ∀ᶠ n in atTop,
      stepMean (movingStepLaw μ (fun n => Real.log (b n)) hθ n) = (x n : ℝ) / (n : ℝ))
    (hx : ∀ᶠ n in atTop,
      (x n : ℝ) = (n : ℝ) * mean (stepIntegerMeasure μ) + lam n) :
    UniformGaussianLLT (movingStepLaw μ (fun n => Real.log (b n)) hθ)
      (boundaryScale α lam (fun n => 1 - b n)) x := by
  have hP := bd_isProb μ
  have hm1 := bd_summable_mom1 μ (hgf.integrable (bd_hnat μ) hα)
  obtain ⟨j, k, hjk, hj, hk⟩ := bd_two_atoms μ hθ hlr hb hm1 hmatch hx
  have hε := bd_eps_tendsto μ hgf hα hm1 hjk hj hk hθ hb hln hmatch hx
  have hequiv := bd_scale_equiv μ hgf hα hm1 hjk hj hk hθ hb hε hmatch hx
  obtain ⟨-, hT⟩ := bd_T_tendsto μ hgf hα hm1 hjk hj hk hθ hb hlr hmatch hx
  obtain ⟨v₀, hv₀, hfacts⟩ := bd_row_facts μ hm1 hjk hj hk hε
  have hpos : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * stepVariance (movingStepLaw μ (fun n => Real.log (b n)) hθ n) ≠ 0 := by
    filter_upwards [hfacts, hb, eventually_ge_atTop 1] with n hfn hbn hn1
    have hV : stepVariance (movingStepLaw μ (fun n => Real.log (b n)) hθ n) = bdV μ (b n) :=
      bd_tilt_var μ hbn.1 (hθ n)
    rw [hV]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    exact (mul_pos hn0 (by linarith [hfn.2.2.2])).ne'
  have hratio := (Asymptotics.isEquivalent_iff_tendsto_one hpos).mp hequiv
  exact bd_llt_core μ (boundaryScale α lam (fun n => 1 - b n)) hθ hgf hα hspan hm1 hjk hj hk hε
    hmatch hratio hT

end BGW.Probability.BridgeConvergence
