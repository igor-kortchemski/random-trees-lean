/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Fragmentation.BrownianCutDistanceLawAuxInput
import BGW.Fragmentation.BrownianCutDistanceLawAuxTailLaw

/-!
# Decay of the Brownian inverse-distance expectation
-/

@[expose] public section

namespace BGW.Fragmentation

open Set Filter Topology MeasureTheory ProbabilityTheory
open BGW.Combinatorics BGW.Combinatorics.CayleyPairDistance
open BGW.ContinuumTrees BGW.ContinuumTrees.RealTree BGW.MetricMeasure BGW.Probability
open scoped ENNReal NNReal BigOperators
open scoped BGW.Combinatorics.CayleyPairDistance

noncomputable section

section BrownianTail

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : ProbabilityMeasure Ω} {e : Ω → C(unitInterval, ℝ)} {v : Ω → ℕ → unitInterval}
  {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}

/-- The Rayleigh inverse-distance tail tends to zero as the horizon grows, including for a
probe measured from the original root. The horizon-zero tail dominates every integrand.
 -/
theorem tendsto_brownianCutMass_tail
    (_hP : IsBrownianCutRainSource P e v points ξ) (i : ℕ) :
    Tendsto (fun T : ℝ≥0 =>
      ∫ z, brownianInverseDistanceTail i T z ∂brownianProbeCoordinatesLaw.toMeasure)
      atTop (𝓝 0) := by
  let μ := brownianProbeCoordinatesLaw.toMeasure
  let F := brownianInverseDistanceTail i
  have hm (T : ℝ≥0) : Measurable (F T) := by
    change Measurable (fun z =>
      Real.exp (-(T : ℝ) * brownianDistanceToProbe i z) / brownianDistanceToProbe i z)
    have hd := BrownianCutDistanceLaw.measurable_distanceToProbe i
    exact (measurable_const.mul hd).exp.div hd
  have hS : Integrable (F 0) μ := (brownianCutMass_tail _hP i 0).1
  have hbound : ∀ᶠ T : ℝ≥0 in atTop, ∀ᵐ z ∂μ, ‖F T z‖ ≤ F 0 z := by
    refine Eventually.of_forall fun T => ?_
    refine ae_of_all _ fun z => ?_
    have hd : 0 ≤ brownianDistanceToProbe i z := dist_nonneg
    have hT : (0 : ℝ≥0) ≤ T := zero_le
    unfold F brownianInverseDistanceTail
    rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le hd)]
    exact div_le_div_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (neg_le_neg (NNReal.coe_le_coe.mpr hT)) hd)) hd
  have hlim : ∀ᵐ z ∂μ, Tendsto (fun T => F T z) atTop (𝓝 (0 : ℝ)) := by
    refine ae_of_all _ fun z => ?_
    let d := brownianDistanceToProbe i z
    have hd : 0 ≤ d := dist_nonneg
    change Tendsto (fun T : ℝ≥0 => Real.exp (-(T : ℝ) * d) / d) atTop (𝓝 0)
    rcases eq_or_lt_of_le hd with hz | hp
    · simp only [← hz, div_zero]
      exact tendsto_const_nhds
    · have htop : Tendsto (fun T : ℝ≥0 => (T : ℝ)) atTop atTop :=
        NNReal.tendsto_coe_atTop.mpr tendsto_id
      have hbot : Tendsto (fun T : ℝ≥0 => (T : ℝ) * -d) atTop atBot :=
        htop.atTop_mul_const_of_neg (neg_neg_of_pos hp)
      simpa only [Function.comp_def, mul_neg, neg_mul, zero_div] using
        (Real.tendsto_exp_atBot.comp hbot).div_const d
  simpa only [integral_zero] using
    tendsto_integral_filter_of_dominated_convergence (f := fun _ => 0) (F 0)
      (Eventually.of_forall fun T => (hm T).aestronglyMeasurable) hbound hS hlim

end BrownianTail

end

end BGW.Fragmentation
