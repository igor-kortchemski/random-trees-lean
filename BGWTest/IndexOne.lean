/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW

/-!
# Index-one stable layer: consumer examples

Short examples using only the public umbrella import: the law `𝒞₁` (`stableLawOne`), its Laplace
transform and characteristic function, the explicit witness, and the index-one stable limit theorem
for that witness and for critical offspring laws with a regularly varying tail.
-/

open MeasureTheory Filter Topology
open scoped ENNReal
open BGW.StableTrees BGW.StableTrees.Attraction BGW.StableTrees.IndexOne
open BGW.Analysis.RegularVariation (IsRegVaryAtTop)
open BGW.Probability.RandomWalk BGW.Analysis.AsymptoticInverse

/-- The Laplace transform of `𝒞₁`: `E[e^{-s 𝒞₁}] = e^{s log s}` for `s > 0`. -/
example {s : ℝ} (hs : 0 < s) :
    ∫ x, Real.exp (-(s * x)) ∂(stableLawOne : Measure ℝ) = Real.exp (s * Real.log s) :=
  (isStableOneLaw_stableLawOne.2 s hs).2

/-- The characteristic function of `𝒞₁`. -/
example (t : ℝ) : charFun (stableLawOne : Measure ℝ) t = stableOneCF t :=
  charFun_of_isStableOneLaw isStableOneLaw_stableLawOne t

/-- A law with the Laplace transform `e^{s log s}` is `𝒞₁`. -/
example {ρ : Measure ℝ} (hρ : IsStableOneLaw ρ) : ρ = (stableLawOne : Measure ℝ) :=
  isStableOneLaw_iff.1 hρ

/-- The Lévy exponent at `s = 1` is `γ_E - 1`. -/
example :
    ∫ x in Set.Ioi (0 : ℝ), (Real.exp (-(1 * x)) - 1 + (if x ≤ 1 then 1 * x else 0)) / x ^ 2 =
      Real.eulerMascheroniConstant - 1 := by
  have h := (integral_levyKernel (s := 1) one_pos).2
  simpa using h

/-- The explicit witness has an index-one step law. -/
example : IsIndexOneStepLaw (stepLaw indexOneWitness) :=
  indexOneWitness_isIndexOneStepLaw

/-- The index-one stable limit theorem for the witness, with the tail-quantile norming and the
truncated-mean centering: the limit is `𝒞₁ + (1 - γ_E)`. -/
example (f : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n : ℕ => ∫ x, f x ∂((intWalk (stepLaw indexOneWitness) n).map
        (fun z : ℤ => ((z : ℝ) - truncCentering (stepLaw indexOneWitness)
          (tailQuantile (stepLaw indexOneWitness)) n) /
            tailQuantile (stepLaw indexOneWitness) n)))
      atTop (𝓝 (∫ y, f (y + (1 - Real.eulerMascheroniConstant)) ∂(stableLawOne : Measure ℝ))) :=
  tendsto_truncCentering _ indexOneWitness_isIndexOneStepLaw
    (tendsto_mul_tail_tailQuantile _ indexOneWitness_isIndexOneStepLaw) f

/-- For a critical offspring law whose step tail is regularly varying of index `-1`, the walk with
centering `b_n + (1 - γ_E) a_n` and norming `a_n = tailQuantile` is attracted to `𝒞₁` exactly. -/
example {μ : PMF ℕ} (hc : IsCritical μ)
    (htail : IsRegVaryAtTop (fun x : ℝ => (stepLaw μ).real {z : ℤ | x < (z : ℝ)}) (-1)) :
    IsStableOneAttracted (stepLaw μ) (tailQuantile (stepLaw μ))
      (fun n => truncCentering (stepLaw μ) (tailQuantile (stepLaw μ)) n +
        (1 - Real.eulerMascheroniConstant) * tailQuantile (stepLaw μ) n) := by
  have hν : IsIndexOneStepLaw (stepLaw μ) :=
    isIndexOneStepLaw_stepLaw (by rw [hc]; exact ENNReal.one_ne_top) htail
  exact isStableOneAttracted _ hν (tendsto_mul_tail_tailQuantile _ hν)

/-- Laplace uniqueness on `ℝ` (index-free). -/
example {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ s : ℝ, 0 < s → Integrable (fun x => Real.exp (-s * x)) μ)
    (hν : ∀ s : ℝ, 0 < s → Integrable (fun x => Real.exp (-s * x)) ν)
    (hL : ∀ s : ℝ, 0 < s → (∫ x, Real.exp (-s * x) ∂μ) = ∫ x, Real.exp (-s * x) ∂ν) : μ = ν :=
  BGW.Probability.measure_eq_of_laplace_eq_Ioi hμ hν hL
