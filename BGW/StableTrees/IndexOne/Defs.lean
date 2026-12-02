/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.IndexOne.LawDefs
public import BGW.Analysis.RegularVariation.Defs
public import BGW.Probability.RandomWalk.Defs
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Index-one step laws and attraction

Defines the tail and moment hypotheses for integer step laws, the two truncated centerings, and
convergence in distribution to the chosen index-one stable law.

Adapted from the formalization of arXiv:2503.07530 (Kortchemski–Vetter), module
`SubcriticalCauchy/CauchyOneLaw.lean`. The Cauchy
offspring law is replaced by BGW's integer step law, with `truncMean`, `truncCentering`, and
`IsStableOneAttracted` as the corresponding definitions; no proof is included in this module.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace BGW.StableTrees.IndexOne
open BGW.Analysis.RegularVariation
open BGW.Probability.RandomWalk

open BGW.StableTrees

/-- The hypotheses of the index-one limit theorem for a step law `ν` on `ℤ`: no step below `-1`,
a finite mean, and a right tail `x ↦ P(X > x)` regularly varying of index `-1`
(equivalently
`P(X > x) ~ L(x)/x` with `L` slowly varying). That `ν` is a probability measure is not a field:
as elsewhere
in BGW, the theorems take
`[IsProbabilityMeasure ν]` separately. -/
structure IsIndexOneStepLaw (ν : Measure ℤ) : Prop where
  skipFree : ν {z : ℤ | z < -1} = 0
  integrable : Integrable (fun z : ℤ => (z : ℝ)) ν
  tail : IsRegVaryAtTop (fun x : ℝ => ν.real {z : ℤ | x < (z : ℝ)}) (-1)

/-- The truncated mean `E[X 1_{|X| ≤ r}]`. -/
noncomputable def truncMean (ν : Measure ℤ) (r : ℝ) : ℝ :=
  ∫ z, (if |(z : ℝ)| ≤ r then (z : ℝ) else 0) ∂ν

/-- The centering `b_n = n E[X 1_{|X| ≤ a_n}]`. -/
noncomputable def truncCentering (ν : Measure ℤ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  n * truncMean ν (a n)

/-- Attraction to `𝒞₁` with norming `a` and centering `c`: `(S_n - c_n) / a_n → 𝒞₁` in
distribution,
where `S_n` has law
`intWalk ν n` and `a_n > 0` eventually. -/
structure IsStableOneAttracted (ν : Measure ℤ) (a c : ℕ → ℝ) : Prop where
  pos : ∀ᶠ n in atTop, 0 < a n
  converges : ∀ f : BoundedContinuousFunction ℝ ℝ,
    Tendsto (fun n : ℕ => ∫ x, f x ∂((intWalk ν n).map
        (fun z : ℤ => ((z : ℝ) - c n) / a n)))
      atTop (𝓝 (∫ x, f x ∂(stableLawOne : Measure ℝ)))

end BGW.StableTrees.IndexOne
