/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.StableTrees.Attraction.Defs
public import BGW.StableTrees.KendallAdapter
public import BGW.StableTrees.LeafConditioning.Conditioning.Defs
import BGW.StableTrees.LeafConditioning.ForestLaw.Defs
import BGW.StableTrees.LeafConditioning.LeafConcentration.Defs
import BGW.StableTrees.LeafConditioning.LeafMass.Defs
import BGW.StableTrees.LeafConditioning.Passage.Defs
import BGW.Analysis.RegularVariation.Potter
import BGW.StableTrees.Attraction.Defs
import BGW.StableTrees.Attraction.Norming
import BGW.StableTrees.Scalar.DensityLaw
import BGW.StableTrees.Scalar.FiniteVariance
import BGW.StableTrees.Scalar.ForestBounds
import BGW.StableTrees.Scalar.LocalLimit
import BGW.StableTrees.Scalar.Normalization

/-!
# Leaf conditioning: LocalEstimates definitions and adapters

Adapted from the formalization accompanying [Kortchemski2012],
`BGWLeaves/LocalEstimates/Defs.lean`.
-/

@[expose] public section

namespace BGW.StableTrees.LeafConditioning

open MeasureTheory ProbabilityTheory Filter Asymptotics BGW
open BGW.StableTrees BGW.LocallyFinite BGW.StableTrees.Attraction
open BGW.Probability.RandomWalk BGW.Analysis.RegularVariation
open scoped ENNReal NNReal Topology

/-- `P_{μ,j}[ζ(f) ≥ n]` (the left side of Lemma 5.11).
-/
noncomputable def sizeTailProb (μ : PMF ℕ) (n j : ℕ) : ℝ := (forestLaw μ j).real
    (forestSizeGeEvent j n)

/-- `B_u = B_{⌊u⌋}` (line 1363: "we put `B_u = B_{⌊u⌋}` for `u ≥ 1`"), with the `B_n`.
-/
noncomputable def normB (μ : PMF ℕ) (θ u : ℝ) : ℝ := norming (stepLaw μ) θ ⌊u⌋₊

/-- `p_s(x) = s^{-1/θ} p₁(x s^{-1/θ})`: the density of `X_s`, defined through the scaling property
`eq:scaling` (`p_{λ s}(x) = λ^{-1/θ} p_s(x λ^{-1/θ})` at `s = 1`).  No process is constructed.
-/
noncomputable def pDens (θ s x : ℝ) : ℝ :=
  s ^ (-(1 / θ)) * Scalar.stableDensity θ (x * s ^ (-(1 / θ)))

/-- `q_s(x) = (x/s) p_s(-x)` (Proposition 5.3, line 1397).
-/
noncomputable def qKernel (θ s x : ℝ) : ℝ := x / s * pDens θ s (-x)

/-- `∫_a^∞ q_s(x) ds` (`a = 1` in Lemmas 5.4, 5.11; `a = 1 - a'` in Corollary 5.5).
-/
noncomputable def sizeTailKernel (θ a x : ℝ) : ℝ := ∫ s in Set.Ioi a, qKernel θ s x

/-- `r_n`, "the greatest positive integer such that `⌈μ₀ r_n - r_n^{3/4}⌉ = n`" (line 1783; the
threshold inversion of Lemma 5.4(i)); `0` (junk) if there is none or no greatest one, which does
not happen for large `n` (`thresholdInv_spec`).
-/
noncomputable def thresholdInv (m : ℝ) (n : ℕ) : ℕ :=
  sSup {r : ℕ | 1 ≤ r ∧ ⌈m * r - (r : ℝ) ^ (3 / 4 : ℝ)⌉ = (n : ℤ)}


/-- At a natural index, `normB` agrees with the integer stable norming of the step law. -/
theorem normB_natCast (μ : PMF ℕ) (θ : ℝ) (n : ℕ) :
    normB μ θ (n : ℝ) = norming (stepLaw μ) θ n := by
  simp [normB]

/-- `q_1(x) = x p₁(-x)` (line 1700: "Recall that `q_1(x) = x p_1(-x)`").
-/
theorem qKernel_one (θ x : ℝ) : qKernel θ 1 x = x * Scalar.stableDensity θ (-x) := by
  simp [qKernel, pDens]

/-- The extracted stable-time density equals the canonical BGW density. -/
theorem pDens_eq_stableDensityAt (θ s x : ℝ) :
    pDens θ s x = BGW.StableTrees.stableDensityAt θ s x := by
  simp [pDens, BGW.StableTrees.stableDensityAt, neg_div, mul_comm]

/-- The extracted Kendall kernel equals the canonical BGW kernel. -/
theorem qKernel_eq_stableTrees_qKernel (θ s x : ℝ) :
    BGW.StableTrees.LeafConditioning.qKernel θ s x = BGW.StableTrees.qKernel θ s x := by
  simp [qKernel, BGW.StableTrees.qKernel, pDens_eq_stableDensityAt]

/-- The extracted size-tail kernel equals the canonical BGW size-tail kernel. -/
theorem sizeTailKernel_eq_stableTrees_sizeTailKernel (θ a x : ℝ) :
    BGW.StableTrees.LeafConditioning.sizeTailKernel θ a x =
      BGW.StableTrees.sizeTailKernel θ a x := by
  simp [sizeTailKernel, BGW.StableTrees.sizeTailKernel, qKernel_eq_stableTrees_qKernel]

end BGW.StableTrees.LeafConditioning
