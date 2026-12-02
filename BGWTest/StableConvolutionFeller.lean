/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.StableConvolution
public import BGW.Probability.Levy.FellerCore

/-!
# Feller consumer for stable convolution

The stable triple, continuous convolution semigroup, and exact characteristic exponent compose
with the generic Lévy Feller-core existence theorem.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ContDiff ENNReal NNReal Topology ZeroAtInfty

open BGW.Skorokhod BGW.Probability.Feller BGW.Probability.Levy BGW.StableTrees

/-- The generic Lévy Feller-core theorem applies to every stable parameter in `1 < θ ≤ 2`. -/
theorem stableConvolutionFeller_exists {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    ∃ (S : C0FellerSemigroup ℝ) (A : C₀(ℝ, ℝ) → C₀(ℝ, ℝ))
      (μ : ProbabilityMeasure DLoc)
      (P : ∀ T : ℝ≥0, HasFellerPathLaw S (T := (T : ℝ))),
      IsCadlagConvolutionLaw (stableMarginalFamily θ) μ ∧
        (∀ t f x, S.op t f x =
          ∫ y, f (x + y) ∂(stableMarginalFamily θ t : Measure ℝ)) ∧
        IsGeneratorCoreOn S A levyCore ∧
        (∀ f, f ∈ levyCore → ∀ x, A f x = levyGenerator (stableLevyTriple θ) f x) ∧
        ∀ T x, (P T).pathLaw x =
          μ.map (fun p => DLoc.restrict T (levyTranslatePath x p)) := by
  exact exists_levyFellerCore (stableLevyTriple θ)
    (isValidRealLevyTriple_stableLevyTriple hθ) (stableMarginalFamily θ)
    (isContinuousConvolutionSemigroup_stableMarginalFamily hθ)
    (hasLevyExponent_stableMarginalFamily hθ)
