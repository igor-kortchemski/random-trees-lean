/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.ClassicalLimits.Defs
public import BGW.StableTrees.LeafConditioning.LocalEstimates.Defs
public import BGW.StableTrees.JointExcursion
import BGW.StableTrees.StableLaw
import BGW.StableTrees.StableBridgeMinimum
public import BGW.StableTrees.VervaatIto
public import BGW.StableTrees.RealAttractionInteger

/-!
Adapted from the formalization accompanying [Kortchemski2012],
`BGWLeaves/ClassicalLimits/Cited.lean`.

# The cited results, restated on BGW's objects

The cited results, restated on BGW's objects. The statements have exactly the types stated in
`BGW.StableTrees.LeafConditioning.ClassicalLimits`. The printed-norming version `thm_cv1_printed`
uses
`isRealStableAttracted_norming` (`BGW.StableTrees.LeafConditioning.Coding`).
-/

@[expose] public section

namespace BGW.StableTrees.LeafConditioning.ClassicalLimits.Cited

open MeasureTheory ProbabilityTheory Filter BGW
open BGW.StableTrees BGW.LocallyFinite
open scoped ENNReal NNReal Topology

/-- The normalized tail-conditioned tree pair converges in law to the tail-conditioned stable
excursion pair. -/
theorem tendsto_tailTreeLaw_map_treePairPath {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ} (hc : IsCritical μ)
    (hne : μ 1 ≠ 1)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B) {T : ℝ≥0} (hT : 0 < T) :
    Tendsto (fun n : ℕ => (DiscreteForest.tailTreeLaw μ n).map (TailPair.treePairPath B n T))
      atTop (𝓝 (tailExcLaw θ T)) := by
  exact TailPair.tendsto_tailPairLaw_of_attracted hc hne hB hT

/-- Integration against the stable excursion law is integration against its tail law weighted by
`gammaA`. -/
theorem integral_excLaw_restrictPair_eq_gammaA_mul {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) (a : ℝ≥0)
    (ha : a ∈ Set.Ioo (0 : ℝ≥0) 1)
    (F : Skorokhod.D (a : ℝ) ℝ × C(Set.Icc (0 : ℝ) a, ℝ) → ℝ) (hF : Measurable F)
    (hFb : ∃ C : ℝ, ∀ z, |F z| ≤ C) :
    ∫ z, F (restrictPair ha.2.le z) ∂(excLaw θ).toMeasure =
      ∫ z, F (restrictPair ha.2.le z) * gammaA θ a (evalEnd a (restrictPair ha.2.le z).1)
        ∂(tailExcLaw θ 1).toMeasure := by
  exact (gamma_identity hθ a ha F hF hFb).2.2

/-- The endpoint density `gammaA` is `θ` times the ratio of the local-limit and size-tail
kernels. -/
theorem gammaA_eq_qKernel_div_sizeTailKernel (θ a x : ℝ) :
    gammaA θ a x = θ * BGW.StableTrees.LeafConditioning.qKernel θ (1 - a) x /
      BGW.StableTrees.LeafConditioning.sizeTailKernel θ (1 - a) x := by
  unfold gammaA
  rw [qKernel_eq_stableTrees_qKernel, sizeTailKernel_eq_stableTrees_sizeTailKernel]

/-- The Vervaat map is almost-surely continuous at stable bridges and sends their law to the
Lévy excursion law. -/
theorem continuousAt_vervaatD_ae_and_map_stableBridgeLaw {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    (∀ᵐ f ∂(stableBridgeLaw θ).toMeasure, ContinuousAt Skorokhod.vervaatD f) ∧
      (stableBridgeLaw θ).map Skorokhod.vervaatD = levyExcLaw θ := by
  refine ⟨stableBridgeLaw_ae_continuousAt_vervaatD hθ, ?_⟩
  apply Subtype.ext
  exact VervaatIto.map_vervaatD_stableBridgeLaw hθ

end BGW.StableTrees.LeafConditioning.ClassicalLimits.Cited
