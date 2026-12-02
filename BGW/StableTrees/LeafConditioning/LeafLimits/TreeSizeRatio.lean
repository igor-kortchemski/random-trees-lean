/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.StableTrees.Attraction.Defs
import BGW.StableTrees.LeafConditioning.LeafLimits.TreeSizeRatioPeriodic
public import BGW.StableTrees.LeafConditioning.Coding.Defs
import BGW.StableTrees.LeafConditioning.LeafConcentration.Defs
import BGW.StableTrees.LeafConditioning.LeafConcentration.OeLemmas
import BGW.StableTrees.LeafConditioning.LeafLimits.Defs
import BGW.StableTrees.LeafConditioning.LeafMass.LeafCountDeviation
import BGW.StableTrees.LeafConditioning.LeafMass.Defs
import BGW.StableTrees.LeafConditioning.Vervaat.Defs
import BGW.StableTrees.LeafConditioning.Vervaat.Discrete

/-!
Adapted from the formalization accompanying [Kortchemski2012],
`BGWLeaves/LeafLimits/Helpers.lean`.

# Size concentration under aperiodic leaf conditioning

`tendsto_treeSize_div_leaf_of_aperiodic` preserves the extracted interface for `eq:lg`.
Its proof specializes the general result from `TreeSizeRatioPeriodic`.
-/

@[expose] public section

namespace BGW.StableTrees.LeafConditioning.LeafLimits.TreeSizeRatio

open MeasureTheory ProbabilityTheory Filter BGW
open BGW.StableTrees BGW.LocallyFinite
open BGW.StableTrees.Attraction (Aperiodic)
open BGW.StableTrees.LeafConditioning.LeafConcentration.OeLemmas
open BGW.StableTrees.LeafConditioning.LeafMass.LeafCountDeviation
open BGW.StableTrees.LeafConditioning.Vervaat.Discrete
open scoped ENNReal NNReal Topology

-- Preserve the aperiodicity binder of the existing public interface.
set_option linter.unusedVariables false in
/-- Under `P_μ[· | λ = n]`, `ζ(τ_n)/n → 1/μ₀` in probability (`eq:lg`). -/
theorem _root_.BGW.StableTrees.LeafConditioning.tendsto_treeSize_div_leaf_of_aperiodic {μ : PMF ℕ}
    {θ : ℝ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hap : Aperiodic μ) (hDA : ∃ a, StableDomain μ θ a) {q : ℕ → ℕ}
    (hqtop : Tendsto q atTop atTop) (hq : ∀ k, LeafAdmissible μ (q k)) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun k => (leafTreeLaw μ (q k)).toMeasure.real
      {τ | ε < |(treeSize τ : ℝ) / q k - 1 / (μ 0).toReal|}) atTop (𝓝 0) := by
  exact tendsto_treeSize_div_leaf hc hne hDA hqtop hq hε

end BGW.StableTrees.LeafConditioning.LeafLimits.TreeSizeRatio
