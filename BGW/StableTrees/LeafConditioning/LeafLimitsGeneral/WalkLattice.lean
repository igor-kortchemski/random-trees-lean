/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.LeafLimitsGeneral.FullBridgeLattice
import BGW.StableTrees.LeafConditioning.LeafLimits.LeafLukasiewiczLaw
public import BGW.StableTrees.RealAttractionInteger

/-!
Adapted from the formalization accompanying [Kortchemski2012],
`BGWLeaves/LeafLimitsGeneral/WalkLattice.lean`.

Lattice Theorem 6.1, by the proved Vervaat-law identity and the lattice bridge.
Adapted from `LeafLimits.LeafLukasiewiczLaw.tendsto_leafTreeLaw_rescaledLuka_of_aperiodic`. -/

@[expose] public section
namespace BGW.StableTrees.LeafConditioning.LeafLimitsGeneral.WalkLattice
open MeasureTheory ProbabilityTheory Filter BGW BGW.StableTrees BGW.LocallyFinite
open BGW.StableTrees.Attraction BGW.StableTrees.LeafConditioning.LeafLimits.LeafLukasiewiczLaw
open BGW.StableTrees.LeafConditioning.LeafLimits
open scoped ENNReal NNReal Topology

/-- Theorem 6.1 without the aperiodicity assumption: the rescaled Łukasiewicz path
converges in law. -/
theorem tendsto_leafTreeLaw_rescaledLuka {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ} (hc :
    IsCritical μ) (hne : μ 1 ≠ 1)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B)
 {q : ℕ → ℕ}
    (hqtop : Tendsto q atTop atTop) (hq : ∀ k, LeafAdmissible μ (q k)) :
    Tendsto (fun k => (leafTreeLaw μ (q k)).map
        (fun τ => rescaledLuka (treeSize τ) (B (treeSize τ)) τ))
      atTop (𝓝 (levyExcLaw θ)) := by
  have ht := BGW.Probability.tendsto_map_of_ae_continuousAt
    (FullBridgeLattice.tendsto_bridgeWalkPath_general hc hne hB hqtop hq)
    (fun _ => Skorokhod.measurable_vervaatD.aemeasurable)
    (ClassicalLimits.Cited.continuousAt_vervaatD_ae_and_map_stableBridgeLaw hB.index_mem).1
  rw [(ClassicalLimits.Cited.continuousAt_vervaatD_ae_and_map_stableBridgeLaw hB.index_mem).2] at ht
  apply ht.congr'
  filter_upwards [eventually_map_leafTreeLaw_eq_map_vervaat hB hqtop hq] with k hk
  exact hk.symm

set_option linter.unusedVariables false in
/-- Theorem 6.1 (lattice form): under `λ = q k`, the Łukasiewicz path rescaled in time by the size
and in space by `B` of the size converges in law to the normalized excursion `levyExcLaw θ`. -/
theorem tendsto_leafTreeLaw_rescaledLuka_of_aperiodic {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ} (hc :
    IsCritical μ) (hne : μ 1 ≠ 1)
    (hap : Aperiodic μ) (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B)
 {q : ℕ → ℕ}
    (hqtop : Tendsto q atTop atTop) (hq : ∀ k, LeafAdmissible μ (q k)) :
    Tendsto (fun k => (leafTreeLaw μ (q k)).map
        (fun τ => rescaledLuka (treeSize τ) (B (treeSize τ)) τ))
      atTop (𝓝 (levyExcLaw θ)) := by
  exact tendsto_leafTreeLaw_rescaledLuka hc hne hB hqtop hq

end BGW.StableTrees.LeafConditioning.LeafLimitsGeneral.WalkLattice
