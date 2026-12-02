/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.StableTrees.LeafConditioning.LeafLimits.Defs
public import BGW.StableTrees.LeafConditioning.LeafLimits.Bridge
import BGW.StableTrees.LeafConditioning.LeafLimits.VervaatLaw
public import BGW.StableTrees.RealAttractionInteger

/-!
Adapted from the formalization accompanying [Kortchemski2012],
`BGWLeaves/LeafLimits/Walk.lean`.

# Theorem 6.1: the Łukasiewicz path under `λ = n`

Theorem 6.1 from the bridge invariance principle, Corollary 6.7 and the continuous mapping theorem
with Proposition 6.9(i) (`continuousAt_vervaatD_ae_and_map_stableBridgeLaw`).
The law identity is first proved for positive normings; finite modification and the stopped-clock
lower bound then handle arbitrary admissible normings, whose positivity is only eventual.
-/

@[expose] public section

namespace BGW.StableTrees.LeafConditioning.LeafLimits.LeafLukasiewiczLaw

open MeasureTheory ProbabilityTheory Filter BGW
open BGW.StableTrees BGW.LocallyFinite
open BGW.StableTrees.LeafConditioning.Vervaat.Discrete
open scoped ENNReal NNReal Topology

/-- Corollary 6.7 as an equality of probability laws at an admissible leaf count. -/
theorem map_leafTreeLaw_eq_map_vervaat (μ : PMF ℕ) (B : ℕ → ℝ)
    (hBpos : ∀ m, 1 ≤ m → 0 < B m) {n : ℕ} (hn : 1 ≤ n)
    (hadm : LeafAdmissible μ n) :
    (leafTreeLaw μ n).map (fun τ => rescaledLuka (treeSize τ) (B (treeSize τ)) τ) =
      ((bridgeWalkLaw μ n).map (bridgeWalkPath B n)).map Skorokhod.vervaatD := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map,
    Measure.map_map Skorokhod.measurable_vervaatD (measurable_bridgeWalkPath B n),
    coe_leafTreeLaw hadm,
    coe_bridgeWalkLaw ((iidWalk_bridgeAtMark_ne_zero_iff μ hn).mpr hadm)]
  exact VervaatLaw.map_rescaledLuka_cond_leafCount_eq_map_vervaatD_bridge μ B hBpos hn

/-- Finite modifications of the norming do not affect the leaf-conditioned path laws. -/
theorem eventually_map_rescaledLuka_eq {μ : PMF ℕ} {B B' : ℕ → ℝ}
    (hBB' : ∀ᶠ n in atTop, B n = B' n) {q : ℕ → ℕ}
    (hqtop : Tendsto q atTop atTop) (hq : ∀ k, LeafAdmissible μ (q k)) :
    ∀ᶠ k in atTop,
      (leafTreeLaw μ (q k)).map (fun τ => rescaledLuka (treeSize τ) (B (treeSize τ)) τ) =
      (leafTreeLaw μ (q k)).map (fun τ => rescaledLuka (treeSize τ) (B' (treeSize τ)) τ) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hBB'
  filter_upwards [hqtop.eventually_ge_atTop N] with k hk
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map,
    coe_leafTreeLaw (hq k)]
  apply Measure.map_congr
  filter_upwards [ae_cond_mem (measurableSet_leafCountEvent (q k))] with τ hτ
  obtain ⟨t, rfl, ht⟩ := hτ
  have hsize : N ≤ treeSize t.toLocallyFinite := by
    rw [treeSize_toLocallyFinite]
    exact hk.trans (ht ▸ t.degreeCount_le_size 0)
  rw [hN _ hsize]

/-- An admissible norming can be made positive at every size without changing any limiting law. -/
theorem exists_positive_norming {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B) :
    ∃ B' : ℕ → ℝ, (∀ m, 0 < B' m) ∧
      (∀ᶠ m in atTop, B m = B' m) ∧
      IsRealStableAttracted (realOffspringStepLaw μ) θ B' := by
  classical
  let B' : ℕ → ℝ := fun m => if 0 < B m then B m else 1
  have heq : ∀ᶠ m in atTop, B m = B' m := by
    filter_upwards [hB.pos] with m hm
    simp [B', hm]
  refine ⟨B', ?_, heq, hB.congr_eventually heq⟩
  intro m
  dsimp [B']
  split_ifs with hm
  · exact hm
  · exact zero_lt_one

/-- The law identity needed for Theorem 6.1 holds eventually for every admissible norming,
even when its finitely many initial values fail to be positive. -/
theorem eventually_map_leafTreeLaw_eq_map_vervaat {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B) {q : ℕ → ℕ}
    (hqtop : Tendsto q atTop atTop) (hq : ∀ k, LeafAdmissible μ (q k)) :
    ∀ᶠ k in atTop,
      (leafTreeLaw μ (q k)).map (fun τ => rescaledLuka (treeSize τ) (B (treeSize τ)) τ) =
        ((bridgeWalkLaw μ (q k)).map (bridgeWalkPath B (q k))).map Skorokhod.vervaatD := by
  obtain ⟨B', hpos, heq, -⟩ := exists_positive_norming hB
  filter_upwards [eventually_map_rescaledLuka_eq heq hqtop hq,
    Bridge.eventually_map_bridgeWalkPath_eq heq hqtop hq,
    hqtop.eventually_ge_atTop 1] with k htree hbridge hk
  rw [htree, map_leafTreeLaw_eq_map_vervaat μ B' (fun m _ => hpos m) hk (hq k), hbridge]

end BGW.StableTrees.LeafConditioning.LeafLimits.LeafLukasiewiczLaw
