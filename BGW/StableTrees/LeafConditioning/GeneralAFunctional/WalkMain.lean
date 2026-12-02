/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.GeneralAFunctional.WalkTerminal

import BGW.StableTrees.LeafConditioning.ClassicalLimits.Cited
import BGW.StableTrees.LeafConditioning.LeafLimits.LeafLukasiewiczLaw
import BGW.StableTrees.StableBridgeClosed

/-!
# Whole marked-bridge and tree-walk convergence

Prefix convergence and terminal control give the full stopped-bridge limit and its Vervaat
transport to marked trees.
-/

/- Adapted from the formalization accompanying [Kortchemski2012]. -/

@[expose] public section

namespace BGW.StableTrees.LeafConditioning.GeneralAFunctional

open MeasureTheory ProbabilityTheory Filter Set BGW
open BGW.StableTrees BGW.LocallyFinite BGW.StableTrees.Attraction
open BGW.StableTrees.LeafConditioning
open BGW.StableTrees.LeafConditioning.GeneralA
open BGW.StableTrees.LeafConditioning.GeneralA.MarkedWalk
open BGW.StableTrees.LeafConditioning.GeneralA.MarkedTime
open BGW.StableTrees.LeafConditioning.LeafLimits
open BGW.StableTrees.LeafConditioning.LeafLimits.Bridge
open BGW.StableTrees.LeafConditioning.LeafLimits.BridgeTerminal
open BGW.StableTrees.LeafConditioning.LeafLimits.LeafLukasiewiczLaw
open BGW.StableTrees.LeafConditioning.Vervaat
open BGW.StableTrees.LeafConditioning.Vervaat.Cyclic
open scoped ENNReal NNReal Topology

noncomputable section

/-- The whole arbitrary-mark stopped bridge walk converges to the stable bridge along
admissible counts. The inherited source qualification applies only in infinite variance. `_hfc`
is the source's infinite-variance qualification of [Kortchemski2012], Theorem 8.1, retained for
fidelity and not used by the proof. -/
@[nolint unusedArguments]
theorem tendsto_aBridgeWalkPath {μ : PMF ℕ} {θ : ℝ} {A : Set ℕ} {B : ℕ → ℝ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (_hfc : ¬ Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepLaw μ) → A.Finite ∨ Aᶜ.Finite)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, ZetaAAdmissible μ A (q k)) :
    Tendsto (fun k => (aBridgeLaw μ A (q k)).map (aBridgeWalkPath A B (q k)))
      atTop (𝓝 (stableBridgeLaw θ)) := by
  let a : ℕ → ℝ := fun j => 1 - 1 / ((j : ℝ) + 2)
  have ha0 (j : ℕ) : 0 ≤ a j := by
    dsimp [a]
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hd : 0 < (j : ℝ) + 2 := by positivity
    exact (sub_pos.mpr ((div_lt_one hd).mpr (by linarith))).le
  have ha1 (j : ℕ) : a j < 1 := by
    dsimp [a]
    exact sub_lt_self _ (by positivity)
  have halim : Tendsto a atTop (𝓝 1) := by
    have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_atTop_add_const_right atTop (2 : ℝ)
        tendsto_natCast_atTop_atTop).const_div_atTop (1 : ℝ))
    simpa only [sub_zero] using ht
  have hpre := fun (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1) =>
    aBridge_prefix_tendsto hc hne hB hqtop hq hs0 hs1
  exact Skorokhod.tendsto_of_tendsto_restrict_of_oscillation
    (fun k => aBridgeLaw μ A (q k))
    (fun k => measurable_aBridgeWalkPath A B (q k)) zero_lt_one ha0 ha1 halim
    (fun j => hpre (a j) (ha0 j) (ha1 j))
    (stableBridgeLaw_ae_continuousAt hB.index_mem ⟨1, zero_le_one, le_rfl⟩)
    (aBridge_terminal_oscillation hc hne hB hqtop hq
      (by norm_num : (1 / 2 : ℝ) ≤ 1) (hpre (1 / 2) (by norm_num) (by norm_num))
      ha0 ha1 halim)

private theorem map_zetaATreeLaw_eq_map_vervaat {μ : PMF ℕ} {A : Set ℕ} {B : ℕ → ℝ}
    (hBpos : ∀ m, 1 ≤ m → 0 < B m) {n : ℕ} (hn : 1 ≤ n)
    (hadm : ZetaAAdmissible μ A n) :
    (zetaATreeLaw μ A n).map (fun τ => rescaledLuka (treeSize τ) (B (treeSize τ)) τ) =
      ((aBridgeLaw μ A n).map (aBridgeWalkPath A B n)).map Skorokhod.vervaatD := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map, coe_zetaATreeLaw hadm, coe_aBridgeLaw hn hadm,
    Measure.map_map Skorokhod.measurable_vervaatD (measurable_aBridgeWalkPath A B n)]
  simpa only [coe_zetaATreeLaw hadm, Function.comp_def] using
    zetaATreeLaw_map_rescaledLuka_eq_cond_vervaatD_aBridgeWalkPath μ A B hBpos hn hadm

private theorem eventually_map_zetaATreeLaw_eq_map_vervaat {μ : PMF ℕ} {θ : ℝ}
    {A : Set ℕ} {B : ℕ → ℝ} (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop)
    (hq : ∀ k, ZetaAAdmissible μ A (q k)) :
    ∀ᶠ k in atTop, (zetaATreeLaw μ A (q k)).map
        (fun τ => rescaledLuka (treeSize τ) (B (treeSize τ)) τ) =
      ((aBridgeLaw μ A (q k)).map (aBridgeWalkPath A B (q k))).map
        Skorokhod.vervaatD := by
  classical
  let B' : ℕ → ℝ := fun m => if 0 < B m then B m else 1
  have hpos (m : ℕ) : 0 < B' m := by
    dsimp [B']
    split_ifs with hm
    · exact hm
    · exact zero_lt_one
  obtain ⟨N, hN⟩ := eventually_atTop.mp hB.pos
  filter_upwards [hqtop.eventually_ge_atTop (max N 1)] with k hk
  have hq1 : 1 ≤ q k := (le_max_right _ _).trans hk
  have htree : (zetaATreeLaw μ A (q k)).map
        (fun τ => rescaledLuka (treeSize τ) (B (treeSize τ)) τ) =
      (zetaATreeLaw μ A (q k)).map
        (fun τ => rescaledLuka (treeSize τ) (B' (treeSize τ)) τ) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      coe_zetaATreeLaw (hq k)]
    apply Measure.map_congr
    filter_upwards [ae_cond_mem (measurableSet_zetaAEvent A (q k))] with τ hτ
    have hsize : q k ≤ treeSize τ := by
      obtain ⟨t, rfl, hn⟩ := hτ
      rw [treeSize_toLocallyFinite, ← hn, PlaneTree.treeACount]
      exact List.countP_le_length.trans (PlaneTree.length_degrees t).le
    have hp := hN (treeSize τ) (le_trans ((le_max_left _ _).trans hk) hsize)
    simp only [B', ite_eq_left hp]
  have hwalk : (aBridgeLaw μ A (q k)).map (aBridgeWalkPath A B (q k)) =
      (aBridgeLaw μ A (q k)).map (aBridgeWalkPath A B' (q k)) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      coe_aBridgeLaw hq1 (hq k)]
    apply Measure.map_congr
    filter_upwards [ae_cond_mem (measurableSet_bridgeAtAMark A (q k))] with ω hω
    have hsize : q k ≤ aMarkTime A (q k) ω := by
      obtain ⟨m, hm, -⟩ := hω
      rw [aMarkTime_eq hm, ← hm.1]
      exact (Finset.card_filter_le _ _).trans (by simp)
    have hp := hN (aMarkTime A (q k) ω) (le_trans ((le_max_left _ _).trans hk) hsize)
    simp only [aBridgeWalkPath, B', ite_eq_left hp]
  rw [htree, map_zetaATreeLaw_eq_map_vervaat (μ := μ) (A := A) (B := B')
    (fun m _ => hpos m) hq1 (hq k), ← hwalk]

/-- **Theorem 8.1(II), coordinate 1.** The Łukasiewicz path under the marked-tree law, normalized
by its random size `treeSize` and by `B treeSize`, converges to the stable excursion. `_hfc` is
the source's infinite-variance qualification of [Kortchemski2012], Theorem 8.1, retained for
fidelity and not used by the proof. -/
@[nolint unusedArguments]
theorem tendsto_zetaATreeLaw_rescaledLuka {μ : PMF ℕ} {θ : ℝ} {A : Set ℕ} {B : ℕ → ℝ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (_hfc : ¬ Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepLaw μ) → A.Finite ∨ Aᶜ.Finite)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, ZetaAAdmissible μ A (q k)) :
    Tendsto (fun k => (zetaATreeLaw μ A (q k)).map
      (fun τ => rescaledLuka (treeSize τ) (B (treeSize τ)) τ))
      atTop (𝓝 (levyExcLaw θ)) := by
  have ht := BGW.Probability.tendsto_map_of_ae_continuousAt
    (tendsto_aBridgeWalkPath hc hne _hfc hB hqtop hq)
    (fun _ => Skorokhod.measurable_vervaatD.aemeasurable)
    (ClassicalLimits.Cited.continuousAt_vervaatD_ae_and_map_stableBridgeLaw hB.index_mem).1
  rw [(ClassicalLimits.Cited.continuousAt_vervaatD_ae_and_map_stableBridgeLaw
    hB.index_mem).2] at ht
  apply ht.congr'
  filter_upwards [eventually_map_zetaATreeLaw_eq_map_vervaat hB hqtop hq] with k hk
  exact hk.symm

end
end BGW.StableTrees.LeafConditioning.GeneralAFunctional
