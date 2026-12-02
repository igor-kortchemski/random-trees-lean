/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.LocalEstimates.Defs
public import BGW.StableTrees.LeafConditioning.StableAnalysis.EtaTransfer
import BGW.StableTrees.Attraction.TransformConvergence

/-!
Adapted from the formalization accompanying [Kortchemski2012],
`BGWLeaves/LocalEstimates/NormRatios.lean`.

# The arithmetic of `Y` and the norming ratios

Proofs of the arithmetic of `Y` and the norming ratios: `IsCritical.apply_zero_ne_one`,
`nonLattice_etaLaw_iff`,
`hS_of_nonLattice`, `normB_ratio_tendsto`, `normBp_ratio_tendsto`, `normBp_div_normB_infVar`,
`normBp_div_normB_finVar`. The source statements in `BGWLeaves.LocalEstimates` are exported
here in `BGW.StableTrees.LeafConditioning.LocalEstimates.NormRatios` with exactly the same types.
-/

@[expose] public section

namespace BGW.StableTrees.LeafConditioning.LocalEstimates.NormRatios

open MeasureTheory ProbabilityTheory Filter BGW BGW.StableTrees
open BGW.Probability.RandomWalk BGW.StableTrees.Attraction
open BGW.StableTrees.LeafConditioning.StableAnalysis
open scoped ENNReal Topology

set_option linter.unusedSectionVars false

/-- A nondegenerate critical offspring law has zero-mass strictly between zero and one. -/
theorem mu0_bounds {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1) :
    0 < (μ 0).toReal ∧ (μ 0).toReal < 1 := by
  refine ⟨ENNReal.toReal_pos (hc.apply_zero_ne_zero hne) (μ.apply_ne_top 0), ?_⟩
  have hle : (μ 0).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one μ 0)
  refine lt_of_le_of_ne hle fun heq => hc.apply_zero_ne_one hne ?_
  exact (ENNReal.toReal_eq_toReal_iff' (μ.apply_ne_top 0) ENNReal.one_ne_top).1
    (by simpa using heq)

private theorem floor_index_ratio {u : ℕ → ℝ} {l : ℝ} (hl : 0 < l)
    (hu : Tendsto (fun n : ℕ => u n / n) atTop (𝓝 l)) :
    Tendsto (fun n : ℕ => (⌊u n⌋₊ : ℝ) / n) atTop (𝓝 l) := by
  have hlow : Tendsto (fun n : ℕ => u n / n - 1 / (n : ℝ)) atTop (𝓝 l) := by
    simpa only [sub_zero] using hu.sub tendsto_one_div_atTop_nhds_zero_nat
  have hpos : ∀ᶠ n : ℕ in atTop, 0 ≤ u n ∧ 0 < (n : ℝ) := by
    filter_upwards [hu.eventually (Ioi_mem_nhds hl), eventually_ge_atTop 1] with n hn hn1
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
    rw [lt_div_iff₀ hnR, zero_mul] at hn
    exact ⟨hn.le, hnR⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hu
  · filter_upwards [hpos] with n hn
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith [Nat.lt_floor_add_one (u n)]) hn.2.le
  · filter_upwards [hpos] with n hn
    exact div_le_div_of_nonneg_right (Nat.floor_le hn.1) hn.2.le

set_option linter.unusedVariables false in
/-- The stable norming ratio has the same limit without the aperiodicity assumption. -/
theorem normB_ratio_tendsto_general {μ : PMF ℕ} {θ : ℝ} (hc : IsCritical μ)
    (hne : μ 1 ≠ 1) (hDA : ∃ b, StableDomain μ θ b) {u : ℕ → ℝ} {l : ℝ} (hl : 0 < l)
    (hu : Tendsto (fun n : ℕ => u n / n) atTop (𝓝 l)) :
    Tendsto (fun n : ℕ => normB μ θ (u n) / normB μ θ n) atTop (𝓝 (l ^ (1 / θ))) := by
  obtain ⟨b, hb⟩ := hDA
  have hDA' : ∃ b, IsStableAttracted (stepLaw μ) θ (mean (stepLaw μ)) b :=
    ⟨b, by rw [mean_stepLaw hc]; exact stableDomain_isStableAttracted hb⟩
  have ha := BGW.StableTrees.Attraction.Norming.locallimit_i (stepLaw μ) (stepLaw_lt_neg_one μ)
    (integrable_stepLaw hc) hDA'
  have ht := TransformConvergence.tendsto_div_of_tendsto_div' (stepLaw μ) ha ha hl
    (floor_index_ratio hl hu)
  simpa only [normB, Nat.floor_natCast] using ht

section Htheta
variable {μ : PMF ℕ} {θ : ℝ} (hc : IsCritical μ) (hne : μ 1 ≠ 1) (hap : Aperiodic μ)
  (hDA : ∃ b, StableDomain μ θ b)
include hc hne hap hDA

/-- The stable norming evaluated along a linearly growing index has ratio limit `l^(1 / θ)`. -/
theorem normB_ratio_tendsto {u : ℕ → ℝ} {l : ℝ} (hl : 0 < l)
    (hu : Tendsto (fun n : ℕ => u n / n) atTop (𝓝 l)) :
    Tendsto (fun n : ℕ => normB μ θ (u n) / normB μ θ n) atTop (𝓝 (l ^ (1 / θ))) := by
  exact normB_ratio_tendsto_general hc hne hDA hl hu

end Htheta
end BGW.StableTrees.LeafConditioning.LocalEstimates.NormRatios

/- Adapted from `LocalEstimates/NormingPos`. -/
namespace BGW.StableTrees.LeafConditioning.LocalEstimates.NormRatios

open MeasureTheory ProbabilityTheory Filter BGW
open BGW.StableTrees BGW.StableTrees.Attraction
open BGW.StableTrees.LeafConditioning.StableAnalysis
open scoped ENNReal Topology

set_option linter.unusedVariables false in
/-- The norming is eventually positive without the aperiodicity assumption. -/
theorem normB_pos_eventually_general {μ : PMF ℕ} {θ : ℝ} (hc : IsCritical μ)
    (hne : μ 1 ≠ 1)
    (hDA : ∃ b, StableDomain μ θ b) :
    ∀ᶠ n : ℕ in atTop, 0 < norming (stepLaw μ) θ n := by
  obtain ⟨b, hb⟩ := hDA
  have := Attraction.isProbabilityMeasure_stepLaw μ
  obtain ⟨N, hN⟩ := (Attraction.Norming.locallimit_i (stepLaw μ)
    (Attraction.stepLaw_lt_neg_one μ) (Attraction.integrable_stepLaw hc)
    ⟨b, by
      rw [Attraction.mean_stepLaw hc]
      exact Attraction.stableDomain_isStableAttracted hb⟩).pos
  exact eventually_atTop.2 ⟨N, hN⟩

set_option linter.unusedVariables false in
/-- `B_n > 0` for large `n` (from `BGW.StableTrees.Attraction.Norming.locallimit_i`, as in
`hSlow_slowlyVarying`). The source hypotheses `hne` and `hap` are not used in the proof. -/
theorem normB_pos_eventually {μ : PMF ℕ} {θ : ℝ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hap : Aperiodic μ) (hDA : ∃ b, StableDomain μ θ b) :
    ∀ᶠ n : ℕ in atTop, 0 < norming (stepLaw μ) θ n := by
  exact normB_pos_eventually_general hc hne hDA

end BGW.StableTrees.LeafConditioning.LocalEstimates.NormRatios
