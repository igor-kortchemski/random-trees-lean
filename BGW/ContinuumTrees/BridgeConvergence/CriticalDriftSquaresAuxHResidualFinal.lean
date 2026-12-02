/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.ContinuumTrees.BridgeConvergence.CriticalDriftSquaresAuxMoments
import all BGW.ContinuumTrees.BridgeConvergence.CriticalDriftSquaresAuxLLT
import all BGW.ContinuumTrees.BridgeConvergence.CriticalDriftSquaresAuxHResidualTransfer
import all BGW.ContinuumTrees.BridgeConvergence.CriticalDriftSquaresAuxHResidualBlock
import all BGW.ContinuumTrees.BridgeConvergence.CriticalDriftSquaresAuxHResidual
import BGW.StableTrees.Attraction.DomainCriterion

/-!
# Uniform centered residual squares for critical-drift bridges

Canonical-tail estimates give arbitrarily small Markov bounds on independent blocks. The fixed
local-limit transfer constant upgrades both block bounds to the total weighted-bridge residual.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace BGW.Probability.BridgeConvergence.CriticalDriftSquaresH

open BGW.Probability.RandomWalk
open BGW.StableTrees
open BGW.StableTrees.Attraction
open BGW.StableTrees.Attraction.GaussianBranch
open BGW.Analysis.RegularVariation

private noncomputable def residualConstant (α : ℝ) (c : ℝ) : ℝ :=
  8 * ((2 * c) ^ 2 / (-Real.Gamma (1 - α)) *
    (α / (2 - α) * (1 / (2 * c)) ^ α))

private theorem residualConstant_eq (α c : ℝ) :
    residualConstant α c = 8 * ((2 * c) ^ 2 / (-Real.Gamma (1 - α)) *
      (α / (2 - α) * (1 / (2 * c)) ^ α)) := rfl

private theorem eventually_block_tail_lt (μ : PMF ℕ) {α : ℝ} {r : ℕ → ℝ}
    (hα : 1 < α ∧ α < 2)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure μ))
    (hatt : IsStableAttracted (stepIntegerMeasure μ) α
      (mean (stepIntegerMeasure μ)) r)
    (hT : IsRegVaryAtTop (fun x : ℝ => (stepIntegerMeasure μ).real
      {z : ℤ | x < (z : ℝ)}) (-α))
    {k : ℕ → ℕ} (hk : ∀ n, k n ≤ n) {δ η γ : ℝ}
    (hδ : 0 < δ) (hη : 0 < η)
    (hsmall : 2 * residualConstant α (2 * δ) / (η / 2) < γ) :
    ∀ᶠ n : ℕ in atTop, (Measure.pi fun _ : Fin (k n) => μ.toMeasure).real
      {u | η / 2 < blockCenteredSquare (mean (stepIntegerMeasure μ)) (r n) δ u} < γ := by
  let _ : IsProbabilityMeasure (stepIntegerMeasure μ) := by
    unfold stepIntegerMeasure
    infer_instance
  have hstep : stepIntegerMeasure μ {z | z < -1} = 0 :=
    CriticalDriftSquares.stepIntegerMeasure_lt_neg_one μ
  have hKevent := eventually_nat_truncSecondMoment_div_attracted_sq_le hα hstep hint hatt hT
    (show 0 < 2 * δ by positivity)
  have hcorr := tendsto_nat_div_attracted_norming_sq hα hstep hint hatt
  have hrpos : ∀ᶠ n : ℕ in atTop, 0 < r n := by
    obtain ⟨N, hN⟩ := hatt.pos
    exact (eventually_ge_atTop N).mono hN
  have hrtop := TransformConvergence.tendsto_atTop (stepIntegerMeasure μ) hatt
  have hm : ∀ᶠ n : ℕ in atTop, |mean (stepIntegerMeasure μ)| ≤ δ * r n := by
    exact (hrtop.const_mul_atTop hδ).eventually_gt_atTop _ |>.mono fun _ h => h.le
  let U : ℕ → ℝ := fun n =>
    (2 * residualConstant α (2 * δ) +
      2 * mean (stepIntegerMeasure μ) ^ 2 * ((n : ℝ) / r n ^ 2)) / (η / 2)
  have hU : Tendsto U atTop (𝓝 (2 * residualConstant α (2 * δ) / (η / 2))) := by
    have h := (hcorr.const_mul (2 * mean (stepIntegerMeasure μ) ^ 2)).const_add
      (2 * residualConstant α (2 * δ)) |>.div_const (η / 2)
    simpa [U] using h
  have hUγ := hU.eventually_lt_const hsmall
  filter_upwards [hKevent, hrpos, hm, hUγ] with n hnK hnpos hnm hnU
  have hprob := blockCenteredSquare_tail_le μ (mean (stepIntegerMeasure μ)) (r n) δ
    hnpos hnm (hk n) (show 0 < η / 2 by positivity)
  have halg : (n : ℝ) *
      (2 * truncSecondMoment (stepIntegerMeasure μ) (2 * δ * r n) / r n ^ 2 +
        2 * mean (stepIntegerMeasure μ) ^ 2 / r n ^ 2) / (η / 2) =
      (2 * ((n : ℝ) * truncSecondMoment (stepIntegerMeasure μ) (2 * δ * r n) / r n ^ 2) +
        2 * mean (stepIntegerMeasure μ) ^ 2 * ((n : ℝ) / r n ^ 2)) / (η / 2) := by
    ring
  have hnum : 2 * ((n : ℝ) * truncSecondMoment (stepIntegerMeasure μ) (2 * δ * r n) /
      r n ^ 2) + 2 * mean (stepIntegerMeasure μ) ^ 2 * ((n : ℝ) / r n ^ 2) ≤
      2 * residualConstant α (2 * δ) +
        2 * mean (stepIntegerMeasure μ) ^ 2 * ((n : ℝ) / r n ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hnK (show (0 : ℝ) ≤ 2 by norm_num)
    exact add_le_add_left hmul _
  refine hprob.trans_lt (lt_of_le_of_lt ?_ hnU)
  rw [halg]
  exact div_le_div_of_nonneg_right hnum (by positivity)

private theorem smallResidual_normalizedBridge (μ : PMF ℕ) {α : ℝ} {r : ℕ → ℝ}
    (hα : 1 < α ∧ α < 2)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure μ))
    (hspan : HasSpan (stepIntegerMeasure μ) 1) (hmono : Monotone r)
    (hatt : IsStableAttracted (stepIntegerMeasure μ) α
      (mean (stepIntegerMeasure μ)) r)
    (x : ℕ → ℕ) {lam : ℝ}
    (hx : Tendsto (fun n => ((x n : ℝ) - n * mean (stepIntegerMeasure μ)) / r n)
      atTop (𝓝 lam))
    (hpos : ∀ n, 0 < WeightedBridge.normalizer (stepWeights μ) n (x n)) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      let _ : MeasurableSpace (WeightedBridge.Bridge n (x n)) := ⊤
      (WeightedBridge.law (stepWeights μ) n (x n) (hpos n)).toMeasure.real
        {p | ε < blockCenteredSquare (mean (stepIntegerMeasure μ)) (r n) δ p.val} < ε := by
  let _ : IsProbabilityMeasure (stepIntegerMeasure μ) := by
    unfold stepIntegerMeasure
    infer_instance
  have hstep : stepIntegerMeasure μ {z | z < -1} = 0 :=
    CriticalDriftSquares.stepIntegerMeasure_lt_neg_one μ
  have hinf : ¬ Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepIntegerMeasure μ) :=
    DomainCriterion.not_integrable_sq_of_index_lt_two hatt hint hα.2
  have hT : IsRegVaryAtTop (fun x : ℝ => (stepIntegerMeasure μ).real
      {z : ℤ | x < (z : ℝ)}) (-α) :=
    DomainCriterion.rightTail_regularlyVarying hatt hstep hint hinf hα.2
  let k : ℕ → ℕ := fun n => ⌊(n : ℝ) / 2⌋₊
  have hk : ∀ n, k n + (n - k n) = n := CriticalDriftSquares.half_add_remaining
  have hkr : Tendsto (fun n => ((n - k n : ℕ) : ℝ) / n) atTop (𝓝 (1 - 1 / 2)) := by
    convert CriticalDriftSquares.half_remaining_ratio using 1
    norm_num [k]
  obtain ⟨C, hC, hbridge⟩ := normalized_bridge_centered_tail_bound μ hint hspan hmono hatt
    (show 0 < (1 : ℝ) / 2 by norm_num) (show (1 : ℝ) / 2 < 1 by norm_num)
    (by simpa [k] using CriticalDriftSquares.half_floor_ratio) hk hkr x hx hpos
  intro ε hε
  let γ : ℝ := ε / (4 * C)
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hR : Tendsto (residualConstant α) (𝓝[>] 0) (𝓝 0) := by
    rw [show residualConstant α = (fun c : ℝ => 8 * ((2 * c) ^ 2 /
      (-Real.Gamma (1 - α)) * (α / (2 - α) * (1 / (2 * c)) ^ α))) from
      funext fun c => residualConstant_eq α c]
    exact residualBound_tendsto_zero_right hα
  have hc : Tendsto (fun δ : ℝ => 2 * δ) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h : Tendsto (fun δ : ℝ => 2 * δ) (𝓝 0) (𝓝 0) := by
        simpa using (tendsto_id : Tendsto (fun δ : ℝ => δ) (𝓝 0) (𝓝 0)).const_mul 2
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact mul_pos (by norm_num) hδ
  have hQ := (hR.comp hc).const_mul (4 / ε)
  rw [mul_zero] at hQ
  obtain ⟨δ, hQδ, hδ⟩ := (hQ.eventually_lt_const hγ |>.and self_mem_nhdsWithin).exists
  have hsmall : 2 * residualConstant α (2 * δ) / (ε / 2) < γ := by
    simp only [Function.comp_def] at hQδ
    convert hQδ using 1
    field_simp [hε.ne']
    ring
  have hpre := eventually_block_tail_lt μ hα hint hatt hT
    (fun n => CriticalDriftSquares.half_floor_le n)
    hδ hε hsmall
  have hsuf := eventually_block_tail_lt μ hα hint hatt hT
    (fun n => Nat.sub_le n (k n)) hδ hε hsmall
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hbridge (mean (stepIntegerMeasure μ)) δ ε hε, hpre, hsuf] with n hn hnp hns
  calc
    _ ≤ C * ((Measure.pi fun _ : Fin (k n) => μ.toMeasure).real
        {u | ε / 2 < blockCenteredSquare (mean (stepIntegerMeasure μ)) (r n) δ u} +
      (Measure.pi fun _ : Fin (n - k n) => μ.toMeasure).real
        {u | ε / 2 < blockCenteredSquare (mean (stepIntegerMeasure μ)) (r n) δ u}) := hn
    _ < C * (γ + γ) := by nlinarith [hC]
    _ < ε := by dsimp [γ]; field_simp [hC.ne', hε.ne']; linarith

end BGW.Probability.BridgeConvergence.CriticalDriftSquaresH
