/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.StableTrees.Attraction.Defs
import BGW.StableTrees.Attraction.Norming
import BGW.StableTrees.LeafConditioning.Coding.Defs
import BGW.Analysis.RegularVariation.Potter
import BGW.StableTrees.Attraction.Defs
import BGW.StableTrees.Attraction.Norming
import BGW.StableTrees.Scalar.DensityLaw
import BGW.StableTrees.Scalar.FiniteVariance
import BGW.StableTrees.Scalar.ForestBounds
import BGW.StableTrees.Scalar.LocalLimit
import BGW.StableTrees.Scalar.Normalization
public import BGW.StableTrees.NonmonotoneNorming
import BGW.StableTrees.RealAttraction
public import BGW.StableTrees.RealAttractionInteger

/-!
# Leaf conditioning: Coding definitions and adapters

Adapted from the formalization accompanying [Kortchemski2012],
`BGWLeaves/Coding/Norming.lean`.
-/

@[expose] public section

namespace BGW.StableTrees.LeafConditioning.Coding.Norming

open MeasureTheory ProbabilityTheory Filter Asymptotics BGW
open BGW.StableTrees BGW.LocallyFinite BGW.StableTrees.Attraction
open BGW.Probability.RandomWalk BGW.Analysis.RegularVariation
open scoped ENNReal NNReal Topology

open BGW.Probability.RealWalk in
/-- The two copies of the `n`-fold convolution power coincide.
This name preserves compatibility with existing callers.
-/
theorem intWalk_eq (ν : Measure ℤ) :
    BGW.Probability.RandomWalk.intWalk ν = BGW.Probability.RandomWalk.intWalk ν := by
  rfl

open BGW.Probability.RealWalk in
/-- The project's attraction predicate implies BGW's (same fields).
This name preserves compatibility with existing callers.
-/
theorem isStableAttracted_toBGW {ν : Measure ℤ} {θ m : ℝ} {a : ℕ → ℝ}
    (h : BGW.StableTrees.Attraction.IsStableAttracted ν θ m a) :
    BGW.StableTrees.Attraction.IsStableAttracted ν θ m a := by
  obtain ⟨h1, h2, X, hX, hL, hw⟩ := h
  rw [intWalk_eq] at hw
  exact ⟨h1, h2, X, hX, hL, hw⟩

open BGW.Probability.RealWalk in
/-- BGW's attraction predicate implies the project's (same fields).
This name preserves compatibility with existing callers.
-/
theorem isStableAttracted_ofBGW {ν : Measure ℤ} {θ m : ℝ} {a : ℕ → ℝ}
    (h : BGW.StableTrees.Attraction.IsStableAttracted ν θ m a) :
    BGW.StableTrees.Attraction.IsStableAttracted ν θ m a := by
  obtain ⟨h1, h2, X, hX, hL, hw⟩ := h
  rw [← intWalk_eq] at hw
  exact ⟨h1, h2, X, hX, hL, hw⟩

open BGW.Probability.RealWalk in
/-- A real attracted norming of `realOffspringStepLaw μ` gives BGW's integer attraction predicate
with centering `0` (re-derivation of BGW's private
`isStableAttracted_of_isRealStableAttracted`).
-/
theorem isStableAttracted_of_isRealStableAttracted {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B) :
    BGW.StableTrees.Attraction.IsStableAttracted (stepLaw μ) θ 0 B := by
  refine ⟨hB.index_mem, ?_, (stableLaw θ : Measure ℝ), inferInstance, ?_, ?_⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.mp hB.pos
    exact ⟨N, hN⟩
  · intro lam hlam
    exact integral_exp_neg_mul_stableLaw hB.index_mem hlam.le
  · intro f
    have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hB.converges) f
    refine h.congr' ?_
    filter_upwards [] with n
    have hmap : (scaledSumLaw (realOffspringStepLaw μ) B n : Measure ℝ) =
        (BGW.Probability.RandomWalk.intWalk (stepLaw μ) n).map (fun z : ℤ => (z : ℝ) / B n) := by
      change Measure.map (fun x : ℝ => x / B n)
        (sumLaw (castLaw (stepLaw μ)) n : Measure ℝ) = _
      rw [sumLaw_castLaw, Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    rw [hmap]
    simp

open BGW.Probability.RealWalk in

/-- Stable-domain membership gives real stable attraction of the offspring step law with its
integer norming. -/
theorem isRealStableAttracted_norming {μ : PMF ℕ} {θ : ℝ} (hc : IsCritical μ) (_hne : μ 1 ≠ 1)
    (hDA : ∃ a, StableDomain μ θ a) :
    IsRealStableAttracted (realOffspringStepLaw μ) θ (norming (stepLaw μ) θ) := by
  obtain ⟨a, ha⟩ := hDA
  have hmean := BGW.StableTrees.Attraction.mean_stepLaw hc
  have h0 : BGW.StableTrees.Attraction.IsStableAttracted (stepLaw μ) θ
      (BGW.Probability.RandomWalk.mean (stepLaw μ)) a := by
    rw [hmean]
    exact BGW.StableTrees.Attraction.stableDomain_isStableAttracted ha
  have hcan := BGW.StableTrees.Attraction.Norming.locallimit_i (stepLaw μ)
    (BGW.StableTrees.Attraction.stepLaw_lt_neg_one μ)
    (BGW.StableTrees.Attraction.integrable_stepLaw hc) ⟨a, h0⟩
  rw [hmean] at hcan
  exact BGW.StableTrees.Attraction.IsStableAttracted.isRealStableAttracted
    (isStableAttracted_toBGW hcan)

open BGW.Probability.RealWalk in

/-- Real stable attraction of the offspring step law yields a stable domain and asymptotic
equivalence of normings. -/
theorem stableDomain_of_isRealStableAttracted {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B) :
    (∃ a, StableDomain μ θ a) ∧ Tendsto (fun n => B n / norming (stepLaw μ) θ n) atTop (𝓝 1) := by
  have hmean := BGW.StableTrees.Attraction.mean_stepLaw hc
  have hB' : BGW.StableTrees.Attraction.IsStableAttracted (stepLaw μ) θ
      (BGW.Probability.RandomWalk.mean (stepLaw μ)) B := by
    rw [hmean]
    exact isStableAttracted_ofBGW (isStableAttracted_of_isRealStableAttracted hB)
  have hstep := BGW.StableTrees.Attraction.stepLaw_lt_neg_one μ
  have hint := BGW.StableTrees.Attraction.integrable_stepLaw hc
  have hcan := BGW.StableTrees.Attraction.Norming.locallimit_i (stepLaw μ) hstep hint
      ⟨B, hB'⟩
  have hmono := (BGW.StableTrees.Attraction.Norming.locallimit_ii (stepLaw μ) hstep
      hint ⟨B, hB'⟩).1
  rw [hmean] at hcan
  obtain ⟨a', -, hdom⟩ := hcan.exists_stableDomain hc hne hmono
  refine ⟨⟨a', hdom⟩, ?_⟩
  have hr := (BGW.StableTrees.Attraction.Norming.norming_isEquivalent (stepLaw μ)
      hstep hint hB').inv₀
    one_ne_zero
  simpa only [inv_div, inv_one] using hr

end BGW.StableTrees.LeafConditioning.Coding.Norming
