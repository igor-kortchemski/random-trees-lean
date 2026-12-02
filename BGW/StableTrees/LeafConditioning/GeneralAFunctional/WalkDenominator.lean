/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.GeneralAFunctional.WalkStrongMarkov
public import BGW.StableTrees.LeafConditioning.LeafLimitsGeneral.Residue

/-!
# Arbitrary-mark zero-start denominator

This module proves the asymptotic formula for the scaled zero-start stopped denominator along
admissible counts.
-/

/-
Proofs adapted from the formalization accompanying [Kortchemski2012], Lemmas 6.10--6.11.
-/

@[expose] public section

namespace BGW.StableTrees.LeafConditioning.GeneralAFunctional

open MeasureTheory ProbabilityTheory Filter Set BGW
open BGW.StableTrees BGW.LocallyFinite BGW.StableTrees.Attraction
open BGW.StableTrees.DiscreteForest
open BGW.StableTrees.LeafConditioning BGW.StableTrees.LeafConditioning.GeneralA
open BGW.StableTrees.LeafConditioning.GeneralA.MarkedWalk
open BGW.StableTrees.LeafConditioning.GeneralA.MarkedTime
open BGW.StableTrees.LeafConditioning.GeneralA.Regroup
open BGW.Probability BGW.Probability.RandomWalk
open scoped ENNReal NNReal Topology

noncomputable section
attribute [local instance] Classical.propDecidable

/-- Along admissible counts, the scaled zero-start stopped denominator has the lattice
multiplier. -/
theorem chi_zero_asymp {μ : PMF ℕ} {θ : ℝ} {A : Set ℕ} (hc : IsCritical μ)
    (hDA : ∃ a, StableDomain μ θ a)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, ZetaAAdmissible μ A (q k)) :
    Tendsto (fun k => markScale μ A θ (q k) *
      (chiA μ A (q k) 0).toReal) atTop
      (𝓝 ((arithFactor μ A : ℝ) * Scalar.stableDensity θ 0)) := by
  have hne := hDA.choose_spec.nondegenerate
  have hA := measure_ne_zero_of_sequence hc hne hqtop hq
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := chiA_local_signed hc hDA hA (half_pos hε)
  filter_upwards [hqtop.eventually (eventually_ge_atTop (max N 1))] with k hk
  have hr := admissible_dvd hc hne (hq k)
  have h := hN (q k) (le_trans (le_max_left _ _) hk) 0
  simpa only [Int.cast_zero, zero_div, neg_zero, sub_zero, ite_eq_left hr, Real.dist_eq] using
    h.trans_lt (half_lt_self hε)

end
end BGW.StableTrees.LeafConditioning.GeneralAFunctional
