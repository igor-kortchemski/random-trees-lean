/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Analysis.AsymptoticInverse
import BGW.Analysis.RegularVariation.Bridges
import BGW.Analysis.RegularVariation.Consequences
import BGW.Analysis.RegularVariation.KaramataTransforms
import BGW.Analysis.RegularVariation.SlowVariation
import BGW.StableTrees.Attraction.DomainCriterion
public import BGW.StableTrees.Attraction.Norming
import BGW.StableTrees.Attraction.StableDomainTail
import BGW.Analysis.RegularVariation.Potter
import BGW.StableTrees.Attraction.Defs
import BGW.StableTrees.Attraction.Norming
import BGW.StableTrees.ForestLocalLimitAsymptotics
import BGW.StableTrees.Scalar.DensityLaw
import BGW.StableTrees.Scalar.FiniteVariance
import BGW.StableTrees.Scalar.ForestBounds
import BGW.StableTrees.Scalar.LocalLimit
import BGW.StableTrees.Scalar.Normalization
import BGW.StableTrees.LeafConditioning.StableAnalysis.SizeTail
import BGW.StableTrees.Scalar.AbstractLocalLimit
import BGW.StableTrees.Scalar.ForestBounds
import all BGW.Analysis.AsymptoticInverse
import all BGW.Analysis.RegularVariation.KaramataTransforms
import all BGW.Analysis.RegularVariation.MonotoneDensity
import all BGW.Analysis.RegularVariation.SlowVariation
import all BGW.StableTrees.Attraction.CanonicalAttraction
import all BGW.StableTrees.Attraction.Defs
import all BGW.StableTrees.Attraction.DomainCriterion
import all BGW.StableTrees.Attraction.GaussianBranchCore
import all BGW.StableTrees.Attraction.GaussianSmoothing
import all BGW.StableTrees.Attraction.LaplaceContinuity
import all BGW.StableTrees.Attraction.LaplaceExpansion
import all BGW.StableTrees.Attraction.MonotoneDensity
import all BGW.StableTrees.Attraction.Norming
import all BGW.StableTrees.Attraction.QuantileAnalysis
import all BGW.StableTrees.Attraction.QuantileInversion
import all BGW.StableTrees.Attraction.TransformConvergence
import all BGW.StableTrees.Scalar.AbstractLocalLimit

/-!
# Leaf conditioning: the local limit under the stable-domain hypotheses

Adapted from the formalization accompanying [Kortchemski2012],
`BGWLeaves/StableAnalysis/Consequences.lean`.
Source formalization: Igor Kortchemski, Apache-2.0.
Private declarations shared with other BGW modules are reused through `import all`.
-/

@[expose] public section

open BGW.Analysis.RegularVariation BGW.Probability.RandomWalk
open BGW.StableTrees.Attraction
open BGW.StableTrees

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace BGW.StableTrees.LeafConditioning.StableAnalysis

open BGW.LocallyFinite (bienaymeLaw sizeEvent FiniteVertices Present)

/-! ## Lemma 1.11 -/


/-- The tail conclusion of Lemma 1.11, without the aperiodicity assumption. -/
theorem tendsto_norming_mul_sizeGeProb {μ : PMF ℕ} {θ : ℝ} (hc : IsCritical μ)
    (hne : μ 1 ≠ 1) (hDA : ∃ b, StableDomain μ θ b) :
    Tendsto (fun n : ℕ => Attraction.norming (stepLaw μ) θ n *
      (bienaymeLaw μ.toMeasure).real (Attraction.sizeGeEvent n)) atTop
      (𝓝 (θ * Scalar.stableDensity θ 0)) := by
  obtain ⟨b, hb⟩ := hDA
  have := Attraction.isProbabilityMeasure_stepLaw μ
  have hstep := Attraction.stepLaw_lt_neg_one μ
  have hmean := Attraction.mean_stepLaw hc
  have hi := BGW.StableTrees.Attraction.Norming.locallimit_i (stepLaw μ) hstep
    (Attraction.integrable_stepLaw hc)
    ⟨b, by rw [hmean]; exact Attraction.stableDomain_isStableAttracted hb⟩
  have hm := (BGW.StableTrees.Attraction.Norming.locallimit_ii (stepLaw μ) hstep
    (Attraction.integrable_stepLaw hc)
    ⟨b, by rw [hmean]; exact Attraction.stableDomain_isStableAttracted hb⟩).1
  rw [hmean] at hi
  obtain ⟨a', hae, hdom⟩ := hi.exists_stableDomain hc hne hm
  have ht := treeTail_asymp hdom
  simp_rw [forestTail_one_eq_sizeGe hc hne] at ht
  exact ht.congr' (hae.mono fun n hn => by simp [hn])

/-- Lemma 1.11 in the paper's wording, `B_n := norming (stepLaw μ) θ n = n^{1/θ} h(n)`.
Both bridges
`BGW.StableTrees.Attraction.Norming.locallimit_i`/`BGW.StableTrees.Attraction.Norming.locallimit_ii`
are used to see `norming` as a `StableDomain` norming.
    -/
theorem lem_locallimit {μ : PMF ℕ} {θ : ℝ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hap : Attraction.Aperiodic μ) (hDA : ∃ b, StableDomain μ θ b) :
    Tendsto (fun n : ℕ => (n : ℝ) * Attraction.norming (stepLaw μ) θ n *
        (bienaymeLaw μ.toMeasure).real (sizeEvent n)) atTop (𝓝 (Scalar.stableDensity θ 0)) ∧
      Tendsto (fun n : ℕ => Attraction.norming (stepLaw μ) θ n *
        (bienaymeLaw μ.toMeasure).real (Attraction.sizeGeEvent n)) atTop
        (𝓝 (θ * Scalar.stableDensity θ 0)) := by
  obtain ⟨b, hb⟩ := hDA
  have := Attraction.isProbabilityMeasure_stepLaw μ
  have hstep := Attraction.stepLaw_lt_neg_one μ
  have hmean := Attraction.mean_stepLaw hc
  have hi := BGW.StableTrees.Attraction.Norming.locallimit_i (stepLaw μ) hstep
    (Attraction.integrable_stepLaw hc)
    ⟨b, by rw [hmean]; exact Attraction.stableDomain_isStableAttracted hb⟩
  have hm := (BGW.StableTrees.Attraction.Norming.locallimit_ii (stepLaw μ) hstep
    (Attraction.integrable_stepLaw hc)
    ⟨b, by rw [hmean]; exact Attraction.stableDomain_isStableAttracted hb⟩).1
  rw [hmean] at hi
  obtain ⟨a', hae, hdom⟩ := hi.exists_stableDomain hc hne hm
  refine ⟨(Attraction.sizeProb_asymp hdom hap).congr' (hae.mono fun n hn => by simp [hn]),
    (BGW.StableTrees.LeafConditioning.StableAnalysis.SizeTail.sizeTail_asymp hdom hap).congr'
      (hae.mono fun n hn => by simp [hn])⟩

end BGW.StableTrees.LeafConditioning.StableAnalysis
