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
# Leaf conditioning: EtaTransfer residue

Adapted from the formalization accompanying [Kortchemski2012],
`BGWLeaves/StableAnalysis/EtaTransfer.lean`.
Source formalization: Igor Kortchemski, Apache-2.0.
Private declarations shared with other BGW modules are reused through `import all`.
-/

@[expose] public section

open BGW.Analysis.RegularVariation BGW.Probability.RandomWalk
open BGW.StableTrees.Attraction
open BGW.StableTrees

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace BGW.StableTrees.LeafConditioning.StableAnalysis.EtaTransfer

open BGW.StableTrees.LeafConditioning.StableAnalysis


/-- The conditioning event `K ≥ 1` has real mass `1 - μ 0`. -/
theorem offspring_pos_real (μ : PMF ℕ) :
    (μ.toMeasure (Set.Ici 1)).toReal = 1 - (μ 0).toReal := by
  have hs : (Set.Ici 1 : Set ℕ) = ({0}ᶜ) := by
    ext k
    simp only [Set.mem_Ici, Set.mem_compl_iff, Set.mem_singleton_iff]
    omega
  rw [hs, prob_compl_eq_one_sub (measurableSet_singleton 0),
    PMF.toMeasure_apply_singleton μ 0 (measurableSet_singleton 0)]
  have hle : (μ 0 : ℝ≥0∞) ≤ 1 := by exact_mod_cast μ.coe_le_one 0
  rw [ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top]
  simp


/-- The conditioning event `K ≥ 1` has positive probability for a critical nondegenerate law. -/
theorem offspring_pos_ne_zero {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1) :
    μ.toMeasure (Set.Ici 1) ≠ 0 := by
  obtain ⟨j, hj, hjμ⟩ := hc.exists_two_le_ne_zero hne
  have hpos : 0 < μ.toMeasure {j} := by
    rw [PMF.toMeasure_apply_singleton μ j (measurableSet_singleton j)]
    exact_mod_cast (pos_iff_ne_zero.mpr hjμ)
  have hle : μ.toMeasure {j} ≤ μ.toMeasure (Set.Ici 1) :=
    measure_mono (by
      intro k hk
      simp only [Set.mem_singleton_iff] at hk
      subst k
      exact Set.mem_Ici.mpr (by omega))
  exact (ne_of_gt (lt_of_lt_of_le hpos hle))


/-- `q = 1 - μ 0 > 0` for a critical nondegenerate law. -/
theorem one_sub_apply_zero_pos {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1) :
    0 < 1 - (μ 0).toReal := by
  rw [← EtaTransfer.offspring_pos_real]
  exact ENNReal.toReal_pos (EtaTransfer.offspring_pos_ne_zero hc hne) (measure_ne_top _ _)


/-- `etaLaw μ` is a probability measure for a critical nondegenerate law. -/
theorem isProbabilityMeasure_etaLaw {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1) :
    IsProbabilityMeasure (Attraction.etaLaw μ) := by
  have : IsProbabilityMeasure (ProbabilityTheory.cond μ.toMeasure (Set.Ici 1)) :=
    cond_isProbabilityMeasure_of_finite (EtaTransfer.offspring_pos_ne_zero hc hne) (measure_ne_top _
        _)
  unfold Attraction.etaLaw
  infer_instance


/-- Mass of a set under `etaLaw`, in terms of the offspring law. -/
theorem etaLaw_apply (μ : PMF ℕ) (t : Set ℤ) :
    Attraction.etaLaw μ t = (μ.toMeasure (Set.Ici 1))⁻¹ *
      μ.toMeasure (Set.Ici 1 ∩ (fun k : ℕ => (k : ℤ) - 1) ⁻¹' t) := by
  rw [Attraction.etaLaw, Measure.map_apply (measurable_of_countable _) (MeasurableSet.of_discrete),
    ProbabilityTheory.cond_apply measurableSet_Ici]


/-- Mass of a set under `stepLaw`, in terms of the offspring law. -/
theorem stepLaw_apply (μ : PMF ℕ) (t : Set ℤ) :
    stepLaw μ t = μ.toMeasure ((fun k : ℕ => (k : ℤ) - 1) ⁻¹' t) := by
  rw [stepLaw, Measure.map_apply (measurable_of_countable _) (MeasurableSet.of_discrete)]


/-- (iii) `Y ≥ 0`: `etaLaw` gives no mass to negative integers. -/
theorem etaLaw_lt_zero (μ : PMF ℕ) : Attraction.etaLaw μ {z : ℤ | z < 0} = 0 := by
  rw [EtaTransfer.etaLaw_apply]
  have : Set.Ici 1 ∩ (fun k : ℕ => (k : ℤ) - 1) ⁻¹' {z : ℤ | z < 0} = (∅ : Set ℕ) := by
    ext k
    simp only [mem_inter_iff, mem_Ici, mem_preimage, mem_ofPred_eq, mem_empty_iff_false,
      iff_false, not_and, not_lt]
    intro h
    omega
  rw [this]
  simp


/-- (iii') `etaLaw` gives no mass below `-1` (a fortiori). -/
theorem etaLaw_lt_neg_one (μ : PMF ℕ) : Attraction.etaLaw μ {z : ℤ | z < -1} = 0 :=
  measure_mono_null (fun z hz => by simp only [mem_ofPred_eq] at hz ⊢; omega)
      (EtaTransfer.etaLaw_lt_zero μ)

end BGW.StableTrees.LeafConditioning.StableAnalysis.EtaTransfer
