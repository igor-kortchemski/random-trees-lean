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
# Leaf conditioning: EtaLaw residue

Adapted from the formalization accompanying [Kortchemski2012],
`BGWLeaves/StableAnalysis/EtaLaw.lean`.
Source formalization: Igor Kortchemski, Apache-2.0.
Private declarations shared with other BGW modules are reused through `import all`.
-/

@[expose] public section

open BGW.Analysis.RegularVariation BGW.Probability.RandomWalk
open BGW.StableTrees.Attraction
open BGW.Probability
open BGW.StableTrees

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace BGW.StableTrees.LeafConditioning.StableAnalysis.EtaLaw

open BGW.StableTrees.LeafConditioning.StableAnalysis


private lemma eta_event_mass (μ : PMF ℕ) :
    μ.toMeasure (Set.Ici 1) = 1 - (μ 0 : ℝ≥0∞) := by
  have hs : (Set.Ici 1 : Set ℕ) = ({0}ᶜ) := by
    ext k
    simp only [Set.mem_Ici, Set.mem_compl_iff, Set.mem_singleton_iff]
    omega
  rw [hs, prob_compl_eq_one_sub (measurableSet_singleton 0),
    PMF.toMeasure_apply_singleton μ 0 (measurableSet_singleton 0)]


private lemma eta_event_ne_zero {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1) :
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


private lemma eta_event_real (μ : PMF ℕ) :
    (μ.toMeasure (Set.Ici 1)).toReal = 1 - (μ 0).toReal := by
  rw [EtaLaw.eta_event_mass]
  have hle : (μ 0 : ℝ≥0∞) ≤ 1 := by
    exact_mod_cast μ.coe_le_one 0
  rw [ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top]
  simp


private lemma eta_scale (μ : PMF ℕ) :
    ((μ.toMeasure (Set.Ici 1))⁻¹).toReal = (1 - (μ 0).toReal)⁻¹ := by
  rw [ENNReal.toReal_inv, EtaLaw.eta_event_real]


private lemma eta_integral (μ : PMF ℕ) (f : ℤ → ℝ) :
    ∫ z, f z ∂Attraction.etaLaw μ =
      ((μ.toMeasure (Set.Ici 1))⁻¹).toReal *
        ∫ k in Set.Ici 1, f ((k : ℤ) - 1) ∂μ.toMeasure := by
  rw [Attraction.etaLaw, integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul]


private lemma eta_integrable_sq {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (h : Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepLaw μ)) :
    Integrable (fun z : ℤ => (z : ℝ) ^ 2) (Attraction.etaLaw μ) := by
  have hμ : Integrable ((fun z : ℤ => (z : ℝ) ^ 2) ∘
      (fun k : ℕ => (k : ℤ) - 1)) μ.toMeasure := by
    have hm := (integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
      (measurable_of_countable _).aemeasurable).mp (by simpa only [stepLaw] using h)
    exact hm
  have hrestrict' : Integrable ((fun z : ℤ => (z : ℝ) ^ 2) ∘
      (fun k : ℕ => (k : ℤ) - 1)) (μ.toMeasure.restrict (Set.Ici 1)) := hμ.mono_measure
        Measure.restrict_le_self
  have hc0 : (μ.toMeasure (Set.Ici 1))⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)
  have hctop : (μ.toMeasure (Set.Ici 1))⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (EtaLaw.eta_event_ne_zero hc hne)
  rw [Attraction.etaLaw, integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
    (measurable_of_countable _).aemeasurable]
  rw [ProbabilityTheory.cond]
  exact (integrable_smul_measure hc0 hctop).2 hrestrict'


private lemma eta_event_first_moment {μ : PMF ℕ} (hc : IsCritical μ) :
    ∫ k in Set.Ici 1, (((k : ℤ) - 1 : ℝ)) ∂μ.toMeasure = (μ 0).toReal := by
  let f : ℕ → ℝ := fun k => ((k : ℤ) - 1 : ℝ)
  have hf : Integrable f μ.toMeasure := by
    have hf' : Integrable (fun k : ℕ => (k : ℝ) - 1) μ.toMeasure :=
      (Attraction.integrable_offspring hc).sub (integrable_const 1)
    simpa only [f, Int.cast_sub, Int.cast_natCast, Int.cast_one] using hf'
  have htotal : ∫ k, f k ∂μ.toMeasure = 0 := by
    calc
      ∫ k, f k ∂μ.toMeasure = ∫ k, (k : ℝ) - 1 ∂μ.toMeasure := by
        congr 1
      _ = 0 := by
        rw [integral_sub (Attraction.integrable_offspring hc) (integrable_const 1),
          Scalar.offspring_integral_eq_one hc]
        simp
  have hzero : ∫ k in ({0} : Set ℕ), f k ∂μ.toMeasure = -(μ 0).toReal := by
    rw [integral_singleton]
    simp [f, measureReal_def, PMF.toMeasure_apply_singleton μ 0 (measurableSet_singleton 0)]
  have hcomp : (Set.Ici 1 : Set ℕ)ᶜ = ({0} : Set ℕ) := by
    ext k
    simp only [Set.mem_compl_iff, Set.mem_Ici, Set.mem_singleton_iff]
    omega
  have hsplit := integral_add_compl (μ := μ.toMeasure) (s := Set.Ici 1)
    measurableSet_Ici hf
  rw [hcomp, htotal, hzero] at hsplit
  have hres : ∫ k in Set.Ici 1, f k ∂μ.toMeasure = (μ 0).toReal := by linarith
  simpa [f] using hres


/-- `E[Y] = μ₀/(1-μ₀)` for `Y = K - 1` conditioned on `K ≥ 1`. -/
theorem mean_etaLaw {μ : PMF ℕ} (hc : IsCritical μ) (_hne : μ 1 ≠ 1) :
    RandomWalk.mean (Attraction.etaLaw μ) = (μ 0).toReal / (1 - (μ 0).toReal) := by
  rw [RandomWalk.mean, EtaLaw.eta_integral]
  rw [EtaLaw.eta_scale μ]
  simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one]
  have hfirst := EtaLaw.eta_event_first_moment hc
  have hfirst' : ∫ k in Set.Ici 1, ((k : ℝ) - 1) ∂μ.toMeasure = (μ 0).toReal := by
    simpa only [Int.cast_sub, Int.cast_natCast, Int.cast_one] using hfirst
  rw [hfirst']
  ring


/-- Finite second moment of `μ` gives a finite second moment for its conditioned excess law. -/
theorem integrable_sq_etaLaw {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (h : Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepLaw μ)) :
    Integrable (fun z : ℤ => (z : ℝ) ^ 2) (Attraction.etaLaw μ) :=
  EtaLaw.eta_integrable_sq hc hne h

end BGW.StableTrees.LeafConditioning.StableAnalysis.EtaLaw

end
