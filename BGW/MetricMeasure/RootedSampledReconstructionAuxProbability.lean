/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.Probability.Independence.InfinitePi
import all BGW.MetricMeasure.SampledReconstructionAuxProbability

/-!
# Probability input for rooted sampled reconstruction

The strong law and almost-sure density for the explicit finite Dirac prefixes.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal Topology

universe u

namespace BGW.MetricMeasure

namespace RootedSampledReconstructionAuxProbability

/-- Almost surely the normalized finite Dirac sums of an iid sequence from a compact
full-support law are probability measures converging weakly to that law, and the samples
are dense. The sequence at index `n` uses positions `0,…,n`. -/
theorem ae_exists_diracPrefix_tendsto_and_denseRange {X : Type u} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : ProbabilityMeasure X) [μ.toMeasure.IsOpenPosMeasure] :
    ∀ᵐ v ∂(Measure.infinitePi fun _ : ℕ ↦ (μ : Measure X)),
      ∃ η : ℕ → ProbabilityMeasure X,
        (∀ n, (η n : Measure X) =
          ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ i : Fin (n + 1), Measure.dirac (v i.1)) ∧
        Tendsto η atTop (𝓝 μ) ∧ DenseRange v := by
  filter_upwards [SampledReconstruction.empirical_converges_ae μ] with v hv
  refine ⟨fun n ↦ SampledReconstruction.empiricalLaw n
    (fun i : Fin (n + 1) ↦ v i), fun n ↦ ?_, hv.1, hv.2⟩
  classical
  ext s hs
  rw [show (SampledReconstruction.empiricalLaw n
      (fun i : Fin (n + 1) ↦ v i) : Measure X) =
      (ProbabilityTheory.uniformOn Set.univ).map
        (fun i : Fin (n + 1) ↦ v i) from rfl]
  rw [Measure.map_apply (by fun_prop) hs]
  simp only [Measure.smul_apply, Measure.finsetSum_apply, Measure.dirac_apply' _ hs,
    smul_eq_mul]
  rw [ProbabilityTheory.uniformOn_univ]
  rw [Measure.count_apply_finite _ (Set.toFinite _)]
  simp only [Set.indicator_apply, Pi.one_apply]
  rw [Finset.sum_boole, ENNReal.div_eq_inv_mul]
  have hcard :
      (Set.toFinite ((fun i : Fin (n + 1) ↦ v i.1) ⁻¹' s)).toFinset.card =
        (Finset.univ.filter fun i : Fin (n + 1) ↦ v i.1 ∈ s).card := by
    congr 1
    ext i
    simp
  rw [hcard]
  simp


end RootedSampledReconstructionAuxProbability

end BGW.MetricMeasure
