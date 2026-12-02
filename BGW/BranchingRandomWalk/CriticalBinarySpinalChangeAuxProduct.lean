/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.ProductMeasure

/-!
# Private product-kernel measurability for critical binary spinal changes

A parameterized infinite product is shown measurable by evaluation on square cylinders.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace BGW.BranchingRandomWalk

private theorem measurable_binarySpinal_infinitePi {Ω ι α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] (μ : Ω → ι → Measure α)
    [∀ ω i, IsProbabilityMeasure (μ ω i)] (hμ : ∀ i, Measurable (fun ω => μ ω i)) :
    Measurable (fun ω => Measure.infinitePi (μ ω)) := by
  classical
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet) (by simp))
  intro S hS
  rcases hS with ⟨s, t, ht, rfl⟩
  have htm (i : ι) (hi : i ∈ s) : MeasurableSet (t i) := ht i (Set.mem_univ i)
  simp only [Measure.infinitePi_pi _ htm]
  exact Finset.measurable_prod s fun i hi =>
    (Measure.measurable_coe (htm i hi)).comp (hμ i)

private theorem measurable_binarySpinal_map_of_joint {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) [SFinite μ] (f : Ω → α →
      β)
    (hf : Measurable (fun p : Ω × α => f p.1 p.2)) :
    Measurable (fun ω => μ.map (f ω)) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have hpre : MeasurableSet {p : Ω × α | f p.1 p.2 ∈ s} := hs.preimage hf
  have hm := measurable_measure_prodMk_left (ν := μ)
    (s := {p : Ω × α | f p.1 p.2 ∈ s}) hpre
  convert hm using 1
  funext ω
  exact Measure.map_apply (hf.comp (measurable_const.prodMk measurable_id)) hs

private theorem measurable_binarySpinal_map_of_joint_kernel {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β]
    (μ : Ω → Measure α) [∀ ω, IsProbabilityMeasure (μ ω)] (hμ : Measurable μ)
    (f : Ω → α → β) (hf : Measurable (fun p : Ω × α => f p.1 p.2)) :
    Measurable (fun ω => (μ ω).map (f ω)) := by
  let κ : ProbabilityTheory.Kernel Ω α := ⟨μ, hμ⟩
  let _ : IsMarkovKernel κ := ⟨fun ω => inferInstance⟩
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have hi : Measurable (fun p : Ω × α =>
      s.indicator (fun _ => (1 : ℝ≥0∞)) (f p.1 p.2)) :=
    measurable_one.indicator (hs.preimage hf)
  have hm := Measurable.lintegral_kernel_prod_right (κ := κ)
    (f := fun ω a => s.indicator (fun _ => (1 : ℝ≥0∞)) (f ω a)) hi
  convert hm using 1
  funext ω
  have hfω : Measurable (f ω) := hf.comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply hfω hs]
  change _ = ∫⁻ a, s.indicator (fun _ => (1 : ℝ≥0∞)) (f ω a) ∂μ ω
  simpa using (lintegral_indicator_const_comp (μ := μ ω) hfω hs (1 : ℝ≥0∞)).symm

private theorem measurable_binarySpinal_withDensity {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] (μ : Measure α) [SFinite μ] (f : Ω → α → ℝ≥0∞)
    (hf : Measurable (fun p : Ω × α => f p.1 p.2)) :
    Measurable (fun ω => (μ.withDensity (f ω))) := by
  let κ : ProbabilityTheory.Kernel Ω α := ProbabilityTheory.Kernel.const Ω μ
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have hi : Measurable (fun p : Ω × α => s.indicator (f p.1) p.2) :=
    hf.indicator (hs.preimage measurable_snd)
  have hm := Measurable.lintegral_kernel_prod_right (κ := κ)
    (f := fun ω a => s.indicator (f ω) a) hi
  simp_rw [withDensity_apply _ hs]
  convert hm using 1
  funext ω
  exact (lintegral_indicator (f := f ω) hs).symm

end BGW.BranchingRandomWalk
