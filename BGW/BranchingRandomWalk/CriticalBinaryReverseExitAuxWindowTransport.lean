/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # Transport of a joint law on an event determined by its first coordinate -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace BGW.BranchingRandomWalk.CriticalBinaryReverseExitWindow

private theorem lintegral_restrict_joint
    {M D A : Type*} [MeasurableSpace M] [MeasurableSpace D] [MeasurableSpace A]
    {μ : Measure M} {d : M → D} {a : M → A} {S : Set M} {T : Set D}
    {ρ : D → Measure (D × A)}
    (hd : Measurable d) (ha : Measurable a) (hρ : Measurable ρ)
    (hT : MeasurableSet T) (hS : S =ᵐ[μ] d ⁻¹' T)
    (hjoint : μ.map (fun m => (d m, a m)) = (μ.map d).bind ρ)
    (hρT : ∀ t, ∀ᵐ p ∂ρ t, (p.1 ∈ T ↔ t ∈ T))
    {F : D × A → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ m in S, F (d m, a m) ∂μ) =
      ∫⁻ t, ∫⁻ p, F p ∂ρ t ∂(μ.restrict S).map d := by
  rw [Measure.restrict_congr_set hS, ← Measure.restrict_map hd hT]
  let J : M → D × A := fun m => (d m, a m)
  have hJ : Measurable J := hd.prodMk ha
  let U : Set (D × A) := Prod.fst ⁻¹' T
  have hU : MeasurableSet U := hT.preimage measurable_fst
  have hJU : J ⁻¹' U = d ⁻¹' T := rfl
  change (∫⁻ m in d ⁻¹' T, F (J m) ∂μ) = _
  rw [← hJU, ← lintegral_map hF hJ, ← Measure.restrict_map hJ hU,
    show μ.map J = _ from hjoint,
    ← lintegral_indicator hU, Measure.lintegral_bind hρ.aemeasurable
      (hF.indicator hU).aemeasurable, ← lintegral_indicator hT]
  apply lintegral_congr
  intro t
  by_cases ht : t ∈ T
  · rw [Set.indicator_of_mem ht]
    apply lintegral_congr_ae
    filter_upwards [hρT t] with p hp
    exact Set.indicator_of_mem (show p ∈ U from hp.mpr ht) F
  · rw [Set.indicator_of_notMem ht, ← lintegral_zero (μ := ρ t)]
    apply lintegral_congr_ae
    filter_upwards [hρT t] with p hp
    exact Set.indicator_of_notMem (show p ∉ U from mt hp.mp ht) F

private theorem lintegral_restrict_pair
    {M D A : Type*} [MeasurableSpace M] [MeasurableSpace D] [MeasurableSpace A]
    {μ : Measure M} {d : M → D} {a : M → A} {S : Set M} {T : Set D}
    {ν : D → Measure A} [∀ t, IsProbabilityMeasure (ν t)]
    (hd : Measurable d) (ha : Measurable a) (hν : Measurable ν)
    (hT : MeasurableSet T) (hS : S =ᵐ[μ] d ⁻¹' T)
    (hjoint : μ.map (fun m => (d m, a m)) =
      (μ.map d).bind (fun t => (ν t).map (Prod.mk t)))
    {F : D × A → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ m in S, F (d m, a m) ∂μ) =
      ∫⁻ t, ∫⁻ b, F (t, b) ∂ν t ∂(μ.restrict S).map d := by
  let κ : Kernel D A := ⟨ν, hν⟩
  let _ : IsMarkovKernel κ := ⟨fun t => inferInstanceAs (IsProbabilityMeasure (ν t))⟩
  have hρ : Measurable (fun t => (ν t).map (Prod.mk t)) := by
    apply Measure.measurable_of_measurable_coe
    intro B hB
    simp_rw [Measure.map_apply measurable_prodMk_left hB]
    exact Kernel.measurable_kernel_prodMk_left (κ := κ) hB
  have hρT (t : D) :
      ∀ᵐ p ∂(ν t).map (Prod.mk t), (p.1 ∈ T ↔ t ∈ T) := by
    by_cases ht : t ∈ T
    · simp only [ht, iff_true]
      exact (ae_map_iff measurable_prodMk_left.aemeasurable (hT.preimage measurable_fst)).mpr
        (Filter.Eventually.of_forall fun _ => ht)
    · simp only [ht, iff_false]
      exact (ae_map_iff measurable_prodMk_left.aemeasurable
        (hT.preimage measurable_fst).compl).mpr (Filter.Eventually.of_forall fun _ => ht)
  rw [lintegral_restrict_joint hd ha hρ hT hS hjoint hρT hF]
  exact lintegral_congr fun t => lintegral_map hF measurable_prodMk_left

end BGW.BranchingRandomWalk.CriticalBinaryReverseExitWindow
