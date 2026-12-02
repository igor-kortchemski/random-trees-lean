/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import Mathlib.Tactic.Linter.Header
import Mathlib.Tactic.Linter.DeprecatedSyntaxLinter
import Mathlib.Tactic.Linter.Style

public import BGW.Fragmentation.BrownianMarkedCutsAux

/-!
# The independent slab law under conditioning
-/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory MeasurableSpace

namespace BGW.Fragmentation.MarkedPoissonCuts

private theorem ae_condExpKernel_map_eq_of_indepFun
    {Ω β γ : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace β] [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
    (P : Measure Ω) [IsProbabilityMeasure P] {Z : Ω → β} {W : Ω → γ}
    (hZ : Measurable Z) (hW : Measurable W) (h : IndepFun Z W P) :
    ∀ᵐ ω ∂P,
      (condExpKernel (mΩ := mΩ) P (MeasurableSpace.comap Z inferInstance) ω).map W =
      P.map W := by
  classical
  have hcond := condDistrib_ae_eq_of_measure_eq_compProd (μ := P)
    hZ.aemeasurable hW.aemeasurable
    (κ := Kernel.const β (P.map W)) (by
      rw [Measure.compProd_const]
      exact h.map_prod_eq_prod_map_map hZ.aemeasurable hW.aemeasurable)
  have hc := ae_of_ae_map hZ.aemeasurable hcond
  let B (J : Finset ℕ) := ⋂ j ∈ J, natGeneratingSequence γ j
  have hm (J : Finset ℕ) : MeasurableSet (B J) :=
    J.measurableSet_biInter fun j _ => measurableSet_natGeneratingSequence j
  have hB (J : Finset ℕ) := condDistrib_apply_ae_eq_condExpKernel_map
    (μ := P) hW hZ (hm J)
  filter_upwards [hc, ae_all_iff.mpr hB] with ω hω hEval
  have hgen : (inferInstance : MeasurableSpace γ) = generateFrom (range B) := by
    apply le_antisymm
    · rw [← generateFrom_natGeneratingSequence γ]
      apply generateFrom_mono
      rintro s ⟨j, rfl⟩
      exact ⟨{j}, by simp [B]⟩
    · rw [generateFrom_le_iff]
      rintro _ ⟨J, rfl⟩
      exact hm J
  have hpi : IsPiSystem (range B) := by
    rintro _ ⟨I, rfl⟩ _ ⟨J, rfl⟩ _
    refine ⟨I ∪ J, ?_⟩
    ext x
    simp only [B, mem_iInter, mem_inter_iff, Finset.mem_union]
    aesop
  apply ext_of_generate_finite _ hgen hpi
  · rintro _ ⟨J, rfl⟩
    have hJ := hEval J
    change condDistrib W Z P (Z ω) (B J) =
      ((condExpKernel (mΩ := mΩ) P (MeasurableSpace.comap Z inferInstance)).map W ω) (B J) at hJ
    rw [hω, Kernel.const_apply, Kernel.map_apply _ hW] at hJ
    exact hJ.symm
  · simp

/-- Independence preserves the law of the whole slab array under conditioning. -/
theorem ae_condExpKernel_map_slabs {Ω β : Type*}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace β]
    (P : Measure Ω) [IsProbabilityMeasure P] {Z : Ω → β}
    {points : Ω → RainSlab → FiniteSlab}
    (hZ : Measurable Z) (hp : Measurable points) (h : IndepFun Z points P) :
    ∀ᵐ ω ∂P,
      (condExpKernel (mΩ := mΩ) P (MeasurableSpace.comap Z inferInstance) ω).map points =
      P.map points := by
  let F (c : RainSlab → FiniteSlab) (q : RainSlab) := padSlab (c q)
  let G (c : RainSlab → PaddedSlab) (q : RainSlab) := truncateSlab (c q)
  have hF : Measurable F := measurable_pi_iff.mpr fun q =>
    measurable_padSlab.comp (measurable_pi_apply q)
  have hG : Measurable G := measurable_pi_iff.mpr fun q =>
    measurable_truncateSlab.comp (measurable_pi_apply q)
  have hGF : G ∘ (F ∘ points) = points := by
    funext ω q
    exact truncateSlab_padSlab (points ω q)
  filter_upwards [ae_condExpKernel_map_eq_of_indepFun P hZ (hF.comp hp)
    (h.comp measurable_id hF)] with ω hω
  have he := congrArg (Measure.map G) hω
  simpa only [Measure.map_map hG (hF.comp hp), hGF] using he

end BGW.Fragmentation.MarkedPoissonCuts
