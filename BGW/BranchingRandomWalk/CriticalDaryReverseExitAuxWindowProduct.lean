/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalDaryReverseExitAuxWindowCore
public import BGW.BranchingRandomWalk.CriticalDaryField
import BGW.BranchingRandomWalk.CriticalDaryReverseExitAuxLaw

/-! Product-kernel measurability for retained windows. -/

@[expose] public section

noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology Classical
namespace BGW.BranchingRandomWalk.CriticalDaryReverseExitWindow
open BGW.LocallyFinite BGW.BranchingRandomWalk
open BGW.BranchingRandomWalk.CriticalDaryMarkedField
open BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAux

/-- The selected-increment sibling kernel at the critical `d`-ary law. -/
abbrev daryWindowMarkKernel (d : ℕ) (hd : 2 ≤ d) : Kernel ℝ (Reproduction × ℕ) :=
  selectedIncrementSiblingKernel (sharedShiftCriticalDaryLaw d hd)
    (sharedShiftCriticalTilt d) (criticalDaryLaw_isCriticalLaw d hd).intensity_eq

theorem daryWindowMarkKernel_markov (d : ℕ) (hd : 2 ≤ d) :
    IsMarkovKernel (daryWindowMarkKernel d hd) := by
  let _ : IsProbabilityMeasure (criticalDaryMarkedTiltedFieldLaw d hd 0) :=
    criticalDaryMarkedTiltedFieldLaw_probability d hd 0
  dsimp [daryWindowMarkKernel, selectedIncrementSiblingKernel]
  infer_instance

/-- The product of selected marks and independent fields, assembled into window data. -/
abbrev daryWindowProduct (d : ℕ) (hd : 2 ≤ d) (L : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) : Measure CriticalReverseWindowData :=
  ((Measure.infinitePi fun i : Fin K =>
      daryWindowMarkKernel d hd (criticalReverseWindowIncrement K z i)).prod
    (Measure.infinitePi fun _ : ℕ × ℕ => fieldLaw (sharedShiftCriticalDaryLaw d hd))).map
      (fun p => criticalReverseWindowAssemble L K z p.1 p.2)
private theorem measurable_measure_pi_param {α ι : Type} [MeasurableSpace α] [Fintype ι]
    {X : ι → Type} [∀ i, MeasurableSpace (X i)] (μ : α → ∀ i, Measure (X i))
    [∀ a i, IsProbabilityMeasure (μ a i)] (hμ : ∀ i, Measurable fun a => μ a i) :
    Measurable (fun a => Measure.pi (μ a)) := by
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_pi.symm
    isPiSystem_pi
  rintro s ⟨t, ht, rfl⟩
  have ht' : ∀ i, MeasurableSet (t i) := fun i => ht i (Set.mem_univ i)
  simp_rw [Measure.pi_pi]
  exact Finset.measurable_prod _ fun i _ => (Measure.measurable_coe (ht' i)).comp (hμ i)

theorem measurable_infinitePi_param {α ι : Type} [MeasurableSpace α]
    {X : ι → Type} [∀ i, MeasurableSpace (X i)] (μ : α → ∀ i, Measure (X i))
    [∀ a i, IsProbabilityMeasure (μ a i)] (hμ : ∀ i, Measurable fun a => μ a i) :
    Measurable (fun a => Measure.infinitePi (μ a)) := by
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
  intro s hs
  rw [measurableCylinders.eq_cylinder hs]
  simp_rw [Measure.infinitePi_cylinder _ (measurableCylinders.measurableSet hs)]
  exact Measure.measurable_measure.1
    (measurable_measure_pi_param (fun a (i : measurableCylinders.finset hs) => μ a i)
      (fun i => hμ i)) _ (measurableCylinders.measurableSet hs)

/-- Measurability of a retained-window product with arbitrary selected and original-field laws. -/
theorem measurable_windowProduct (R : Measure Reproduction) [IsProbabilityMeasure R]
    (L : ℝ) (K : ℕ) (μ : (ℝ × (Fin K → ℝ)) → Fin K → Measure (Reproduction × ℕ))
    [∀ z i, IsProbabilityMeasure (μ z i)] (hμ : ∀ i, Measurable fun z => μ z i) :
    Measurable (fun z : ℝ × (Fin K → ℝ) =>
      ((Measure.infinitePi (μ z)).prod
        (Measure.infinitePi fun _ : ℕ × ℕ => fieldLaw R)).map
          (fun p => criticalReverseWindowAssemble L K z p.1 p.2)) := by
  let Z := ℝ × (Fin K → ℝ)
  let P := (Fin K → Reproduction × ℕ) × ((ℕ × ℕ) → ReproductionField)
  let ν : Z → Measure P := fun z => (Measure.infinitePi (μ z)).prod
    (Measure.infinitePi fun _ : ℕ × ℕ => fieldLaw R)
  have hmarks : Measurable (fun z : Z => Measure.infinitePi (μ z)) := by
    apply measurable_infinitePi_param
    exact hμ
  have hprod : Measurable ν := by
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      generateFrom_prod.symm isPiSystem_prod
    rintro _ ⟨s, hs, t, ht, rfl⟩
    dsimp [ν]
    simp_rw [Measure.prod_prod]
    exact (Measure.measurable_measure.1 hmarks s hs).mul measurable_const
  let k : Kernel Z P := ⟨ν, hprod⟩
  let _ : IsMarkovKernel k := ⟨fun z => by dsimp [k, ν]; infer_instance⟩
  apply Measure.measurable_of_measurable_coe
  intro s hs
  change Measurable (fun z : Z => (ν z).map
    (fun p => criticalReverseWindowAssemble L K z p.1 p.2) s)
  have hmap (z : Z) : (ν z).map
      (fun p => criticalReverseWindowAssemble L K z p.1 p.2) s =
      ν z ((fun p => criticalReverseWindowAssemble L K z p.1 p.2) ⁻¹' s) :=
    Measure.map_apply (measurable_assemble_uncurry L K |>.comp
      (measurable_const.prodMk measurable_id)) hs
  simp_rw [hmap]
  change Measurable (fun z : Z => k z (Prod.mk z ⁻¹' {q : Z × P |
    criticalReverseWindowAssemble L K q.1 q.2.1 q.2.2 ∈ s}))
  exact Kernel.measurable_kernel_prodMk_left ((measurable_assemble_uncurry L K) hs)


theorem measurable_windowIntegral {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μ : Z → Measure W) (hμ : Measurable μ)
    (hprob : ∀ z, IsProbabilityMeasure (μ z)) (r : Z → W → ℝ)
    (hr : Measurable (Function.uncurry r)) :
    Measurable (fun z => ∫ w, r z w ∂μ z) := by
  let k : Kernel Z W := ⟨μ, hμ⟩
  let _ : IsMarkovKernel k := ⟨hprob⟩
  exact (StronglyMeasurable.integral_kernel_prod_right (κ := k)
    hr.stronglyMeasurable).measurable

private theorem windowProduct_probability (R : Measure Reproduction) [IsProbabilityMeasure R]
    (L : ℝ) (K : ℕ) (z : ℝ × (Fin K → ℝ)) (μ : Fin K → Measure (Reproduction × ℕ))
    [∀ i, IsProbabilityMeasure (μ i)] :
    IsProbabilityMeasure (((Measure.infinitePi μ).prod
      (Measure.infinitePi fun _ : ℕ × ℕ => fieldLaw R)).map
        (fun p => criticalReverseWindowAssemble L K z p.1 p.2)) :=
  (Measure.isProbabilityMeasure_map_iff
    ((measurable_assemble_uncurry L K).comp
      (measurable_const.prodMk measurable_id)).aemeasurable).2 inferInstance

theorem daryWindowProduct_probability (d : ℕ) (hd : 2 ≤ d) (L : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) : IsProbabilityMeasure (daryWindowProduct d hd L K z) := by
  let _ := daryWindowMarkKernel_markov d hd
  exact windowProduct_probability (sharedShiftCriticalDaryLaw d hd) L K z _

end BGW.BranchingRandomWalk.CriticalDaryReverseExitWindow
