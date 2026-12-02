/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxInner
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxWindowMeasurability
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxWindowInterface

/-! # The common reverse-spine extension
The selected-increment mark kernels are attached independently given the limiting path.
The sibling fields are independent of the path and marks.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk.CriticalDaryInverseSpineRealization

private abbrev ReverseSpinePath := ℝ × (ℕ → ℝ)

private abbrev ReverseSpineFieldData :=
  (ℕ → Reproduction × ℕ) × ((ℕ × ℕ) → ReproductionField)

private abbrev ReverseSpineData := ReverseSpinePath × ReverseSpineFieldData

private theorem measurable_measure_pi_family (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {α ι : Type}
  [MeasurableSpace
  α] [Fintype ι]
    {X : ι → Type} [∀ i, MeasurableSpace (X i)] (μ : α → ∀ i, Measure (X i))
    [∀ a i, IsProbabilityMeasure (μ a i)] (hμ : ∀ i, Measurable fun a => μ a i) :
    Measurable (fun a => Measure.pi (μ a)) := by
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_pi.symm
    isPiSystem_pi
  rintro s ⟨t, ht, rfl⟩
  have ht' : ∀ i, MeasurableSet (t i) := fun i => ht i (Set.mem_univ i)
  simp_rw [Measure.pi_pi]
  exact Finset.measurable_prod _ fun i _ => (Measure.measurable_coe (ht' i)).comp (hμ i)

private theorem measurable_infinitePi_family (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {α ι : Type}
  [MeasurableSpace
  α]
    {X : ι → Type} [∀ i, MeasurableSpace (X i)] (μ : α → ∀ i, Measure (X i))
    [∀ a i, IsProbabilityMeasure (μ a i)] (hμ : ∀ i, Measurable fun a => μ a i) :
    Measurable (fun a => Measure.infinitePi (μ a)) := by
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
  intro s hs
  rw [measurableCylinders.eq_cylinder hs]
  simp_rw [Measure.infinitePi_cylinder _ (measurableCylinders.measurableSet hs)]
  exact Measure.measurable_measure.1
    (measurable_measure_pi_family _d₀ _hd₀ (fun a (i : measurableCylinders.finset hs) => μ a i)
      (fun i => hμ i)) _ (measurableCylinders.measurableSet hs)

private def reverseSpineIncrement (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (S : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i = 0 then S 1 else S (i + 1) - S i

private theorem measurable_reverseSpineIncrement (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (i : ℕ) :
    Measurable (fun S => reverseSpineIncrement _d₀ _hd₀ S i) := by
  unfold reverseSpineIncrement
  split_ifs
  · fun_prop
  · fun_prop

private theorem reverseSpineIncrement_eq_window (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (K : ℕ) (p :
  ReverseSpinePath) (i : Fin K) :
    reverseSpineIncrement _d₀ _hd₀ p.2 i =
      criticalReverseWindowIncrement K (reverseExitLimitObservation K p) i := by
  unfold reverseSpineIncrement
  simp only [criticalReverseWindowIncrement_def]
  split_ifs with hi
  · simp [reverseExitLimitObservation_eq_height, hi]
  · have h : i.val - 1 + 1 = i.val := by omega
    simp only [reverseExitLimitObservation_eq_height, h]

local instance extensionSelectedSiblingKernelMarkov (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) : IsMarkovKernel
  (selectedIncrementSiblingKernel
      (sharedShiftCriticalDaryLaw _d₀ _hd₀) (sharedShiftCriticalTilt _d₀)
      (criticalDaryLaw_isCriticalLaw _d₀ _hd₀).intensity_eq) := by
  let _ := criticalDaryMarkedTiltedFieldLaw_probability _d₀ _hd₀ 0
  dsimp [selectedIncrementSiblingKernel]
  infer_instance

private def reverseSpineFieldLaw (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (p : ReverseSpinePath) : Measure
  ReverseSpineFieldData :=
  (Measure.infinitePi fun i : ℕ =>
    selectedIncrementSiblingKernel (sharedShiftCriticalDaryLaw _d₀ _hd₀)
        (sharedShiftCriticalTilt _d₀) (criticalDaryLaw_isCriticalLaw _d₀ _hd₀).intensity_eq
          (reverseSpineIncrement _d₀ _hd₀ p.2 i)).prod
    (Measure.infinitePi fun _ : ℕ × ℕ => fieldLaw (sharedShiftCriticalDaryLaw _d₀ _hd₀))

local instance extensionReverseSpineFieldLawProbability (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (p : ReverseSpinePath) :
  IsProbabilityMeasure
  (reverseSpineFieldLaw _d₀ _hd₀ p) := by
  unfold reverseSpineFieldLaw
  infer_instance

private theorem measurable_reverseSpineFieldLaw (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) : Measurable
  (reverseSpineFieldLaw _d₀ _hd₀) := by
  have hmarks : Measurable (fun p : ReverseSpinePath => Measure.infinitePi fun i : ℕ =>
      selectedIncrementSiblingKernel (sharedShiftCriticalDaryLaw _d₀ _hd₀)
        (sharedShiftCriticalTilt _d₀) (criticalDaryLaw_isCriticalLaw _d₀ _hd₀).intensity_eq
          (reverseSpineIncrement _d₀ _hd₀ p.2 i)) := by
    apply measurable_infinitePi_family _d₀ _hd₀
    intro i
    exact (selectedIncrementSiblingKernel (sharedShiftCriticalDaryLaw _d₀ _hd₀)
        (sharedShiftCriticalTilt _d₀) (criticalDaryLaw_isCriticalLaw _d₀
          _hd₀).intensity_eq).measurable.comp
      ((measurable_reverseSpineIncrement _d₀ _hd₀ i).comp measurable_snd)
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_prod.symm isPiSystem_prod
  rintro _ ⟨s, hs, t, ht, rfl⟩
  simp only [reverseSpineFieldLaw, Measure.prod_prod]
  exact (Measure.measurable_measure.1 hmarks s hs).mul measurable_const

private def reverseSpineFieldKernel (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) : Kernel ReverseSpinePath
  ReverseSpineFieldData :=
  ⟨reverseSpineFieldLaw _d₀ _hd₀, measurable_reverseSpineFieldLaw _d₀ _hd₀⟩

local instance reverseSpineFieldKernel_markov (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) : IsMarkovKernel
  (reverseSpineFieldKernel _d₀ _hd₀) :=
  ⟨fun p => by change IsProbabilityMeasure (reverseSpineFieldLaw _d₀ _hd₀ p); infer_instance⟩

private def reverseSpineExtension (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (Λ : Measure ReverseSpinePath) :
  Measure
  ReverseSpineData :=
  Λ ⊗ₘ reverseSpineFieldKernel _d₀ _hd₀

local instance reverseSpineExtension_probability (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (Λ : Measure
  ReverseSpinePath)
    [IsProbabilityMeasure Λ] :
    IsProbabilityMeasure (reverseSpineExtension _d₀ _hd₀ Λ) := by
  unfold reverseSpineExtension
  infer_instance

/-- Check for the extension: its first projection recovers the reverse path law. -/
private theorem reverseSpineExtension_map_fst (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (Λ : Measure
  ReverseSpinePath)
    [IsProbabilityMeasure Λ] :
    (reverseSpineExtension _d₀ _hd₀ Λ).map Prod.fst = Λ := by
  exact Measure.fst_compProd Λ (reverseSpineFieldKernel _d₀ _hd₀)

private theorem reverseSpine_prefix_mark_law (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (p : ReverseSpinePath) (K :
  ℕ)
  :
    (Measure.infinitePi fun i : ℕ =>
      selectedIncrementSiblingKernel (sharedShiftCriticalDaryLaw _d₀ _hd₀)
        (sharedShiftCriticalTilt _d₀) (criticalDaryLaw_isCriticalLaw _d₀ _hd₀).intensity_eq
          (reverseSpineIncrement _d₀ _hd₀ p.2 i)).map
        (fun a (i : Fin K) => a i) =
      Measure.infinitePi fun i : Fin K =>
        selectedIncrementSiblingKernel (sharedShiftCriticalDaryLaw _d₀ _hd₀)
        (sharedShiftCriticalTilt _d₀) (criticalDaryLaw_isCriticalLaw _d₀ _hd₀).intensity_eq
          (criticalReverseWindowIncrement K (reverseExitLimitObservation K p) i) := by
  let J : Set ℕ := Set.Iio K
  let e : Fin K ≃ J :=
    ⟨fun i => ⟨i.val, i.isLt⟩, fun i => ⟨i.val, i.property⟩, fun _ => rfl, fun _ => rfl⟩
  let μ (i : ℕ) := selectedIncrementSiblingKernel (sharedShiftCriticalDaryLaw _d₀ _hd₀)
        (sharedShiftCriticalTilt _d₀) (criticalDaryLaw_isCriticalLaw _d₀ _hd₀).intensity_eq
          (reverseSpineIncrement _d₀ _hd₀ p.2 i)
  have hm : Measurable (fun a : ℕ → Reproduction × ℕ => J.domRestrict a) := by fun_prop
  have he : Measurable (MeasurableEquiv.piCongrLeft (fun _ : Fin K => Reproduction × ℕ)
      e.symm) := by fun_prop
  have hcomp : (fun a : ℕ → Reproduction × ℕ => fun i : Fin K => a i.val) =
      (MeasurableEquiv.piCongrLeft (fun _ : Fin K => Reproduction × ℕ) e.symm) ∘
        J.domRestrict := rfl
  change (Measure.infinitePi μ).map _ = _
  rw [hcomp, ← Measure.map_map he hm, Measure.infinitePi_map_restrict']
  have hmap := Measure.infinitePi_map_piCongrLeft (fun i : Fin K => μ i.val) e.symm
  rw [show (fun i : J => μ i.val) = (fun i : J => μ ((e.symm i).val)) by rfl, hmap]
  congr 1
  funext i
  exact congrArg _ (reverseSpineIncrement_eq_window _d₀ _hd₀ K p i)


private def reverseSpinePrefixIndex (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (K k : ℕ) : ℕ :=
  if k < K then K - (k + 1) else k

private theorem reverseSpinePrefixIndex_involutive (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (K : ℕ) :
    Function.Involutive (reverseSpinePrefixIndex _d₀ _hd₀ K) := by
  intro k
  by_cases hk : k < K
  · have h : K - (k + 1) < K := by omega
    simp only [reverseSpinePrefixIndex, ite_eq_left hk, ite_eq_left h]
    omega
  · simp [reverseSpinePrefixIndex, hk]

private def reverseSpinePrefixFields (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (K : ℕ) (fields : (ℕ × ℕ) →
  ReproductionField) :
    (ℕ × ℕ) → ReproductionField :=
  fun kj => fields (reverseSpinePrefixIndex _d₀ _hd₀ K kj.1, kj.2)

private theorem measurable_reverseSpinePrefixFields (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (K : ℕ) :
    Measurable (reverseSpinePrefixFields _d₀ _hd₀ K) :=
  Measurable.of_eval fun kj => measurable_pi_apply (reverseSpinePrefixIndex _d₀ _hd₀ K kj.1, kj.2)

private theorem reverseSpine_prefix_field_law (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (K : ℕ) :
    (Measure.infinitePi fun _ : ℕ × ℕ => fieldLaw (sharedShiftCriticalDaryLaw _d₀ _hd₀)).map
      (reverseSpinePrefixFields _d₀ _hd₀ K) =
      Measure.infinitePi fun _ : ℕ × ℕ => fieldLaw (sharedShiftCriticalDaryLaw _d₀ _hd₀) := by
  let e : ℕ ≃ ℕ := (reverseSpinePrefixIndex_involutive _d₀ _hd₀ K).toPerm _
  let ep := e.prodCongr (Equiv.refl ℕ)
  have h : reverseSpinePrefixFields _d₀ _hd₀ K =
      MeasurableEquiv.piCongrLeft (fun _ => ReproductionField) ep := by
    funext fields kj
    have hkj := MeasurableEquiv.piCongrLeft_apply_apply ep
      (β := fun _ => ReproductionField) fields (ep.symm kj)
    rw [Equiv.apply_symm_apply] at hkj
    exact hkj.symm
  rw [h]
  exact Measure.infinitePi_map_piCongrLeft
    (fun _ : ℕ × ℕ => fieldLaw (sharedShiftCriticalDaryLaw _d₀ _hd₀)) ep

private def reverseSpineAssemblePrefix (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (p : ReverseSpinePath) (K : ℕ)
    (a : ReverseSpineFieldData) : CriticalReverseWindowData :=
  criticalReverseWindowAssemble 1 K (reverseExitLimitObservation K p)
    (fun i => a.1 i) (reverseSpinePrefixFields _d₀ _hd₀ K a.2)

private theorem reverseSpine_assemble_prefix_law (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (p : ReverseSpinePath)
  (K
  : ℕ) :
    (reverseSpineFieldLaw _d₀ _hd₀ p).map (reverseSpineAssemblePrefix _d₀ _hd₀ p K) =
      criticalDaryReverseWindowSiblingMarkMeasure _d₀ _hd₀ 1 K (reverseExitLimitObservation K p) :=
        by
  let z := reverseExitLimitObservation K p
  let F : ReverseSpineFieldData →
      (Fin K → Reproduction × ℕ) × ((ℕ × ℕ) → ReproductionField) :=
    Prod.map (fun a i => a i.val) (reverseSpinePrefixFields _d₀ _hd₀ K)
  let A : (Fin K → Reproduction × ℕ) × ((ℕ × ℕ) → ReproductionField) →
      CriticalReverseWindowData :=
    fun a => criticalReverseWindowAssemble 1 K z a.1 a.2
  have hF₁ : Measurable (fun a : ℕ → Reproduction × ℕ => fun i : Fin K => a i.val) :=
    Measurable.of_eval fun i => measurable_pi_apply i.val
  have hF : Measurable F := hF₁.prodMap (measurable_reverseSpinePrefixFields _d₀ _hd₀ K)
  have hA : Measurable A := measurable_criticalReverseWindowAssemble _d₀ _hd₀ 1 K z
  rw [criticalDaryReverseWindowSiblingMarkMeasure_def _d₀ _hd₀]
  rw [show reverseSpineAssemblePrefix _d₀ _hd₀ p K = A ∘ F by rfl, ← Measure.map_map hA hF]
  congr 1
  unfold reverseSpineFieldLaw
  simp only [F, ← Measure.map_prod_map _ _ hF₁ (measurable_reverseSpinePrefixFields _d₀ _hd₀ K),
    reverseSpine_prefix_mark_law _d₀ _hd₀, reverseSpine_prefix_field_law _d₀ _hd₀]

private theorem measurable_reverseSpineObservation (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (K : ℕ) :
    Measurable (reverseExitLimitObservation K) := by
  exact measurable_reverseExitLimitObservation K

private theorem measurable_reverseSpineAssemblePrefix (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (K : ℕ) :
    Measurable (fun q : ReverseSpineData => reverseSpineAssemblePrefix _d₀ _hd₀ q.1 K q.2) := by
  have hm : Measurable (fun q : ReverseSpineData => fun i : Fin K => q.2.1 i.val) := by
    apply Measurable.of_eval
    intro i
    fun_prop
  have hf : Measurable (fun q : ReverseSpineData => reverseSpinePrefixFields _d₀ _hd₀ K q.2.2) :=
    (measurable_reverseSpinePrefixFields _d₀ _hd₀ K).comp (measurable_snd.comp measurable_snd)
  exact (measurable_criticalReverseWindowAssemble_uncurry _d₀ _hd₀ 1 K).comp
    (((measurable_reverseSpineObservation _d₀ _hd₀ K).comp measurable_fst).prodMk (hm.prodMk hf))

private theorem integral_reverseSpine_prefix (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (Λ : Measure
  ReverseSpinePath)
    [IsProbabilityMeasure Λ] (K : ℕ)
    (g : (ℝ × (Fin K → ℝ)) × CriticalReverseWindowData → ℝ)
    (hg : Measurable g) (C : ℝ) (hC : ∀ q, ‖g q‖ ≤ C) :
    (∫ q, g (reverseExitLimitObservation K q.1, reverseSpineAssemblePrefix _d₀ _hd₀ q.1 K q.2)
      ∂reverseSpineExtension _d₀ _hd₀ Λ) =
    ∫ p, ∫ w, g (reverseExitLimitObservation K p, w)
      ∂criticalDaryReverseWindowSiblingMarkMeasure _d₀ _hd₀ 1 K (reverseExitLimitObservation K p) ∂Λ
        := by
  have hm := hg.comp (((measurable_reverseSpineObservation _d₀ _hd₀ K).comp measurable_fst).prodMk
    (measurable_reverseSpineAssemblePrefix _d₀ _hd₀ K))
  have hi : Integrable (fun q : ReverseSpineData =>
      g (reverseExitLimitObservation K q.1, reverseSpineAssemblePrefix _d₀ _hd₀ q.1 K q.2))
      (Λ ⊗ₘ reverseSpineFieldKernel _d₀ _hd₀) :=
    Integrable.of_bound hm.aestronglyMeasurable C
    (Eventually.of_forall fun q => hC _)
  rw [reverseSpineExtension, Measure.integral_compProd hi]
  apply integral_congr_ae
  filter_upwards with p
  change (∫ b, g (reverseExitLimitObservation K p, reverseSpineAssemblePrefix _d₀ _hd₀ p K b)
    ∂reverseSpineFieldLaw _d₀ _hd₀ p) = _
  rw [← reverseSpine_assemble_prefix_law _d₀ _hd₀]
  exact (integral_map ((measurable_reverseSpineAssemblePrefix _d₀ _hd₀ K).comp
    (measurable_const.prodMk measurable_id)).aemeasurable
    (hg.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).symm

end BGW.BranchingRandomWalk.CriticalDaryInverseSpineRealization
