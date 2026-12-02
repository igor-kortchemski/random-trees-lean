/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxExtension
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxThreshold
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxExhaustion
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxExit
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxWindowMeasurability
import BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxWindowInterface

/-! # The sample of full and good inverse-spine measures -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology Classical

namespace BGW.BranchingRandomWalk.CriticalDaryInverseSpineRealization

open BGW.LocallyFinite

local instance sampleReverseSpineExtensionProbability (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (Λ : Measure ReverseSpinePath)
  [IsProbabilityMeasure Λ] :
    IsProbabilityMeasure (reverseSpineExtension _d₀ _hd₀ Λ) := reverseSpineExtension_probability _d₀
      _hd₀ Λ

local instance sampleSelectedSiblingKernelMarkov (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) : IsMarkovKernel
  (selectedIncrementSiblingKernel
      (sharedShiftCriticalDaryLaw _d₀ _hd₀) (sharedShiftCriticalTilt _d₀)
      (criticalDaryLaw_isCriticalLaw _d₀ _hd₀).intensity_eq) := by
  let _ := criticalDaryMarkedTiltedFieldLaw_probability _d₀ _hd₀ 0
  dsimp [selectedIncrementSiblingKernel]
  infer_instance

local instance sampleReverseSpineFieldKernelMarkov (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) : IsMarkovKernel (reverseSpineFieldKernel
  _d₀
  _hd₀) :=
  reverseSpineFieldKernel_markov _d₀ _hd₀

private def spineMeasure (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (κ : Option ℝ) (q : ReverseSpineData) : Measure
  ℝ
  :=
  reverseSpineMeasure _d₀ _hd₀ (reverseSpineTime _d₀ _hd₀ q.1) q.1.2 q.2.1 q.2.2 κ

private def spineExp (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (y : ℝ) : ℝ := Real.exp (sharedShiftCriticalTilt
  _d₀ *
  y)

private theorem measurable_spineExp (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) :
    Measurable (spineExp _d₀ _hd₀) := by
  unfold spineExp
  fun_prop

private theorem measurable_spineStart (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (kj : ℕ × ℕ) :
    Measurable (fun q : ReverseSpineData =>
      reverseSpineSiblingStart _d₀ _hd₀ (reverseSpineTime _d₀ _hd₀ q.1) q.1.2 q.2.1 kj) := by
  have hT : Measurable (fun q : ReverseSpineData => reverseSpineTime _d₀ _hd₀ q.1) :=
    (measurable_reverseSpineTime _d₀ _hd₀).comp measurable_fst
  unfold reverseSpineSiblingStart
  fun_prop

private theorem measurable_spineThreshold (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (k j : ℕ) :
    Measurable (fun q : ReverseSpineData =>
      reverseSpineThreshold _d₀ _hd₀ (reverseSpineTime _d₀ _hd₀ q.1) q.1.2 q.2.1 k j) := by
  have hT : Measurable (fun q : ReverseSpineData => reverseSpineTime _d₀ _hd₀ q.1) :=
    (measurable_reverseSpineTime _d₀ _hd₀).comp measurable_fst
  have hw : Measurable (fun q : ReverseSpineData => windowSiblingWeight _d₀ _hd₀ (q.2.1 k).1 j) :=
    (measurable_windowSiblingWeight _d₀ _hd₀ j).comp (by fun_prop)
  unfold reverseSpineThreshold
  fun_prop

private theorem measurable_markedThreshold (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (k : ℕ) :
    Measurable (fun q : ReverseSpineData => markedThreshold _d₀ _hd₀ q k) := by
  have h : Measurable (fun p : ReverseSpineData × ℕ =>
      reverseSpineThreshold _d₀ _hd₀ (reverseSpineTime _d₀ _hd₀ p.1.1) p.1.1.2 p.1.2.1 k p.2) :=
    measurable_from_prod_countable_left (fun j => measurable_spineThreshold _d₀ _hd₀ k j)
  exact h.comp (measurable_id.prodMk (by fun_prop))

private theorem measurableSet_spineActive (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (kj : ℕ × ℕ) :
    MeasurableSet {q : ReverseSpineData | reverseSpineSiblingActive _d₀ _hd₀ q.2.1 kj} := by
  have hn : Measurable (fun q : ReverseSpineData => (q.2.1 kj.1).1.1) := by fun_prop
  have hs : Measurable (fun q : ReverseSpineData => (q.2.1 kj.1).2) := by fun_prop
  have h0 : MeasurableSet {q : ReverseSpineData | (1 : ℕ) ≤ kj.2} := by
    by_cases h : 1 ≤ kj.2 <;> simp [h]
  exact h0.inter ((measurableSet_le measurable_const hn).inter
    (measurableSet_eq_fun measurable_const hs).compl)

private theorem measurable_spineSibling (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (kj : ℕ × ℕ) :
    Measurable (fun q : ReverseSpineData =>
      (reverseSpineSiblingStart _d₀ _hd₀ (reverseSpineTime _d₀ _hd₀ q.1) q.1.2 q.2.1 kj, q.2.2 kj))
        :=
  (measurable_spineStart _d₀ _hd₀ kj).prodMk (by fun_prop)

private theorem measurable_spineOvershoot (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (u : ReverseSpineAtom) :
    Measurable (fun q : ReverseSpineData =>
      reverseSpineOvershoot _d₀ _hd₀ (reverseSpineTime _d₀ _hd₀ q.1) q.1.2 q.2.1 q.2.2 u) := by
  cases u with
  | none => exact (measurable_reverseSpineTime _d₀ _hd₀).comp measurable_fst
  | some a =>
    exact ((measurable_position_joint_window _d₀ _hd₀ a.2).comp (measurable_spineSibling _d₀ _hd₀
      a.1)).sub_const 1

private theorem measurableSet_spineExit (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (u : ReverseSpineAtom) :
    MeasurableSet {q : ReverseSpineData |
      reverseSpineExit _d₀ _hd₀ (reverseSpineTime _d₀ _hd₀ q.1) q.1.2 q.2.1 q.2.2 u} := by
  cases u with
  | none => exact MeasurableSet.univ
  | some a =>
    obtain ⟨kj, u⟩ := a
    exact (measurableSet_spineActive _d₀ _hd₀ kj).inter
      (((measurableSet_present u).preimage (measurable_tree.comp (by fun_prop))).inter
      ((measurableSet_upperIic_nonkilled _d₀ _hd₀ 1 u).preimage (measurable_spineSibling _d₀ _hd₀
        kj)))

private theorem measurableSet_spineGood (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {c : ℝ} (hc : 0 < c) (u :
  ReverseSpineAtom) :
    MeasurableSet {q : ReverseSpineData |
      reverseSpineGood _d₀ _hd₀ (reverseSpineTime _d₀ _hd₀ q.1) q.1.2 q.2.1 q.2.2 c u} := by
  cases u with
  | none =>
    change MeasurableSet {q : ReverseSpineData | ∀ k, markedThreshold _d₀ _hd₀ q k ≤ c}
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun k =>
      measurableSet_le (measurable_markedThreshold _d₀ _hd₀ k) measurable_const
  | some a =>
    obtain ⟨kj, u⟩ := a
    show MeasurableSet ({q : ReverseSpineData |
        reverseSpineThreshold _d₀ _hd₀ (reverseSpineTime _d₀ _hd₀ q.1) q.1.2 q.2.1 kj.1 kj.2 ≤ c} ∩
      ({q | ∀ k > kj.1, markedThreshold _d₀ _hd₀ q k ≤ c} ∩ {q |
        ∀ k : Fin u.length,
          windowSiblingWeight _d₀ _hd₀ (q.2.2 kj (u.take k)) (u.get k) *
            Real.exp (sharedShiftCriticalTilt _d₀ *
              (position (reverseSpineSiblingStart _d₀ _hd₀ (reverseSpineTime _d₀ _hd₀ q.1) q.1.2
                q.2.1
                kj)
                (q.2.2 kj) (u.take k) - 1) / 2) ≤ c}))
    apply (measurableSet_le (measurable_spineThreshold _d₀ _hd₀ kj.1 kj.2) measurable_const).inter
    have hTail :
        MeasurableSet {q : ReverseSpineData | ∀ k > kj.1, markedThreshold _d₀ _hd₀ q k ≤ c} := by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
        measurableSet_le (measurable_markedThreshold _d₀ _hd₀ k) measurable_const
    refine hTail.inter ?_
    simp_rw [← goodSiblingPath_iff_thresholds _d₀ _hd₀ hc]
    exact (measurableSet_goodSiblingPath (sharedShiftCriticalTilt _d₀)
      (1 + 2 * Real.log c / (sharedShiftCriticalTilt _d₀)) u).preimage (measurable_spineSibling _d₀
        _hd₀
        kj)

private theorem measurable_spineMeasure (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (κ : Option ℝ)
    (hκ : ∀ c, κ = some c → 0 < c) : Measurable (spineMeasure _d₀ _hd₀ κ) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp only [spineMeasure, reverseSpineMeasure, Measure.sum_apply _ hA]
  apply Measurable.tsum
  intro u
  have hm : MeasurableSet {q : ReverseSpineData |
      ∀ c, κ = some c → reverseSpineGood _d₀ _hd₀ (reverseSpineTime _d₀ _hd₀ q.1) q.1.2 q.2.1 q.2.2
        c
        u} := by
    cases κ with
    | none => simp
    | some c =>
      simpa using measurableSet_spineGood _d₀ _hd₀ (hκ c rfl) u
  have hd : Measurable (fun q : ReverseSpineData =>
      Measure.dirac (reverseSpineOvershoot _d₀ _hd₀ (reverseSpineTime _d₀ _hd₀ q.1) q.1.2 q.2.1
        q.2.2
        u) A) :=
    ((Measure.measurable_coe hA).comp Measure.measurable_dirac).comp
      (measurable_spineOvershoot _d₀ _hd₀ u)
  have hs := (measurableSet_spineExit _d₀ _hd₀ u).inter hm
  simp only [apply_ite (fun μ : Measure ℝ => μ A)]
  exact Measurable.ite hs hd measurable_const

private def spineSample (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (q : ReverseSpineData) :
  CriticalHighBarrierInverseSpineSample :=
  ((spineMeasure _d₀ _hd₀ none q,
    ⟨fun c => spineMeasure _d₀ _hd₀ (some (max 1 c)) q,
      fun _ _ _ hc => reverseSpineMeasure_mono _d₀ _hd₀ _ _ _ _ (max_le_max_left 1 hc)⟩),
    (∫⁻ y, ENNReal.ofReal (spineExp _d₀ _hd₀ y) ∂spineMeasure _d₀ _hd₀ none q).toReal)

private theorem measurable_spineSample (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) : Measurable (spineSample _d₀
  _hd₀) :=
  by
  have hμ : Measurable (spineMeasure _d₀ _hd₀ none) :=
    measurable_spineMeasure _d₀ _hd₀ none (by simp)
  have hG : Measurable (fun q : ReverseSpineData => (spineSample _d₀ _hd₀ q).1.2) := by
    apply Measurable.subtype_mk
    exact Measurable.of_eval fun c => measurable_spineMeasure _d₀ _hd₀ (some (max 1 c))
      (fun d h => by obtain rfl := Option.some.inj h; exact zero_lt_one.trans_le (le_max_left _ _))
  exact (hμ.prodMk hG).prodMk
    ((Measure.measurable_lintegral (measurable_spineExp _d₀ _hd₀).ennreal_ofReal).comp
      hμ).ennreal_toReal

private theorem ae_spine_positive_time (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (Λ : Measure ReverseSpinePath)
    (hu : Λ.map Prod.fst = volume.restrict (Set.Ioo (0 : ℝ) 1))
    (hS : ∀ᵐ p ∂Λ, 0 < criticalLastNewMinimumHeight p.2) :
    ∀ᵐ q ∂reverseSpineExtension _d₀ _hd₀ Λ, 0 < reverseSpineTime _d₀ _hd₀ q.1 := by
  have hU : ∀ᵐ p ∂Λ, 0 < p.1 := by
    have h : ∀ᵐ u ∂Λ.map Prod.fst, u ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [hu]
      exact ae_restrict_mem measurableSet_Ioo
    exact ((ae_map_iff measurable_fst.aemeasurable measurableSet_Ioo).mp h).mono fun _ hp => hp.1
  have ht : ∀ᵐ p ∂Λ, 0 < reverseSpineTime _d₀ _hd₀ p := by
    filter_upwards [hU, hS] with p hU hS
    rw [reverseSpineTime_eq _d₀ _hd₀]
    exact mul_pos hU hS
  exact Measure.ae_compProd_of_ae_fst _ (measurableSet_lt measurable_const
    (measurable_reverseSpineTime _d₀ _hd₀)) ht

private theorem ae_spine_siblingExp_finite (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (Λ : Measure ReverseSpinePath)
  [IsProbabilityMeasure Λ]
    (hB : ∀ᵐ q ∂reverseSpineExtension _d₀ _hd₀ Λ, BddAbove (Set.range (markedThreshold _d₀ _hd₀ q)))
    (hocc : ∀ᵐ p ∂Λ,
      (∑' k : ℕ, ENNReal.ofReal (Real.exp (-(sharedShiftCriticalTilt _d₀ / 2) * p.2 (k + 1)))) ≠ ⊤)
        :
    ∀ᵐ q ∂reverseSpineExtension _d₀ _hd₀ Λ,
      reverseSpineSiblingExpMass _d₀ _hd₀ (reverseSpineTime _d₀ _hd₀ q.1) q.1.2 q.2.1 q.2.2 ≠ ⊤ :=
        by
  have hm : Measurable (fun q : ReverseSpineData =>
      reverseSpineSiblingExpMass _d₀ _hd₀ (reverseSpineTime _d₀ _hd₀ q.1) q.1.2 q.2.1 q.2.2) := by
    unfold reverseSpineSiblingExpMass
    apply Measurable.tsum
    intro kj
    exact (((measurable_nonkilled_integral _d₀ _hd₀ 1 (spineExp _d₀ _hd₀)
      (measurable_spineExp _d₀ _hd₀)).comp
      (measurable_spineSibling _d₀ _hd₀ kj)).ite (measurableSet_spineActive _d₀ _hd₀ kj)
        measurable_const)
  have hf := (measurableSet_eq_fun hm (measurable_const (a := (⊤ : ℝ≥0∞)))).compl
  apply Measure.ae_compProd_of_ae_ae hf
  filter_upwards [hocc, Measure.ae_ae_of_ae_compProd hB] with p hp hmark
  change ∀ᵐ v ∂reverseSpineFieldLaw _d₀ _hd₀ p, _
  have hmarks := (Measure.ae_ae_of_ae_prod (μ := Measure.infinitePi fun i =>
      selectedIncrementSiblingKernel (sharedShiftCriticalDaryLaw _d₀ _hd₀)
        (sharedShiftCriticalTilt _d₀) (criticalDaryLaw_isCriticalLaw _d₀ _hd₀).intensity_eq
          (reverseSpineIncrement _d₀ _hd₀ p.2 i))
      (ν := Measure.infinitePi fun _ : ℕ × ℕ => fieldLaw (sharedShiftCriticalDaryLaw _d₀ _hd₀)))
        hmark
  apply (Measure.ae_prod_iff_ae_ae (hf.preimage
    (measurable_const.prodMk measurable_id))).mpr
  filter_upwards [hmarks] with marks hmarks
  obtain ⟨fields, hfields⟩ := hmarks.exists
  exact ae_reverseSpineSiblingExpMass_ne_top _d₀ _hd₀ (reverseSpineTime _d₀ _hd₀ p) p.2 marks
    (reverseSpineSiblingStart_sum_ne_top _d₀ _hd₀ _ _ _ hfields hp)

private def spineLaw (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (Λ : Measure ReverseSpinePath) :
    Measure CriticalHighBarrierInverseSpineSample :=
  (reverseSpineExtension _d₀ _hd₀ Λ).map (spineSample _d₀ _hd₀)

private theorem spineLaw_probability (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (Λ : Measure ReverseSpinePath)
  [IsProbabilityMeasure Λ] :
    IsProbabilityMeasure (spineLaw _d₀ _hd₀ Λ) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_spineSample _d₀ _hd₀).aemeasurable).mpr
    inferInstance

end BGW.BranchingRandomWalk.CriticalDaryInverseSpineRealization
