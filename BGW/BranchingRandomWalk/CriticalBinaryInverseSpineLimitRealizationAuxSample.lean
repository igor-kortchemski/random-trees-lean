/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitRealizationAuxExtension
import all BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitRealizationAuxThreshold
import all BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitRealizationAuxExhaustion
import all BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitRealizationAuxExit
import all BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitWindowMeasurability

/-! # The sample of full and good inverse-spine measures -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology Classical

namespace BGW.BranchingRandomWalk.CriticalBinaryInverseSpineRealization

open BGW.LocallyFinite

local instance (Λ : Measure ReverseSpinePath) [IsProbabilityMeasure Λ] :
    IsProbabilityMeasure (reverseSpineExtension Λ) := reverseSpineExtension_probability Λ

local instance : IsMarkovKernel criticalSelectedIncrementSiblingKernel := by
  let _ := criticalMarkedTiltedFieldLaw_probability 0
  dsimp [criticalSelectedIncrementSiblingKernel]
  infer_instance

local instance : IsMarkovKernel reverseSpineFieldKernel := reverseSpineFieldKernel_markov

private def spineMeasure (κ : Option ℝ) (q : ReverseSpineData) : Measure ℝ :=
  reverseSpineMeasure (reverseSpineTime q.1) q.1.2 q.2.1 q.2.2 κ

private def spineExp (y : ℝ) : ℝ := Real.exp (criticalBinaryTilt * y)

private theorem measurable_spineExp : Measurable spineExp := by unfold spineExp; fun_prop

private theorem measurable_spineStart (kj : ℕ × ℕ) :
    Measurable (fun q : ReverseSpineData =>
      reverseSpineSiblingStart (reverseSpineTime q.1) q.1.2 q.2.1 kj) := by
  have hT : Measurable (fun q : ReverseSpineData => reverseSpineTime q.1) :=
    measurable_reverseSpineTime.comp measurable_fst
  unfold reverseSpineSiblingStart
  fun_prop

private theorem measurable_spineThreshold (k j : ℕ) :
    Measurable (fun q : ReverseSpineData =>
      reverseSpineThreshold (reverseSpineTime q.1) q.1.2 q.2.1 k j) := by
  have hT : Measurable (fun q : ReverseSpineData => reverseSpineTime q.1) :=
    measurable_reverseSpineTime.comp measurable_fst
  have hw : Measurable (fun q : ReverseSpineData => windowSiblingWeight (q.2.1 k).1 j) :=
    (measurable_windowSiblingWeight j).comp (by fun_prop)
  unfold reverseSpineThreshold
  fun_prop

private theorem measurable_markedThreshold (k : ℕ) :
    Measurable (fun q : ReverseSpineData => markedThreshold q k) := by
  have h : Measurable (fun p : ReverseSpineData × ℕ =>
      reverseSpineThreshold (reverseSpineTime p.1.1) p.1.1.2 p.1.2.1 k p.2) :=
    measurable_from_prod_countable_left (fun j => measurable_spineThreshold k j)
  exact h.comp (measurable_id.prodMk (by fun_prop))

private theorem measurableSet_spineActive (kj : ℕ × ℕ) :
    MeasurableSet {q : ReverseSpineData | reverseSpineSiblingActive q.2.1 kj} := by
  have hn : Measurable (fun q : ReverseSpineData => (q.2.1 kj.1).1.1) := by fun_prop
  have hs : Measurable (fun q : ReverseSpineData => (q.2.1 kj.1).2) := by fun_prop
  have h0 : MeasurableSet {q : ReverseSpineData | (1 : ℕ) ≤ kj.2} := by
    by_cases h : 1 ≤ kj.2 <;> simp [h]
  exact h0.inter ((measurableSet_le measurable_const hn).inter
    (measurableSet_eq_fun measurable_const hs).compl)

private theorem measurable_spineSibling (kj : ℕ × ℕ) :
    Measurable (fun q : ReverseSpineData =>
      (reverseSpineSiblingStart (reverseSpineTime q.1) q.1.2 q.2.1 kj, q.2.2 kj)) :=
  (measurable_spineStart kj).prodMk (by fun_prop)

private theorem measurable_spineOvershoot (u : ReverseSpineAtom) :
    Measurable (fun q : ReverseSpineData =>
      reverseSpineOvershoot (reverseSpineTime q.1) q.1.2 q.2.1 q.2.2 u) := by
  cases u with
  | none => exact measurable_reverseSpineTime.comp measurable_fst
  | some a =>
    exact ((measurable_position_joint_window a.2).comp (measurable_spineSibling a.1)).sub_const 1

private theorem measurableSet_spineExit (u : ReverseSpineAtom) :
    MeasurableSet {q : ReverseSpineData |
      reverseSpineExit (reverseSpineTime q.1) q.1.2 q.2.1 q.2.2 u} := by
  cases u with
  | none => exact MeasurableSet.univ
  | some a =>
    obtain ⟨kj, u⟩ := a
    exact (measurableSet_spineActive kj).inter
      (((measurableSet_present u).preimage (measurable_tree.comp (by fun_prop))).inter
      ((measurableSet_upperIic_nonkilled 1 u).preimage (measurable_spineSibling kj)))

private theorem measurableSet_spineGood {c : ℝ} (hc : 0 < c) (u : ReverseSpineAtom) :
    MeasurableSet {q : ReverseSpineData |
      reverseSpineGood (reverseSpineTime q.1) q.1.2 q.2.1 q.2.2 c u} := by
  cases u with
  | none =>
    change MeasurableSet {q : ReverseSpineData | ∀ k, markedThreshold q k ≤ c}
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun k =>
      measurableSet_le (measurable_markedThreshold k) measurable_const
  | some a =>
    obtain ⟨kj, u⟩ := a
    show MeasurableSet ({q : ReverseSpineData |
        reverseSpineThreshold (reverseSpineTime q.1) q.1.2 q.2.1 kj.1 kj.2 ≤ c} ∩
      ({q | ∀ k > kj.1, markedThreshold q k ≤ c} ∩ {q |
        ∀ k : Fin u.length,
          windowSiblingWeight (q.2.2 kj (u.take k)) (u.get k) *
            Real.exp (criticalBinaryTilt *
              (position (reverseSpineSiblingStart (reverseSpineTime q.1) q.1.2 q.2.1 kj)
                (q.2.2 kj) (u.take k) - 1) / 2) ≤ c}))
    apply (measurableSet_le (measurable_spineThreshold kj.1 kj.2) measurable_const).inter
    have hTail :
        MeasurableSet {q : ReverseSpineData | ∀ k > kj.1, markedThreshold q k ≤ c} := by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
        measurableSet_le (measurable_markedThreshold k) measurable_const
    refine hTail.inter ?_
    simp_rw [← goodSiblingPath_iff_thresholds hc]
    exact (measurableSet_goodSiblingPath criticalBinaryTilt
      (1 + 2 * Real.log c / criticalBinaryTilt) u).preimage (measurable_spineSibling kj)

private theorem measurable_spineMeasure (κ : Option ℝ)
    (hκ : ∀ c, κ = some c → 0 < c) : Measurable (spineMeasure κ) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp only [spineMeasure, reverseSpineMeasure, Measure.sum_apply _ hA]
  apply Measurable.tsum
  intro u
  have hm : MeasurableSet {q : ReverseSpineData |
      ∀ c, κ = some c → reverseSpineGood (reverseSpineTime q.1) q.1.2 q.2.1 q.2.2 c u} := by
    cases κ with
    | none => simp
    | some c =>
      simpa using measurableSet_spineGood (hκ c rfl) u
  have hd : Measurable (fun q : ReverseSpineData =>
      Measure.dirac (reverseSpineOvershoot (reverseSpineTime q.1) q.1.2 q.2.1 q.2.2 u) A) :=
    ((Measure.measurable_coe hA).comp Measure.measurable_dirac).comp
      (measurable_spineOvershoot u)
  have hs := (measurableSet_spineExit u).inter hm
  simp only [apply_ite (fun μ : Measure ℝ => μ A)]
  exact Measurable.ite hs hd measurable_const

private def spineSample (q : ReverseSpineData) : CriticalHighBarrierInverseSpineSample :=
  ((spineMeasure none q,
    ⟨fun c => spineMeasure (some (max 1 c)) q,
      fun _ _ _ hc => reverseSpineMeasure_mono _ _ _ _ (max_le_max_left 1 hc)⟩),
    (∫⁻ y, ENNReal.ofReal (spineExp y) ∂spineMeasure none q).toReal)

private theorem measurable_spineSample : Measurable spineSample := by
  have hμ : Measurable (spineMeasure none) :=
    measurable_spineMeasure none (by simp)
  have hG : Measurable (fun q : ReverseSpineData => (spineSample q).1.2) := by
    apply Measurable.subtype_mk
    exact Measurable.of_eval fun c => measurable_spineMeasure (some (max 1 c))
      (fun d h => by obtain rfl := Option.some.inj h; exact zero_lt_one.trans_le (le_max_left _ _))
  exact (hμ.prodMk hG).prodMk
    ((Measure.measurable_lintegral measurable_spineExp.ennreal_ofReal).comp hμ).ennreal_toReal

private theorem ae_spine_positive_time (Λ : Measure ReverseSpinePath)
    (hu : Λ.map Prod.fst = volume.restrict (Set.Ioo (0 : ℝ) 1))
    (hS : ∀ᵐ p ∂Λ, 0 < criticalLastNewMinimumHeight p.2) :
    ∀ᵐ q ∂reverseSpineExtension Λ, 0 < reverseSpineTime q.1 := by
  have hU : ∀ᵐ p ∂Λ, 0 < p.1 := by
    have h : ∀ᵐ u ∂Λ.map Prod.fst, u ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [hu]
      exact ae_restrict_mem measurableSet_Ioo
    exact ((ae_map_iff measurable_fst.aemeasurable measurableSet_Ioo).mp h).mono fun _ hp => hp.1
  have ht : ∀ᵐ p ∂Λ, 0 < reverseSpineTime p := by
    filter_upwards [hU, hS] with p hU hS
    rw [reverseSpineTime_eq]
    exact mul_pos hU hS
  exact Measure.ae_compProd_of_ae_fst _ (measurableSet_lt measurable_const
    measurable_reverseSpineTime) ht

private theorem ae_spine_siblingExp_finite (Λ : Measure ReverseSpinePath) [IsProbabilityMeasure Λ]
    (hB : ∀ᵐ q ∂reverseSpineExtension Λ, BddAbove (Set.range (markedThreshold q)))
    (hocc : ∀ᵐ p ∂Λ,
      (∑' k : ℕ, ENNReal.ofReal (Real.exp (-(criticalBinaryTilt / 2) * p.2 (k + 1)))) ≠ ⊤) :
    ∀ᵐ q ∂reverseSpineExtension Λ,
      reverseSpineSiblingExpMass (reverseSpineTime q.1) q.1.2 q.2.1 q.2.2 ≠ ⊤ := by
  have hm : Measurable (fun q : ReverseSpineData =>
      reverseSpineSiblingExpMass (reverseSpineTime q.1) q.1.2 q.2.1 q.2.2) := by
    unfold reverseSpineSiblingExpMass
    apply Measurable.tsum
    intro kj
    exact (((measurable_nonkilled_integral 1 spineExp measurable_spineExp).comp
      (measurable_spineSibling kj)).ite (measurableSet_spineActive kj) measurable_const)
  have hf := (measurableSet_eq_fun hm (measurable_const (a := (⊤ : ℝ≥0∞)))).compl
  apply Measure.ae_compProd_of_ae_ae hf
  filter_upwards [hocc, Measure.ae_ae_of_ae_compProd hB] with p hp hmark
  change ∀ᵐ v ∂reverseSpineFieldLaw p, _
  have hmarks := (Measure.ae_ae_of_ae_prod (μ := Measure.infinitePi fun i =>
      criticalSelectedIncrementSiblingKernel (reverseSpineIncrement p.2 i))
      (ν := Measure.infinitePi fun _ : ℕ × ℕ => fieldLaw sharedShiftCriticalBinaryLaw)) hmark
  apply (Measure.ae_prod_iff_ae_ae (hf.preimage
    (measurable_const.prodMk measurable_id))).mpr
  filter_upwards [hmarks] with marks hmarks
  obtain ⟨fields, hfields⟩ := hmarks.exists
  exact ae_reverseSpineSiblingExpMass_ne_top (reverseSpineTime p) p.2 marks
    (reverseSpineSiblingStart_sum_ne_top _ _ _ hfields hp)

private def spineLaw (Λ : Measure ReverseSpinePath) :
    Measure CriticalHighBarrierInverseSpineSample :=
  (reverseSpineExtension Λ).map spineSample

private theorem spineLaw_probability (Λ : Measure ReverseSpinePath) [IsProbabilityMeasure Λ] :
    IsProbabilityMeasure (spineLaw Λ) :=
  (Measure.isProbabilityMeasure_map_iff measurable_spineSample.aemeasurable).mpr inferInstance

end BGW.BranchingRandomWalk.CriticalBinaryInverseSpineRealization
