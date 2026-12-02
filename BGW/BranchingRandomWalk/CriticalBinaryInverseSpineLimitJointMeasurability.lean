/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitWindowMeasurability
import all BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitWindowMeasurability

/-!
# Joint measurability of reverse-window ratios

Private joint versions of the goodness predicates, extended masses, and finite and infinite
ratios, measurable together in the reverse observation and retained stopped data.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology Classical

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

private theorem measurableSet_goodEdge_joint (κ : ℝ) (K : ℕ)
    (selected : (ℝ × (Fin K → ℝ)) × CriticalReverseWindowStoppedData → ℕ)
    (hselected : Measurable selected) (i : Fin K) :
    MeasurableSet {q : (ℝ × (Fin K → ℝ)) × CriticalReverseWindowStoppedData |
      criticalReverseWindowGoodEdge κ K q.1 q.2 (selected q) i} := by
  have hk : Measurable (fun q : (ℝ × (Fin K → ℝ)) ×
      CriticalReverseWindowStoppedData => q.2.1 - (i.val + 1)) := by fun_prop
  have heval : Measurable (fun p : ℕ × CriticalReverseWindowStoppedData => p.2.2.2 p.1) :=
    measurable_from_prod_countable_right fun k =>
      (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)
  have hobs : Measurable (fun q : (ℝ × (Fin K → ℝ)) ×
      CriticalReverseWindowStoppedData => q.2.2.2 (q.2.1 - (i.val + 1))) :=
    heval.comp (hk.prodMk measurable_snd)
  have hr : Measurable (fun q : (ℝ × (Fin K → ℝ)) ×
      CriticalReverseWindowStoppedData => (q.2.2.2 (q.2.1 - (i.val + 1))).1) :=
    measurable_fst.comp hobs
  have hg : Measurable (fun y : ℝ => 1 + Real.exp (criticalBinaryTilt * y)) := by fun_prop
  have hsum : Measurable (fun q : (ℝ × (Fin K → ℝ)) ×
      CriticalReverseWindowStoppedData =>
      ∑ j : Fin ((q.2.2.2 (q.2.1 - (i.val + 1))).1).1,
        if j.val + 1 ≠ selected q then
          1 + Real.exp (criticalBinaryTilt * active (q.2.2.2 (q.2.1 - (i.val + 1))).1 j)
        else 0) :=
    (measurable_activeSum_excluding _ hg).comp (hr.prodMk hselected)
  simp only [criticalReverseWindowGoodEdge_iff]
  apply measurableSet_le
  · simpa only [Finset.sum_filter] using hsum
  · fun_prop

private theorem measurableSet_goodFrom_joint (κ : ℝ) (K : ℕ) (i : ℕ) :
    MeasurableSet {q : (ℝ × (Fin K → ℝ)) × CriticalReverseWindowStoppedData |
      criticalReverseWindowGoodFrom κ K q.1 q.2 i} := by
  have hset : {q : (ℝ × (Fin K → ℝ)) × CriticalReverseWindowStoppedData |
      criticalReverseWindowGoodFrom κ K q.1 q.2 i} =
      ⋂ j : Fin K, {q | i ≤ j.val → criticalReverseWindowGoodEdge κ K q.1 q.2
        (q.2.2.1 (q.2.1 - (j.val + 1))) j} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, criticalReverseWindowGoodFrom_iff]
  rw [hset]
  apply MeasurableSet.iInter
  intro j
  by_cases hj : i ≤ j.val
  · have htime : Measurable (fun q : (ℝ × (Fin K → ℝ)) ×
        CriticalReverseWindowStoppedData => q.2.1 - (j.val + 1)) := by fun_prop
    have heval : Measurable (fun p : ℕ × CriticalReverseWindowStoppedData => p.2.2.1 p.1) :=
      measurable_from_prod_countable_right fun k =>
        (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)
    have hsel : Measurable (fun q : (ℝ × (Fin K → ℝ)) ×
        CriticalReverseWindowStoppedData => q.2.2.1 (q.2.1 - (j.val + 1))) :=
      heval.comp (htime.prodMk measurable_snd)
    simpa only [hj, true_implies] using measurableSet_goodEdge_joint κ K _ hsel j
  · have hset : {q : (ℝ × (Fin K → ℝ)) × CriticalReverseWindowStoppedData |
        i ≤ j.val → criticalReverseWindowGoodEdge κ K q.1 q.2
          (q.2.2.1 (q.2.1 - (j.val + 1))) j} = Set.univ := by
      ext q
      simp [hj]
    rw [hset]
    exact MeasurableSet.univ

private theorem measurableSet_goodFrom_dynamic_joint (κ : ℝ) (K : ℕ)
    (start : (ℝ × (Fin K → ℝ)) × CriticalReverseWindowStoppedData → ℕ)
    (hstart : Measurable start) :
    MeasurableSet {q : (ℝ × (Fin K → ℝ)) × CriticalReverseWindowStoppedData |
      criticalReverseWindowGoodFrom κ K q.1 q.2 (start q)} := by
  have hset : {q : (ℝ × (Fin K → ℝ)) × CriticalReverseWindowStoppedData |
      criticalReverseWindowGoodFrom κ K q.1 q.2 (start q)} =
      ⋃ i : ℕ, ((start ⁻¹' {i}) ∩ {q | criticalReverseWindowGoodFrom κ K q.1 q.2 i}) := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      exact ⟨start q, rfl, h⟩
    · rintro ⟨i, hi, h⟩
      simpa only [hi] using h
  rw [hset]
  exact MeasurableSet.iUnion fun i =>
    ((measurableSet_singleton i).preimage hstart).inter (measurableSet_goodFrom_joint κ K i)

private theorem measurableSet_rootGood_joint (κ : ℝ) (K : ℕ) :
    MeasurableSet {q : (ℝ × (Fin K → ℝ)) × CriticalReverseWindowStoppedData |
      criticalReverseWindowRootGood κ K q.1 q.2} := by
  simpa only [criticalReverseWindowRootGood_iff] using measurableSet_goodFrom_joint κ K 0

private theorem measurableSet_siblingGood_joint (κ : ℝ) (K : ℕ) (kj : ℕ × ℕ) :
    MeasurableSet {q : (ℝ × (Fin K → ℝ)) × CriticalReverseWindowStoppedData |
      criticalReverseWindowSiblingGood κ K q.1 q.2 kj} := by
  have hset : {q : (ℝ × (Fin K → ℝ)) × CriticalReverseWindowStoppedData |
      criticalReverseWindowSiblingGood κ K q.1 q.2 kj} =
      (⋂ j : Fin K, {q | j.val = q.2.1 - (kj.1 + 1) →
        criticalReverseWindowGoodEdge κ K q.1 q.2 kj.2 j}) ∩
      {q | criticalReverseWindowGoodFrom κ K q.1 q.2 (q.2.1 - (kj.1 + 1) + 1)} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff,
      criticalReverseWindowSiblingGood_iff]
  rw [hset]
  apply MeasurableSet.inter
  · apply MeasurableSet.iInter
    intro j
    have htime : Measurable (fun q : (ℝ × (Fin K → ℝ)) ×
        CriticalReverseWindowStoppedData => q.2.1 - (kj.1 + 1)) := by fun_prop
    have heq : MeasurableSet {q : (ℝ × (Fin K → ℝ)) ×
        CriticalReverseWindowStoppedData | j.val = q.2.1 - (kj.1 + 1)} := by
      convert (measurableSet_singleton j.val).preimage htime using 1
      ext q
      exact eq_comm
    have hegood := measurableSet_goodEdge_joint κ K (fun _ => kj.2) measurable_const j
    have hset : {q : (ℝ × (Fin K → ℝ)) × CriticalReverseWindowStoppedData |
        j.val = q.2.1 - (kj.1 + 1) → criticalReverseWindowGoodEdge κ K q.1 q.2 kj.2 j} =
        {q : (ℝ × (Fin K → ℝ)) × CriticalReverseWindowStoppedData |
          j.val = q.2.1 - (kj.1 + 1)}ᶜ ∪
        {q | criticalReverseWindowGoodEdge κ K q.1 q.2 kj.2 j} := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff]
      tauto
    rw [hset]
    exact heq.compl.union hegood
  · have hs : Measurable (fun q : (ℝ × (Fin K → ℝ)) ×
        CriticalReverseWindowStoppedData => q.2.1 - (kj.1 + 1) + 1) := by fun_prop
    exact measurableSet_goodFrom_dynamic_joint κ K _ hs

private theorem measurable_numeratorMass_joint (κ : Option ℝ) (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (hf : Measurable f) :
    Measurable (fun q : (ℝ × (Fin K → ℝ)) × CriticalReverseWindowData =>
      criticalReverseWindowNumeratorMass κ L K f q.1 q.2) := by
  classical
  have hsib (kj : ℕ × ℕ) := (measurableSet_reverseWindowDataSibling K kj).preimage
    (measurable_fst.comp measurable_snd :
      Measurable (fun q : (ℝ × (Fin K → ℝ)) × CriticalReverseWindowData => q.2.1))
  cases κ with
  | none =>
      simp only [criticalReverseWindowNumeratorMass_def]
      exact Measurable.add
        (f := fun q : (ℝ × (Fin K → ℝ)) × CriticalReverseWindowData =>
          ENNReal.ofReal (f q.1.1))
        (g := fun q => ∑' kj : ℕ × ℕ,
          if criticalReverseWindowDataSibling K q.2.1 kj then
            ∫⁻ y, ENNReal.ofReal (f y) ∂nonkilledHighBarrierOvershootMeasure
              L (q.2.2.2 kj) (q.2.2.1 kj)
          else 0)
        (by fun_prop) (Measurable.tsum fun kj => Measurable.ite (hsib kj)
          ((measurable_nonkilled_integral_window L f hf kj).comp measurable_snd) measurable_const)
  | some κ =>
      simp only [criticalReverseWindowNumeratorMass_def]
      apply Measurable.add
      · exact Measurable.ite ((measurableSet_rootGood_joint κ K).preimage
          (measurable_fst.prodMk (measurable_fst.comp measurable_snd))) (by fun_prop)
          measurable_const
      · apply Measurable.tsum
        intro kj
        exact Measurable.ite (hsib kj)
          (Measurable.ite ((measurableSet_siblingGood_joint κ K kj).preimage
            (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
            ((measurable_nonkilledGoodIntegral_window κ L f hf kj).comp measurable_snd)
            measurable_const) measurable_const

private theorem measurable_denominatorMass_joint (L : ℝ) (K : ℕ) :
    Measurable (fun q : (ℝ × (Fin K → ℝ)) × CriticalReverseWindowData =>
      criticalReverseWindowDenominatorMass L K q.1 q.2) := by
  classical
  simp only [criticalReverseWindowDenominatorMass_def]
  exact Measurable.add (by fun_prop) (Measurable.tsum fun kj => Measurable.ite
    ((measurableSet_reverseWindowDataSibling K kj).preimage
      (measurable_fst.comp measurable_snd))
    ((measurable_nonkilled_integral_window L _ (by fun_prop) kj).comp measurable_snd)
    measurable_const)

private theorem measurable_correctionMass_joint (L : ℝ) (K : ℕ) :
    Measurable (fun q : (ℝ × (Fin K → ℝ)) × CriticalReverseWindowData =>
      criticalReverseWindowCorrectionMass L K q.1 q.2) := by
  classical
  simp only [criticalReverseWindowCorrectionMass_def]
  exact Measurable.add (by fun_prop) (Measurable.tsum fun kj => Measurable.ite
    ((measurableSet_reverseWindowDataSibling K kj).preimage
      (measurable_fst.comp measurable_snd))
    ((measurable_nonkilled_integral_window L _ (by fun_prop) kj).comp measurable_snd)
    measurable_const)

private theorem measurableSet_dataOK_joint (κ : Option ℝ) (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (hf : Measurable f) :
    MeasurableSet {q : (ℝ × (Fin K → ℝ)) × CriticalReverseWindowData |
      criticalReverseWindowDataOK κ L K f q.1 q.2} := by
  have hc : MeasurableSet {q : (ℝ × (Fin K → ℝ)) × CriticalReverseWindowData |
      0 < L ∧ 0 < q.1.1 ∧ ∀ j, 0 ≤ q.1.2 j} := by
    have hset : {q : (ℝ × (Fin K → ℝ)) × CriticalReverseWindowData |
        0 < L ∧ 0 < q.1.1 ∧ ∀ j, 0 ≤ q.1.2 j} =
        {q | 0 < L} ∩ ({q | 0 < q.1.1} ∩ ⋂ j, {q | 0 ≤ q.1.2 j}) := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [hset]
    exact (measurableSet_lt measurable_const measurable_const).inter
      ((measurableSet_lt measurable_const (by fun_prop)).inter
        (MeasurableSet.iInter fun j => measurableSet_le measurable_const (by fun_prop)))
  have hnum := (measurableSet_singleton ⊤).preimage (measurable_numeratorMass_joint κ L K f hf)
  have hden := (measurableSet_singleton ⊤).preimage (measurable_denominatorMass_joint L K)
  have hset : {q : (ℝ × (Fin K → ℝ)) × CriticalReverseWindowData |
      criticalReverseWindowDataOK κ L K f q.1 q.2} =
      {q | 0 < L ∧ 0 < q.1.1 ∧ ∀ j, 0 ≤ q.1.2 j} ∩
        ({q | criticalReverseWindowNumeratorMass κ L K f q.1 q.2 = ⊤}ᶜ ∩
          {q | criticalReverseWindowDenominatorMass L K q.1 q.2 = ⊤}ᶜ) := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff,
      criticalReverseWindowDataOK_iff]
    tauto
  rw [hset]
  exact hc.inter (hnum.compl.inter hden.compl)

private theorem measurable_numerator_joint (κ : Option ℝ) (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (hf : Measurable f) :
    Measurable (fun q : (ℝ × (Fin K → ℝ)) × CriticalReverseWindowData =>
      criticalReverseWindowNumerator κ L K f q.1 q.2) := by
  simp only [criticalReverseWindowNumerator_def]
  exact Measurable.ite
    ((measurableSet_singleton ⊤).preimage (measurable_numeratorMass_joint κ L K f hf))
    measurable_const (Real.measurable_exp.comp
      ((ENNReal.measurable_toReal.comp (measurable_numeratorMass_joint κ L K f hf)).neg))

private theorem measurableFiniteWindowRatio_joint (κ : Option ℝ) (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (hf : Measurable f) :
    Measurable (fun q : (ℝ × (Fin K → ℝ)) × CriticalReverseWindowData =>
      criticalFiniteWindowRatio κ L K f q.1 q.2) := by
  simp only [criticalFiniteWindowRatio_def, criticalReverseWindowDenominator_def,
    criticalReverseWindowCorrection_def]
  exact Measurable.ite (measurableSet_dataOK_joint κ L K f hf)
    ((measurable_numerator_joint κ L K f hf).div
      ((ENNReal.measurable_toReal.comp (measurable_denominatorMass_joint L K)).add
        ((ENNReal.measurable_toReal.comp (measurable_correctionMass_joint L K)).div
          measurable_const))) measurable_const

private theorem measurableInfiniteWindowRatio_joint (κ : Option ℝ) (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (hf : Measurable f) :
    Measurable (fun q : (ℝ × (Fin K → ℝ)) × CriticalReverseWindowData =>
      criticalInfiniteWindowRatio κ L K f q.1 q.2) := by
  simp only [criticalInfiniteWindowRatio_def, criticalReverseWindowDenominator_def]
  exact Measurable.ite (measurableSet_dataOK_joint κ L K f hf)
    ((measurable_numerator_joint κ L K f hf).div
      (ENNReal.measurable_toReal.comp (measurable_denominatorMass_joint L K))) measurable_const

end BGW.BranchingRandomWalk
