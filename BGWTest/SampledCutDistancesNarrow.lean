/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Fragmentation.SampledCutDistances
import Mathlib.Probability.Distributions.Uniform

/-!
Narrow checks for sampled cut-tree distances on the real interval `[0, 4]`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace BGW.Fragmentation.SampledCutDistancesTest

open BGW.ContinuumTrees.RealTree
private abbrev Carrier := Set.Icc (0 : ℝ) 4

private def zeroPoint : Carrier := ⟨0, by norm_num⟩
private def halfPoint : Carrier := ⟨1 / 2, by norm_num⟩
private def twoPoint : Carrier := ⟨2, by norm_num⟩
private def sevenHalfPoint : Carrier := ⟨7 / 2, by norm_num⟩
private def fourPoint : Carrier := ⟨4, by norm_num⟩

private abbrev CutPoint := ℝ≥0 × Carrier

private def marks : List CutPoint := [(1, twoPoint), (3, halfPoint), (3, sevenHalfPoint)]

private noncomputable def rain : Measure CutPoint := (marks.map Measure.dirac).sum

private def cuts : ℝ → Set Carrier := rainCuts rain

private noncomputable def massMeasure : Measure Carrier :=
  (1 / 3 : ℝ≥0) • Measure.dirac halfPoint + (2 / 3 : ℝ≥0) • Measure.dirac sevenHalfPoint

private noncomputable def mass : FiniteMeasure Carrier :=
  ⟨massMeasure, by unfold massMeasure; infer_instance⟩

private def targets : Fin 2 → Carrier := ![zeroPoint, fourPoint]

private def targetsExtra : Fin 3 → Carrier := ![zeroPoint, fourPoint, twoPoint]

private def includeLabel : Fin 2 → Fin 3 := Fin.castLE (by omega)

private lemma h4_real : FourPoint ℝ := by
  intro a b c d
  simp only [Real.dist_eq]
  rcases abs_cases (a - b) with ⟨hab, _⟩ | ⟨hab, _⟩ <;>
    rcases abs_cases (c - d) with ⟨hcd, _⟩ | ⟨hcd, _⟩ <;> rw [hab, hcd]
  · apply (le_max_right _ _).trans'
    linarith only [le_abs_self (a - d), neg_le_abs (b - c)]
  · apply (le_max_left _ _).trans'
    linarith only [le_abs_self (a - c), neg_le_abs (b - d)]
  · apply (le_max_left _ _).trans'
    linarith only [neg_le_abs (a - c), le_abs_self (b - d)]
  · apply (le_max_right _ _).trans'
    linarith only [neg_le_abs (a - d), le_abs_self (b - c)]

private lemma hseg_real : ∀ x y : ℝ, ∃ γ, IsSegment x y γ := by
  intro x y
  rcases le_total x y with hxy | hyx
  · have hd : dist x y = y - x := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy)]
      ring
    refine ⟨fun t => x + t, add_zero _, ?_, ?_⟩
    · rw [hd]
      ring
    · intro a _ b _
      rw [Real.dist_eq, show x + a - (x + b) = a - b by ring]
  · have hd : dist x y = x - y := by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyx)]
    refine ⟨fun t => x - t, sub_zero _, ?_, ?_⟩
    · rw [hd]
      ring
    · intro a _ b _
      rw [Real.dist_eq, show x - a - (x - b) = b - a by ring, abs_sub_comm]

private lemma h4 : FourPoint Carrier := by
  intro a b c d
  exact h4_real (a : ℝ) b c d

private lemma segment_uIcc_real (x y : ℝ) : segment x y = Set.uIcc x y := by
  ext z
  simp only [mem_segment_iff]
  rcases le_total x y with hxy | hxy
  · rw [Set.uIcc_of_le hxy]
    simp only [Set.mem_Icc, Real.dist_eq]
    constructor
    · intro h
      rw [abs_of_nonpos (sub_nonpos.mpr hxy)] at h
      have ha := neg_le_abs (x - z)
      have hb := neg_le_abs (z - y)
      exact ⟨by linarith [abs_nonneg (x - z)], by linarith [abs_nonneg (z - y)]⟩
    · rintro ⟨hxz, hzy⟩
      rw [abs_of_nonpos (sub_nonpos.mpr hxz), abs_of_nonpos (sub_nonpos.mpr hzy),
        abs_of_nonpos (sub_nonpos.mpr hxy)]
      ring
  · rw [Set.uIcc_of_ge hxy]
    simp only [Set.mem_Icc, Real.dist_eq]
    constructor
    · intro h
      rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at h
      have ha := le_abs_self (x - z)
      have hb := le_abs_self (z - y)
      exact ⟨by linarith [abs_nonneg (z - y)], by linarith [abs_nonneg (x - z)]⟩
    · rintro ⟨hyz, hzx⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hzx), abs_of_nonneg (sub_nonneg.mpr hyz),
        abs_of_nonneg (sub_nonneg.mpr hxy)]
      ring

private lemma hseg : ∀ x y : Carrier, ∃ γ, IsSegment x y γ := by
  intro x y
  obtain ⟨γ, hγ⟩ := hseg_real (x : ℝ) (y : ℝ)
  have hmem (t : ℝ) (ht : t ∈ Set.Icc 0 (dist x y)) : γ t ∈ Set.Icc 0 4 := by
    have ht' : γ t ∈ segment (x : ℝ) (y : ℝ) := by
      rw [segment_eq_image h4_real hγ]
      exact ⟨t, ht, rfl⟩
    rw [segment_uIcc_real] at ht'
    rcases le_total (x : ℝ) (y : ℝ) with hxy | hxy
    · rw [Set.uIcc_of_le hxy] at ht'
      exact ⟨x.property.1.trans ht'.1, ht'.2.trans y.property.2⟩
    · rw [Set.uIcc_of_ge hxy] at ht'
      exact ⟨y.property.1.trans ht'.1, ht'.2.trans x.property.2⟩
  let δ : ℝ → Carrier := fun t =>
    if ht : t ∈ Set.Icc 0 (dist x y) then ⟨γ t, hmem t ht⟩ else x
  refine ⟨δ, ?_, ?_, ?_⟩
  · apply Subtype.ext
    simp [δ, hγ.1]
  · apply Subtype.ext
    simpa [δ, Subtype.dist_eq] using hγ.2.1
  · intro a ha b hb
    change dist (δ a) (δ b) = |a - b|
    rw [show δ a = ⟨γ a, hmem a ha⟩ from dite_eq_left ha,
      show δ b = ⟨γ b, hmem b hb⟩ from dite_eq_left hb]
    exact hγ.2.2 a ha b hb

private lemma segment_eq (x y : Carrier) :
    segment x y = Subtype.val ⁻¹' Set.uIcc (x : ℝ) (y : ℝ) := by
  ext z
  exact Set.ext_iff.mp (segment_uIcc_real (x : ℝ) (y : ℝ)) (z : ℝ)

private lemma cut_formula (s : ℝ) : cuts s = {x |
    (1 ≤ s ∧ x = twoPoint) ∨ (3 ≤ s ∧ (x = halfPoint ∨ x = sevenHalfPoint))} := by
  unfold cuts rain
  rw [rainCuts_sum_dirac]
  ext x
  simp only [marks, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), hts⟩
    · exact Or.inl ⟨hts, rfl⟩
    · exact Or.inr ⟨hts, Or.inl rfl⟩
    · exact Or.inr ⟨hts, Or.inr rfl⟩
  · rintro (⟨hs, rfl⟩ | ⟨hs, rfl | rfl⟩)
    · exact ⟨1, Or.inl ⟨rfl, rfl⟩, hs⟩
    · exact ⟨3, Or.inr (Or.inl ⟨rfl, rfl⟩), hs⟩
    · exact ⟨3, Or.inr (Or.inr ⟨rfl, rfl⟩), hs⟩

private lemma cuts_eq_empty_of_lt_one {s : ℝ} (hs : s < 1) : cuts s = ∅ := by
  have hs3 : ¬ 3 ≤ s := by linarith
  simp [cut_formula, not_le_of_gt hs, hs3]

private lemma cuts_eq_singleton {s : ℝ} (hs1 : 1 ≤ s) (hs3 : s < 3) : cuts s = {twoPoint} := by
  rw [cut_formula]
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro (⟨_, rfl⟩ | ⟨h, _⟩)
    · rfl
    · linarith
  · intro hx
    exact Or.inl ⟨hs1, hx⟩

private lemma cuts_eq_three {s : ℝ} (hs : 3 ≤ s) :
    cuts s = {halfPoint, twoPoint, sevenHalfPoint} := by
  rw [cut_formula]
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (⟨_, rfl⟩ | ⟨_, rfl | rfl⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact Or.inr ⟨hs, Or.inl rfl⟩
    · exact Or.inl ⟨by linarith, rfl⟩
    · exact Or.inr ⟨hs, Or.inr rfl⟩

private lemma mem_component (s : ℝ) (x z : Carrier) :
    z ∈ fullComponent cuts s x ↔ Disjoint (segment x z) (cuts s) :=
  mem_fullComponent_iff_disjoint_segment h4 hseg cuts s x z

private lemma mass_on (S : Set Carrier) : massMeasure.real S =
    (1 / 3 : ℝ) * S.indicator 1 halfPoint + (2 / 3 : ℝ) * S.indicator 1 sevenHalfPoint := by
  unfold massMeasure
  rw [measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _)]
  simp

private lemma mass_zero (s : ℝ) : fullComponentMass mass cuts s zeroPoint =
    if s < 1 then 1 else if s < 3 then 1 / 3 else 0 := by
  by_cases hs1 : s < 1
  · have hcut := cuts_eq_empty_of_lt_one hs1
    have hm : ∀ z : Carrier, z ∈ fullComponent cuts s zeroPoint := by
      intro z
      simp [mem_component, hcut]
    simp only [hs1, ite_true]
    change massMeasure.real (fullComponent cuts s zeroPoint) = 1
    norm_num [mass_on, hm]
  · have hs1' : 1 ≤ s := le_of_not_gt hs1
    by_cases hs3 : s < 3
    · have hcut := cuts_eq_singleton hs1' hs3
      have hm₁ : halfPoint ∈ fullComponent cuts s zeroPoint := by
        rw [mem_component, hcut, segment_eq]
        norm_num [Set.disjoint_singleton_right, zeroPoint, halfPoint, twoPoint, sevenHalfPoint,
          Set.uIcc_of_le (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
      have hm₂ : sevenHalfPoint ∉ fullComponent cuts s zeroPoint := by
        rw [mem_component, hcut, segment_eq]
        norm_num [Set.disjoint_singleton_right, zeroPoint, halfPoint, twoPoint, sevenHalfPoint,
          Set.uIcc_of_le (show (0 : ℝ) ≤ 7 / 2 by norm_num)]
      simp only [hs1, ite_false, hs3, ite_true]
      change massMeasure.real (fullComponent cuts s zeroPoint) = 1 / 3
      norm_num [mass_on, hm₁, hm₂]
    · have hs3' : 3 ≤ s := le_of_not_gt hs3
      have hcut := cuts_eq_three hs3'
      have hm₁ : halfPoint ∉ fullComponent cuts s zeroPoint := by
        rw [mem_component, hcut]
        intro h
        exact Set.disjoint_left.mp h (right_mem_segment _ _) (by simp)
      have hm₂ : sevenHalfPoint ∉ fullComponent cuts s zeroPoint := by
        rw [mem_component, hcut]
        intro h
        exact Set.disjoint_left.mp h (right_mem_segment _ _) (by simp)
      simp only [hs1, ite_false, hs3, ite_false]
      change massMeasure.real (fullComponent cuts s zeroPoint) = 0
      norm_num [mass_on, hm₁, hm₂]

private lemma mass_four (s : ℝ) : fullComponentMass mass cuts s fourPoint =
    if s < 1 then 1 else if s < 3 then 2 / 3 else 0 := by
  by_cases hs1 : s < 1
  · have hcut := cuts_eq_empty_of_lt_one hs1
    have hm : ∀ z : Carrier, z ∈ fullComponent cuts s fourPoint := by
      intro z
      simp [mem_component, hcut]
    simp only [hs1, ite_true]
    change massMeasure.real (fullComponent cuts s fourPoint) = 1
    norm_num [mass_on, hm]
  · have hs1' : 1 ≤ s := le_of_not_gt hs1
    by_cases hs3 : s < 3
    · have hcut := cuts_eq_singleton hs1' hs3
      have hm₁ : halfPoint ∉ fullComponent cuts s fourPoint := by
        rw [mem_component, hcut, segment_eq]
        norm_num [Set.disjoint_singleton_right, halfPoint, twoPoint, sevenHalfPoint, fourPoint,
          Set.uIcc_of_ge (show (1 / 2 : ℝ) ≤ 4 by norm_num)]
      have hm₂ : sevenHalfPoint ∈ fullComponent cuts s fourPoint := by
        rw [mem_component, hcut, segment_eq]
        norm_num [Set.disjoint_singleton_right, halfPoint, twoPoint, sevenHalfPoint, fourPoint,
          Set.uIcc_of_ge (show (7 / 2 : ℝ) ≤ 4 by norm_num)]
      simp only [hs1, ite_false, hs3, ite_true]
      change massMeasure.real (fullComponent cuts s fourPoint) = 2 / 3
      norm_num [mass_on, hm₁, hm₂]
    · have hs3' : 3 ≤ s := le_of_not_gt hs3
      have hcut := cuts_eq_three hs3'
      have hm₁ : halfPoint ∉ fullComponent cuts s fourPoint := by
        rw [mem_component, hcut]
        intro h
        exact Set.disjoint_left.mp h (right_mem_segment _ _) (by simp)
      have hm₂ : sevenHalfPoint ∉ fullComponent cuts s fourPoint := by
        rw [mem_component, hcut]
        intro h
        exact Set.disjoint_left.mp h (right_mem_segment _ _) (by simp)
      simp only [hs1, ite_false, hs3, ite_false]
      change massMeasure.real (fullComponent cuts s fourPoint) = 0
      norm_num [mass_on, hm₁, hm₂]

private lemma integral_steps (u v : ℝ) :
    (∫ s : ℝ in Set.Ici 0, if s < 1 then u else if s < 3 then v else 0) = u + 2 * v := by
  let f : ℝ → ℝ := fun s => if s < 1 then u else if s < 3 then v else 0
  have hi : (Set.Ici 0).indicator f =
      (Set.Ico 0 1).indicator (fun _ => u) + (Set.Ico 1 3).indicator (fun _ => v) := by
    funext s
    by_cases hs0 : 0 ≤ s
    · by_cases hs1 : s < 1
      · have hs3 : s < 3 := by linarith
        simp [hs0, hs1, hs3, f]
      · have hs1' : 1 ≤ s := le_of_not_gt hs1
        by_cases hs3 : s < 3
        · simp [hs0, hs1, hs1', hs3, f]
        · simp [hs0, hs1, hs1', hs3, f]
    · have h1 : ¬ 1 ≤ s := by linarith
      simp [hs0, h1]
  have hu : Integrable (μ := volume) ((Set.Ico (0 : ℝ) 1).indicator (fun _ => u)) :=
    (integrable_indicator_iff measurableSet_Ico).2
      (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
  have hv : Integrable (μ := volume) ((Set.Ico (1 : ℝ) 3).indicator (fun _ => v)) :=
    (integrable_indicator_iff measurableSet_Ico).2
      (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
  change (∫ s in Set.Ici 0, f s) = _
  rw [← MeasureTheory.integral_indicator measurableSet_Ici, hi]
  simp only [Pi.add_apply, MeasureTheory.integral_add hu hv,
    MeasureTheory.integral_indicator_const _ measurableSet_Ico, Real.volume_real_Ico, smul_eq_mul]
  norm_num [max_def]

example : sampledCutDistance mass cuts targets none (some 0) = 5 / 3 := by
  change (∫ s in Set.Ici 0, fullComponentMass mass cuts s zeroPoint) = 5 / 3
  simp_rw [mass_zero]
  rw [integral_steps]
  norm_num

example : sampledCutDistance mass cuts targets none (some 1) = 7 / 3 := by
  change (∫ s in Set.Ici 0, fullComponentMass mass cuts s fourPoint) = 7 / 3
  simp_rw [mass_four]
  rw [integral_steps]
  norm_num

private lemma first_separation : firstSeparation cuts zeroPoint fourPoint = 1 := by
  apply le_antisymm
  · apply sInf_le
    refine ⟨1, ⟨zero_le_one, ?_⟩, by simp⟩
    intro heq
    have hm := congrArg (fun S : Set Carrier => massMeasure.real S) heq
    change fullComponentMass mass cuts 1 zeroPoint = fullComponentMass mass cuts 1 fourPoint at hm
    rw [mass_zero, mass_four] at hm
    norm_num at hm
  · apply le_sInf
    rintro _ ⟨s, hs, rfl⟩
    have hs1 : 1 ≤ s := by
      by_contra hn
      have hslt : s < 1 := lt_of_not_ge hn
      have hc := cuts_eq_empty_of_lt_one hslt
      apply hs.2
      ext z
      simp [mem_component, hc]
    exact ENNReal.one_le_ofReal.mpr hs1

example : sampledCutDistance mass cuts targets (some 0) (some 1) = 2 := by
  change (∫ s in {s : ℝ | 0 ≤ s ∧
      firstSeparation cuts zeroPoint fourPoint ≤ ENNReal.ofReal s},
    fullComponentMass mass cuts s zeroPoint + fullComponentMass mass cuts s fourPoint) = 2
  rw [first_separation]
  have hset : {s : ℝ | 0 ≤ s ∧ (1 : ℝ≥0∞) ≤ ENNReal.ofReal s} = Set.Ici 1 := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    constructor
    · rintro ⟨_, hs⟩
      exact ENNReal.one_le_ofReal.mp hs
    · intro hs
      exact ⟨by linarith, ENNReal.one_le_ofReal.mpr hs⟩
  rw [hset]
  have heq : (Set.Ici (1 : ℝ)).indicator (fun s =>
      if s < 1 then (2 : ℝ) else if s < 3 then 1 else 0) =
      (Set.Ico 1 3).indicator (fun _ => (1 : ℝ)) := by
    funext s
    by_cases hs1 : 1 ≤ s
    · by_cases hs3 : s < 3
      · simp [hs1, hs3]
      · simp [hs1, hs3]
    · simp [hs1]
  have hf (s : ℝ) :
      fullComponentMass mass cuts s zeroPoint + fullComponentMass mass cuts s fourPoint =
        if s < 1 then 2 else if s < 3 then 1 else 0 := by
    rw [mass_zero, mass_four]
    split_ifs <;> norm_num
  simp_rw [hf]
  rw [← MeasureTheory.integral_indicator measurableSet_Ici, heq]
  norm_num [smul_eq_mul]

example (a : Option (Fin 2)) : sampledCutDistance mass cuts targets a a = 0 :=
  sampledCutDistance_self mass cuts targets a

private lemma include_targets : targetsExtra ∘ includeLabel = targets := by
  funext i
  fin_cases i <;> rfl

example (a b : Option (Fin 2)) :
    sampledCutDistance mass cuts targetsExtra (a.map includeLabel) (b.map includeLabel) =
      sampledCutDistance mass cuts targets a b := by
  rw [← sampledCutDistance_reindex mass cuts targetsExtra includeLabel a b, include_targets]

end BGW.Fragmentation.SampledCutDistancesTest

namespace BGW.Fragmentation.SampledCutDistancesFixedTreeRegression

private abbrev BitSpace := Bool × Bool
private abbrev Mark := ℝ≥0 × Bool

/-- One fair Boolean marginal. -/
private noncomputable def fairBit : Measure Bool := Measure.uniformOfFinset Finset.univ

private theorem fairBit_isProbability : IsProbabilityMeasure fairBit := by
  constructor
  rw [fairBit, Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true]
  exact ENNReal.div_self (by simp) (by simp)

local instance : IsProbabilityMeasure fairBit := fairBit_isProbability

/-- The joint law of two independent fair bits. -/
private noncomputable def bitPairLaw : Measure BitSpace := fairBit.prod fairBit

local instance : IsProbabilityMeasure bitPairLaw := by
  unfold bitPairLaw
  infer_instance

private def fixedTree : BitSpace → Unit := fun _ => ()

private def pairSamples : ℕ → BitSpace → Bool
  | 0 => fun _ => false
  | _ + 1 => fun ω => ω.1

private def bitMass : BitSpace → ProbabilityMeasure Bool :=
  fun _ => ⟨fairBit, inferInstance⟩

/-- Zero marks for one value of the second bit and one fixed Dirac mark for the other. -/
private noncomputable def pairRain (ω : BitSpace) : Measure Mark :=
  if ω.2 then Measure.dirac (0, true) else 0

example : fairBit {true} = (2 : ℝ≥0∞)⁻¹ := by
  simp [fairBit, Measure.uniformOfFinset_apply_singleton]

example : IndepFun (fun ω : BitSpace => ω.1) (fun ω : BitSpace => ω.2) bitPairLaw :=
  indepFun_prod measurable_id measurable_id

example : MeasurableSpace.comap fixedTree inferInstance = (⊥ : MeasurableSpace BitSpace) :=
  MeasurableSpace.comap_const ()

example : ∀ i, Measurable (pairSamples (i + 1)) :=
  fun _ => measurable_of_countable _

example : Measurable pairRain := measurable_of_countable _

example : ¬ Measurable[⊥] (pairSamples 1) := by
  intro h
  obtain ⟨c, hc⟩ := eq_const_of_measurable_bot h
  have hff := congrFun hc (false, false)
  have htf := congrFun hc (true, false)
  have : (false : Bool) = true := by simpa [pairSamples] using hff.trans htf.symm
  contradiction

example : ¬ Measurable[⊥] pairRain := by
  intro h
  have hcount : Measurable[⊥] (fun ω => pairRain ω {(0, true)}) :=
    (Measure.measurable_coe (measurableSet_singleton _)).comp h
  obtain ⟨c, hc⟩ := eq_const_of_measurable_bot hcount
  have hff := congrFun hc (false, false)
  have hft := congrFun hc (false, true)
  have : (0 : ℝ≥0∞) = 1 := by simpa [pairRain] using hff.trans hft.symm
  exact zero_ne_one this

/-- This equality fails if the first conjunct again uses the conditioning σ-algebra. -/
example : ConditionallyIIDMassSamples bitPairLaw (⊥ : MeasurableSpace BitSpace) bot_le
    bitMass pairSamples =
    ((∀ i, Measurable (pairSamples (i + 1))) ∧
      ∀ᵐ ω ∂bitPairLaw,
        @Measure.map BitSpace (ℕ → Bool) inferInstance inferInstance
          (fun ω' i => pairSamples (i + 1) ω')
          (@condExpKernel BitSpace inferInstance inferInstance bitPairLaw inferInstance ⊥ ω) =
        Measure.infinitePi (fun _ : ℕ => (bitMass ω : Measure Bool))) := rfl

/-- This equality independently fails if the rain conjunct uses the conditioning σ-algebra. -/
example : CondIndepSamplesRain bitPairLaw (⊥ : MeasurableSpace BitSpace) bot_le
    pairSamples pairRain =
    (Measurable pairRain ∧
      CondIndepFun ⊥ bot_le (μ := bitPairLaw) (fun ω i => pairSamples (i + 1) ω) pairRain) :=
  rfl

end BGW.Fragmentation.SampledCutDistancesFixedTreeRegression
