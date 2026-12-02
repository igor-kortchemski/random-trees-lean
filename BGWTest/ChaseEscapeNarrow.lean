/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.BranchingRandomWalk.ChaseEscape
import BGW.BranchingRandomWalk.CriticalFixedStartAHZ

/-!
# Narrow consumer for binary chase--escape

Exercises the exponential-clock coupling, its finite connected initial sets, shared recovery
coordinates, conditional descendant independence, and the AHZ-conditional limiting coefficients.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

#check chaseEscapeClockLaw
#check chaseEscapeReproductionField
#check measurable_chaseEscapeReproductionField
#check chaseEscapeClockLaw_map_reproductionField
#check IsBinaryAddress
#check chaseEscapeInfected
#check mem_chaseEscapeInfected
#check measurable_chaseEscapeInfected
#check chaseEscapeInfectedCount
#check measurable_chaseEscapeInfectedCount
#check chaseEscapeInfectedCount_eq_totalSurvivingProgeny
#check chaseEscapeRootLaw
#check chaseEscapeRootLaw_eq
#check chaseEscapeRootTail
#check IsChaseEscapeInitialSet
#check chaseEscapeBoundary
#check chaseEscapeBoundaryRecoveryTime
#check measurable_chaseEscapeBoundaryRecoveryTime
#check chaseEscapeRecoveryClockLaw
#check chaseEscapeRecoveryClockLaw_map_boundaryRecoveryTime
#check chaseEscapeRecoveryVector
#check measurable_chaseEscapeRecoveryVector
#check chaseEscapeRecoveryVectorLaw
#check chaseEscapeBoundaryBranchLaw
#check chaseEscapeFiniteSetJointLaw
#check chaseEscapeInfectedFrom
#check measurable_chaseEscapeInfectedFrom
#check chaseEscapeFiniteSetData
#check chaseEscapeClockLaw_map_fst
#check chaseEscapeClockLaw_map_finiteSetData
#check chaseEscapeFiniteSetCount
#check measurable_chaseEscapeFiniteSetCount
#check chaseEscape_conditional_descendant_independence
#check chaseEscapeFiniteSetCountLaw
#check chaseEscapeFiniteSetTail
#check chaseEscape_finiteSet_decomposition
#check chaseEscapeInfectedFrom_root
#check chaseEscape_rootOnly_tail_eq
#check tendsto_chaseEscape_finiteSet_tail_mul

example : IsProbabilityMeasure chaseEscapeClockLaw := inferInstance
example : IsProbabilityMeasure chaseEscapeRecoveryClockLaw := inferInstance
example (A : Finset Address) : IsProbabilityMeasure (chaseEscapeRecoveryVectorLaw A) :=
  inferInstance
example (A : Finset Address) : IsProbabilityMeasure (chaseEscapeBoundaryBranchLaw A) :=
  inferInstance
example (A : Finset Address) : IsProbabilityMeasure (chaseEscapeFiniteSetJointLaw A) :=
  inferInstance

#print axioms instIsProbabilityMeasureForallAddressProdRealChaseEscapeClockLaw
#print axioms instIsProbabilityMeasureForallAddressRealChaseEscapeRecoveryClockLaw
#print axioms instIsProbabilityMeasureForallSubtypeAddressMemFinsetChaseEscapeBoundaryRealChaseEscapeRecoveryVectorLaw
#print axioms instIsProbabilityMeasureForallSubtypeAddressMemFinsetChaseEscapeBoundaryProdRealReproductionFieldChaseEscapeBoundaryBranchLaw
#print axioms instIsProbabilityMeasureProdForallSubtypeAddressMemFinsetChaseEscapeBoundaryRealForallReproductionFieldChaseEscapeFiniteSetJointLaw

private theorem acceptance_rootInitialSet :
    IsChaseEscapeInitialSet {[]} := by
  simp [IsChaseEscapeInitialSet, IsBinaryAddress]

private theorem acceptance_rootBoundary :
    chaseEscapeBoundary {[]} = {[1], [2]} ∧
      (chaseEscapeBoundary {[]}).card = 2 ∧
      ∀ u ∈ chaseEscapeBoundary {[]}, u.length = 1 := by
  have hB : chaseEscapeBoundary {[]} = {[1], [2]} := by decide
  refine ⟨hB, by rw [hB]; decide, ?_⟩
  rw [hB]
  decide

private theorem acceptance_rootOnly_tail_eq (n : ℕ) :
    chaseEscapeFiniteSetTail {[]} n = chaseEscapeRootTail n :=
  chaseEscape_rootOnly_tail_eq n

private theorem acceptance_rootTail_one :
    chaseEscapeRootTail 1 =
      2 * sharedShiftCriticalRate 2 / (1 + 2 * sharedShiftCriticalRate 2) := by
  have hS : MeasurableSet {z : ℝ≥0∞ | (1 : ℝ≥0∞) < z} :=
    measurableSet_lt measurable_const measurable_id
  have hT : Measurable (totalSurvivingProgeny 0) := by
    unfold totalSurvivingProgeny
    apply Measurable.tsum
    intro n
    exact (measurable_of_countable fun s : Finset Address => (s.card : ℝ≥0∞)).comp
      (measurable_survivingGeneration 0 n)
  unfold chaseEscapeRootTail
  norm_num only [Nat.cast_one]
  rw [chaseEscapeRootLaw_eq, Measure.map_apply hT hS]
  change (fieldLaw sharedShiftCriticalBinaryLaw
    {ω | (1 : ℝ≥0∞) < totalSurvivingProgeny 0 ω}).toReal = _
  rw [critical_binary_progeny_tail_one le_rfl]
  norm_num
  have hlam : 0 < sharedShiftCriticalRate 2 := sharedShiftCriticalRate_pos (by norm_num)
  have hden : 0 < 1 + 2 * sharedShiftCriticalRate 2 := by positivity
  have harg : 0 ≤ 1 - (1 + 2 * sharedShiftCriticalRate 2)⁻¹ := by
    rw [show 1 - (1 + 2 * sharedShiftCriticalRate 2)⁻¹ =
      2 * sharedShiftCriticalRate 2 / (1 + 2 * sharedShiftCriticalRate 2) by
        field_simp [ne_of_gt hden]
        ring]
    positivity
  rw [ENNReal.toReal_ofReal harg]
  field_simp [ne_of_gt hden]
  ring

private theorem acceptance_twoLevelInitialSet :
    IsChaseEscapeInitialSet {[], [1]} := by
  norm_num [IsChaseEscapeInitialSet, IsBinaryAddress]

private theorem acceptance_twoLevelBoundary :
    chaseEscapeBoundary {[], [1]} = {[2], [1, 1], [1, 2]} ∧
      ([2] : Address).length = 1 ∧
      ([1, 1] : Address).length = 2 ∧
      ([1, 2] : Address).length = 2 := by
  decide

private theorem acceptance_twoLevel_sharedRecovery (c : Address → ℝ) :
    chaseEscapeBoundaryRecoveryTime [2] c = c [] ∧
      chaseEscapeBoundaryRecoveryTime [1, 1] c = c [] + c [1] ∧
      chaseEscapeBoundaryRecoveryTime [1, 2] c = c [] + c [1] := by
  simp [chaseEscapeBoundaryRecoveryTime, Fin.sum_univ_two]

private theorem acceptance_twoLevel_countLaw :
    chaseEscapeClockLaw.map
        (fun c => ENat.toENNReal (chaseEscapeInfectedFrom {[], [1]} c).encard) =
      (chaseEscapeFiniteSetJointLaw {[], [1]}).map
        (chaseEscapeFiniteSetCount {[], [1]}) :=
  chaseEscapeFiniteSetCountLaw _ acceptance_twoLevelInitialSet

private theorem acceptance_emptyBoundary_descendant_independence
    (R : ↥(chaseEscapeBoundary ∅) → ℝ) :
    (chaseEscapeBoundaryBranchLaw ∅).map (fun z u =>
        if (z u).1 < R u then totalSurvivingProgeny (R u - (z u).1) (z u).2 else 0) =
      Measure.pi (fun u : ↥(chaseEscapeBoundary ∅) =>
        ((expMeasure (sharedShiftCriticalRate 2)).prod
          (fieldLaw sharedShiftCriticalBinaryLaw)).map (fun z : ℝ × ReproductionField =>
            if z.1 < R u then totalSurvivingProgeny (R u - z.1) z.2 else 0)) :=
  chaseEscape_conditional_descendant_independence ∅ R

example (c : Address → ℝ × ℝ) :
    (chaseEscapeReproductionField c []).2 0 = (c []).1 - (c [1]).2 := by
  norm_num [chaseEscapeReproductionField]

example (c : Address → ℝ × ℝ) :
    (chaseEscapeReproductionField c []).2 1 = (c []).1 - (c [2]).2 := by
  norm_num [chaseEscapeReproductionField]

example (x : ℝ) (c : Address → ℝ × ℝ) :
    chaseEscapeInfectedCount x c =
      totalSurvivingProgeny x (chaseEscapeReproductionField c) :=
  chaseEscapeInfectedCount_eq_totalSurvivingProgeny x c

example : chaseEscapeClockLaw.map chaseEscapeReproductionField =
    fieldLaw sharedShiftCriticalBinaryLaw :=
  chaseEscapeClockLaw_map_reproductionField

example : chaseEscapeClockLaw.map (fun c u => (c u).1) =
    chaseEscapeRecoveryClockLaw :=
  chaseEscapeClockLaw_map_fst

example : Measurable (chaseEscapeInfected 0) := measurable_chaseEscapeInfected 0
example : Measurable (chaseEscapeInfectedCount 0) := measurable_chaseEscapeInfectedCount 0
example : Measurable (chaseEscapeInfectedFrom {[], [1]}) :=
  measurable_chaseEscapeInfectedFrom {[], [1]}
example (u : Address) : Measurable (chaseEscapeBoundaryRecoveryTime u) :=
  measurable_chaseEscapeBoundaryRecoveryTime u
example : Measurable (chaseEscapeFiniteSetData {[], [1]}) := by
  fun_prop [chaseEscapeFiniteSetData, chaseEscapeBoundaryRecoveryTime,
    chaseEscapeReproductionField]
example : Measurable (chaseEscapeFiniteSetCount {[], [1]}) :=
  measurable_chaseEscapeFiniteSetCount {[], [1]}

example : chaseEscapeRecoveryClockLaw.map (chaseEscapeBoundaryRecoveryTime [1]) =
    expMeasure 1 := by
  rw [chaseEscapeRecoveryClockLaw_map_boundaryRecoveryTime (by decide)]
  norm_num [expMeasure]

example : chaseEscapeRecoveryClockLaw.map (chaseEscapeBoundaryRecoveryTime [2]) =
    expMeasure 1 := by
  rw [chaseEscapeRecoveryClockLaw_map_boundaryRecoveryTime (by decide)]
  norm_num [expMeasure]

example : chaseEscapeRecoveryClockLaw.map (chaseEscapeBoundaryRecoveryTime [1, 1]) =
    gammaMeasure 2 1 := by
  rw [chaseEscapeRecoveryClockLaw_map_boundaryRecoveryTime (by decide)]
  norm_num

example : chaseEscapeRecoveryClockLaw.map (chaseEscapeBoundaryRecoveryTime [1, 2]) =
    gammaMeasure 2 1 := by
  rw [chaseEscapeRecoveryClockLaw_map_boundaryRecoveryTime (by decide)]
  norm_num

example (c : Address → ℝ × ℝ) :
    chaseEscapeInfectedFrom {[]} c = chaseEscapeInfected 0 c :=
  chaseEscapeInfectedFrom_root c

example (n : ℕ) : chaseEscapeFiniteSetTail {[]} n =
    boundaryRecoveryProgenyTail (chaseEscapeRecoveryVectorLaw {[]}) 1 n :=
  chaseEscape_finiteSet_decomposition {[]} acceptance_rootInitialSet n

private theorem acceptance_rootBoundaryWeightSum :
    (1 + Real.sqrt 2) * ∑ u : ↥(chaseEscapeBoundary {[]}),
      (u.1.length : ℝ) / (2 * (2 - Real.sqrt 2) ^ (u.1.length - 1)) =
      criticalBoundaryStartWeight 0 + criticalBoundaryStartWeight 0 := by
  rw [acceptance_rootBoundary.1, ← Finset.sum_attach]
  norm_num [Finset.sum_image]
  rw [Finset.sum_image]
  · have hs : ({[2]} : Finset Address).attach = {⟨[2], by simp⟩} := by
      ext x
      simp [Subtype.ext_iff]
      exact Finset.mem_singleton.mp x.property
    rw [hs, criticalBoundaryStartWeight_eq 0]
    norm_num
  · intro x _ y _ h
    apply Subtype.ext
    injection h

example :
    Tendsto (fun n : ℕ => (n * Real.log n ^ 2) * chaseEscapeFiniteSetTail {[]} n)
      atTop (𝓝 (1 + Real.sqrt 2)) := by
  have h := tendsto_chaseEscape_finiteSet_tail_mul {[]}
    acceptance_rootInitialSet ahzCriticalBinaryFixedStartTail
  rw [acceptance_rootBoundaryWeightSum, criticalBoundaryStartWeight_eq 0] at h
  convert h using 1
  norm_num

example : chaseEscapeClockLaw.map (chaseEscapeFiniteSetData {[], [1]}) =
    chaseEscapeFiniteSetJointLaw {[], [1]} :=
  chaseEscapeClockLaw_map_finiteSetData _ acceptance_twoLevelInitialSet

private theorem acceptance_twoLevelBoundaryWeightSum :
    (∑ u : ↥(chaseEscapeBoundary {[], [1]}),
      (u.1.length : ℝ) / (2 * (2 - Real.sqrt 2) ^ (u.1.length - 1))) =
      1 / 2 + 2 / (2 * (2 - Real.sqrt 2)) + 2 / (2 * (2 - Real.sqrt 2)) := by
  rw [acceptance_twoLevelBoundary.1, ← Finset.sum_attach]
  norm_num [Finset.sum_image]
  rw [Finset.sum_image]
  · have hs : ({[1, 2]} : Finset Address).attach = {⟨[1, 2], by simp⟩} := by
      ext x
      simp [Subtype.ext_iff]
      exact Finset.mem_singleton.mp x.property
    rw [hs]
    norm_num
    ring
  · intro x _ y _ h
    apply Subtype.ext
    injection h

example (hAHZ : AHZCriticalBinaryFixedStartTail) :
    Tendsto (fun n : ℕ => (n * Real.log n ^ 2) * chaseEscapeFiniteSetTail {[], [1]} n)
      atTop (𝓝 ((1 + Real.sqrt 2) * (1 / 2 + 2 / (2 * (2 - Real.sqrt 2)) +
        2 / (2 * (2 - Real.sqrt 2))))) := by
  have h := tendsto_chaseEscape_finiteSet_tail_mul {[], [1]}
    acceptance_twoLevelInitialSet hAHZ
  rw [acceptance_twoLevelBoundaryWeightSum] at h
  exact h

private def acceptance_twoLevelU2 : ↥(chaseEscapeBoundary {[], [1]}) :=
  ⟨[2], by decide⟩
private def acceptance_twoLevelU11 : ↥(chaseEscapeBoundary {[], [1]}) :=
  ⟨[1, 1], by decide⟩
private def acceptance_twoLevelU12 : ↥(chaseEscapeBoundary {[], [1]}) :=
  ⟨[1, 2], by decide⟩

private theorem acceptance_twoLevel_recoveryPushforward :
    (chaseEscapeRecoveryVectorLaw {[], [1]}).map (fun R =>
      (R acceptance_twoLevelU2, R acceptance_twoLevelU11, R acceptance_twoLevelU12)) =
      chaseEscapeRecoveryClockLaw.map (fun c => (c [], c [] + c [1], c [] + c [1])) := by
  unfold chaseEscapeRecoveryVectorLaw
  rw [Measure.map_map (by fun_prop) (measurable_chaseEscapeRecoveryVector {[], [1]})]
  apply Measure.map_congr
  filter_upwards with c
  simp [chaseEscapeRecoveryVector, acceptance_twoLevelU2,
    acceptance_twoLevelU11, acceptance_twoLevelU12, acceptance_twoLevel_sharedRecovery]

example : ∀ᵐ R ∂chaseEscapeRecoveryVectorLaw {[], [1]},
    R acceptance_twoLevelU11 = R acceptance_twoLevelU12 := by
  apply (ae_map_iff (f := fun R : ↥(chaseEscapeBoundary {[], [1]}) → ℝ =>
      (R acceptance_twoLevelU11, R acceptance_twoLevelU12))
    (by fun_prop) (by measurability : MeasurableSet {p : ℝ × ℝ | p.1 = p.2})).1
  have hmap := congrArg (fun μ : Measure (ℝ × ℝ × ℝ) => μ.map
    (fun p => (p.2.1, p.2.2))) acceptance_twoLevel_recoveryPushforward
  have hproj : Measurable (fun p : ℝ × ℝ × ℝ => (p.2.1, p.2.2)) := by fun_prop
  have htriple : Measurable (fun R : ↥(chaseEscapeBoundary {[], [1]}) → ℝ =>
      (R acceptance_twoLevelU2, R acceptance_twoLevelU11, R acceptance_twoLevelU12)) := by
    fun_prop
  have hclock : Measurable (fun c : Address → ℝ =>
      (c [], c [] + c [1], c [] + c [1])) := by fun_prop
  rw [Measure.map_map hproj htriple, Measure.map_map hproj hclock] at hmap
  have hmap' : (chaseEscapeRecoveryVectorLaw {[], [1]}).map
      (fun R => (R acceptance_twoLevelU11, R acceptance_twoLevelU12)) =
      chaseEscapeRecoveryClockLaw.map (fun c => (c [] + c [1], c [] + c [1])) := by
    simpa only [Function.comp_def] using hmap
  rw [hmap']
  rw [ae_map_iff (by fun_prop)
    (by measurability : MeasurableSet {p : ℝ × ℝ | p.1 = p.2})]
  filter_upwards with c
  rfl

example (R : ↥(chaseEscapeBoundary {[], [1]}) → ℝ) :
    (chaseEscapeBoundaryBranchLaw {[], [1]}).map (fun z u =>
        if (z u).1 < R u then totalSurvivingProgeny (R u - (z u).1) (z u).2 else 0) =
      Measure.pi (fun u : ↥(chaseEscapeBoundary {[], [1]}) =>
        ((expMeasure (sharedShiftCriticalRate 2)).prod
          (fieldLaw sharedShiftCriticalBinaryLaw)).map (fun z : ℝ × ReproductionField =>
            if z.1 < R u then totalSurvivingProgeny (R u - z.1) z.2 else 0)) :=
  chaseEscape_conditional_descendant_independence _ R

example (ω : ReproductionField) : ∀ᵐ e ∂expMeasure (sharedShiftCriticalRate 2),
    (if e < 0 then totalSurvivingProgeny (0 - e) ω else 0) = 0 := by
  have hnonneg : ∀ᵐ e ∂expMeasure (sharedShiftCriticalRate 2), 0 ≤ e := by
    have := isProbabilityMeasure_expMeasure
      (sharedShiftCriticalRate_pos (d := 2) (by norm_num))
    rw [ae_iff]
    have hset : {s : ℝ | ¬0 ≤ s} = Set.Iio 0 := by
      ext s
      simp
    rw [hset]
    change (volume.withDensity (exponentialPDF (sharedShiftCriticalRate 2))) (Set.Iio 0) = 0
    rw [withDensity_apply _ measurableSet_Iio, lintegral_exponentialPDF_of_nonpos le_rfl]
  filter_upwards [hnonneg] with e he
  simp [not_lt_of_ge he]

example (A : Finset Address) (hA : IsChaseEscapeInitialSet A) :
    (chaseEscapeBoundary A).Nonempty := by
  obtain ⟨u, hu, hmax⟩ := A.exists_max_image List.length ⟨[], hA.1⟩
  refine ⟨u ++ [1], Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
  · exact Finset.mem_biUnion.mpr ⟨u, hu, by simp⟩
  · intro hmem
    have hle := hmax (u ++ [1]) hmem
    simp only [List.length_append, List.length_singleton] at hle
    omega

end BGW.BranchingRandomWalk
