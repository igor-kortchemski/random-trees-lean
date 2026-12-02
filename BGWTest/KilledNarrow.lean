/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.Killed
public import BGW.BranchingRandomWalk.ExponentialMoments
public import BGW.Probability.ExponentialResidual

/-!
# Narrow consumer for the killed branching random walk

These examples exercise path endpoints, zero contact, permanent killing, measurable filtered
generations, deterministic many-to-one formulas, sibling dependence, and the shared clock of
[Kortchemski2013].
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

example : pathPositions 3 (![4, -2] : Fin 2 → ℝ) 0 = 3 := by
  rw [pathPositions_zero]

example : pathPositions 3 (![4, -2] : Fin 2 → ℝ) (Fin.last 2) = 5 := by
  rw [pathPositions_last]
  norm_num [Fin.sum_univ_succ]

example : SurvivingPath 0 (Fin.elim0 : Fin 0 → ℝ) := by
  rw [survivingPath_empty_iff]

example : ¬SurvivingPath (-1) (Fin.elim0 : Fin 0 → ℝ) := by
  rw [survivingPath_empty_iff]
  norm_num

example (ω : ReproductionField) : SurvivesAt 0 ω [] := by
  rw [survivesAt_nil_iff]

example (ω : ReproductionField) : ¬SurvivesAt (-1) ω [] := by
  rw [survivesAt_nil_iff]
  norm_num

example (x : ℝ) : Measurable (fun z : Fin 2 → ℝ => pathPositions x z) :=
  measurable_pathPositions x 2

example (x : ℝ) : MeasurableSet {y : Fin 2 → ℝ | SurvivingPath x y} :=
  measurableSet_survivingPath x 2

example (x : ℝ) (u : Address) : MeasurableSet {ω : ReproductionField | SurvivesAt x ω u} :=
  measurableSet_survivesAt x u

example : SurvivingPath 0 (![1, -1, 2] : Fin 3 → ℝ) := by
  intro k
  fin_cases k <;> norm_num [pathPositions, Fin.partialSum, List.sum_ofFn]

example : ¬SurvivingPath 0 (![-1, 2] : Fin 2 → ℝ) := by
  intro h
  have h1 := h ⟨1, by norm_num⟩
  norm_num [pathPositions, Fin.partialSum, List.sum_ofFn] at h1

example (x : ℝ) (ω : ReproductionField) (n : ℕ) (u : Address)
    (hu : u ∈ survivingGeneration x ω n) : u ∈ generation (tree ω) n :=
  ((mem_survivingGeneration x ω n u).mp hu).1

example (x : ℝ) (n : ℕ) :
    Measurable (fun ω : ReproductionField => survivingGeneration x ω n) :=
  measurable_survivingGeneration x n

example (x : ℝ) (n : ℕ) :
    Measurable (fun ω : ReproductionField => (survivingGeneration x ω n).card) :=
  measurable_card_survivingGeneration x n

example (ω : ReproductionField) : survivingGeneration 2 ω 0 = {[]} := by
  rw [survivingGeneration_zero]
  norm_num

example (ω : ReproductionField) : survivingGeneration 0 ω 0 = {[]} := by
  rw [survivingGeneration_zero]
  norm_num

example (ω : ReproductionField) : survivingGeneration (-1) ω 0 = ∅ := by
  rw [survivingGeneration_zero]
  norm_num

example :
    let ω : ReproductionField := fun _ => ofActive 2 ![-1, 2]
    [1, 2] ∈ generation (tree ω) 2 ∧
      position 0 ω ([1, 2].take 0) = 0 ∧
      position 0 ω ([1, 2].take 1) = -1 ∧
      position 0 ω ([1, 2].take 2) = 1 ∧
      [1, 2] ∉ survivingGeneration 0 ω 2 := by
  let ω : ReproductionField := fun _ => ofActive 2 ![-1, 2]
  have hpresent : [1, 2] ∈ generation (tree ω) 2 := by
    norm_num [mem_generation, Present, tree, degree, child, prune, pruneRaw, ω]
  have hinc : increments ω [1, 2] = ![-1, 2] := by
    simp only [increments_cons, increments_nil, ω, subfield]
    norm_num [ofActive_displacement]
    rfl
  have hroot : position 0 ω ([1, 2].take 0) = 0 := by
    calc
      _ = pathPositions 0 (increments ω [1, 2]) 0 :=
        position_take_eq_pathPositions 0 ω [1, 2] 0
      _ = 0 := pathPositions_zero 0 _
  have hpos : position 0 ω ([1, 2].take 1) = -1 := by
    rw [position_take_eq_pathPositions 0 ω [1, 2] ⟨1, by norm_num⟩, hinc]
    norm_num [pathPositions, Fin.partialSum, List.sum_ofFn]
  have hend : position 0 ω ([1, 2].take 2) = 1 := by
    calc
      _ = pathPositions 0 (increments ω [1, 2]) (Fin.last 2) :=
        position_take_eq_pathPositions 0 ω [1, 2] (Fin.last 2)
      _ = 1 := by
        rw [hinc]
        change pathPositions 0 (![-1, 2] : Fin 2 → ℝ) (Fin.last 2) = 1
        rw [pathPositions_last]
        norm_num [Fin.sum_univ_succ]
  have hmem : [1, 2] ∉ survivingGeneration 0 ω 2 := by
    rw [mem_survivingGeneration]
    intro h
    have h1 : 0 ≤ position 0 ω ([1, 2].take 1) := h.2 ⟨1, by norm_num⟩
    rw [hpos] at h1
    norm_num at h1
  exact ⟨hpresent, hroot, hpos, hend, hmem⟩


example : intensity (Measure.dirac (ofActive 1 ![-1])) = Measure.dirac (-1) := by
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_intensity _ hg]
  simp only [lintegral_dirac]
  change (∑ i : Fin 1, g ((ofActive 1 ![-1]).2 i.val)) = g (-1)
  rw [Fin.sum_univ_one]
  norm_num [ofActive_displacement]

example : pathIntensity (Measure.dirac (ofActive 1 ![-1])) 2 =
    Measure.dirac (![-1, -1] : Fin 2 → ℝ) := by
  have hi : intensity (Measure.dirac (ofActive 1 ![-1])) = Measure.dirac (-1) := by
    apply Measure.ext_of_lintegral
    intro g hg
    rw [lintegral_intensity _ hg]
    simp only [lintegral_dirac]
    change (∑ i : Fin 1, g ((ofActive 1 ![-1]).2 i.val)) = g (-1)
    rw [Fin.sum_univ_one]
    norm_num [ofActive_displacement]
  rw [pathIntensity_succ, pathIntensity_succ, pathIntensity_zero, hi]
  rw [Measure.dirac_prod_dirac]
  simp only [Measure.map_dirac]
  rw [Measure.dirac_prod_dirac]
  simp only [Measure.map_dirac]
  rfl


private def oneNegField : ReproductionField := fun _ => ofActive 1 ![-1]

private theorem oneNeg_generation : generation (tree oneNegField) 2 = {[1, 1]} := by
  norm_num [generation, tree, oneNegField, prune, pruneRaw, child, degree, ofActive]

private theorem oneNegPathIntensity :
    pathIntensity (Measure.dirac (ofActive 1 ![-1])) 2 =
      Measure.dirac (![-1, -1] : Fin 2 → ℝ) := by
  have hi : intensity (Measure.dirac (ofActive 1 ![-1])) = Measure.dirac (-1) := by
    apply Measure.ext_of_lintegral
    intro g hg
    rw [lintegral_intensity _ hg]
    simp only [lintegral_dirac]
    change (∑ i : Fin 1, g ((ofActive 1 ![-1]).2 i.val)) = g (-1)
    rw [Fin.sum_univ_one]
    norm_num [ofActive_displacement]
  rw [pathIntensity_succ, pathIntensity_succ, pathIntensity_zero, hi]
  rw [Measure.dirac_prod_dirac]
  simp only [Measure.map_dirac]
  rw [Measure.dirac_prod_dirac]
  simp only [Measure.map_dirac]
  rfl

private theorem oneNeg_surviving_two : survivingGeneration 2 oneNegField 2 = {[1, 1]} := by
  classical
  rw [survivingGeneration, oneNeg_generation]
  have hs : SurvivesAt 2 oneNegField [1, 1] := by
    intro k
    fin_cases k <;> norm_num [position, oneNegField, subfield, ofActive_displacement]
  simp [hs]

example :
    (∫⁻ ω, (survivingGeneration 2 ω 2).attach.sum (fun _ =>
      (1 : ℝ≥0∞)) ∂fieldLaw (Measure.dirac (ofActive 1 ![-1]))) = 1 := by
  have h := lintegral_sum_survivingGeneration (Measure.dirac (ofActive 1 ![-1])) 2 2
    (G := fun _ => 1) measurable_const
  rw [oneNegPathIntensity] at h
  have hs : SurvivingPath 2 (![-1, -1] : Fin 2 → ℝ) := by
    intro k
    fin_cases k <;> norm_num [pathPositions, Fin.partialSum, List.sum_ofFn]
  simpa [fieldLaw, Measure.infinitePi_dirac, oneNegField, oneNeg_surviving_two,
    Measure.dirac_apply, hs] using h

example :
    (∫⁻ ω, (survivingGeneration 2 ω 2).card
      ∂fieldLaw (Measure.dirac (ofActive 1 ![-1]))) = 1 := by
  rw [lintegral_card_survivingGeneration, oneNegPathIntensity]
  have hs : SurvivingPath 2 (![-1, -1] : Fin 2 → ℝ) := by
    intro k
    fin_cases k <;> norm_num [pathPositions, Fin.partialSum, List.sum_ofFn]
  simp [hs]


private theorem not_surviving_oneNegPath_of_lt_two {x : ℝ} (hx : x < 2) :
    ¬SurvivingPath x (![-1, -1] : Fin 2 → ℝ) := by
  intro h
  have hlast := h (Fin.last 2)
  rw [pathPositions_last] at hlast
  norm_num [Fin.sum_univ_succ] at hlast
  linarith

private theorem oneNeg_surviving_empty_of_lt_two {x : ℝ} (hx : x < 2) :
    survivingGeneration x oneNegField 2 = ∅ := by
  classical
  rw [survivingGeneration, oneNeg_generation]
  have hinc : increments oneNegField [1, 1] = ![-1, -1] := by
    simp only [increments_cons, increments_nil, oneNegField, subfield]
    norm_num [ofActive_displacement]
    rfl
  have hnot : ¬SurvivesAt x oneNegField [1, 1] := by
    rw [survivesAt_iff_survivingPath, hinc]
    exact not_surviving_oneNegPath_of_lt_two hx
  simp [hnot]

example :
    (∫⁻ ω, (survivingGeneration 1 ω 2).attach.sum (fun _ =>
      (1 : ℝ≥0∞)) ∂fieldLaw (Measure.dirac (ofActive 1 ![-1]))) = 0 := by
  have h := lintegral_sum_survivingGeneration (Measure.dirac (ofActive 1 ![-1])) 2 1
    (G := fun _ => 1) measurable_const
  rw [oneNegPathIntensity] at h
  have hs := not_surviving_oneNegPath_of_lt_two (show (1 : ℝ) < 2 by norm_num)
  simpa [fieldLaw, Measure.infinitePi_dirac, oneNegField,
    oneNeg_surviving_empty_of_lt_two (show (1 : ℝ) < 2 by norm_num),
    Measure.dirac_apply, hs] using h

example :
    (∫⁻ ω, (survivingGeneration 1 ω 2).card
      ∂fieldLaw (Measure.dirac (ofActive 1 ![-1]))) = 0 := by
  rw [lintegral_card_survivingGeneration, oneNegPathIntensity]
  have hs := not_surviving_oneNegPath_of_lt_two (show (1 : ℝ) < 2 by norm_num)
  simp [Measure.dirac_apply, hs]

example :
    (∫⁻ ω, (survivingGeneration 0 ω 2).attach.sum (fun _ =>
      (1 : ℝ≥0∞)) ∂fieldLaw (Measure.dirac (ofActive 1 ![-1]))) = 0 := by
  have h := lintegral_sum_survivingGeneration (Measure.dirac (ofActive 1 ![-1])) 2 0
    (G := fun _ => 1) measurable_const
  rw [oneNegPathIntensity] at h
  have hs := not_surviving_oneNegPath_of_lt_two (show (0 : ℝ) < 2 by norm_num)
  simpa [fieldLaw, Measure.infinitePi_dirac, oneNegField,
    oneNeg_surviving_empty_of_lt_two (show (0 : ℝ) < 2 by norm_num),
    Measure.dirac_apply, hs] using h

example :
    (∫⁻ ω, (survivingGeneration 0 ω 2).card
      ∂fieldLaw (Measure.dirac (ofActive 1 ![-1]))) = 0 := by
  rw [lintegral_card_survivingGeneration, oneNegPathIntensity]
  have hs := not_surviving_oneNegPath_of_lt_two (show (0 : ℝ) < 2 by norm_num)
  simp [Measure.dirac_apply, hs]


private theorem recoveryIntensity :
    intensity (Measure.dirac (ofActive 2 ![-1, 1])) =
      Measure.dirac (-1) + Measure.dirac 1 := by
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_intensity _ hg]
  simp only [lintegral_dirac, lintegral_add_measure]
  change (∑ i : Fin 2, g ((ofActive 2 ![-1, 1]).2 i.val)) = g (-1) + g 1
  rw [Fin.sum_univ_two]
  norm_num [ofActive_displacement]

private theorem recoveryPathIntensity :
    pathIntensity (Measure.dirac (ofActive 2 ![-1, 1])) 2 =
      (Measure.dirac (![-1, -1] : Fin 2 → ℝ) + Measure.dirac (![-1, 1] : Fin 2 → ℝ)) +
        (Measure.dirac (![1, -1] : Fin 2 → ℝ) + Measure.dirac (![1, 1] : Fin 2 → ℝ)) := by
  rw [pathIntensity_succ, pathIntensity_succ, pathIntensity_zero, recoveryIntensity]
  simp only [Measure.dirac_prod_dirac, Measure.add_prod]
  simp only [Measure.map_add _ _
    (f := fun p : ℝ × (Fin 0 → ℝ) => (Fin.cons p.1 p.2 : Fin 1 → ℝ)) (by fun_prop),
    Measure.map_dirac]
  simp only [Measure.prod_add, Measure.map_add _ _
    (f := fun p : ℝ × (Fin 1 → ℝ) => (Fin.cons p.1 p.2 : Fin 2 → ℝ)) (by fun_prop)]
  simp only [Measure.dirac_prod_dirac, Measure.map_dirac]
  rfl


private def recoveryField : ReproductionField := fun _ => ofActive 2 ![-1, 1]

private theorem recovery_generation : generation (tree recoveryField) 2 =
    {[1, 2], [2, 2], [2, 1], [1, 1]} := by
  norm_num [generation, tree, recoveryField, prune, pruneRaw, child, degree, ofActive,
    Finset.range_add_one]

private theorem not_surviving_negOneOne :
    ¬SurvivingPath 0 (![-1, 1] : Fin 2 → ℝ) := by
  intro h
  have h1 := h ⟨1, by norm_num⟩
  norm_num [pathPositions, Fin.partialSum, List.sum_ofFn] at h1

private theorem surviving_oneNegOne : SurvivingPath 0 (![1, -1] : Fin 2 → ℝ) := by
  intro k
  fin_cases k <;> norm_num [pathPositions, Fin.partialSum, List.sum_ofFn]

private theorem surviving_oneOne : SurvivingPath 0 (![1, 1] : Fin 2 → ℝ) := by
  intro k
  fin_cases k <;> norm_num [pathPositions, Fin.partialSum, List.sum_ofFn]

private theorem recovery_survivingGeneration :
    survivingGeneration 0 recoveryField 2 = {[2, 2], [2, 1]} := by
  classical
  rw [survivingGeneration, recovery_generation]
  have h11 : ¬SurvivesAt 0 recoveryField [1, 1] := by
    rw [survivesAt_iff_survivingPath]
    have hinc : increments recoveryField [1, 1] = ![-1, -1] := by
      simp only [increments_cons, increments_nil, recoveryField, subfield]
      norm_num [ofActive_displacement]
      rfl
    rw [hinc]
    exact not_surviving_oneNegPath_of_lt_two (by norm_num)
  have h12 : ¬SurvivesAt 0 recoveryField [1, 2] := by
    rw [survivesAt_iff_survivingPath]
    have hinc : increments recoveryField [1, 2] = ![-1, 1] := by
      simp only [increments_cons, increments_nil, recoveryField, subfield]
      norm_num [ofActive_displacement]
      rfl
    rw [hinc]
    exact not_surviving_negOneOne
  have h21 : SurvivesAt 0 recoveryField [2, 1] := by
    rw [survivesAt_iff_survivingPath]
    have hinc : increments recoveryField [2, 1] = ![1, -1] := by
      simp only [increments_cons, increments_nil, recoveryField, subfield]
      norm_num [ofActive_displacement]
      rfl
    rw [hinc]
    exact surviving_oneNegOne
  have h22 : SurvivesAt 0 recoveryField [2, 2] := by
    rw [survivesAt_iff_survivingPath]
    have hinc : increments recoveryField [2, 2] = ![1, 1] := by
      simp only [increments_cons, increments_nil, recoveryField, subfield]
      norm_num [ofActive_displacement]
      rfl
    rw [hinc]
    exact surviving_oneOne
  simp only [Finset.filter_insert]
  rw [ite_eq_right h12, ite_eq_left h22, ite_eq_left h21,
    Finset.filter_singleton, ite_eq_right h11]
  simp

example :
    (∫⁻ ω, (survivingGeneration 0 ω 2).attach.sum (fun _ =>
      (1 : ℝ≥0∞)) ∂fieldLaw (Measure.dirac (ofActive 2 ![-1, 1]))) = 2 := by
  have h := lintegral_sum_survivingGeneration (Measure.dirac (ofActive 2 ![-1, 1])) 2 0
    (G := fun _ => 1) measurable_const
  rw [recoveryPathIntensity] at h
  have h11 := not_surviving_oneNegPath_of_lt_two (show (0 : ℝ) < 2 by norm_num)
  simp [fieldLaw, Measure.infinitePi_dirac, Measure.dirac_apply,
    Set.indicator, h11, not_surviving_negOneOne, surviving_oneNegOne,
    surviving_oneOne] at h
  norm_num at h
  simpa [fieldLaw, Measure.infinitePi_dirac, recoveryField, recovery_survivingGeneration] using h

example :
    (∫⁻ ω, (survivingGeneration 0 ω 2).card
      ∂fieldLaw (Measure.dirac (ofActive 2 ![-1, 1]))) = 2 := by
  rw [lintegral_card_survivingGeneration, recoveryPathIntensity]
  have h11 := not_surviving_oneNegPath_of_lt_two (show (0 : ℝ) < 2 by norm_num)
  simp [Measure.dirac_apply, h11, not_surviving_negOneOne, surviving_oneNegOne,
    surviving_oneOne]
  norm_num


/-- Fair siblings sharing the same sign, used to test dependence in the narrow consumer. -/
private def depLaw : Measure Reproduction :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (ofActive 2 ![-1, -1]) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac (ofActive 2 ![1, 1])

/-- Independent fair sibling signs with the same one-path intensity as `depLaw`. -/
private def indLaw : Measure Reproduction :=
  (1 / 4 : ℝ≥0∞) • Measure.dirac (ofActive 2 ![-1, -1]) +
    (1 / 4 : ℝ≥0∞) • Measure.dirac (ofActive 2 ![-1, 1]) +
      (1 / 4 : ℝ≥0∞) • Measure.dirac (ofActive 2 ![1, -1]) +
        (1 / 4 : ℝ≥0∞) • Measure.dirac (ofActive 2 ![1, 1])

private theorem depLaw_probability : IsProbabilityMeasure depLaw := by
  constructor
  simp [depLaw]
  rw [show (2⁻¹ + 2⁻¹ : ℝ≥0∞) = 2 * 2⁻¹ by ring]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

private theorem indLaw_probability : IsProbabilityMeasure indLaw := by
  constructor
  simp [indLaw]
  rw [show (4⁻¹ + 4⁻¹ + 4⁻¹ + 4⁻¹ : ℝ≥0∞) = 4 * 4⁻¹ by ring]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

private local instance depLaw_prob_inst : IsProbabilityMeasure depLaw := depLaw_probability
private local instance indLaw_prob_inst : IsProbabilityMeasure indLaw := indLaw_probability

private theorem intensity_dep_ind : intensity depLaw = intensity indLaw := by
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_intensity _ hg, lintegral_intensity _ hg]
  simp only [depLaw, indLaw, lintegral_add_measure, lintegral_smul_measure,
    lintegral_dirac, smul_eq_mul]
  change (1 / 2 : ℝ≥0∞) * (∑ i : Fin 2, g ((ofActive 2 ![-1, -1]).2 i.val)) +
      (1 / 2 : ℝ≥0∞) * (∑ i : Fin 2, g ((ofActive 2 ![1, 1]).2 i.val)) =
    (1 / 4 : ℝ≥0∞) * (∑ i : Fin 2, g ((ofActive 2 ![-1, -1]).2 i.val)) +
      (1 / 4 : ℝ≥0∞) * (∑ i : Fin 2, g ((ofActive 2 ![-1, 1]).2 i.val)) +
        (1 / 4 : ℝ≥0∞) * (∑ i : Fin 2, g ((ofActive 2 ![1, -1]).2 i.val)) +
          (1 / 4 : ℝ≥0∞) * (∑ i : Fin 2, g ((ofActive 2 ![1, 1]).2 i.val))
  simp only [Fin.sum_univ_two]
  norm_num [ofActive_displacement]
  have h2 (a : ℝ≥0∞) : 2⁻¹ * a * 2 = a := by
    calc
      _ = (2 * 2⁻¹) * a := by ring
      _ = a := by rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have h4 (a : ℝ≥0∞) : a * 4⁻¹ * 4 = a := by
    calc
      _ = (4 * 4⁻¹) * a := by ring
      _ = a := by rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  ring_nf
  rw [h2, h2, h4, h4]

example (n : ℕ) (x : ℝ) {G : (Fin n → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ ω, (survivingGeneration x ω n).attach.sum (fun u =>
      G (incrementsOfMem ω
        ((mem_survivingGeneration x ω n u.val).mp u.property).1)) ∂fieldLaw depLaw) =
      ∫⁻ ω, (survivingGeneration x ω n).attach.sum (fun u =>
        G (incrementsOfMem ω
          ((mem_survivingGeneration x ω n u.val).mp u.property).1)) ∂fieldLaw indLaw := by
  rw [lintegral_sum_survivingGeneration depLaw n x hG,
    lintegral_sum_survivingGeneration indLaw n x hG,
    pathIntensity_congr intensity_dep_ind n]

example (n : ℕ) (x : ℝ) :
    (∫⁻ ω, (survivingGeneration x ω n).card ∂fieldLaw depLaw) =
      ∫⁻ ω, (survivingGeneration x ω n).card ∂fieldLaw indLaw := by
  rw [lintegral_card_survivingGeneration, lintegral_card_survivingGeneration,
    pathIntensity_congr intensity_dep_ind n]

private theorem joint_positions (L : Measure Reproduction) [IsProbabilityMeasure L] :
    fieldLaw L {ω | position 0 ω [1] = position 0 ω [2]} =
      L {r | r.2 0 = r.2 1} := by
  have hset : MeasurableSet {r : Reproduction | r.2 0 = r.2 1} :=
    measurableSet_eq_fun ((measurable_pi_apply 0).comp measurable_snd)
      ((measurable_pi_apply 1).comp measurable_snd)
  have he : {ω : ReproductionField | position 0 ω [1] = position 0 ω [2]} =
      (fun ω => ω []) ⁻¹' {r | r.2 0 = r.2 1} := by
    ext ω
    simp [position]
  rw [he, ← Measure.map_apply (measurable_pi_apply []) hset, fieldLaw_map_root]

example : fieldLaw depLaw {ω | position 0 ω [1] = position 0 ω [2]} = 1 := by
  rw [joint_positions]
  simp [depLaw, ofActive_displacement]
  rw [show (2⁻¹ + 2⁻¹ : ℝ≥0∞) = 2 * 2⁻¹ by ring]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

example : fieldLaw indLaw {ω | position 0 ω [1] = position 0 ω [2]} = 1 / 2 := by
  rw [joint_positions]
  simp [indLaw, ofActive_displacement, Set.indicator]
  norm_num
  change (4⁻¹ + 4⁻¹ : ℝ≥0∞) = 2⁻¹
  rw [show (4⁻¹ + 4⁻¹ : ℝ≥0∞) = 2 * 4⁻¹ by ring,
    show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  rw [show (2 : ℝ≥0∞) * (2⁻¹ * 2⁻¹) = (2 * 2⁻¹) * 2⁻¹ by ring,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]


open BGW.Probability

example :
    letI : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
      isProbabilityMeasure_expMeasure zero_lt_one
    (∫⁻ ω, (survivingGeneration 0 ω 1).card
      ∂fieldLaw (sharedShiftLaw (Measure.dirac 2) (expMeasure 1) (expMeasure 1))) =
      pathIntensity (sharedShiftLaw (Measure.dirac 2) (expMeasure 1) (expMeasure 1)) 1
        {y | SurvivingPath 0 y} := by
  rw [lintegral_card_survivingGeneration]

private def clockVector (p : ℝ × (ℕ → ℝ)) : Fin 3 → ℝ := ![p.1, p.2 0, p.2 1]

private theorem pairClockLaw (ξ : Measure ℝ) [IsProbabilityMeasure ξ] :
    (Measure.infinitePi (fun _ : ℕ => ξ)).map
      (fun (y : ℕ → ℝ) (i : Fin 2) => y i.val) = Measure.pi ![ξ, ξ] := by
  have h := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => ξ)
    (f := fun i : Fin 2 => i.val) Fin.val_injective
  have hvec : Measure.pi (fun _ : Fin 2 => ξ) = Measure.pi ![ξ, ξ] := by
    congr 1
    funext i
    fin_cases i <;> rfl
  exact (h.trans (Measure.infinitePi_eq_pi (fun _ : Fin 2 => ξ))).trans hvec

private theorem clockVector_law (η ξ : Measure ℝ)
    [IsProbabilityMeasure η] [IsProbabilityMeasure ξ] :
    (η.prod (Measure.infinitePi fun _ : ℕ => ξ)).map clockVector =
      Measure.pi ![η, ξ, ξ] := by
  let rates : Fin 3 → Measure ℝ := ![η, ξ, ξ]
  let _ : ∀ i, IsProbabilityMeasure (rates i) := by
    intro i
    fin_cases i
    · change IsProbabilityMeasure η
      infer_instance
    · change IsProbabilityMeasure ξ
      infer_instance
    · change IsProbabilityMeasure ξ
      infer_instance
  have hsplit : Measure.pi rates =
      (η.prod (Measure.pi ![ξ, ξ])).map (fun p => Fin.cons p.1 p.2) := by
    have h := (measurePreserving_piFinSuccAbove rates 0).symm.map_eq
    simpa [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, rates] using h.symm
  change _ = Measure.pi rates
  rw [hsplit]
  unfold clockVector
  have hfun : (fun p : ℝ × (ℕ → ℝ) => (![p.1, p.2 0, p.2 1] : Fin 3 → ℝ)) =
      (fun q : ℝ × (Fin 2 → ℝ) => Fin.cons q.1 q.2) ∘
        Prod.map id (fun (y : ℕ → ℝ) (i : Fin 2) => y i.val) := by
    funext p i
    fin_cases i <;> rfl
  rw [hfun, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id, pairClockLaw]

private theorem sharedShiftLaw_dirac (k : ℕ) (η ξ : Measure ℝ)
    [IsProbabilityMeasure η] [IsProbabilityMeasure ξ] :
    sharedShiftLaw (Measure.dirac k) η ξ =
      (η.prod (Measure.infinitePi fun _ : ℕ => ξ)).map
        (fun p : ℝ × (ℕ → ℝ) => (k, fun i => p.1 - p.2 i)) := by
  unfold sharedShiftLaw
  calc
    _ = ((((Measure.dirac k).prod η).prod
        (Measure.infinitePi fun _ : ℕ => ξ)).map MeasurableEquiv.prodAssoc).map
        (fun p : ℕ × (ℝ × (ℕ → ℝ)) =>
          (p.1, fun i => p.2.1 - p.2.2 i)) := by
      rw [Measure.map_map (by fun_prop) MeasurableEquiv.prodAssoc.measurable]
      rfl
    _ = _ := by
      rw [Measure.prodAssoc_prod, Measure.dirac_prod,
        Measure.map_map (by fun_prop) (by fun_prop)]
      rfl

private theorem shared_root_both (L : Measure Reproduction) [IsProbabilityMeasure L] :
    fieldLaw L {ω | SurvivesAt 0 ω [1] ∧ SurvivesAt 0 ω [2]} =
      L {r | 0 ≤ r.2 0 ∧ 0 ≤ r.2 1} := by
  have hset : MeasurableSet {r : Reproduction | 0 ≤ r.2 0 ∧ 0 ≤ r.2 1} :=
    (measurableSet_le measurable_const ((measurable_pi_apply 0).comp measurable_snd)).inter
      (measurableSet_le measurable_const ((measurable_pi_apply 1).comp measurable_snd))
  have hone (ω : ReproductionField) (j : ℕ) :
      SurvivesAt 0 ω [j] ↔ 0 ≤ (ω []).2 (j - 1) := by
    constructor
    · intro h
      have h1 := h ⟨1, by norm_num⟩
      simpa [position] using h1
    · intro h k
      fin_cases k
      · simp
      · simpa [position] using h
  have he : {ω : ReproductionField | SurvivesAt 0 ω [1] ∧ SurvivesAt 0 ω [2]} =
      (fun ω => ω []) ⁻¹' {r | 0 ≤ r.2 0 ∧ 0 ≤ r.2 1} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hone]
  rw [he, ← Measure.map_apply (measurable_pi_apply []) hset, fieldLaw_map_root]

private theorem shared_root_one (L : Measure Reproduction) [IsProbabilityMeasure L] (j : ℕ) :
    fieldLaw L {ω | SurvivesAt 0 ω [j]} = L {r | 0 ≤ r.2 (j - 1)} := by
  have hset : MeasurableSet {r : Reproduction | 0 ≤ r.2 (j - 1)} :=
    measurableSet_le measurable_const ((measurable_pi_apply (j - 1)).comp measurable_snd)
  have hone (ω : ReproductionField) :
      SurvivesAt 0 ω [j] ↔ 0 ≤ (ω []).2 (j - 1) := by
    constructor
    · intro h
      have h1 := h ⟨1, by norm_num⟩
      simpa [position] using h1
    · intro h k
      fin_cases k
      · simp
      · simpa [position] using h
  have he : {ω : ReproductionField | SurvivesAt 0 ω [j]} =
      (fun ω => ω []) ⁻¹' {r | 0 ≤ r.2 (j - 1)} := by
    ext ω
    exact Set.mem_preimage.symm.trans (hone ω)
  rw [he, ← Measure.map_apply (measurable_pi_apply []) hset, fieldLaw_map_root]


local instance expOne_prob_inst : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
  isProbabilityMeasure_expMeasure zero_lt_one

private theorem shared_both_probability_one :
    fieldLaw (sharedShiftLaw (Measure.dirac 2) (expMeasure 1) (expMeasure 1))
      {ω | SurvivesAt 0 ω [1] ∧ SurvivesAt 0 ω [2]} = ENNReal.ofReal (1 / 3 : ℝ) := by
  have hset : MeasurableSet {r : Reproduction | 0 ≤ r.2 0 ∧ 0 ≤ r.2 1} :=
    (measurableSet_le measurable_const ((measurable_pi_apply 0).comp measurable_snd)).inter
      (measurableSet_le measurable_const ((measurable_pi_apply 1).comp measurable_snd))
  rw [shared_root_both, sharedShiftLaw_dirac, Measure.map_apply (by fun_prop) hset]
  have hA : MeasurableSet {t : Fin 3 → ℝ | 0 ≤ t 0 - t 1 ∧ 0 ≤ t 0 - t 2} := by
    exact (measurableSet_le measurable_const
      ((measurable_pi_apply 0).sub (measurable_pi_apply 1))).inter
      (measurableSet_le measurable_const
        ((measurable_pi_apply 0).sub (measurable_pi_apply 2)))
  have hpre : (fun p : ℝ × (ℕ → ℝ) => (2, fun i => p.1 - p.2 i)) ⁻¹'
      {r : Reproduction | 0 ≤ r.2 0 ∧ 0 ≤ r.2 1} =
      clockVector ⁻¹' {t : Fin 3 → ℝ | 0 ≤ t 0 - t 1 ∧ 0 ≤ t 0 - t 2} := by
    rfl
  rw [hpre, ← Measure.map_apply (by unfold clockVector; fun_prop) hA, clockVector_law]
  have hr : ∀ j, 0 < (![1, 1, 1] : Fin 3 → ℝ) j := by
    intro j
    fin_cases j <;> exact zero_lt_one
  have hm : Measure.pi ![expMeasure 1, expMeasure 1, expMeasure 1] =
      Measure.pi (fun j => expMeasure (![1, 1, 1] j)) := by
    congr 1
    funext j
    fin_cases j <;> rfl
  rw [hm]
  let _ : ∀ j, IsProbabilityMeasure (expMeasure (![1, 1, 1] j)) := by
    intro j
    fin_cases j <;> change IsProbabilityMeasure (expMeasure (1 : ℝ)) <;> infer_instance
  let P : Measure (Fin 3 → ℝ) := Measure.pi (fun j => expMeasure (![1, 1, 1] j))
  let _ : IsProbabilityMeasure P := by
    dsimp [P]
    infer_instance
  have hstrict (j : Fin 3) (hj : j ≠ 0) : P {t | t 0 < t j} = ENNReal.ofReal (1 / 2 : ℝ) := by
    calc
      _ = (P.map (fun t => (t 0, t j))) {z : ℝ × ℝ | z.1 < z.2} := by
        rw [Measure.map_apply (by fun_prop) (measurableSet_lt measurable_fst measurable_snd)]
        rfl
      _ = ((expMeasure 1).prod (expMeasure 1)) {z : ℝ × ℝ | z.1 < z.2} := by
        dsimp [P]
        rw [independent_two_clock_law ![1, 1, 1] hr 0 j hj]
        fin_cases j
        · exact (hj rfl).elim
        · rfl
        · rfl
      _ = _ := by
        rw [exponential_race_left zero_lt_one zero_lt_one]
        congr 1
        norm_num
  have hinter : P ({t | t 0 < t 1} ∩ {t | t 0 < t 2}) = ENNReal.ofReal (1 / 3 : ℝ) := by
    have hsetinter : {t : Fin 3 → ℝ | t 0 < t 1} ∩ {t | t 0 < t 2} = clockWins 0 := by
      ext t
      constructor
      · intro h j hj
        fin_cases j
        · exact (hj rfl).elim
        · exact h.1
        · exact h.2
      · intro h
        exact ⟨h 1 (by norm_num), h 2 (by norm_num)⟩
    rw [hsetinter]
    dsimp [P]
    rw [independent_exponential_clock_wins ![1, 1, 1] hr 0]
    congr 1
    norm_num [Fin.sum_univ_succ]
  have hsum := measure_union_add_inter (μ := P) {t | t 0 < t 1}
    (measurableSet_lt (measurable_pi_apply 0) (measurable_pi_apply 2))
  rw [hstrict 1 (by norm_num), hstrict 2 (by norm_num), hinter] at hsum
  norm_num [← ENNReal.ofReal_add (show (0 : ℝ) ≤ 1 / 2 by norm_num)] at hsum
  have hAc : {t : Fin 3 → ℝ | 0 ≤ t 0 - t 1 ∧ 0 ≤ t 0 - t 2} =
      ({t | t 0 < t 1} ∪ {t | t 0 < t 2})ᶜ := by
    ext t
    simp [not_lt, sub_nonneg]
  have hcomp := measure_add_measure_compl (μ := P)
    ((measurableSet_lt (measurable_pi_apply 0) (measurable_pi_apply 1)).union
      (measurableSet_lt (measurable_pi_apply 0) (measurable_pi_apply 2)))
  rw [measure_univ, ← hAc] at hcomp
  change P {t | 0 ≤ t 0 - t 1 ∧ 0 ≤ t 0 - t 2} = _
  exact ((ENNReal.add_right_inj (measure_ne_top P _)).mp (hsum.trans hcomp.symm)).symm

private theorem nonnegative_displacement {lam : ℝ} (hlam : 0 < lam) :
    ((expMeasure 1).prod (expMeasure lam)) {p | 0 ≤ p.1 - p.2} =
      ENNReal.ofReal (lam / (1 + lam)) := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have hnull : ((expMeasure 1).prod (expMeasure lam)) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
    rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
    have hsingle : ∀ x : ℝ, {y : ℝ | x = y} = {x} := by
      intro x
      ext y
      simp [eq_comm]
    have hns : NullSingletonClass (expMeasure lam) := by
      change NullSingletonClass (volume.withDensity (gammaPDF 1 lam))
      infer_instance
    simp only [Set.preimage_ofPred_eq, hsingle, measure_singleton, lintegral_zero]
  have hne : ∀ᵐ p ∂(expMeasure 1).prod (expMeasure lam), p.1 ≠ p.2 := by
    rw [ae_iff]
    simpa only [not_not] using hnull
  calc
    _ = ((expMeasure 1).prod (expMeasure lam)) {p : ℝ × ℝ | p.2 < p.1} := by
      apply measure_congr
      filter_upwards [hne] with p hp
      apply propext
      exact ⟨fun h => lt_of_le_of_ne (sub_nonneg.mp h) hp.symm, fun h => sub_nonneg.mpr h.le⟩
    _ = _ := exponential_race_right zero_lt_one hlam

private theorem shared_one_probability {lam : ℝ} (hlam : 0 < lam) (j : ℕ) :
    letI : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
      isProbabilityMeasure_expMeasure zero_lt_one
    letI : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
    fieldLaw (sharedShiftLaw (Measure.dirac 2) (expMeasure 1) (expMeasure lam))
      {ω | SurvivesAt 0 ω [j + 1]} = ENNReal.ofReal (lam / (1 + lam)) := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have hset : MeasurableSet {r : Reproduction | 0 ≤ r.2 j} :=
    measurableSet_le measurable_const ((measurable_pi_apply j).comp measurable_snd)
  rw [shared_root_one, sharedShiftLaw_dirac]
  simp only [Nat.add_sub_cancel]
  rw [Measure.map_apply (by fun_prop) hset]
  have hA : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1 - p.2} :=
    measurableSet_le measurable_const (measurable_fst.sub measurable_snd)
  have hpair : ((expMeasure 1).prod
      (Measure.infinitePi fun _ : ℕ => expMeasure lam)).map (fun p => (p.1, p.2 j)) =
      (expMeasure 1).prod (expMeasure lam) := by
    change ((expMeasure 1).prod (Measure.infinitePi fun _ : ℕ => expMeasure lam)).map
      (Prod.map id (fun y => y j)) = _
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_pi_apply j),
      Measure.map_id, (measurePreserving_eval_infinitePi
        (fun _ : ℕ => expMeasure lam) j).map_eq]
  rw [show (fun p : ℝ × (ℕ → ℝ) => (2, fun i => p.1 - p.2 i)) ⁻¹'
      {r : Reproduction | 0 ≤ r.2 j} =
      (fun p : ℝ × (ℕ → ℝ) => (p.1, p.2 j)) ⁻¹'
        {p : ℝ × ℝ | 0 ≤ p.1 - p.2} from rfl,
    ← Measure.map_apply (by fun_prop) hA, hpair]
  exact nonnegative_displacement hlam

example : fieldLaw (sharedShiftLaw (Measure.dirac 2) (expMeasure 1) (expMeasure 1))
    {ω | SurvivesAt 0 ω [1] ∧ SurvivesAt 0 ω [2]} = ENNReal.ofReal (1 / 3 : ℝ) := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  exact shared_both_probability_one

example :
    (fieldLaw (sharedShiftLaw (Measure.dirac 2) (expMeasure 1) (expMeasure 1))
      {ω | SurvivesAt 0 ω [1]}) *
      (fieldLaw (sharedShiftLaw (Measure.dirac 2) (expMeasure 1) (expMeasure 1))
        {ω | SurvivesAt 0 ω [2]}) = ENNReal.ofReal (1 / 4 : ℝ) := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  rw [shared_one_probability zero_lt_one 0, shared_one_probability zero_lt_one 1]
  norm_num only [show (1 : ℝ) + 1 = 2 by norm_num]
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  congr 1
  norm_num

private theorem pathIntensity_one_zero (L : Measure Reproduction) [IsProbabilityMeasure L] :
    pathIntensity L 1 {y | SurvivingPath 0 y} = intensity L {z | 0 ≤ z} := by
  rw [pathIntensity_succ, pathIntensity_zero, Measure.prod_dirac,
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_apply (by fun_prop) (measurableSet_survivingPath 0 1)]
  congr 1
  ext z
  constructor
  · intro h
    have h1 := h ⟨1, by norm_num⟩
    norm_num [pathPositions, Fin.partialSum] at h1
    exact h1
  · intro hz k
    fin_cases k
    · simp
    · norm_num [pathPositions, Fin.partialSum]
      exact hz

example {lam : ℝ} (hlam : 0 < lam) :
    letI : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
      isProbabilityMeasure_expMeasure zero_lt_one
    letI : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
    (∫⁻ ω, (survivingGeneration 0 ω 1).card
      ∂fieldLaw (sharedShiftLaw (Measure.dirac 1) (expMeasure 1) (expMeasure lam))) =
        ENNReal.ofReal (lam / (1 + lam)) := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  rw [lintegral_card_survivingGeneration, pathIntensity_one_zero,
    intensity_sharedShiftLaw, Measure.smul_apply, smul_eq_mul]
  rw [Measure.map_apply (s := {z : ℝ | 0 ≤ z}) (f := fun p : ℝ × ℝ => p.1 - p.2)
    (by fun_prop)
    (measurableSet_le measurable_const measurable_id)]
  change offspringMean (Measure.dirac 1) *
    ((expMeasure 1).prod (expMeasure lam)) {p | 0 ≤ p.1 - p.2} = _
  rw [nonnegative_displacement hlam]
  simp [offspringMean]

example {G : (Fin 1 → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    letI : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
      isProbabilityMeasure_expMeasure zero_lt_one
    (∫⁻ ω, (survivingGeneration 0 ω 1).attach.sum (fun u =>
        G (incrementsOfMem ω
          ((mem_survivingGeneration 0 ω 1 u.val).mp u.property).1))
      ∂fieldLaw (sharedShiftLaw (Measure.dirac 2) (expMeasure 1) (expMeasure 1))) =
      ∫⁻ y in {y | SurvivingPath 0 y}, G y
        ∂pathIntensity (sharedShiftLaw (Measure.dirac 2) (expMeasure 1) (expMeasure 1)) 1 := by
  rw [lintegral_sum_survivingGeneration _ _ _ hG]

end BGW.BranchingRandomWalk
