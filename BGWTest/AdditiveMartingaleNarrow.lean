/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.BranchingRandomWalk.AdditiveMartingale

/-!
# Narrow consumer for normalized additive martingales

Constant binary displacements and a two-point reproduction law test the normalization.
The filtration tests distinguish the first two depths, and the unit-intensity tests recover
the raw generation sum.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators

namespace BGWTest.AdditiveMartingaleNarrow

open BGW.BranchingRandomWalk BGW.LocallyFinite

private theorem intensity_dirac_const (k : ℕ) (a r : ℝ) :
    exponentialIntensity (Measure.dirac (ofActive k (fun _ => a))) r =
      k * ENNReal.ofReal (Real.exp (r * a)) := by
  rw [exponentialIntensity, lintegral_intensity _ (by fun_prop), lintegral_dirac]
  change (∑ i : Fin k, ENNReal.ofReal (Real.exp (r * (ofActive k (fun _ => a)).2 i))) = _
  calc
    _ = ∑ _ : Fin k, ENNReal.ofReal (Real.exp (r * a)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ofActive_displacement_of_lt k (fun _ => a) i.isLt]
    _ = _ := by simp [nsmul_eq_mul]

private abbrev binaryUnit : Measure Reproduction := Measure.dirac (ofActive 2 (fun _ => 1))

private theorem binary_intensity_zero : exponentialIntensity binaryUnit 0 = 2 := by
  rw [intensity_dirac_const]
  norm_num

example : ∫ ω, additiveMartingale binaryUnit 0 1 ω ∂fieldLaw binaryUnit = 1 :=
  integral_additiveMartingale_eq_one binaryUnit
    (by rw [binary_intensity_zero]; norm_num)
    (by rw [binary_intensity_zero]; simp) 1

private def binaryField : ReproductionField := fun _ => ofActive 2 (fun _ => 1)

private theorem binary_generation_succ (n : ℕ) :
    generation (tree binaryField) (n + 1) =
      ((generation (tree binaryField) n).image (List.cons 1)) ∪
        ((generation (tree binaryField) n).image (List.cons 2)) := by
  have hc1 : child (tree binaryField) 1 = tree binaryField :=
    child_tree_eq binaryField (by change 1 ≤ 1 ∧ 1 ≤ 2; decide)
  have hc2 : child (tree binaryField) 2 = tree binaryField :=
    child_tree_eq binaryField (by change 1 ≤ 2 ∧ 2 ≤ 2; decide)
  rw [generation, degree_tree, show (binaryField []).1 = 2 from rfl,
    show Finset.range 2 = ({0, 1} : Finset ℕ) by decide]
  simp [Finset.biUnion_insert, hc1, hc2]

private theorem binary_generation_one :
    generation (tree binaryField) 1 = {([1] : Address), [2]} := by
  rw [binary_generation_succ]
  simp [generation, Finset.singleton_union]

private theorem binary_generation_two :
    generation (tree binaryField) 2 = {([1, 1] : Address), [1, 2], [2, 1], [2, 2]} := by
  rw [binary_generation_succ, binary_generation_one]
  decide

private theorem binary_numerator_one :
    (∑ u ∈ generation (tree binaryField) 1, Real.exp (0 * position 0 binaryField u)) = 2 := by
  norm_num [binary_generation_one]

example : additiveMartingale binaryUnit 0 1 binaryField = 1 := by
  rw [additiveMartingale, binary_numerator_one, binary_intensity_zero]
  norm_num

private theorem binary_intensity_log : exponentialIntensity binaryUnit (Real.log 2) = 4 := by
  rw [intensity_dirac_const, mul_one, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

private theorem binary_numerator_two :
    (∑ u ∈ generation (tree binaryField) 2,
      Real.exp (Real.log 2 * position 0 binaryField u)) = 16 := by
  have h : Real.exp (Real.log 2 * 2) = 4 := by
    rw [mul_two, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [binary_generation_two]
  norm_num [position_cons, binaryField, subfield, ofActive]
  norm_num [h]

example : additiveMartingale binaryUnit (Real.log 2) 2 binaryField = 1 := by
  rw [additiveMartingale, binary_numerator_two, binary_intensity_log]
  norm_num

example : exponentialIntensity binaryUnit (-Real.log 2) = 1 := by
  rw [intensity_dirac_const, mul_one, Real.exp_neg,
    Real.exp_log (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

private abbrev emptyLitter : Reproduction := ofActive 0 Fin.elim0

private abbrev zeroTriplets : Reproduction := ofActive 3 (fun _ => 0)

private def mixed : Measure Reproduction :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac emptyLitter +
    (1 / 2 : ℝ≥0∞) • Measure.dirac zeroTriplets

private local instance mixedProbability : IsProbabilityMeasure mixed where
  measure_univ := by
    simpa [mixed, one_div] using ENNReal.add_halves (1 : ℝ≥0∞)

private theorem mixed_intensity (r : ℝ) : exponentialIntensity mixed r = 3 / 2 := by
  rw [exponentialIntensity, lintegral_intensity _ (by fun_prop), mixed, lintegral_add_measure,
    lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, lintegral_dirac]
  norm_num [ofActive_count, ofActive, nsmul_eq_mul, div_eq_mul_inv, mul_comm]

private theorem mixed_mean (r : ℝ) :
    ∫ ω, additiveMartingale mixed r 1 ω ∂fieldLaw mixed = 1 := by
  apply integral_additiveMartingale_eq_one
  · rw [mixed_intensity]
    exact ENNReal.div_pos (by norm_num) (by simp)
  · rw [mixed_intensity]
    exact ENNReal.div_ne_top (by simp) (by simp)

private theorem generation_one_sum (ω : ReproductionField) (f : Address → ℝ) :
    ∑ u ∈ generation (tree ω) 1, f u = ∑ j ∈ Finset.range (ω []).1, f [j + 1] := by
  classical
  rw [generation, degree_tree]
  simp only [generation, Finset.image_singleton]
  rw [Finset.sum_biUnion]
  · simp
  · intro i _ j _ hij
    simpa using hij

private theorem mixed_root_weight (r : ℝ) (ω : ReproductionField) :
    additiveMartingale mixed r 1 ω =
      (∑ j ∈ Finset.range (ω []).1, Real.exp (r * (ω []).2 j)) / (3 / 2 : ℝ) := by
  rw [additiveMartingale, mixed_intensity, pow_one, generation_one_sum]
  simp [ENNReal.toReal_div]

private def mixedWeight (r : ℝ) (ρ : Reproduction) : ℝ :=
  (∑ j ∈ Finset.range ρ.1, Real.exp (r * ρ.2 j)) / (3 / 2 : ℝ)

private theorem measurable_mixedWeight (r : ℝ) : Measurable (mixedWeight r) := by
  have h : Measurable (fun ρ : Reproduction => fun _ : Address => ρ) := by
    rw [measurable_pi_iff]
    exact fun _ => measurable_id
  convert (measurable_additiveMartingale mixed r 1).comp h using 1
  funext ρ
  exact (mixed_root_weight r (fun _ => ρ)).symm

private theorem mixedWeight_empty (r : ℝ) : mixedWeight r emptyLitter = 0 := by
  norm_num [mixedWeight, ofActive_count]

private theorem mixedWeight_triplets (r : ℝ) : mixedWeight r zeroTriplets = 2 := by
  norm_num [mixedWeight, ofActive]

private theorem mixed_mass (r : ℝ) (a : ℝ) (ha : a = 0 ∨ a = 2) :
    fieldLaw mixed {ω | additiveMartingale mixed r 1 ω = a} = 1 / 2 := by
  let s : Set Reproduction := {ρ | mixedWeight r ρ = a}
  have hs : MeasurableSet s := (measurable_mixedWeight r) (measurableSet_singleton a)
  have hpre : {ω | additiveMartingale mixed r 1 ω = a} =
      (fun ω : ReproductionField => ω []) ⁻¹' s := by
    ext ω
    change additiveMartingale mixed r 1 ω = a ↔ mixedWeight r (ω []) = a
    rw [mixed_root_weight, mixedWeight]
  rw [hpre, ← Measure.map_apply (measurable_pi_apply []) hs, fieldLaw_map_root, mixed,
    Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs]
  rcases ha with rfl | rfl <;> simp [s, mixedWeight_empty, mixedWeight_triplets]

example (r : ℝ) :
    fieldLaw mixed {ω | additiveMartingale mixed r 1 ω = 0} = 1 / 2 ∧
      fieldLaw mixed {ω | additiveMartingale mixed r 1 ω = 2} = 1 / 2 ∧
      (∫ ω, additiveMartingale mixed r 1 ω ∂fieldLaw mixed) = 1 :=
  ⟨mixed_mass r 0 (Or.inl rfl), mixed_mass r 2 (Or.inr rfl), mixed_mean r⟩

example (r a : ℝ) : ¬ ∀ᵐ ω ∂fieldLaw mixed, additiveMartingale mixed r 1 ω = a := by
  intro hae
  rw [ae_iff] at hae
  obtain ⟨b, hb, hba⟩ : ∃ b : ℝ, (b = 0 ∨ b = 2) ∧ b ≠ a := by
    by_cases h : a = 0
    · exact ⟨2, Or.inr rfl, by simp [h]⟩
    · exact ⟨0, Or.inl rfl, Ne.symm h⟩
  have hnull := measure_mono_null (μ := fieldLaw mixed)
    (s := {ω | additiveMartingale mixed r 1 ω = b})
    (t := {ω | ¬ additiveMartingale mixed r 1 ω = a})
    (fun ω hω => by
      change additiveMartingale mixed r 1 ω = b at hω
      change additiveMartingale mixed r 1 ω ≠ a
      rwa [hω]) hae
  rw [mixed_mass r b hb] at hnull
  simp at hnull

private theorem belowSigma_one :
    belowSigma 1 = MeasurableSpace.comap (fun ω : ReproductionField => ω []) inferInstance := by
  apply le_antisymm
  · apply iSup₂_le
    intro v hv
    have hz : v.length = 0 := Nat.lt_one_iff.mp hv
    rw [List.length_eq_zero_iff.mp hz]
  · exact comap_eval_le_belowSigma (by decide : ([] : Address).length < 1)

example :
    belowSigma 1 = MeasurableSpace.comap (fun ω : ReproductionField => ω []) inferInstance :=
  belowSigma_one

example : belowFiltration 1 =
    MeasurableSpace.comap (fun ω : ReproductionField => ω []) inferInstance := by
  simp [belowSigma_one]

example : belowSigma 0 = ⊥ := by simp

example : belowFiltration 0 = ⊥ := by simp

private abbrev unaryZero : Measure Reproduction := Measure.dirac (ofActive 1 (fun _ => 0))

private theorem unary_intensity (r : ℝ) : exponentialIntensity unaryZero r = 1 := by
  rw [intensity_dirac_const]
  simp

example (r : ℝ) (n : ℕ) (ω : ReproductionField) :
    additiveMartingale unaryZero r n ω =
      ∑ u ∈ generation (tree ω) n, Real.exp (r * position 0 ω u) := by
  rw [additiveMartingale_eq_unit unaryZero (unary_intensity r)]

example (L : Measure Reproduction) [IsProbabilityMeasure L] (r : ℝ)
    (ω : ReproductionField) : additiveMartingale L r 0 ω = 1 := by
  simp

end BGWTest.AdditiveMartingaleNarrow
