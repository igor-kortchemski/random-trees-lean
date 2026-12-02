/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.Scalar.ForestBridgeBounds

/-!
# Numerical checks for forest bridge bounds

The concrete offspring law with masses `1/2, 1/4, 1/4` on `{0,1,2}` checks the prefix
normalization, signs, suffix lengths and bridge/nonbridge dichotomy from the hand computation.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace BGWTest.ForestBridgeBoundsNarrow

open BGW BGW.StableTrees BGW.StableTrees.Scalar

private noncomputable def μ012Measure : Measure ℕ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 4 : ℝ≥0∞) • Measure.dirac 1 +
    (1 / 4 : ℝ≥0∞) • Measure.dirac 2

private instance : IsProbabilityMeasure μ012Measure := ⟨by
  norm_num [μ012Measure, Measure.smul_apply, smul_eq_mul]
  rw [show (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ / 2 by
    rw [div_eq_mul_inv, ← ENNReal.mul_inv (by norm_num) (by norm_num)]
    norm_num]
  rw [add_assoc, ENNReal.add_halves]
  exact ENNReal.inv_two_add_inv_two
⟩

private noncomputable def μ012 : PMF ℕ := μ012Measure.toPMF

private theorem μ012_toMeasure : μ012.toMeasure = μ012Measure :=
  Measure.toPMF_toMeasure _

private theorem μ012_apply (k : ℕ) : μ012 k = μ012Measure {k} := rfl

private theorem stepLaw012 : stepLaw μ012 =
    (1 / 2 : ℝ≥0∞) • Measure.dirac (-1) + (1 / 4 : ℝ≥0∞) • Measure.dirac 0 +
      (1 / 4 : ℝ≥0∞) • Measure.dirac 1 := by
  rw [stepLaw, μ012_toMeasure, μ012Measure]
  simp only [Measure.map_add _ _ (measurable_of_countable _),
    Measure.map_smul _ (measurable_of_countable _).aemeasurable, Measure.map_dirac]
  norm_num

private theorem walkProb012_zero :
    walkProb μ012 0 0 = 1 ∧ walkProb μ012 0 2 = 0 := by
  constructor <;> norm_num [walkProb, walkLaw, measureReal_def]

private theorem walkProb012_one :
    walkProb μ012 1 (-1) = 1 / 2 ∧ walkProb μ012 1 0 = 1 / 4 := by
  refine ⟨?_, ?_⟩
  all_goals norm_num [walkProb, measureReal_def]
  all_goals simp only [walkLaw, stepLaw012, Measure.conv_add,
    Measure.conv_smul_right, Measure.dirac_conv_dirac, Measure.add_apply,
    Measure.smul_apply, smul_eq_mul]
  all_goals repeat rw [ENNReal.toReal_add]
  all_goals norm_num [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, ENNReal.mul_ne_top, ENNReal.add_ne_top]

private theorem walkProb012_two :
    walkProb μ012 2 0 = 5 / 16 ∧ walkProb μ012 2 (-1) = 1 / 4 ∧
      walkProb μ012 2 (-2) = 1 / 4 ∧ walkProb μ012 2 1 = 1 / 8 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals norm_num [walkProb, measureReal_def]
  all_goals simp only [walkLaw, stepLaw012, Measure.add_conv, Measure.conv_add,
    Measure.conv_smul_left, Measure.conv_smul_right, Measure.dirac_conv_dirac,
    Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  all_goals repeat rw [ENNReal.toReal_add]
  all_goals norm_num [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, ENNReal.mul_ne_top, ENNReal.add_ne_top]

private theorem walkProb012_three :
    walkProb μ012 3 (-1) = 9 / 32 ∧ walkProb μ012 3 0 = 13 / 64 := by
  refine ⟨?_, ?_⟩
  all_goals norm_num [walkProb, measureReal_def]
  all_goals simp only [walkLaw, stepLaw012, Measure.add_conv, Measure.conv_add,
    Measure.conv_smul_left, Measure.conv_smul_right, Measure.dirac_conv_dirac,
    Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  all_goals repeat rw [ENNReal.toReal_add]
  all_goals norm_num [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, ENNReal.mul_ne_top, ENNReal.add_ne_top]

private theorem walkProb012_denom_pos : 0 < walkProb μ012 3 (-1) := by
  rw [walkProb012_three.1]
  norm_num

private theorem μ012_toReal_zero : (μ012 0).toReal = 1 / 2 := by
  norm_num [μ012_apply, μ012Measure, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.mul_ne_top,
    ENNReal.add_ne_top]

private theorem μ012_toReal_one : (μ012 1).toReal = 1 / 4 := by
  norm_num [μ012_apply, μ012Measure, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.mul_ne_top,
    ENNReal.add_ne_top]

private theorem μ012_toReal_two : (μ012 2).toReal = 1 / 4 := by
  norm_num [μ012_apply, μ012Measure, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.mul_ne_top,
    ENNReal.add_ne_top]

private theorem prefix_m0_univ :
    ((Measure.pi fun _ : Fin 3 => μ012.toMeasure)[|countForestBridges 1 3]).real
      {ω | (fun i : Fin 0 => ω (Fin.castLE (by omega) i)) ∈ Set.univ} = 1 := by
  have h := cond_countForestBridges_prefix_eq_tsum μ012 (j := 1) (m := 0) (n := 3)
    (by omega) walkProb012_denom_pos Set.univ
  simpa [walkProb012_zero.1, walkProb012_three.1] using h

private def prefix1 (k : ℕ) : Fin 1 → ℕ := fun _ => k

private theorem prefix_m1_zero :
    ((Measure.pi fun _ : Fin 3 => μ012.toMeasure)[|countForestBridges 1 3]).real
      {ω | (fun i : Fin 1 => ω (Fin.castLE (by omega) i)) ∈
        ({prefix1 0} : Set (Fin 1 → ℕ))} = 5 / 9 := by
  have h := cond_countForestBridges_prefix_eq_tsum μ012 (j := 1) (m := 1) (n := 3)
    (by omega) walkProb012_denom_pos ({prefix1 0} : Set (Fin 1 → ℕ))
  simp [Set.indicator_apply, prefix1, μ012_toReal_zero,
    walkProb012_two.1, walkProb012_three.1] at h
  norm_num [div_eq_mul_inv] at h
  exact h

private theorem prefix_m1_one :
    ((Measure.pi fun _ : Fin 3 => μ012.toMeasure)[|countForestBridges 1 3]).real
      {ω | (fun i : Fin 1 => ω (Fin.castLE (by omega) i)) ∈
        ({prefix1 1} : Set (Fin 1 → ℕ))} = 2 / 9 := by
  have h := cond_countForestBridges_prefix_eq_tsum μ012 (j := 1) (m := 1) (n := 3)
    (by omega) walkProb012_denom_pos ({prefix1 1} : Set (Fin 1 → ℕ))
  simp [Set.indicator_apply, prefix1, μ012_toReal_one,
    walkProb012_two.2.1, walkProb012_three.1] at h
  norm_num [div_eq_mul_inv] at h
  exact h

private theorem prefix_m1_two :
    ((Measure.pi fun _ : Fin 3 => μ012.toMeasure)[|countForestBridges 1 3]).real
      {ω | (fun i : Fin 1 => ω (Fin.castLE (by omega) i)) ∈
        ({prefix1 2} : Set (Fin 1 → ℕ))} = 2 / 9 := by
  have h := cond_countForestBridges_prefix_eq_tsum μ012 (j := 1) (m := 1) (n := 3)
    (by omega) walkProb012_denom_pos ({prefix1 2} : Set (Fin 1 → ℕ))
  simp [Set.indicator_apply, prefix1, μ012_toReal_two,
    walkProb012_two.2.2.1, walkProb012_three.1] at h
  norm_num [div_eq_mul_inv] at h
  exact h

private theorem prefix_m1_univ :
    ∑' η : Fin 1 → ℕ, Set.univ.indicator (fun η =>
      (∏ i, (μ012 (η i)).toReal) *
        walkProb μ012 ((3 - 1 : ℕ) : ℤ) (-((1 : ℤ) + ∑ i, ((η i : ℤ) - 1))) /
          walkProb μ012 (3 : ℤ) (-(1 : ℤ))) η = 1 := by
  have h := cond_countForestBridges_prefix_eq_tsum μ012 (j := 1) (m := 1) (n := 3)
    (by omega) walkProb012_denom_pos Set.univ
  have hl : ((Measure.pi fun _ : Fin 3 => μ012.toMeasure)[|countForestBridges 1 3]).real
      {ω | (fun i : Fin 1 => ω (Fin.castLE (by omega) i)) ∈ Set.univ} = 1 := by
    simpa using prefix_m0_univ
  rw [hl] at h
  exact h.symm

private theorem prefix_m2_zeroOne :
    ((Measure.pi fun _ : Fin 3 => μ012.toMeasure)[|countForestBridges 1 3]).real
      {ω | (fun i : Fin 2 => ω (Fin.castLE (by omega) i)) ∈
        ({![0, 1]} : Set (Fin 2 → ℕ))} = 1 / 9 := by
  have h := cond_countForestBridges_prefix_eq_tsum μ012 (j := 1) (m := 2) (n := 3)
    (by omega) walkProb012_denom_pos ({![0, 1]} : Set (Fin 2 → ℕ))
  simp [Set.indicator_apply, Fin.sum_univ_two, μ012_toReal_zero, μ012_toReal_one,
    walkProb012_one.2, walkProb012_three.1] at h
  norm_num [div_eq_mul_inv] at h
  exact h

private theorem prefix_m3_bridge :
    ((Measure.pi fun _ : Fin 3 => μ012.toMeasure)[|countForestBridges 1 3]).real
      {ω | (fun i : Fin 3 => ω (Fin.castLE (by omega) i)) ∈
        ({![1, 1, 0]} : Set (Fin 3 → ℕ))} = 1 / 9 := by
  have h := cond_countForestBridges_prefix_eq_tsum μ012 (j := 1) (m := 3) (n := 3)
    (by omega) walkProb012_denom_pos ({![1, 1, 0]} : Set (Fin 3 → ℕ))
  simp [Set.indicator_apply, Fin.sum_univ_three, Fin.prod_univ_three, μ012_toReal_zero,
    μ012_toReal_one, walkProb012_zero.1, walkProb012_three.1] at h
  norm_num [div_eq_mul_inv] at h
  exact h

private theorem prefix_m3_nonbridge :
    ((Measure.pi fun _ : Fin 3 => μ012.toMeasure)[|countForestBridges 1 3]).real
      {ω | (fun i : Fin 3 => ω (Fin.castLE (by omega) i)) ∈
        ({![0, 0, 0]} : Set (Fin 3 → ℕ))} = 0 := by
  have h := cond_countForestBridges_prefix_eq_tsum μ012 (j := 1) (m := 3) (n := 3)
    (by omega) walkProb012_denom_pos ({![0, 0, 0]} : Set (Fin 3 → ℕ))
  simpa [Set.indicator_apply, Fin.sum_univ_three, μ012_toReal_zero,
    walkProb012_zero.2, walkProb012_three.1] using h

private theorem prefix_m3_univ :
    ∑' η : Fin 3 → ℕ, Set.univ.indicator (fun η =>
      (∏ i, (μ012 (η i)).toReal) *
        walkProb μ012 ((3 - 3 : ℕ) : ℤ) (-((1 : ℤ) + ∑ i, ((η i : ℤ) - 1))) /
          walkProb μ012 (3 : ℤ) (-(1 : ℤ))) η = 1 := by
  have h := cond_countForestBridges_prefix_eq_tsum μ012 (j := 1) (m := 3) (n := 3)
    (by omega) walkProb012_denom_pos Set.univ
  have hl : ((Measure.pi fun _ : Fin 3 => μ012.toMeasure)[|countForestBridges 1 3]).real
      {ω | (fun i : Fin 3 => ω (Fin.castLE (by omega) i)) ∈ Set.univ} = 1 := by
    simpa using prefix_m0_univ
  rw [hl] at h
  exact h.symm

end BGWTest.ForestBridgeBoundsNarrow
