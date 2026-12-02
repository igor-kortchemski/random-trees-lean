/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalDaryField
public import BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAuxShared
public import BGW.BranchingRandomWalk.CriticalBinaryField

/-!
# Narrow consumer for the critical deterministic `d`-ary field

The checks exercise the relocated law through its former import, the binary and ternary field,
all parameter identities, the ordered-pair and sibling moments, the undershoot and renewal laws,
the harmonic identities, the Biggins--Kyprianou inputs, and the second-moment lower-exit bound.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite
open BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAux

/-! ## Relocation and binary bridge -/

example : IsProbabilityMeasure (sharedShiftCriticalDaryLaw 2 (by omega)) := inferInstance
example : IsProbabilityMeasure (sharedShiftCriticalDaryLaw 3 (by omega)) := inferInstance
example : IsProbabilityMeasure (criticalDaryStepLaw 2 (by omega)) := by
  let _ : IsProbabilityMeasure (criticalDaryStepLaw 2 (by omega)) :=
    criticalDaryStepLaw_probability 2 (by omega)
  infer_instance
example : IsProbabilityMeasure (criticalDaryStepLaw 3 (by omega)) := by
  let _ : IsProbabilityMeasure (criticalDaryStepLaw 3 (by omega)) :=
    criticalDaryStepLaw_probability 3 (by omega)
  infer_instance

example : sharedShiftCriticalDaryLaw 2 (by omega) = sharedShiftCriticalBinaryLaw :=
  sharedShiftCriticalDaryLaw_two

example (d : ℕ) (hd : 2 ≤ d) : sharedShiftCriticalDaryLaw d hd = criticalDaryLaw d hd := rfl

/-- At `d = 2`, the `d`-ary tilted law is the existing binary tilted law. -/
theorem criticalDaryStepLaw_two :
    criticalDaryStepLaw 2 (by omega) = criticalBinaryStepLaw := by
  simp only [criticalDaryStepLaw, criticalBinaryStepLaw,
    sharedShiftCriticalDaryLaw_two]
  norm_num only [Nat.cast_ofNat]

local instance narrowCriticalBinaryStepLawProbability :
    IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability

/-! ## The ten binary recoveries -/

/-- The binary critical rate is the square of the tilt. -/
theorem criticalDary_rate_mul_sub_one_eq_tilt_sq_two :
    criticalBinaryRate = criticalBinaryTilt ^ 2 := by
  have h := criticalDary_rate_mul_sub_one_eq_tilt_sq 2
  norm_num [criticalBinaryRate, criticalBinaryTilt] at h ⊢
  exact h

/-- The binary critical tilt solves its quadratic equation. -/
theorem criticalDary_tilt_quadratic_two :
    criticalBinaryTilt ^ 2 + 2 * criticalBinaryTilt - 1 = 0 := by
  have h := criticalDary_tilt_quadratic 2
  norm_num [criticalBinaryTilt] at h ⊢
  exact h

/-- The square of the binary Laplace rate is twice the sibling rate. -/
theorem criticalDary_rate_mul_eq_laplaceRate_sq_two :
    ((1 + criticalBinaryRate) / 2) ^ 2 = 2 * criticalBinaryRate := by
  have h := criticalDary_rate_mul_eq_laplaceRate_sq 2
  have ha : 1 - sharedShiftCriticalTilt (2 : ℕ) = (1 + sharedShiftCriticalRate (2 : ℕ)) / 2 := by
    rw [sharedShiftCriticalTilt_eq]
    ring
  rw [ha] at h
  norm_num [criticalBinaryRate, criticalBinaryTilt] at h ⊢
  exact h.symm

/-- The binary high-start constant is `√2`. -/
theorem criticalDary_criticalConstant_eq_sqrt_two :
    criticalBinaryTilt * (1 - criticalBinaryTilt) /
        ((1 - criticalBinaryTilt) - criticalBinaryTilt) = Real.sqrt 2 := by
  have h := criticalDary_criticalConstant_eq_sqrt 2
  norm_num [criticalBinaryTilt] at h ⊢
  exact h

/-- The binary high-start ratio equals `ρ / λ`. -/
theorem criticalDary_criticalConstant_div_laplaceRate_two :
    Real.sqrt 2 / (1 - criticalBinaryTilt) = criticalBinaryTilt / criticalBinaryRate := by
  have h := criticalDary_criticalConstant_div_laplaceRate 2 (by omega)
  norm_num [criticalBinaryRate, criticalBinaryTilt] at h ⊢
  exact h

/-- The binary high-start ratio is `1 + √2`. -/
theorem criticalDary_criticalConstant_div_laplaceRate_eq_two :
    Real.sqrt 2 / (1 - criticalBinaryTilt) = 1 + Real.sqrt 2 := by
  have h := criticalDary_criticalConstant_div_laplaceRate_eq 2 (by omega)
  norm_num [criticalBinaryTilt] at h ⊢
  exact h

/-- The ordered binary cross moment is one half. -/
theorem criticalDaryLaw_exp_pair_moment_two :
    (∫⁻ r, ENNReal.ofReal (Real.exp (criticalBinaryTilt * (r.2 0 + r.2 1)))
      ∂sharedShiftCriticalBinaryLaw) = ENNReal.ofReal (1 / 2) := by
  have h := criticalDaryLaw_exp_orderedPair_moment 2 (by omega)
  have he0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have he1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  simp only [Fin.sum_univ_two, he0, he1, Finset.sum_singleton] at h
  rw [lintegral_add_left (by fun_prop)] at h
  norm_num only [Nat.cast_ofNat, Fin.val_zero, Fin.val_one] at h
  have hswap : (∫⁻ r, ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt 2 * (r.2 1 + r.2 0)))
      ∂sharedShiftCriticalDaryLaw 2 (by omega)) =
      ∫⁻ r, ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt (2 : ℕ) * (r.2 0 + r.2 1)))
        ∂sharedShiftCriticalDaryLaw 2 (by omega) := by
    apply lintegral_congr
    intro r
    congr 2
    ring
  norm_num only [Nat.cast_ofNat, Fin.val_zero, Fin.val_one] at hswap
  rw [hswap] at h
  simp only [sharedShiftCriticalDaryLaw_two] at h
  let A : ℝ≥0∞ := ∫⁻ r, ENNReal.ofReal (Real.exp (criticalBinaryTilt * (r.2 0 + r.2 1)))
    ∂sharedShiftCriticalBinaryLaw
  change A + A = ENNReal.ofReal 1 at h
  have hAtop : A ≠ ⊤ := by
    intro hA
    rw [hA] at h
    simp at h
  apply (ENNReal.toReal_eq_toReal_iff' hAtop ENNReal.ofReal_ne_top).mp
  have hr := congrArg ENNReal.toReal h
  simp only [ENNReal.toReal_add hAtop hAtop] at hr
  norm_num at hr ⊢
  dsimp [A] at hr ⊢
  linarith

/-- The binary strict undershoot law is recovered. -/
theorem criticalDaryStepLaw_map_undershoot_two :
    (Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw)).map
      (fun ξ : ℕ → ℝ => firstNegativeUndershoot (walkPositions 0 ξ)) =
        expMeasure ((1 + criticalBinaryRate) / 2) := by
  have h := criticalDaryStepLaw_map_undershoot 2 (by omega)
  norm_num only [Nat.cast_ofNat] at h
  have ha : 1 - sharedShiftCriticalTilt (2 : ℕ) = (1 + sharedShiftCriticalRate (2 : ℕ)) / 2 := by
    rw [sharedShiftCriticalTilt_eq]
    ring
  norm_num only [Nat.cast_ofNat] at ha
  rw [criticalDaryStepLaw_two, ha] at h
  exact h

/-- The binary stopped-renewal weight is affine. -/
theorem criticalDaryPositiveWalkWeight_eq_two {y : ℝ} (hy : 0 ≤ y) :
    (stoppedRenewal criticalBinaryStepLaw y).toReal =
      1 + (1 + criticalBinaryRate) * y / 2 := by
  have h := congrArg ENNReal.toReal (criticalDary_stoppedRenewal_eq_affine 2 (by omega) hy)
  norm_num only [Nat.cast_ofNat] at h
  have ha : 1 - sharedShiftCriticalTilt (2 : ℕ) = (1 + sharedShiftCriticalRate (2 : ℕ)) / 2 := by
    rw [sharedShiftCriticalTilt_eq]
    ring
  norm_num only [Nat.cast_ofNat] at ha
  rw [ha] at h
  change (stoppedRenewal criticalBinaryStepLaw y).toReal =
    1 + (1 + sharedShiftCriticalRate 2) * y / 2
  have harith : 1 + (1 + sharedShiftCriticalRate 2) / 2 * y =
      1 + (1 + sharedShiftCriticalRate 2) * y / 2 := by ring
  rw [harith] at h
  simp only [criticalDaryStepLaw_two] at h
  have hlam : 0 < sharedShiftCriticalRate 2 := sharedShiftCriticalRate_pos (by norm_num)
  have hn : 0 ≤ 1 + (1 + sharedShiftCriticalRate 2) * y / 2 := by positivity
  rw [ENNReal.toReal_ofReal hn] at h
  exact h

/-- A single binary ordered sibling product is bounded. -/
theorem criticalDaryLaw_sibling_weight_bound_two :
    ∃ K : ℝ, 0 < K ∧
      (∫⁻ r, ENNReal.ofReal
        (jumpWeight criticalBinaryTilt (1 - criticalBinaryTilt) (r.2 0) *
          jumpWeight criticalBinaryTilt (1 - criticalBinaryTilt) (r.2 1))
        ∂sharedShiftCriticalBinaryLaw) ≤ ENNReal.ofReal K := by
  obtain ⟨K, hK, hbound⟩ := criticalDaryLaw_sibling_sum_moment_bound 2 (by omega)
  refine ⟨K, hK, ?_⟩
  have hsingle :
      (∫⁻ r, ENNReal.ofReal
        (jumpWeight criticalBinaryTilt (1 - criticalBinaryTilt) (r.2 0) *
          jumpWeight criticalBinaryTilt (1 - criticalBinaryTilt) (r.2 1))
        ∂sharedShiftCriticalBinaryLaw) ≤
      ∫⁻ r, ∑ i : Fin 2, ∑ j ∈ Finset.univ.erase i,
        ENNReal.ofReal
          (jumpWeight (sharedShiftCriticalTilt 2) (1 - sharedShiftCriticalTilt 2) (r.2 i) *
            jumpWeight (sharedShiftCriticalTilt 2) (1 - sharedShiftCriticalTilt 2) (r.2 j))
        ∂sharedShiftCriticalDaryLaw 2 (by omega) := by
    rw [sharedShiftCriticalDaryLaw_two]
    apply lintegral_mono
    intro r
    have he0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    have he1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
    simp only [Fin.sum_univ_two, he0, he1, Finset.sum_singleton,
      criticalBinaryTilt]
    exact le_add_of_nonneg_right zero_le
  exact hsingle.trans (by simpa only [criticalBinaryTilt, Nat.cast_ofNat] using hbound)

/-! ## Concrete binary and ternary parameters -/

example : sharedShiftCriticalTilt 2 = Real.sqrt 2 - 1 := criticalBinaryTilt_eq
example : sharedShiftCriticalRate 2 = 3 - 2 * Real.sqrt 2 := criticalBinaryRate_eq
example : 1 - sharedShiftCriticalTilt 2 = 2 - Real.sqrt 2 := by
  change 1 - criticalBinaryTilt = 2 - Real.sqrt 2
  rw [criticalBinaryTilt_eq]
  ring
example : sharedShiftCriticalTilt 3 = 1 + Real.sqrt 6 - 3 := by
  change sharedShiftCriticalTilt (3 : ℕ) = 1 + Real.sqrt 6 - 3
  norm_num [sharedShiftCriticalTilt]
example : sharedShiftCriticalRate 3 = 5 - 2 * Real.sqrt 6 := by
  change sharedShiftCriticalRate (3 : ℕ) = 5 - 2 * Real.sqrt 6
  norm_num [sharedShiftCriticalRate]
example : 1 - sharedShiftCriticalTilt 3 = 3 - Real.sqrt 6 := by
  rw [show sharedShiftCriticalTilt 3 = 1 + Real.sqrt 6 - 3 by
    change sharedShiftCriticalTilt (3 : ℕ) = 1 + Real.sqrt 6 - 3
    norm_num [sharedShiftCriticalTilt]]
  ring

example : sharedShiftCriticalRate 2 = 1 - 2 * sharedShiftCriticalTilt 2 := by
  rw [sharedShiftCriticalTilt_eq]
  ring
example : sharedShiftCriticalRate 3 = 1 - 2 * sharedShiftCriticalTilt 3 := by
  rw [sharedShiftCriticalTilt_eq]
  ring
example : 1 - sharedShiftCriticalTilt 2 = (1 + sharedShiftCriticalRate 2) / 2 := by
  rw [sharedShiftCriticalTilt_eq]
  ring
example : 1 - sharedShiftCriticalTilt 3 = (1 + sharedShiftCriticalRate 3) / 2 := by
  rw [sharedShiftCriticalTilt_eq]
  ring

example : criticalDaryStepLaw 3 (by omega) = laplaceLaw (3 - Real.sqrt 6) := by
  rw [criticalDaryStepLaw_eq_laplaceLaw]
  congr 1
  norm_num [sharedShiftCriticalTilt]
  ring

private theorem narrow_sqrt_two_mul : Real.sqrt 2 * Real.sqrt (2 - 1) = Real.sqrt 2 := by
  norm_num

example : sharedShiftCriticalTilt 2 * (1 - sharedShiftCriticalTilt 2) /
    ((1 - sharedShiftCriticalTilt 2) - sharedShiftCriticalTilt 2) = Real.sqrt 2 := by
  have h := criticalDary_criticalConstant_eq_sqrt 2
  norm_num [narrow_sqrt_two_mul] at h ⊢
  exact h
example : Real.sqrt 2 / (1 - sharedShiftCriticalTilt 2) = 1 + Real.sqrt 2 := by
  have h := criticalDary_criticalConstant_div_laplaceRate_eq 2 (by omega)
  norm_num [narrow_sqrt_two_mul] at h ⊢
  exact h
private theorem narrow_sqrt_three_mul : Real.sqrt 3 * Real.sqrt (3 - 1) = Real.sqrt 6 := by
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

example : sharedShiftCriticalTilt 3 * (1 - sharedShiftCriticalTilt 3) /
    ((1 - sharedShiftCriticalTilt 3) - sharedShiftCriticalTilt 3) = Real.sqrt 6 := by
  have h := criticalDary_criticalConstant_eq_sqrt 3
  norm_num [narrow_sqrt_three_mul] at h ⊢
  exact h
example : Real.sqrt 6 / (1 - sharedShiftCriticalTilt 3) =
    sharedShiftCriticalTilt 3 / sharedShiftCriticalRate 3 := by
  have h := criticalDary_criticalConstant_div_laplaceRate 3 (by omega)
  norm_num [narrow_sqrt_three_mul] at h ⊢
  exact h
example : Real.sqrt 6 / (1 - sharedShiftCriticalTilt 3) = 2 + Real.sqrt 6 := by
  have h := criticalDary_criticalConstant_div_laplaceRate_eq 3 (by omega)
  norm_num [narrow_sqrt_three_mul] at h ⊢
  exact h

example : (sharedShiftCriticalTilt 2) ^ 2 +
    2 * ((2 : ℝ) - 1) * sharedShiftCriticalTilt 2 - ((2 : ℝ) - 1) = 0 :=
  criticalDary_tilt_quadratic 2
example : (sharedShiftCriticalTilt 3) ^ 2 +
    2 * ((3 : ℝ) - 1) * sharedShiftCriticalTilt 3 - ((3 : ℝ) - 1) = 0 :=
  criticalDary_tilt_quadratic 3
example : ((2 : ℝ) - 1) * sharedShiftCriticalRate 2 = (sharedShiftCriticalTilt 2) ^ 2 :=
  criticalDary_rate_mul_sub_one_eq_tilt_sq 2
example : ((3 : ℝ) - 1) * sharedShiftCriticalRate 3 = (sharedShiftCriticalTilt 3) ^ 2 :=
  criticalDary_rate_mul_sub_one_eq_tilt_sq 3
example : (2 : ℝ) * sharedShiftCriticalRate 2 = (1 - sharedShiftCriticalTilt 2) ^ 2 :=
  criticalDary_rate_mul_eq_laplaceRate_sq 2
example : (3 : ℝ) * sharedShiftCriticalRate 3 = (1 - sharedShiftCriticalTilt 3) ^ 2 :=
  criticalDary_rate_mul_eq_laplaceRate_sq 3

/-! ## Cross moments, `CriticalLaw`, second moments, and finiteness -/

example : (∫⁻ r, ∑ i : Fin 2, ∑ j ∈ Finset.univ.erase i,
    ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt 2 * (r.2 i + r.2 j)))
      ∂sharedShiftCriticalDaryLaw 2 (by omega)) = ENNReal.ofReal 1 := by
  have h := criticalDaryLaw_exp_orderedPair_moment 2 (by omega)
  norm_num only [Nat.cast_ofNat, sub_self, add_zero, Nat.reduceSub] at h
  exact h
example : (∫⁻ r, ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
    ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt 3 * (r.2 i + r.2 j)))
      ∂sharedShiftCriticalDaryLaw 3 (by omega)) = ENNReal.ofReal 2 := by
  have h := criticalDaryLaw_exp_orderedPair_moment 3 (by omega)
  norm_num only [Nat.cast_ofNat, sub_self, add_zero, Nat.reduceSub] at h
  exact h

example : CriticalLaw (sharedShiftCriticalDaryLaw 2 (by omega)) 2
    (sharedShiftCriticalTilt 2) (1 - sharedShiftCriticalTilt 2) :=
  criticalDaryLaw_isCriticalLaw 2 (by omega)
example : CriticalLaw (sharedShiftCriticalDaryLaw 3 (by omega)) 3
    (sharedShiftCriticalTilt 3) (1 - sharedShiftCriticalTilt 3) :=
  criticalDaryLaw_isCriticalLaw 3 (by omega)

example : ∃ K : ℝ, 0 < K ∧
    (∫⁻ r, ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
      ENNReal.ofReal (jumpWeight (sharedShiftCriticalTilt 3) (1 - sharedShiftCriticalTilt 3)
        (r.2 i) * jumpWeight (sharedShiftCriticalTilt 3) (1 - sharedShiftCriticalTilt 3)
        (r.2 j)) ∂sharedShiftCriticalDaryLaw 3 (by omega)) ≤ ENNReal.ofReal K :=
  criticalDaryLaw_sibling_sum_moment_bound 3 (by omega)

example (t : ℝ) : ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw 2 (by omega)),
    firstNegativeProgeny t ω ≠ ⊤ := ae_criticalDaryFirstNegativeProgeny_ne_top 2 (by omega) t
example (t : ℝ) : ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw 3 (by omega)),
    firstNegativeProgeny t ω ≠ ⊤ := ae_criticalDaryFirstNegativeProgeny_ne_top 3 (by omega) t

/-! ## Undershoot, integrability, and renewal -/

example : (Measure.infinitePi (fun _ : ℕ => criticalDaryStepLaw 2 (by omega))).map
    (fun ξ : ℕ → ℝ => firstNegativeUndershoot (walkPositions 0 ξ)) =
      expMeasure (2 - Real.sqrt 2) := by
  have h := criticalDaryStepLaw_map_undershoot 2 (by omega)
  norm_num only [Nat.cast_ofNat] at h
  have ha : 1 - sharedShiftCriticalTilt (2 : ℕ) = 2 - Real.sqrt 2 := by
    change 1 - criticalBinaryTilt = 2 - Real.sqrt 2
    rw [criticalBinaryTilt_eq]
    ring
  norm_num only [Nat.cast_ofNat] at ha
  rw [ha] at h
  exact h
example : (Measure.infinitePi (fun _ : ℕ => criticalDaryStepLaw 3 (by omega))).map
    (fun ξ : ℕ → ℝ => firstNegativeUndershoot (walkPositions 0 ξ)) =
      expMeasure (3 - Real.sqrt 6) := by
  have h := criticalDaryStepLaw_map_undershoot 3 (by omega)
  norm_num only [Nat.cast_ofNat] at h
  have ha : 1 - sharedShiftCriticalTilt (3 : ℕ) = 3 - Real.sqrt 6 := by
    norm_num [sharedShiftCriticalTilt]
    ring
  norm_num only [Nat.cast_ofNat] at ha
  rw [ha] at h
  exact h

example : Integrable (fun ξ : ℕ → ℝ => firstNegativeUndershoot (walkPositions 0 ξ))
    (Measure.infinitePi (fun _ : ℕ => criticalDaryStepLaw 2 (by omega))) :=
  integrable_criticalDaryHighStartUndershoot 2 (by omega)
example : Integrable (fun ξ : ℕ → ℝ => firstNegativeUndershoot (walkPositions 0 ξ))
    (Measure.infinitePi (fun _ : ℕ => criticalDaryStepLaw 3 (by omega))) :=
  integrable_criticalDaryHighStartUndershoot 3 (by omega)
example : Integrable (fun ξ : ℕ → ℝ => Real.exp (sharedShiftCriticalTilt 2 *
    firstNegativeUndershoot (walkPositions 0 ξ)))
    (Measure.infinitePi (fun _ : ℕ => criticalDaryStepLaw 2 (by omega))) :=
  integrable_criticalDaryHighStartExpUndershoot 2 (by omega)
example : Integrable (fun ξ : ℕ → ℝ => Real.exp (sharedShiftCriticalTilt 3 *
    firstNegativeUndershoot (walkPositions 0 ξ)))
    (Measure.infinitePi (fun _ : ℕ => criticalDaryStepLaw 3 (by omega))) :=
  integrable_criticalDaryHighStartExpUndershoot 3 (by omega)
example : 0 < ∫ ξ : ℕ → ℝ, firstNegativeUndershoot (walkPositions 0 ξ)
    ∂Measure.infinitePi (fun _ : ℕ => criticalDaryStepLaw 2 (by omega)) :=
  criticalDaryHighStartMeanUndershoot_pos 2 (by omega)
example : 0 < ∫ ξ : ℕ → ℝ, firstNegativeUndershoot (walkPositions 0 ξ)
    ∂Measure.infinitePi (fun _ : ℕ => criticalDaryStepLaw 3 (by omega)) :=
  criticalDaryHighStartMeanUndershoot_pos 3 (by omega)

example {x : ℝ} (hx : 0 ≤ x) :
    letI : IsProbabilityMeasure (criticalDaryStepLaw 2 (Nat.le_refl 2)) :=
      criticalDaryStepLaw_probability 2 (by omega)
    stoppedRenewal (criticalDaryStepLaw 2 (Nat.le_refl 2)) x =
      ENNReal.ofReal (1 + (2 - Real.sqrt 2) * x) := by
  have h := criticalDary_stoppedRenewal_eq_affine 2 (by omega) hx
  norm_num only [Nat.cast_ofNat] at h
  have ha : 1 - sharedShiftCriticalTilt (2 : ℕ) = 2 - Real.sqrt 2 := by
    change 1 - criticalBinaryTilt = 2 - Real.sqrt 2
    rw [criticalBinaryTilt_eq]
    ring
  norm_num only [Nat.cast_ofNat] at ha
  rw [ha] at h
  exact h
example {x : ℝ} (hx : 0 ≤ x) :
    letI : IsProbabilityMeasure (criticalDaryStepLaw 3 (Nat.le_succ 2)) :=
      criticalDaryStepLaw_probability 3 (by omega)
    stoppedRenewal (criticalDaryStepLaw 3 (Nat.le_succ 2)) x =
      ENNReal.ofReal (1 + (3 - Real.sqrt 6) * x) := by
  have h := criticalDary_stoppedRenewal_eq_affine 3 (by omega) hx
  norm_num only [Nat.cast_ofNat] at h
  have ha : 1 - sharedShiftCriticalTilt (3 : ℕ) = 3 - Real.sqrt 6 := by
    norm_num [sharedShiftCriticalTilt]
    ring
  norm_num only [Nat.cast_ofNat] at ha
  rw [ha] at h
  exact h

/-! ## Harmonicity, including the zero start -/

example : let a := 1 - sharedShiftCriticalTilt 2
    let h : ℝ → ℝ := fun y => if 0 ≤ y then 1 + a * y else 0
    Measurable h ∧ (∀ y < 0, h y = 0) ∧ (∀ y, 0 ≤ y → 0 < h y) ∧
      (∀ y, 0 ≤ y → (∫⁻ z, ENNReal.ofReal (if 0 ≤ y + z then h (y + z) else 0)
        ∂criticalDaryStepLaw 2 (by omega)) = ENNReal.ofReal (h y)) ∧
      ∀ L, BddAbove (h '' Set.Icc 0 L) := criticalDary_laplaceLaw_killedHarmonic 2 (by omega)
example : let a := 1 - sharedShiftCriticalTilt 3
    let h : ℝ → ℝ := fun y => if 0 ≤ y then 1 + a * y else 0
    Measurable h ∧ (∀ y < 0, h y = 0) ∧ (∀ y, 0 ≤ y → 0 < h y) ∧
      (∀ y, 0 ≤ y → (∫⁻ z, ENNReal.ofReal (if 0 ≤ y + z then h (y + z) else 0)
        ∂criticalDaryStepLaw 3 (by omega)) = ENNReal.ofReal (h y)) ∧
      ∀ L, BddAbove (h '' Set.Icc 0 L) := criticalDary_laplaceLaw_killedHarmonic 3 (by omega)

example : (∫⁻ z, ENNReal.ofReal (if 0 ≤ z then 1 + (1 - sharedShiftCriticalTilt 2) * z else 0)
    ∂criticalDaryStepLaw 2 (by omega)) = 1 := by
  have h := (criticalDary_laplaceLaw_killedHarmonic 2 (by omega)).2.2.2.1 0 le_rfl
  norm_num only [Nat.cast_ofNat] at h
  have heq (z : ℝ) : (if 0 ≤ z then (if 0 ≤ z then
      1 + (1 - sharedShiftCriticalTilt 2) * z else 0) else 0) =
      (if 0 ≤ z then 1 + (1 - sharedShiftCriticalTilt 2) * z else 0) := by
    by_cases hz : 0 ≤ z <;> simp [hz]
  simp_rw [heq] at h
  simpa using h
example : (∫⁻ z, ENNReal.ofReal (if 0 ≤ z then 1 + (1 - sharedShiftCriticalTilt 3) * z else 0)
    ∂criticalDaryStepLaw 3 (by omega)) = 1 := by
  have h := (criticalDary_laplaceLaw_killedHarmonic 3 (by omega)).2.2.2.1 0 le_rfl
  norm_num only [Nat.cast_ofNat] at h
  have heq (z : ℝ) : (if 0 ≤ z then (if 0 ≤ z then
      1 + (1 - sharedShiftCriticalTilt 3) * z else 0) else 0) =
      (if 0 ≤ z then 1 + (1 - sharedShiftCriticalTilt 3) * z else 0) := by
    by_cases hz : 0 ≤ z <;> simp [hz]
  simp_rw [heq] at h
  simpa using h

example : let a := 1 - sharedShiftCriticalTilt 2
    let h : ℝ → ℝ := fun y => if 0 ≤ y then 1 + a * y else 0
    Measurable h ∧ (∀ y, 0 < y → 0 < h y) ∧ ∀ y, 0 < y →
      (∫⁻ z, ENNReal.ofReal (if 0 < y + z then h (y + z) else 0)
        ∂(criticalDaryStepLaw 2 (by omega)).map (fun z => -z)) = ENNReal.ofReal (h y) :=
  criticalDaryStepLaw_strictlyKilledHarmonic_reflected 2 (by omega)
example : let a := 1 - sharedShiftCriticalTilt 3
    let h : ℝ → ℝ := fun y => if 0 ≤ y then 1 + a * y else 0
    Measurable h ∧ (∀ y, 0 < y → 0 < h y) ∧ ∀ y, 0 < y →
      (∫⁻ z, ENNReal.ofReal (if 0 < y + z then h (y + z) else 0)
        ∂(criticalDaryStepLaw 3 (by omega)).map (fun z => -z)) = ENNReal.ofReal (h y) :=
  criticalDaryStepLaw_strictlyKilledHarmonic_reflected 3 (by omega)

/-! ## BK inputs and second-moment applications -/

example : ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw 2 (by omega)),
    ∀ n : ℕ, (generation (tree ω) n).Nonempty := ae_criticalDary_generation_nonempty 2 (by omega)
example : ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw 3 (by omega)),
    ∀ n : ℕ, (generation (tree ω) n).Nonempty := ae_criticalDary_generation_nonempty 3 (by omega)
example (p : ℝ≥0) : MemLp (fun r : Reproduction => (r.1 : ℝ)) p
    (sharedShiftCriticalDaryLaw 2 (by omega)) := criticalDary_offspring_memLp 2 (by omega) p
example (p : ℝ≥0) : MemLp (fun r : Reproduction => (r.1 : ℝ)) p
    (sharedShiftCriticalDaryLaw 3 (by omega)) := criticalDary_offspring_memLp 3 (by omega) p

example : ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℝ≥0, ∀ t ∈ Set.Icc (-δ) (sharedShiftCriticalTilt 2 + δ),
    exponentialIntensity (sharedShiftCriticalDaryLaw 2 (by omega)) t ≤ (M : ℝ≥0∞) :=
  criticalDary_exponentialMoment_bounded 2 (by omega)
example : ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℝ≥0, ∀ t ∈ Set.Icc (-δ) (sharedShiftCriticalTilt 3 + δ),
    exponentialIntensity (sharedShiftCriticalDaryLaw 3 (by omega)) t ≤ (M : ℝ≥0∞) :=
  criticalDary_exponentialMoment_bounded 3 (by omega)
example : (criticalDaryStepLaw 2 (by omega)).support = Set.univ :=
  criticalDaryStepLaw_support 2 (by omega)
example : (criticalDaryStepLaw 3 (by omega)).support = Set.univ :=
  criticalDaryStepLaw_support 3 (by omega)
example : HasDerivAt (sharedShiftPsi 2 (sharedShiftCriticalRate 2)) 0 (sharedShiftCriticalTilt 2) :=
  hasDerivAt_sharedShiftPsi_criticalDaryTilt 2 (by omega)
example : HasDerivAt (sharedShiftPsi 3 (sharedShiftCriticalRate 3)) 0 (sharedShiftCriticalTilt 3) :=
  hasDerivAt_sharedShiftPsi_criticalDaryTilt 3 (by omega)

example : ∃ C : ℝ, 0 < C ∧ ∀ L x, 1 ≤ sharedShiftCriticalTilt 2 * L → x ∈ Set.Icc 0 L →
    (∫⁻ ω, lowerExitProgeny L x ω ^ 2 ∂fieldLaw (sharedShiftCriticalDaryLaw 2 (by omega))) ≤
      ENNReal.ofReal (C * (1 + sharedShiftCriticalTilt 2 * x) *
        Real.exp (sharedShiftCriticalTilt 2 * x + sharedShiftCriticalTilt 2 * L) /
          (sharedShiftCriticalTilt 2 * L) ^ 3) := by
  obtain ⟨K, hK, hbound⟩ := criticalDaryLaw_sibling_sum_moment_bound 2 (by omega)
  exact lower_exit_sq_bound (criticalDaryLaw_isCriticalLaw 2 (by omega)) hK hbound

example : ∃ C : ℝ, 0 < C ∧ ∀ L x, 1 ≤ sharedShiftCriticalTilt 3 * L → x ∈ Set.Icc 0 L →
    (∫⁻ ω, lowerExitProgeny L x ω ^ 2 ∂fieldLaw (sharedShiftCriticalDaryLaw 3 (by omega))) ≤
      ENNReal.ofReal (C * (1 + sharedShiftCriticalTilt 3 * x) *
        Real.exp (sharedShiftCriticalTilt 3 * x + sharedShiftCriticalTilt 3 * L) /
          (sharedShiftCriticalTilt 3 * L) ^ 3) := by
  obtain ⟨K, hK, hbound⟩ := criticalDaryLaw_sibling_sum_moment_bound 3 (by omega)
  exact lower_exit_sq_bound (criticalDaryLaw_isCriticalLaw 3 (by omega)) hK hbound

end BGW.BranchingRandomWalk
