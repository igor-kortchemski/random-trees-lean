/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.RandomStartProgenyTailAuxWeights

/-!
# Gamma averages of the random-start weight
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk.RandomStartProgenyTail

private theorem integral_gamma_first_exp_moment (k : ℕ) {ρ : ℝ} (hρ : ρ < 1) :
    (∫ R, (if 0 ≤ R then R * Real.exp (ρ * R) else 0)
      ∂gammaMeasure (k + 1) 1) = (k + 1) / (1 - ρ) ^ (k + 2) := by
  change (∫ R, (if 0 ≤ R then R * Real.exp (ρ * R) else 0)
    ∂volume.withDensity (gammaPDF (k + 1) 1)) = _
  rw [integral_withDensity_eq_integral_toReal_smul (f := gammaPDF (k + 1) 1)
    (measurable_gammaPDFReal (k + 1) 1).ennreal_ofReal (by simp [gammaPDF])]
  let a : ℝ := k + 2
  let r : ℝ := 1 - ρ
  have ha : 0 < a := by dsimp [a]; positivity
  have hr : 0 < r := by dsimp [r]; linarith
  have heq : (fun R => (gammaPDF (k + 1) 1 R).toReal •
      (if 0 ≤ R then R * Real.exp (ρ * R) else 0)) =
      (Set.Ioi 0).indicator (fun R => (1 / (Nat.factorial k : ℝ)) *
        R ^ (a - 1) * Real.exp (-(r * R))) := by
    funext R
    by_cases hR : 0 < R
    · simp only [Set.indicator, Set.mem_Ioi, hR, hR.le, ite_true, smul_eq_mul]
      rw [gammaPDF_of_nonneg hR.le]
      have hnonneg : 0 ≤ 1 ^ ((k : ℝ) + 1) / Real.Gamma ((k : ℝ) + 1) *
          R ^ ((k : ℝ) + 1 - 1) * Real.exp (-(1 * R)) := by
        simpa only [gammaPDFReal, hR.le, ite_true, Nat.cast_add, Nat.cast_one] using
          (gammaPDFReal_nonneg (a := (k : ℝ) + 1) (r := 1) (x := R)
            (by positivity) zero_lt_one)
      rw [ENNReal.toReal_ofReal hnonneg]
      rw [Real.Gamma_nat_eq_factorial]
      have harg : (k : ℝ) + 1 - 1 = k := by ring
      have harg' : a - 1 = (k : ℝ) + 1 := by dsimp [a]; ring
      rw [harg, harg']
      rw [show R ^ ((k : ℝ) + 1) = R ^ (k : ℝ) * R by
        rw [Real.rpow_add_one hR.ne']]
      simp only [Real.one_rpow]
      calc
        _ = (1 / (Nat.factorial k : ℝ)) * (R ^ (k : ℝ) * R) *
            (Real.exp (-(1 * R)) * Real.exp (ρ * R)) := by ring
        _ = _ := by
          rw [← Real.exp_add]
          dsimp [r]
          ring_nf
    · have hR' : R ≤ 0 := le_of_not_gt hR
      by_cases hR0 : R = 0
      · subst R
        simp
      · have hneg : R < 0 := lt_of_le_of_ne hR' hR0
        simp [Set.indicator, hR, gammaPDF_of_neg hneg]
  have hpull : (∫ R in Set.Ioi 0, (1 / (Nat.factorial k : ℝ)) *
      (R ^ (a - 1) * Real.exp (-(r * R)))) =
      (1 / (Nat.factorial k : ℝ)) *
        ∫ R in Set.Ioi 0, R ^ (a - 1) * Real.exp (-(r * R)) := by
    simpa only [mul_assoc] using
      (MeasureTheory.integral_const_mul (μ := volume.restrict (Set.Ioi 0))
        (r := 1 / (Nat.factorial k : ℝ))
        (f := fun R : ℝ => R ^ (a - 1) * Real.exp (-(r * R))))

  rw [heq, integral_indicator measurableSet_Ioi]
  simp_rw [mul_assoc]
  rw [hpull,
    Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr]
  dsimp [a, r]
  rw [show (k : ℝ) + 2 = ((k + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial,
    show ((k + 1 : ℕ) : ℝ) + 1 = (k + 2 : ℕ) by push_cast; ring,
    Real.rpow_natCast, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hk : (Nat.factorial k : ℝ) ≠ 0 := by positivity
  have hrp : (1 - ρ) ≠ 0 := sub_ne_zero.mpr hρ.ne'
  calc
    _ = ((1 / (1 - ρ)) ^ (k + 2)) * (k + 1) *
        ((Nat.factorial k : ℝ) / (Nat.factorial k : ℝ)) := by ring
    _ = _ := by rw [div_self hk, div_pow, one_pow]; ring

end BGW.BranchingRandomWalk.RandomStartProgenyTail
