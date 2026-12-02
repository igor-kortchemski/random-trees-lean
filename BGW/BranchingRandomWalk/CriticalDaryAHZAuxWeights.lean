/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalUndershoot
import all BGW.BranchingRandomWalk.RandomStartProgenyTailAuxWeights
import all BGW.BranchingRandomWalk.RandomStartProgenyTailAuxGamma

/-!
# Coefficient and integral helpers for critical deterministic d-ary tails

These are implementation-local algebraic identities and wrappers around the exponential-clock and
Gamma integration calculations used by the critical binary random-start tail. They do not change
the public d-ary statements.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk.CriticalDaryAHZAux

/-- The square-root form of the constant in front of the stopped-renewal value. -/
theorem criticalDary_root_coefficient (d : ℕ) (hd : 2 ≤ d) :
    ((1 - sharedShiftCriticalRate d) /
        (2 * sharedShiftCriticalRate d * ((d : ℝ) - 1))) =
      1 + Real.sqrt ((d : ℝ) / ((d : ℝ) - 1)) := by
  have hdR : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hm : 0 < (d : ℝ) - 1 := by linarith
  let s := Real.sqrt ((d : ℝ) * ((d : ℝ) - 1))
  have hs : s ^ 2 = (d : ℝ) * ((d : ℝ) - 1) := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hqr : Real.sqrt ((d : ℝ) / ((d : ℝ) - 1)) = s / ((d : ℝ) - 1) := by
    rw [show (d : ℝ) / ((d : ℝ) - 1) = (s / ((d : ℝ) - 1)) ^ 2 by
      rw [div_pow, hs]
      field_simp [hm.ne']]
    exact Real.sqrt_sq (div_nonneg hs0 hm.le)
  have hlam : sharedShiftCriticalRate d = 2 * (d : ℝ) - 1 - 2 * s := by
    simp [sharedShiftCriticalRate, s]
  have hlam0 : 0 < 2 * (d : ℝ) - 1 - 2 * s := by
    rw [← hlam]
    exact sharedShiftCriticalRate_pos (by
      norm_num
      exact_mod_cast (show 1 < d by omega))
  rw [hqr, hlam]
  field_simp [hlam0.ne', hm.ne']
  nlinarith [hs]

/-- The critical tilt is positive on the deterministic d-ary domain. -/
theorem criticalDary_tilt_pos (d : ℕ) (hd : 2 ≤ d) :
    0 < sharedShiftCriticalTilt d := by
  have hdR : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hm : 0 < (d : ℝ) - 1 := by linarith
  have hs : Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)) ^ 2 =
      (d : ℝ) * ((d : ℝ) - 1) := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)) := Real.sqrt_nonneg _
  have hlow : (d : ℝ) - 1 < Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)) := by
    nlinarith
  simp only [sharedShiftCriticalTilt, ENNReal.toReal_natCast]
  linarith

/-- The critical tilt is less than one on the deterministic d-ary domain. -/
theorem criticalDary_tilt_lt_one (d : ℕ) (hd : 2 ≤ d) :
    sharedShiftCriticalTilt d < 1 := by
  have hdR : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hs : Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)) ^ 2 =
      (d : ℝ) * ((d : ℝ) - 1) := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)) := Real.sqrt_nonneg _
  simp only [sharedShiftCriticalTilt, ENNReal.toReal_natCast]
  nlinarith

/-- The critical rate expressed using the complementary exponential scale. -/
theorem criticalDary_rate_eq (d : ℕ) (hd : 2 ≤ d) :
    sharedShiftCriticalRate d =
      (1 - sharedShiftCriticalTilt d) ^ 2 / (d : ℝ) := by
  have hd0 : (d : ℝ) ≠ 0 := by
    exact_mod_cast (show d ≠ 0 by omega)
  have hdR : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hs : Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)) ^ 2 =
      (d : ℝ) * ((d : ℝ) - 1) := Real.sq_sqrt
        (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  simp only [sharedShiftCriticalRate, sharedShiftCriticalTilt, ENNReal.toReal_natCast]
  field_simp [hd0]
  nlinarith [hs]

/-- Average a generic critical fixed-start exponential profile over a strictly gated clock. -/
theorem criticalDary_clock_integral (d : ℕ) (hd : 2 ≤ d) (R : ℝ) :
    (∫ e in Set.Iio R, (if 0 ≤ R - e then
        ((1 - sharedShiftCriticalRate d) /
          (2 * sharedShiftCriticalRate d * ((d : ℝ) - 1))) *
          (1 + (1 + sharedShiftCriticalRate d) * (R - e) / 2) *
          Real.exp (sharedShiftCriticalTilt d * (R - e)) else 0)
      ∂expMeasure (sharedShiftCriticalRate d)) =
      if 0 ≤ R then
        (1 + Real.sqrt ((d : ℝ) / ((d : ℝ) - 1))) * sharedShiftCriticalRate d * R *
          Real.exp (sharedShiftCriticalTilt d * R) else 0 := by
  have hlam : 0 < sharedShiftCriticalRate d := sharedShiftCriticalRate_pos (by
    norm_num
    exact_mod_cast (show 1 < d by omega))
  have ha : (1 + sharedShiftCriticalRate d) / 2 =
      sharedShiftCriticalTilt d + sharedShiftCriticalRate d := by
    rw [sharedShiftCriticalTilt_eq]
    ring
  have hfun (x : ℝ) : 1 + (1 + sharedShiftCriticalRate d) * x / 2 =
      1 + (sharedShiftCriticalTilt d + sharedShiftCriticalRate d) * x := by
    calc
      1 + (1 + sharedShiftCriticalRate d) * x / 2 =
          1 + ((1 + sharedShiftCriticalRate d) / 2) * x := by ring
      _ = 1 + (sharedShiftCriticalTilt d + sharedShiftCriticalRate d) * x := by rw [ha]
  simp_rw [hfun]
  rw [RandomStartProgenyTail.integral_clock_fixed_weight_eq (R := R) hlam]
  rw [criticalDary_root_coefficient d hd]

/-- The Gamma first moment against a subcritical exponential tilt. -/
theorem criticalDary_gamma_integral (k : ℕ) {ρ : ℝ} (hρ : ρ < 1) :
    (∫ R, (if 0 ≤ R then R * Real.exp (ρ * R) else 0)
      ∂gammaMeasure (k + 1) 1) = (k + 1) / (1 - ρ) ^ (k + 2) :=
  RandomStartProgenyTail.integral_gamma_first_exp_moment k hρ

end BGW.BranchingRandomWalk.CriticalDaryAHZAux
