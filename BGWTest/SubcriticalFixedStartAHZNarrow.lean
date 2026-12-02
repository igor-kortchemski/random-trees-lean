/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.BranchingRandomWalk.SubcriticalFixedStartAHZ

/-!
# Narrow consumer for the subcritical fixed-start AHZ asymptotic

The examples instantiate the interface at N-A's rational fixture `d = 3`, `λ = 1/10` (roots `2/5`
and `1/2`, normalization exponent `5/4`, renewal weight `6 - 5 exp (-x/10)`) with N-A's exact
domain certificates, and at the second fixture `d = 2`, `λ = 1/10`. The root constant unfolds to
the `limUnder` of the normalized zero-start tail, the zero-start case of the fixed-start limit
recovers it through `Filter.Tendsto.limUnder_eq`, the `x = 10` coefficient is
`(6 - 5 / exp 1) C₁ exp 5` after the renewal bridge legitimizes the real conversion, the root
constant is positive, and a positive rational start is covered at both fixtures. No closed value
of `C₁` is asserted. Only public declarations are used.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

/-! ## Domain certificates (N-A's fixtures and proof terms) -/

private theorem narrow_hd3 : 2 ≤ 3 := by norm_num

private theorem narrow_hd2 : 2 ≤ 2 := le_rfl

private theorem narrow_hlam : (0 : ℝ) < 1 / 10 := by norm_num

private theorem narrow_sqrt6 : Real.sqrt 6 < 49 / 20 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

private theorem narrow_sqrt2 : Real.sqrt 2 < 29 / 20 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

private theorem narrow_rate3 : sharedShiftCriticalRate ((3 : ℕ) : ℝ≥0∞) = 5 - 2 * Real.sqrt 6 := by
  unfold sharedShiftCriticalRate
  rw [ENNReal.toReal_natCast]
  norm_num

private theorem narrow_rate2 : sharedShiftCriticalRate ((2 : ℕ) : ℝ≥0∞) = 3 - 2 * Real.sqrt 2 := by
  unfold sharedShiftCriticalRate
  rw [ENNReal.toReal_natCast]
  norm_num

private theorem narrow_hsub3 : (1 : ℝ) / 10 < sharedShiftCriticalRate ((3 : ℕ) : ℝ≥0∞) := by
  rw [narrow_rate3]
  linarith [narrow_sqrt6]

private theorem narrow_hsub2 : (1 : ℝ) / 10 < sharedShiftCriticalRate ((2 : ℕ) : ℝ≥0∞) := by
  rw [narrow_rate2]
  linarith [narrow_sqrt2]

private theorem narrow_hdR3 : 1 < ((3 : ℕ) : ℝ≥0∞).toReal := by
  rw [ENNReal.toReal_natCast]
  norm_num

private theorem narrow_hdR2 : 1 < ((2 : ℕ) : ℝ≥0∞).toReal := by
  rw [ENNReal.toReal_natCast]
  norm_num

/-! ## The roots of the main fixture -/

private theorem narrow_disc3 :
    ((1 : ℝ) / 10) ^ 2 - 2 * (1 / 10) * (2 * ((3 : ℕ) : ℝ≥0∞).toReal - 1) + 1 =
      (1 / 10) ^ 2 := by
  rw [ENNReal.toReal_natCast]
  norm_num

private theorem narrow_rhoMinus3 : sharedShiftRhoMinus ((3 : ℕ) : ℝ≥0∞) (1 / 10) = 2 / 5 := by
  unfold sharedShiftRhoMinus
  rw [narrow_disc3, Real.sqrt_sq (by norm_num)]
  norm_num

private theorem narrow_rhoPlus3 : sharedShiftRhoPlus ((3 : ℕ) : ℝ≥0∞) (1 / 10) = 1 / 2 := by
  unfold sharedShiftRhoPlus
  rw [narrow_disc3, Real.sqrt_sq (by norm_num)]
  norm_num

private theorem narrow_exponent3 :
    sharedShiftRhoPlus ((3 : ℕ) : ℝ≥0∞) (1 / 10) / sharedShiftRhoMinus ((3 : ℕ) : ℝ≥0∞) (1 / 10) =
      5 / 4 := by
  rw [narrow_rhoPlus3, narrow_rhoMinus3]
  norm_num

/-- The hand calculation of a nonzero normalization exponent uses `ρ₋ > 0` (N-A). -/
example : sharedShiftRhoPlus ((3 : ℕ) : ℝ≥0∞) (1 / 10) /
    sharedShiftRhoMinus ((3 : ℕ) : ℝ≥0∞) (1 / 10) ≠ 0 := by
  have h1 := sharedShiftRhoMinus_pos narrow_hdR3 narrow_hlam narrow_hsub3
  have h2 := sharedShiftRhoMinus_lt_sharedShiftRhoPlus narrow_hdR3 narrow_hlam narrow_hsub3
  exact (div_pos (h1.trans h2) h1).ne'

/-- The nonvacuity check of the second fixture: its roots are ordered and positive. -/
example : 0 < sharedShiftRhoMinus ((2 : ℕ) : ℝ≥0∞) (1 / 10) ∧
    sharedShiftRhoMinus ((2 : ℕ) : ℝ≥0∞) (1 / 10) <
      sharedShiftRhoPlus ((2 : ℕ) : ℝ≥0∞) (1 / 10) :=
  ⟨sharedShiftRhoMinus_pos narrow_hdR2 narrow_hlam narrow_hsub2,
    sharedShiftRhoMinus_lt_sharedShiftRhoPlus narrow_hdR2 narrow_hlam narrow_hsub2⟩

/-! ## The renewal weight of the main fixture -/

private theorem narrow_renewal3 {x : ℝ} (hx : 0 ≤ x) :
    subcriticalDaryRenewalFunction 3 (1 / 10) x = 6 - 5 * Real.exp (-x / 10) := by
  have hκ : (2 * (1 / 2 : ℝ) + 1 / 10 - 1) = 1 / 10 := by norm_num
  unfold subcriticalDaryRenewalFunction
  simp only [hx, ↓reduceIte, narrow_rhoPlus3, hκ]
  have h1 : (1 / 2 + 1 / 10 : ℝ) / (1 / 10) = 6 := by norm_num
  have h2 : (1 / 2 - 1 : ℝ) / (1 / 10) = -5 := by norm_num
  rw [h1, h2, show -(1 / 10 : ℝ) * x = -x / 10 by ring]
  ring

private theorem narrow_renewal_ten :
    subcriticalDaryRenewalFunction 3 (1 / 10) 10 = 6 - 5 / Real.exp 1 := by
  rw [narrow_renewal3 (by norm_num), show -(10 : ℝ) / 10 = -1 by norm_num, Real.exp_neg,
    div_eq_mul_inv]

example : subcriticalDaryRenewalFunction 3 (1 / 10) 0 = 1 :=
  subcriticalDaryRenewalFunction_zero 3 narrow_hd3 (1 / 10) narrow_hlam narrow_hsub3

/-! ## The root constant is a `limUnder` -/

/-- Syntactically, the root constant is the `limUnder` of the normalized zero-start tail. -/
example : subcriticalRootConstant 3 narrow_hd3 (1 / 10) narrow_hlam narrow_hsub3 =
    Filter.limUnder atTop (fun n : ℕ =>
      (n : ℝ) ^ (sharedShiftRhoPlus ((3 : ℕ) : ℝ≥0∞) (1 / 10) /
          sharedShiftRhoMinus ((3 : ℕ) : ℝ≥0∞) (1 / 10)) *
        subcriticalDaryProgenyTailStart 3 narrow_hd3 (1 / 10) narrow_hlam narrow_hsub3 0 n) := by
  unfold subcriticalRootConstant
  rfl

/-- The zero-start case of the fixed-start limit is the defining limit of the root constant. -/
private theorem narrow_zero3 :
    Tendsto (fun n : ℕ =>
        (n : ℝ) ^ (sharedShiftRhoPlus ((3 : ℕ) : ℝ≥0∞) (1 / 10) /
            sharedShiftRhoMinus ((3 : ℕ) : ℝ≥0∞) (1 / 10)) *
          subcriticalDaryProgenyTailStart 3 narrow_hd3 (1 / 10) narrow_hlam narrow_hsub3 0 n)
      atTop (𝓝 (subcriticalRootConstant 3 narrow_hd3 (1 / 10) narrow_hlam narrow_hsub3)) := by
  have h := ahzSubcriticalFixedStartTail 3 narrow_hd3 (1 / 10) narrow_hlam narrow_hsub3
    (x := 0) le_rfl
  rw [subcriticalDaryRenewalFunction_zero 3 narrow_hd3 (1 / 10) narrow_hlam narrow_hsub3,
    mul_zero, Real.exp_zero, mul_one, mul_one] at h
  exact h

/-- `Filter.Tendsto.limUnder_eq` recovers precisely the root constant, with the identical proof
arguments. -/
example : Filter.limUnder atTop (fun n : ℕ =>
      (n : ℝ) ^ (sharedShiftRhoPlus ((3 : ℕ) : ℝ≥0∞) (1 / 10) /
          sharedShiftRhoMinus ((3 : ℕ) : ℝ≥0∞) (1 / 10)) *
        subcriticalDaryProgenyTailStart 3 narrow_hd3 (1 / 10) narrow_hlam narrow_hsub3 0 n) =
    subcriticalRootConstant 3 narrow_hd3 (1 / 10) narrow_hlam narrow_hsub3 :=
  narrow_zero3.limUnder_eq

/-- The same zero-start limit with the hand-computed exponent `5/4`. -/
example : Tendsto (fun n : ℕ => (n : ℝ) ^ ((5 : ℝ) / 4) *
      subcriticalDaryProgenyTailStart 3 narrow_hd3 (1 / 10) narrow_hlam narrow_hsub3 0 n)
    atTop (𝓝 (subcriticalRootConstant 3 narrow_hd3 (1 / 10) narrow_hlam narrow_hsub3)) := by
  have h := narrow_zero3
  rw [narrow_exponent3] at h
  exact h

/-! ## The start `x = 10` -/

private theorem narrow_unit_rhoPlus3 :
    exponentialIntensity (sharedShiftSubcriticalDaryLaw 3 narrow_hd3 (1 / 10) narrow_hlam
      narrow_hsub3) (sharedShiftRhoPlus ((3 : ℕ) : ℝ≥0∞) (1 / 10)) = 1 := by
  have hmean : offspringMean (Measure.dirac 3) = ((3 : ℕ) : ℝ≥0∞) := by
    simp [offspringMean]
  have hdirac : 1 < (offspringMean (Measure.dirac 3)).toReal := by
    rw [hmean]
    exact narrow_hdR3
  have hle : (1 : ℝ) / 10 ≤ sharedShiftCriticalRate (offspringMean (Measure.dirac 3)) := by
    rw [hmean]
    exact narrow_hsub3.le
  simpa only [sharedShiftSubcriticalDaryLaw, hmean] using
    exponentialIntensity_sharedShiftLaw_rhoPlus (Measure.dirac 3) hdirac narrow_hlam hle

/-- N-A's guarded renewal bridge at `x = 10` for the main fixture. -/
private theorem narrow_bridge_ten : @stoppedRenewal (tiltedStepLaw
    (sharedShiftSubcriticalDaryLaw 3 narrow_hd3 (1 / 10) narrow_hlam narrow_hsub3)
      (sharedShiftRhoPlus ((3 : ℕ) : ℝ≥0∞) (1 / 10)))
    (isProbabilityMeasure_tiltedStepLaw_of_eq_one _ narrow_unit_rhoPlus3) 10 =
      ENNReal.ofReal (6 - 5 / Real.exp 1) :=
  (stoppedRenewal_sharedShiftSubcriticalDaryLaw_eq 3 narrow_hd3 (1 / 10) narrow_hlam
    narrow_hsub3 (x := 10) (by norm_num)).trans (congrArg ENNReal.ofReal narrow_renewal_ten)

/-- The positivity of `R(10)` legitimizes the `ENNReal.ofReal`/real conversion. -/
private theorem narrow_coeff_pos : 0 < 6 - 5 / Real.exp 1 := by
  have h := subcriticalDaryRenewalFunction_pos 3 narrow_hd3 (1 / 10) narrow_hlam narrow_hsub3
    (x := 10) (by norm_num)
  rwa [narrow_renewal_ten] at h

private theorem narrow_bridge_toReal : (@stoppedRenewal (tiltedStepLaw
    (sharedShiftSubcriticalDaryLaw 3 narrow_hd3 (1 / 10) narrow_hlam narrow_hsub3)
      (sharedShiftRhoPlus ((3 : ℕ) : ℝ≥0∞) (1 / 10)))
    (isProbabilityMeasure_tiltedStepLaw_of_eq_one _ narrow_unit_rhoPlus3) 10).toReal =
      6 - 5 / Real.exp 1 := by
  rw [narrow_bridge_ten, ENNReal.toReal_ofReal narrow_coeff_pos.le]

/-- The fixed-start limit at `x = 10`: the renewal factor is the real stopped renewal, and the
coefficient is `(6 - 5 / e) C₁ e^5`, including `exp (ρ₊ 10) = exp 5`. -/
example : Tendsto (fun n : ℕ => (n : ℝ) ^ ((5 : ℝ) / 4) *
      subcriticalDaryProgenyTailStart 3 narrow_hd3 (1 / 10) narrow_hlam narrow_hsub3 10 n)
    atTop (𝓝 ((6 - 5 / Real.exp 1) *
      subcriticalRootConstant 3 narrow_hd3 (1 / 10) narrow_hlam narrow_hsub3 *
        Real.exp 5)) := by
  have h := ahzSubcriticalFixedStartTail 3 narrow_hd3 (1 / 10) narrow_hlam narrow_hsub3
    (x := 10) (by norm_num)
  have hR : subcriticalDaryRenewalFunction 3 (1 / 10) 10 = (@stoppedRenewal (tiltedStepLaw
      (sharedShiftSubcriticalDaryLaw 3 narrow_hd3 (1 / 10) narrow_hlam narrow_hsub3)
        (sharedShiftRhoPlus ((3 : ℕ) : ℝ≥0∞) (1 / 10)))
      (isProbabilityMeasure_tiltedStepLaw_of_eq_one _ narrow_unit_rhoPlus3) 10).toReal := by
    rw [narrow_bridge_toReal, narrow_renewal_ten]
  have hexp : Real.exp (sharedShiftRhoPlus ((3 : ℕ) : ℝ≥0∞) (1 / 10) * 10) = Real.exp 5 := by
    rw [narrow_rhoPlus3]
    norm_num
  rw [narrow_exponent3, hR, narrow_bridge_toReal, hexp] at h
  convert h using 2
  ring

/-! ## Positivity and the remaining starts -/

example : 0 < subcriticalRootConstant 3 narrow_hd3 (1 / 10) narrow_hlam narrow_hsub3 :=
  subcriticalRootConstant_pos 3 narrow_hd3 (1 / 10) narrow_hlam narrow_hsub3

example : 0 < subcriticalRootConstant 2 narrow_hd2 (1 / 10) narrow_hlam narrow_hsub2 :=
  subcriticalRootConstant_pos 2 narrow_hd2 (1 / 10) narrow_hlam narrow_hsub2

/-- A positive rational start at the main fixture: `R(1/2) = 6 - 5 exp (-1/20)`. -/
example : Tendsto (fun n : ℕ => (n : ℝ) ^ ((5 : ℝ) / 4) *
      subcriticalDaryProgenyTailStart 3 narrow_hd3 (1 / 10) narrow_hlam narrow_hsub3 (1 / 2) n)
    atTop (𝓝 (subcriticalRootConstant 3 narrow_hd3 (1 / 10) narrow_hlam narrow_hsub3 *
      (6 - 5 * Real.exp (-(1 / 20))) * Real.exp (1 / 4))) := by
  have h := ahzSubcriticalFixedStartTail 3 narrow_hd3 (1 / 10) narrow_hlam narrow_hsub3
    (x := 1 / 2) (by norm_num)
  rw [narrow_exponent3, narrow_renewal3 (by norm_num), narrow_rhoPlus3,
    show -(1 / 2 : ℝ) / 10 = -(1 / 20) by norm_num, show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num]
    at h
  exact h

/-- The interface at the second fixture `d = 2`, at the zero start and a positive rational
start; its discriminant is not assumed to be a rational square. -/
example : Tendsto (fun n : ℕ =>
      (n : ℝ) ^ (sharedShiftRhoPlus ((2 : ℕ) : ℝ≥0∞) (1 / 10) /
          sharedShiftRhoMinus ((2 : ℕ) : ℝ≥0∞) (1 / 10)) *
        subcriticalDaryProgenyTailStart 2 narrow_hd2 (1 / 10) narrow_hlam narrow_hsub2 0 n)
    atTop (𝓝 (subcriticalRootConstant 2 narrow_hd2 (1 / 10) narrow_hlam narrow_hsub2)) := by
  have h := ahzSubcriticalFixedStartTail 2 narrow_hd2 (1 / 10) narrow_hlam narrow_hsub2
    (x := 0) le_rfl
  rw [subcriticalDaryRenewalFunction_zero 2 narrow_hd2 (1 / 10) narrow_hlam narrow_hsub2,
    mul_zero, Real.exp_zero, mul_one, mul_one] at h
  exact h

example := ahzSubcriticalFixedStartTail 2 narrow_hd2 (1 / 10) narrow_hlam narrow_hsub2
  (x := 3 / 2) (by norm_num)

end BGW.BranchingRandomWalk
