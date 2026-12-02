/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.RandomStartProgenyTail
public import BGW.BranchingRandomWalk.CriticalUndershoot
public import BGW.BranchingRandomWalk.CriticalDaryField
public import BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesFinite
import BGW.BranchingRandomWalk.CriticalDaryAHZAuxWeights
import BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAux
import BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAuxShared
import BGW.BranchingRandomWalk.CriticalDaryLeafTail

/-!
# Critical deterministic d-ary progeny estimates

For critical deterministic d-ary shared litters, this module supplies almost-sure finite
progeny, the AHZ first-negative-leaf estimate, its exact strict-tail transfer and the uniform
progeny estimate. It publicly re-exports the shared-litter law from `CriticalDaryField`, and
contains the progeny tail and fixed-start weight used by these statements.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

/-! ## The deterministic d-ary critical model and its fixed-start weight -/

/-- The real strict tail of total surviving progeny from a fixed real start. Infinite progeny
belongs to every strict finite tail. Negative starts give zero; a nonnegative start counts the
root, so the tail at `n = 0` is one. -/
def criticalDaryProgenyTailStart (d : ℕ) (hd : 2 ≤ d) (x : ℝ) (n : ℕ) : ℝ :=
  (fieldLaw (sharedShiftCriticalDaryLaw d hd)
    {ω | (n : ℝ≥0∞) < totalSurvivingProgeny x ω}).toReal

/-- The binary fixed-start progeny tail agrees with the critical binary tail. -/
theorem criticalDaryProgenyTailStart_two (x : ℝ) (n : ℕ) :
    criticalDaryProgenyTailStart 2 (by omega) x n = criticalProgenyTailStart x n := by
  simp only [criticalDaryProgenyTailStart, criticalProgenyTailStart,
    sharedShiftCriticalDaryLaw_two]

/-- The explicit fixed-start critical weight, extended by zero to negative starts. The nonnegative
branch is the source coefficient times the affine stopped-renewal value and exponential tilt. It
is totalized for every `d`, with junk values for `d < 2`: for `x ≥ 0` they are `W_0(x) = e^x`
and `W_1(x) = 0` by totalized division; the probabilistic interpretation requires `2 ≤ d`. -/
def criticalDaryFixedStartWeight (d : ℕ) (x : ℝ) : ℝ :=
  if 0 ≤ x then
    ((1 - sharedShiftCriticalRate d) /
        (2 * sharedShiftCriticalRate d * ((d : ℝ) - 1))) *
      (1 + (1 + sharedShiftCriticalRate d) * x / 2) *
      Real.exp (sharedShiftCriticalTilt d * x)
  else 0

/-- At the origin the fixed-start weight is the root constant `1 + √(d/(d-1))`. -/
theorem criticalDaryFixedStartWeight_zero (d : ℕ) (hd : 2 ≤ d) :
    criticalDaryFixedStartWeight d 0 =
      1 + Real.sqrt ((d : ℝ) / ((d : ℝ) - 1)) := by
  rw [criticalDaryFixedStartWeight, ite_eq_left le_rfl]
  simp only [mul_zero, add_zero, zero_div, Real.exp_zero, mul_one]
  exact CriticalDaryAHZAux.criticalDary_root_coefficient d hd

/-- The binary shared-litter weight is exactly the critical binary fixed-start weight. This is the
required `d = 2` recovery of the renewal normalization. -/
theorem criticalDaryFixedStartWeight_two (x : ℝ) :
    criticalDaryFixedStartWeight 2 x = criticalFixedStartWeight x := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hrate : sharedShiftCriticalRate 2 = 3 - 2 * Real.sqrt 2 := by
    norm_num [sharedShiftCriticalRate]
  have htilt : sharedShiftCriticalTilt 2 = Real.sqrt 2 - 1 := by
    unfold sharedShiftCriticalTilt
    norm_num
    ring
  have hne : 3 - 2 * Real.sqrt 2 ≠ 0 := by nlinarith
  have hcoef : (1 - sharedShiftCriticalRate 2) /
      (2 * sharedShiftCriticalRate 2 * ((2 : ℝ) - 1)) = 1 + Real.sqrt 2 := by
    rw [hrate]
    norm_num
    field_simp [hne]
    nlinarith
  have haff (y : ℝ) : 1 + (1 + sharedShiftCriticalRate 2) * y / 2 =
      1 + (2 - Real.sqrt 2) * y := by
    rw [hrate]
    ring
  rw [criticalDaryFixedStartWeight, criticalFixedStartWeight]
  by_cases hx : 0 ≤ x
  · simp only [hx, ite_true]
    norm_num at hcoef ⊢
    rw [hcoef, haff, htilt]
  · simp [hx]

/-! ## Leaves, progeny and their estimates -/

/-- The real strict tail of the number of first negative leaves from a fixed start under the
critical deterministic d-ary field. Infinity belongs to every finite strict tail; probability
mass is finite, so `.toReal` preserves it even when the count is infinite. At a negative start,
the tail is one at `n = 0` and zero for `n ≥ 1`. This generalizes
`criticalFirstNegativeTailStart` for the critical binary walk. -/
def criticalDaryFirstNegativeTailStart (d : ℕ) (hd : 2 ≤ d) (x : ℝ) (n : ℕ) : ℝ :=
  (fieldLaw (sharedShiftCriticalDaryLaw d hd)
    {ω | (n : ℝ≥0∞) < firstNegativeProgeny x ω}).toReal

private theorem offspringMean_dirac (d : ℕ) :
    offspringMean (Measure.dirac d) = (d : ℝ≥0∞) := by
  simp [offspringMean]

private theorem one_lt_offspringMean_dirac (d : ℕ) (hd : 2 ≤ d) :
    1 < (offspringMean (Measure.dirac d)).toReal := by
  norm_num [offspringMean]
  exact_mod_cast (show 1 < d by omega)

/-- Every litter of the critical deterministic d-ary field has size `d` almost surely. -/
private theorem ae_criticalDary_count (d : ℕ) (hd : 2 ≤ d) :
    ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd), ∀ u, (ω u).1 = d := by
  refine CriticalDaryProgenyEstimatesAux.ae_forall_count_eq _ d ?_
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate d)) :=
    isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos (by
      norm_num
      exact_mod_cast (show 1 < d by omega)))
  unfold sharedShiftCriticalDaryLaw
  exact CriticalDaryProgenyEstimatesAux.sharedShiftLaw_map_fst _ _ _

/-- Leaves and internal vertices of the finite full d-ary survivor tree satisfy
`L = 1 + (d - 1) Z` almost surely, generalizing the binary `L = Z + 1`. -/
theorem ae_criticalDaryFirstNegativeProgeny_eq (d : ℕ) (hd : 2 ≤ d) (x : ℝ) :
    ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd),
      firstNegativeProgeny x ω =
        1 + ((d : ℝ≥0∞) - 1) * totalSurvivingProgeny x ω := by
  filter_upwards [ae_criticalDary_count d hd,
    ae_criticalDaryTotalSurvivingProgeny_ne_top d hd x] with ω hdeg hfin
  exact CriticalDaryProgenyEstimatesAux.firstNegativeProgeny_eq_one_add_mul (by omega) hdeg hfin

/-- The deterministic leaf-to-progeny identity gives an exact strict-tail transfer at the shifted
index `1 + (d - 1) n`; no asymptotic comparison is hidden in this equality. It generalizes
`criticalFirstNegativeTailStart_add_one`. -/
theorem criticalDaryFirstNegativeTailStart_eq (d : ℕ) (hd : 2 ≤ d) (x : ℝ) (n : ℕ) :
    criticalDaryFirstNegativeTailStart d hd x (1 + (d - 1) * n) =
      criticalDaryProgenyTailStart d hd x n := by
  have hc0 : ((d : ℝ≥0∞) - 1) ≠ 0 := by
    have h1 : (1 : ℝ≥0∞) < d := by exact_mod_cast (show 1 < d by omega)
    exact (tsub_pos_of_lt h1).ne'
  have hctop : ((d : ℝ≥0∞) - 1) ≠ ⊤ := ENNReal.sub_ne_top (ENNReal.natCast_ne_top d)
  have hcast : ((1 + (d - 1) * n : ℕ) : ℝ≥0∞) = 1 + ((d : ℝ≥0∞) - 1) * n := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, ENNReal.natCast_sub]
  unfold criticalDaryFirstNegativeTailStart criticalDaryProgenyTailStart
  congr 1
  apply measure_congr
  filter_upwards [ae_criticalDaryFirstNegativeProgeny_eq d hd x] with ω hω
  rw [hω, hcast, ENNReal.add_lt_add_iff_left ENNReal.one_ne_top,
    ENNReal.mul_lt_mul_iff_right hc0 hctop]

/-- [AidekonHuZindy2013], Theorem 2(i) for leaves, Theorem 1(i) for progeny, and Lemma 2 for the
coefficient relation, give the normalized first-negative-leaf tail coefficient
`(d - 1) * criticalDaryFixedStartWeight d x` for the critical deterministic d-ary shared-shift
law. It generalizes `ahzCriticalBinaryLeafTail` for the critical binary walk. -/
theorem ahzCriticalDaryFirstNegativeTail (d : ℕ) (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ =>
        (n * Real.log n ^ 2) * criticalDaryFirstNegativeTailStart d hd x n)
      atTop (𝓝 (((d : ℝ) - 1) * criticalDaryFixedStartWeight d x)) := by
  have hρ : 0 < sharedShiftCriticalTilt d :=
    (criticalDaryLaw_isCriticalLaw d hd).params.rho_pos
  have hlam : 0 < sharedShiftCriticalRate d :=
    sharedShiftCriticalRate_pos (by
    rw [ENNReal.toReal_natCast]
    exact_mod_cast (show 1 < d by omega))
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have h1lam : 1 - sharedShiftCriticalRate d = 2 * sharedShiftCriticalTilt d := by
    rw [sharedShiftCriticalTilt_eq]
    ring
  have ha : 1 - sharedShiftCriticalTilt d = (1 + sharedShiftCriticalRate d) / 2 := by
    rw [sharedShiftCriticalTilt_eq]
    ring
  have hratio : sharedShiftCriticalTilt d / sharedShiftCriticalRate d =
      (d : ℝ) - 1 + Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)) := by
    rw [← criticalDary_criticalConstant_div_laplaceRate d hd]
    exact criticalDary_criticalConstant_div_laplaceRate_eq d hd
  have hcoef : ((d : ℝ) - 1) * criticalDaryFixedStartWeight d x =
      ((d : ℝ) - 1 + Real.sqrt ((d : ℝ) * ((d : ℝ) - 1))) *
        (1 + (1 - sharedShiftCriticalTilt d) * x) *
        Real.exp (sharedShiftCriticalTilt d * x) := by
    rw [criticalDaryFixedStartWeight, ite_eq_left hx, ← hratio, ha]
    field_simp [hlam.ne', hd1.ne']
    ring_nf
    rw [h1lam]
    ring
  simpa only [criticalDaryFirstNegativeTailStart, ← hcoef] using
    ahzCriticalDaryLeafTail d hd hx

/-- [AidekonHuZindy2013], Proposition 3 and Lemmas 13--14, as used by [Kortchemski2013], give one
constant for each `d`, uniformly
for every `x ≥ 0` and `n ≥ 2`, with no extra estimate premise. It generalizes
`critical_binary_progeny_tail_le`. -/
theorem critical_dary_progeny_tail_le (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x → ∀ n : ℕ, 2 ≤ n →
      fieldLaw (sharedShiftCriticalDaryLaw d hd)
          {ω | (n : ℝ≥0∞) < totalSurvivingProgeny x ω} ≤
        ENNReal.ofReal (C * (x + 1) * Real.exp (sharedShiftCriticalTilt d * x) /
          (n * Real.log n ^ 2)) := by
  exact CriticalDaryProgenyEstimatesAux.criticalDary_progeny_tail_le_aux d hd
    (ae_criticalDaryFirstNegativeProgeny_eq d hd)

end BGW.BranchingRandomWalk
