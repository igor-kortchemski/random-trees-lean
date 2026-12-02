/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.StableTrees.IndexOne.LadderTimes
import BGW.StableTrees.IndexOne.Witness
import BGW.Probability.WordStatistics.MaximumSwap
import BGWTest.CriticalLogTailFixture
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Narrow consumer for the Cauchy ladder-time asymptotics

The mean-zero log-tail mixture exercises the cumulative-tail hypotheses and the common
explicit scale. Deterministic and symmetric walks check the entrance and ladder conventions.
-/

open Filter MeasureTheory Set
open scoped Topology ENNReal BGWTest.CriticalLogTailFixture
open BGW.Probability.WordStatistics (incrementLaw)
open BGW.LocallyFinite BGW.StableTrees.IndexOne BGW.StableTrees.Attraction
open BGW.Analysis.RegularVariation BGW.Probability.RandomWalk
open BGWTest.CriticalLogTailFixture

namespace BGWTest.LadderTimesNarrow

noncomputable section

local notation "ν" => incrementLaw criticalMeasure
local notation "L" => criticalLogScale
local notation "a" => tailQuantile ν
local notation "b" => truncCentering ν a
local notation "Λ" => cauchyLambda ν

local instance : IsProbabilityMeasure (incrementLaw criticalMeasure) := by
  unfold incrementLaw
  infer_instance

example : ν {-1} ≠ 0 ∧ ν {1} ≠ 0 := by
  have hmap (j : ℕ) : ν {(j : ℤ) - 1} = criticalMeasure {j} := by
    rw [incrementLaw, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    congr 1
    ext k
    simp
  have h0 : ν {-1} = criticalMeasure {0} := by simpa using hmap 0
  have h2 : ν {1} = criticalMeasure {2} := by simpa using hmap 2
  exact ⟨h0.symm ▸ criticalMeasure_zero_ne_zero, h2.symm ▸ criticalMeasure_two_ne_zero⟩

example : IsIndexOneStepLaw ν ∧ (∫ z, (z : ℝ) ∂ν) = 0 :=
  ⟨criticalIsIndexOneStepLaw, criticalMeanZero⟩

example : (∀ x : ℝ, 0 < x → 0 < L x) ∧ Measurable L ∧ SlowlyVarying L :=
  ⟨fun _ => criticalLogScale_pos, criticalLogScale_measurable, criticalLogScale_slowlyVarying⟩

example : Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (a n)) atTop (𝓝 1) :=
  criticalNorming

example {x : ℝ} (hx : 1 < x) :
    rightTail ν x = criticalAlpha.toReal * indexOneTail (⌈x⌉₊ + 1) :=
  criticalRightTail hx

example : ∃ h : ℝ → ℝ, Measurable h ∧ (∀ x : ℝ, 0 < x → 0 ≤ h x) ∧
    SlowlyVarying h ∧ Tendsto h atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => sumTail ν n / h n) atTop (𝓝 1) :=
  cauchy_exists_bergerRate criticalIsIndexOneStepLaw criticalMeanZero
    (fun _ => criticalLogScale_pos) criticalLogScale_measurable criticalLogScale_slowlyVarying
    criticalRightTail_asymp criticalNorming

example : Tendsto (fun n : ℕ => sumTail ν n / (L |b n| / indexOneIntegratedTail L |b n|))
    atTop (𝓝 1) :=
  cauchy_sumTail_asymp criticalIsIndexOneStepLaw criticalMeanZero
    (fun _ => criticalLogScale_pos) criticalLogScale_measurable criticalLogScale_slowlyVarying
    criticalRightTail_asymp criticalNorming

example : Tendsto (fun n : ℕ => |b n| / ((n : ℝ) * indexOneIntegratedTail L |b n|))
    atTop (𝓝 1) :=
  cauchy_absTruncCentering_asymp criticalIsIndexOneStepLaw criticalMeanZero
    (fun _ => criticalLogScale_pos) criticalLogScale_measurable criticalLogScale_slowlyVarying
    criticalRightTail_asymp criticalNorming

example : (∀ᶠ n : ℕ in atTop, b n < 0) ∧ Tendsto (fun n : ℕ => |b n|) atTop atTop :=
  cauchy_truncCentering_eventually_neg_and_abs_tendsto
    criticalIsIndexOneStepLaw criticalMeanZero criticalNorming

example : Λ = expLogSeries (sumTail ν) := rfl

example : Monotone Λ ∧ (∀ x, 0 < Λ x) ∧ SlowlyVarying Λ :=
  ⟨monotone_cauchyLambda ν, cauchyLambda_pos ν,
    slowlyVarying_cauchyLambda criticalIsIndexOneStepLaw criticalMeanZero
      (fun _ => criticalLogScale_pos) criticalLogScale_measurable criticalLogScale_slowlyVarying
      criticalRightTail_asymp criticalNorming⟩

example {x : ℝ} (hx : x ≤ 1) : Λ x = 1 := cauchyLambda_of_le_one ν hx

example :
    let f := expLogSeries (sumTail ν)
    Tendsto (fun n : ℕ => survivalTail ν (n + 1) / (L |b n| * f n / |b n|)) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => weakLadderTail ν n / (1 / f n)) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range (n + 1), survivalTail ν (k + 1)) / f n)
      atTop (𝓝 1) := by
  change Tendsto (fun n : ℕ => survivalTail ν (n + 1) / (L |b n| * Λ n / |b n|))
    atTop (𝓝 1) ∧ Tendsto (fun n : ℕ => weakLadderTail ν n / (1 / Λ n)) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range (n + 1), survivalTail ν (k + 1)) / Λ n)
      atTop (𝓝 1)
  refine ⟨cauchy_entrance_tail_asymp criticalIsIndexOneStepLaw criticalMeanZero
    (fun _ => criticalLogScale_pos) criticalLogScale_measurable criticalLogScale_slowlyVarying
    criticalRightTail_asymp criticalNorming, ?_,
    cauchy_entranceTail_partialSum_asymp criticalIsIndexOneStepLaw criticalMeanZero
      (fun _ => criticalLogScale_pos) criticalLogScale_measurable criticalLogScale_slowlyVarying
      criticalRightTail_asymp criticalNorming⟩
  simpa only [one_div, div_inv_eq_mul] using
    cauchy_firstLadder_tail_asymp criticalIsIndexOneStepLaw criticalMeanZero
      (fun _ => criticalLogScale_pos) criticalLogScale_measurable criticalLogScale_slowlyVarying
      criticalRightTail_asymp criticalNorming

private def threshold (n : ℕ) : ℝ := Real.sqrt (n : ℝ)

private theorem threshold_over_time :
    Tendsto (fun n : ℕ => threshold n / (n : ℝ)) atTop (𝓝 0) := by
  apply (Real.tendsto_sqrt_atTop.comp
    tendsto_natCast_atTop_atTop).inv_tendsto_atTop.congr
  intro n
  simp only [Function.comp_apply, Pi.inv_apply, threshold, Real.sqrt_div_self]

example (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ threshold n → j ≤ n →
      |weakLadderTail ν (n - j) / weakLadderTail ν n - 1| < ε :=
  cauchy_firstLadder_shift_ratio criticalIsIndexOneStepLaw criticalMeanZero
    (fun _ => criticalLogScale_pos) criticalLogScale_measurable criticalLogScale_slowlyVarying
    criticalRightTail_asymp criticalNorming threshold_over_time ε hε

example : Tendsto (fun n : ℕ => survivalTail ν (n + 1) / survivalTail ν ⌈threshold n⌉₊)
    atTop (𝓝 0) :=
  cauchy_entrance_ratio_zero criticalIsIndexOneStepLaw criticalMeanZero
    (fun _ => criticalLogScale_pos) criticalLogScale_measurable criticalLogScale_slowlyVarying
    criticalRightTail_asymp criticalNorming threshold_over_time

example : Tendsto (fun n : ℕ =>
    rightTail ν |b n| / (survivalTail ν n * weakLadderTail ν n)) atTop (𝓝 1) :=
  cauchy_bigJump_factor_asymp criticalIsIndexOneStepLaw criticalMeanZero
    (fun _ => criticalLogScale_pos) criticalLogScale_measurable criticalLogScale_slowlyVarying
    criticalRightTail_asymp criticalNorming

example : ¬ ∃ j : ℕ, 1 ≤ j ∧ (j : ℝ) ≤ threshold 0 := by
  rintro ⟨j, hj, hx⟩
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  norm_num [threshold] at hx
  linarith

example (n : ℕ) (hn : 1 ≤ n) : (1 : ℝ) ≤ threshold n ∧ 1 ≤ n := by
  exact ⟨by simpa [threshold] using
    Real.sqrt_le_sqrt (show (1 : ℝ) ≤ n by exact_mod_cast hn), hn⟩

example : survivalTail ν (0 + 1) / survivalTail ν ⌈threshold 0⌉₊ = 1 := by
  simp [threshold]

example : rightTail ν |b 0| / (survivalTail ν 0 * weakLadderTail ν 0) = rightTail ν 0 := by
  simp [truncCentering]

example (m : ℕ) :
    survivalTail ν (m ^ 2 + 1) / survivalTail ν ⌈threshold (m ^ 2)⌉₊ =
      survivalTail ν (m ^ 2 + 1) / survivalTail ν m := by
  rw [show threshold (m ^ 2) = (m : ℝ) by
    simp only [threshold, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg m)],
    Nat.ceil_natCast]

example (m : ℕ) :
    rightTail ν |b (m ^ 2)| / (survivalTail ν (m ^ 2) * weakLadderTail ν (m ^ 2)) =
      (rightTail ν |b (m ^ 2)| / survivalTail ν (m ^ 2)) / weakLadderTail ν (m ^ 2) := by
  rw [div_div]

end

section HandChecks

private theorem diracWalkPath (z : ℤ) (n : ℕ) :
    walkPath (fun _ => z) n = n * z := by
  simp [walkPath]

private theorem positiveDirac_ladder_succ (n : ℕ) :
    weakLadderTail (Measure.dirac (1 : ℤ)) (n + 1) = 0 := by
  rw [weakLadderTail, measureReal_def, Measure.infinitePi_dirac (fun _ : ℕ => (1 : ℤ)),
    Measure.dirac_apply' _ (measurableSet_weakLadderTail _), indicator_apply]
  have h : ¬ (∀ k < n + 1, walkPath (fun _ => (1 : ℤ)) (k + 1) < 0) := by
    intro h
    have h0 := h 0 n.zero_lt_succ
    simp [diracWalkPath] at h0
  change (if ∀ k < n + 1, walkPath (fun _ => (1 : ℤ)) (k + 1) < 0 then
    (1 : ℝ≥0∞) else 0).toReal = 0
  rw [ite_eq_right h, ENNReal.toReal_zero]

example : weakLadderTail (Measure.dirac (1 : ℤ)) 0 = 1 := weakLadderTail_zero _
example : weakLadderTail (Measure.dirac (1 : ℤ)) 1 = 0 := positiveDirac_ladder_succ 0
example (n : ℕ) : weakLadderTail (Measure.dirac (1 : ℤ)) (n + 1) = 0 :=
  positiveDirac_ladder_succ n

example (n : ℕ) : weakLadderTail (Measure.dirac (-1 : ℤ)) n = 1 := by
  rw [weakLadderTail, measureReal_def, Measure.infinitePi_dirac (fun _ : ℕ => (-1 : ℤ)),
    Measure.dirac_apply' _ (measurableSet_weakLadderTail _), indicator_apply]
  have h : ∀ k < n, walkPath (fun _ => (-1 : ℤ)) (k + 1) < 0 := by
    intro k _
    rw [diracWalkPath]
    exact mul_neg_of_pos_of_neg (by positivity) (by norm_num)
  change (if ∀ k < n, walkPath (fun _ => (-1 : ℤ)) (k + 1) < 0 then
    (1 : ℝ≥0∞) else 0).toReal = 1
  rw [ite_eq_left h, ENNReal.toReal_one]

private theorem negativeDirac_sumTail_succ (n : ℕ) :
    sumTail (Measure.dirac (-1 : ℤ)) (n + 1) = 0 := by
  have hm : MeasurableSet {ω : ℕ → ℤ | 0 ≤ ∑ i ∈ Finset.range (n + 1), ω i} :=
    measurableSet_le measurable_const (measurable_walkPath (n + 1))
  rw [sumTail_eq_infinitePi, measureReal_def, Measure.infinitePi_dirac (fun _ : ℕ => (-1 : ℤ)),
    Measure.dirac_apply' _ hm, indicator_apply]
  change (if 0 ≤ walkPath (fun _ => (-1 : ℤ)) (n + 1) then (1 : ℝ≥0∞) else 0).toReal = 0
  have h : walkPath (fun _ => (-1 : ℤ)) (n + 1) < 0 := by
    rw [diracWalkPath]
    exact mul_neg_of_pos_of_neg (by positivity) (by norm_num)
  rw [ite_eq_right h.not_ge, ENNReal.toReal_zero]

example (x : ℝ) : cauchyLambda (Measure.dirac (-1 : ℤ)) x = 1 := by
  simp [cauchyLambda, expLogSeries, negativeDirac_sumTail_succ]

noncomputable section

private def symmetricLaw : Measure ℤ :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac 1 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (-1)

private instance : IsProbabilityMeasure symmetricLaw where
  measure_univ := by simp [symmetricLaw, ENNReal.inv_two_add_inv_two]

private theorem symmetric_eval_zero (S : Set ℤ) :
    (Measure.infinitePi fun _ : ℕ => symmetricLaw).real ((fun ω => ω 0) ⁻¹' S) =
      symmetricLaw.real S := by
  rw [← map_measureReal_apply (measurable_pi_apply 0) MeasurableSet.of_discrete,
    Measure.infinitePi_map_eval]

private theorem symmetric_nonnegative : symmetricLaw.real (Ici 0) = 1 / 2 := by
  norm_num [symmetricLaw, measureReal_def, Measure.add_apply, Measure.smul_apply,
    Measure.dirac_apply, Set.indicator_apply, ENNReal.toReal_inv]

private theorem symmetric_negative : symmetricLaw.real (Iio 0) = 1 / 2 := by
  norm_num [symmetricLaw, measureReal_def, Measure.add_apply, Measure.smul_apply,
    Measure.dirac_apply, Set.indicator_apply, ENNReal.toReal_inv]

example : sumTail symmetricLaw 1 = 1 / 2 := by
  rw [sumTail_eq_infinitePi]
  convert (symmetric_eval_zero (Ici 0)).trans symmetric_nonnegative using 2
  ext ω
  simp

private theorem symmetric_entrance_one : survivalTail symmetricLaw 2 = 1 / 2 := by
  rw [survivalTail]
  convert (symmetric_eval_zero (Ici 0)).trans symmetric_nonnegative using 2
  ext ω
  constructor
  · intro h
    simpa using h 1 (by decide)
  · intro h k hk
    have hd : k = 0 ∨ k = 1 := by omega
    rcases hd with rfl | rfl
    · simp
    · simpa using h

private theorem symmetric_ladder_one : weakLadderTail symmetricLaw 1 = 1 / 2 := by
  rw [weakLadderTail]
  convert (symmetric_eval_zero (Iio 0)).trans symmetric_negative using 2
  ext ω
  simp [walkPath]

example : (1 : ℝ) * (1 / 2) + (1 / 2) * 1 = 1 := by
  simpa [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    symmetric_entrance_one, symmetric_ladder_one] using wienerHopf_product symmetricLaw 1

example {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    (∑' n : ℕ, survivalTail symmetricLaw (n + 1) * s ^ n) *
      (∑' n : ℕ, weakLadderTail symmetricLaw n * s ^ n) = (1 - s)⁻¹ := by
  rw [(entranceGenerating_eq_exp symmetricLaw hs).tsum_eq,
    (weakLadderGenerating_eq symmetricLaw hs).tsum_eq, mul_left_comm,
    ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

end

end HandChecks

end BGWTest.LadderTimesNarrow
