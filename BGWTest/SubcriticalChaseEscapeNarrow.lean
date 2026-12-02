/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.BranchingRandomWalk.SubcriticalChaseEscape

/-!
# Narrow consumer for the subcritical chase--escape analytical tails

The numerical fixture has `ρ₋ = 2/5`, `ρ₊ = 1/2` and exponent `5/4`. The checks use the closed
boundary-weight equation at depths one and two, specialize the general limit independently at the
root and at `{[], [1]}`, and compare the root-only corollary with the same root constant.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

private theorem narrow_hd : 2 ≤ 3 := by norm_num

private theorem narrow_hlam : (0 : ℝ) < 1 / 10 := by norm_num

private theorem narrow_sqrt6 : Real.sqrt 6 < 49 / 20 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

private theorem narrow_rate :
    sharedShiftCriticalRate ((3 : ℕ) : ℝ≥0∞) = 5 - 2 * Real.sqrt 6 := by
  unfold sharedShiftCriticalRate
  rw [ENNReal.toReal_natCast]
  norm_num

private theorem narrow_hsub :
    (1 : ℝ) / 10 < sharedShiftCriticalRate ((3 : ℕ) : ℝ≥0∞) := by
  rw [narrow_rate]
  linarith [narrow_sqrt6]

private theorem narrow_disc :
    ((1 : ℝ) / 10) ^ 2 - 2 * (1 / 10) *
        (2 * ((3 : ℕ) : ℝ≥0∞).toReal - 1) + 1 = (1 / 10) ^ 2 := by
  rw [ENNReal.toReal_natCast]
  norm_num

private theorem narrow_rhoMinus :
    sharedShiftRhoMinus ((3 : ℕ) : ℝ≥0∞) (1 / 10) = 2 / 5 := by
  unfold sharedShiftRhoMinus
  rw [narrow_disc, Real.sqrt_sq (by norm_num)]
  norm_num

private theorem narrow_rhoPlus : sharedShiftRhoPlus ((3 : ℕ) : ℝ≥0∞) (1 / 10) = 1 / 2 := by
  unfold sharedShiftRhoPlus
  rw [narrow_disc, Real.sqrt_sq (by norm_num)]
  norm_num

private theorem narrow_exponent :
    sharedShiftRhoPlus ((3 : ℕ) : ℝ≥0∞) (1 / 10) /
      sharedShiftRhoMinus ((3 : ℕ) : ℝ≥0∞) (1 / 10) = 5 / 4 := by
  rw [narrow_rhoPlus, narrow_rhoMinus]
  norm_num

private theorem narrow_sqrtDisc :
    Real.sqrt (((1 : ℝ) / 10) ^ 2 - 2 * (1 / 10) * (2 * ((3 : ℕ) : ℝ) - 1) + 1) = 1 / 10 := by
  rw [show ((1 : ℝ) / 10) ^ 2 - 2 * (1 / 10) * (2 * ((3 : ℕ) : ℝ) - 1) + 1 =
    (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem narrow_weight_one :
    subcriticalDaryBoundaryStartWeight 3 narrow_hd (1 / 10) narrow_hlam narrow_hsub 0 =
      subcriticalRootConstant 3 narrow_hd (1 / 10) narrow_hlam narrow_hsub / 3 := by
  rw [subcriticalDaryBoundaryStartWeight_eq, narrow_rhoMinus, narrow_rhoPlus, narrow_sqrtDisc]
  norm_num [zpow_neg_one]
  ring

private theorem narrow_weight_two :
    subcriticalDaryBoundaryStartWeight 3 narrow_hd (1 / 10) narrow_hlam narrow_hsub 1 =
      11 * subcriticalRootConstant 3 narrow_hd (1 / 10) narrow_hlam narrow_hsub / 9 := by
  rw [subcriticalDaryBoundaryStartWeight_eq, narrow_rhoMinus, narrow_rhoPlus, narrow_sqrtDisc]
  norm_num [zpow_neg_one]
  ring

private theorem narrow_root_boundary :
    criticalDaryBoundary 3 ({[]} : Finset Address) = {[1], [2], [3]} := by decide

private theorem narrow_root_coefficient :
    (∑ _u : ↥(criticalDaryBoundary 3 {[]}),
      subcriticalDaryBoundaryStartWeight 3 narrow_hd (1 / 10) narrow_hlam narrow_hsub
        (_u.1.length - 1)) =
      subcriticalRootConstant 3 narrow_hd (1 / 10) narrow_hlam narrow_hsub := by
  rw [narrow_root_boundary, Finset.sum_coe_sort {[1], [2], [3]}
    (fun u : Address => subcriticalDaryBoundaryStartWeight 3 narrow_hd (1 / 10) narrow_hlam
      narrow_hsub (u.length - 1))]
  norm_num [Finset.sum_insert, Finset.sum_singleton, narrow_weight_one]
  ring

example : Tendsto (fun n : ℕ =>
    (n : ℝ) ^ (sharedShiftRhoPlus ((3 : ℕ) : ℝ≥0∞) (1 / 10) /
      sharedShiftRhoMinus ((3 : ℕ) : ℝ≥0∞) (1 / 10)) *
      subcriticalDaryConnectedFiniteSetTail 3 narrow_hd (1 / 10) narrow_hlam narrow_hsub {[]} n)
    atTop (𝓝 (subcriticalRootConstant 3 narrow_hd (1 / 10) narrow_hlam narrow_hsub)) :=
  tendsto_subcriticalDaryConnectedFiniteSetTail_root 3 narrow_hd (1 / 10) narrow_hlam narrow_hsub

example : Tendsto (fun n : ℕ => (n : ℝ) ^ (5 / 4 : ℝ) *
    subcriticalDaryConnectedFiniteSetTail 3 narrow_hd (1 / 10) narrow_hlam narrow_hsub {[]} n)
    atTop (𝓝 (subcriticalRootConstant 3 narrow_hd (1 / 10) narrow_hlam narrow_hsub)) := by
  have h := tendsto_subcriticalDaryConnectedFiniteSetTail 3 narrow_hd (1 / 10) narrow_hlam
    narrow_hsub {[]} (isCriticalDaryInitialSet_singleton_root 3 narrow_hd)
  rw [narrow_exponent, narrow_root_coefficient] at h
  exact h

private theorem narrow_two_initial :
    IsCriticalDaryInitialSet 3 ({[], [1]} : Finset Address) := by
  norm_num [IsCriticalDaryInitialSet, IsDaryAddress]

private theorem narrow_two_boundary :
    criticalDaryBoundary 3 ({[], [1]} : Finset Address) =
      {[2], [3], [1, 1], [1, 2], [1, 3]} := by decide

private theorem narrow_two_coefficient :
    (∑ _u : ↥(criticalDaryBoundary 3 ({[], [1]} : Finset Address)),
      subcriticalDaryBoundaryStartWeight 3 narrow_hd (1 / 10) narrow_hlam narrow_hsub
        (_u.1.length - 1)) =
      13 * subcriticalRootConstant 3 narrow_hd (1 / 10) narrow_hlam narrow_hsub / 3 := by
  rw [narrow_two_boundary, Finset.sum_coe_sort {[2], [3], [1, 1], [1, 2], [1, 3]}
    (fun u : Address => subcriticalDaryBoundaryStartWeight 3 narrow_hd (1 / 10) narrow_hlam
      narrow_hsub (u.length - 1))]
  norm_num [Finset.sum_insert, Finset.sum_singleton, narrow_weight_one, narrow_weight_two]
  ring

example : Tendsto (fun n : ℕ => (n : ℝ) ^ (5 / 4 : ℝ) *
    subcriticalDaryConnectedFiniteSetTail 3 narrow_hd (1 / 10) narrow_hlam narrow_hsub
      ({[], [1]} : Finset Address) n)
    atTop (𝓝 (13 * subcriticalRootConstant 3 narrow_hd (1 / 10) narrow_hlam narrow_hsub /
      3)) := by
  have h := tendsto_subcriticalDaryConnectedFiniteSetTail 3 narrow_hd (1 / 10) narrow_hlam
    narrow_hsub {[], [1]} narrow_two_initial
  rw [narrow_exponent, narrow_two_coefficient] at h
  exact h

end BGW.BranchingRandomWalk
