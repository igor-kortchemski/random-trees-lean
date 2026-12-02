/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Private split-ratio integrals

The centered split has zero mean and second moment `1/24` on the unit interval.
-/

open MeasureTheory Set Filter Topology
open scoped BigOperators

namespace BGW.Looptrees.LooptreeBrownianLimit.RecordPrefixAux

private noncomputable def centeredSplit (r : ℝ) : ℝ := min r (1 - r) - r / 2

private theorem integral_centeredSplit :
    (∫ r : ℝ in (0 : ℝ)..1, centeredSplit r) = 0 := by
  have hcont : Continuous centeredSplit := by unfold centeredSplit; fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 (1 / 2)) (hcont.intervalIntegrable (1 / 2) 1)]
  have h₁ : (∫ r : ℝ in (0 : ℝ)..(1 / 2), centeredSplit r) = 1 / 16 := by
    rw [intervalIntegral.integral_congr (g := fun r => r / 2) (fun r hr => ?_)]
    · rw [intervalIntegral.integral_div, integral_id]
      norm_num
    · rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hr
      dsimp [centeredSplit]
      rw [min_eq_left (by linarith [hr.2])]
      ring
  have h₂ : (∫ r : ℝ in (1 / 2 : ℝ)..1, centeredSplit r) = -(1 / 16) := by
    rw [intervalIntegral.integral_congr (g := fun r => 1 - (3 / 2) * r) (fun r hr => ?_)]
    · have hright : IntervalIntegrable (fun r : ℝ => (3 / 2) * r) volume (1 / 2) 1 :=
        (show Continuous (fun r : ℝ => (3 / 2) * r) by fun_prop).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub intervalIntegrable_const hright,
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
      norm_num
    · rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hr
      dsimp [centeredSplit]
      rw [min_eq_right (by linarith [hr.1])]
      ring
  change (∫ r : ℝ in (0 : ℝ)..(1 / 2), centeredSplit r) +
    (∫ r : ℝ in (1 / 2 : ℝ)..1, centeredSplit r) = 0
  rw [h₁, h₂]
  ring

private theorem integral_centeredSplit_sq :
    (∫ r : ℝ in (0 : ℝ)..1, (centeredSplit r) ^ 2) = 1 / 24 := by
  have hcont : Continuous (fun r => (centeredSplit r) ^ 2) := by
    unfold centeredSplit
    fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 (1 / 2)) (hcont.intervalIntegrable (1 / 2) 1)]
  have h₁ : (∫ r : ℝ in (0 : ℝ)..(1 / 2), (centeredSplit r) ^ 2) = 1 / 96 := by
    rw [intervalIntegral.integral_congr (g := fun r => (r / 2) ^ 2) (fun r hr => ?_)]
    · let F := fun r : ℝ => r ^ 3 / 12
      have heq : (∫ r : ℝ in (0 : ℝ)..(1 / 2), (r / 2) ^ 2) = F (1 / 2) - F 0 := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := F) (f' := fun r : ℝ => (r / 2) ^ 2) ?_ ?_
        · intro x hx
          have hd := ((hasDerivAt_id x).pow 3).div_const (12 : ℝ)
          convert hd using 1
          · funext y
            simp [F]
          · norm_num only [id_eq, Nat.cast_ofNat, Nat.reduceSub]
            ring
        · exact (show Continuous (fun r : ℝ => (r / 2) ^ 2) by
            fun_prop).intervalIntegrable _ _
      rw [heq]
      norm_num [F]
    · rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hr
      dsimp [centeredSplit]
      rw [min_eq_left (by linarith [hr.2])]
      ring
  have h₂ : (∫ r : ℝ in (1 / 2 : ℝ)..1, (centeredSplit r) ^ 2) = 1 / 32 := by
    rw [intervalIntegral.integral_congr (g := fun r => (1 - (3 / 2) * r) ^ 2)
      (fun r hr => ?_)]
    · let F := fun r : ℝ => r - (3 / 2) * r ^ 2 + (3 / 4) * r ^ 3
      have heq : (∫ r : ℝ in (1 / 2 : ℝ)..1, (1 - (3 / 2) * r) ^ 2) =
          F 1 - F (1 / 2) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := F) (f' := fun r : ℝ => (1 - (3 / 2) * r) ^ 2) ?_ ?_
        · intro x hx
          have hd := ((hasDerivAt_id x).sub
            (((hasDerivAt_id x).pow 2).const_mul (3 / 2 : ℝ))).add
            (((hasDerivAt_id x).pow 3).const_mul (3 / 4 : ℝ))
          convert hd using 1
          · funext y
            simp only [F, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, id_eq]
          · norm_num only [id_eq, Nat.cast_ofNat, Nat.reduceSub, Pi.one_apply]
            ring
        · exact (show Continuous (fun r : ℝ => (1 - (3 / 2) * r) ^ 2) by
            fun_prop).intervalIntegrable _ _
      rw [heq]
      norm_num [F]
    · rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hr
      dsimp [centeredSplit]
      rw [min_eq_right (by linarith [hr.1])]
      ring
  change (∫ r : ℝ in (0 : ℝ)..(1 / 2), (centeredSplit r) ^ 2) +
    (∫ r : ℝ in (1 / 2 : ℝ)..1, (centeredSplit r) ^ 2) = 1 / 24
  rw [h₁, h₂]
  norm_num

end BGW.Looptrees.LooptreeBrownianLimit.RecordPrefixAux
