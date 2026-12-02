/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.ContinuumTrees.BridgeConvergence.LargeEndpointWeights
import BGW.Skorokhod.JumpMatching
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Jumps on the discrete bridge grid

The endpoint-centered walk has its normalized increments as jumps at the grid times.
-/

open MeasureTheory Set Filter Topology BGW.Skorokhod
open scoped BigOperators Topology

namespace BGW.Probability.BridgeConvergence.CriticalDriftSquaresH

private noncomputable def incrementTime {n : ℕ} (hn : 0 < n) (i : Fin n) : unitInterval :=
  ⟨((i : ℝ) + 1) / n, div_nonneg (by positivity) (by positivity),
    (div_le_one (Nat.cast_pos.mpr hn)).2 (by exact_mod_cast i.isLt)⟩

private theorem incrementTime_injective {n : ℕ} (hn : 0 < n) :
    Function.Injective (incrementTime hn) := by
  intro i j hij
  have h := congrArg Subtype.val hij
  change ((i : ℝ) + 1) / n = ((j : ℝ) + 1) / n at h
  have he := (div_left_inj' (show (n : ℝ) ≠ 0 by positivity)).mp h
  apply Fin.ext
  exact_mod_cast (add_right_cancel he)

private theorem leftLim_realStepPath_grid {n : ℕ} (hn : 0 < n) (B : ℝ) (ω : ℕ → ℝ)
    {t : unitInterval} (ht : 0 < t) :
    Function.leftLim (realStepPath 1 n B ω) t =
      RealWalk.partialSum ω (⌈(n : ℝ) * (t : ℝ)⌉ - 1).toNat / B := by
  have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  apply leftLim_eq_of_tendsto (h := hne)
  have hm : Tendsto (fun s : unitInterval => (n : ℝ) * (s : ℝ)) (𝓝[<] t)
      (𝓝[<] ((n : ℝ) * (t : ℝ))) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(continuous_const.mul continuous_subtype_val).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact mul_lt_mul_of_pos_left hs (Nat.cast_pos.mpr hn)
  have hf := (tendsto_floor_left_pure_ceil_sub_one ((n : ℝ) * (t : ℝ))).comp hm
  have hlim := (tendsto_pure_nhds (fun z : ℤ => RealWalk.partialSum ω z.toNat / B)
    (⌈(n : ℝ) * (t : ℝ)⌉ - 1)).comp hf
  have heq : (realStepPath 1 n B ω : unitInterval → ℝ) =
      fun s : unitInterval => RealWalk.partialSum ω ⌊(n : ℝ) * (s : ℝ)⌋₊ / B :=
    funext realStepPath_apply
  rw [heq]
  simpa only [Function.comp_def, Int.floor_toNat] using hlim

private theorem pathJump_realStepPath_grid {n : ℕ} (hn : 0 < n) (B : ℝ)
    (ω : ℕ → ℝ) (i : Fin n) :
    pathJump (realStepPath 1 n B ω) (incrementTime hn i) = ω i / B := by
  have ht : 0 < incrementTime hn i := by
    change 0 < ((i : ℝ) + 1) / n
    positivity
  have hg : (n : ℝ) * (incrementTime hn i : ℝ) = ((i.val + 1 : ℕ) : ℝ) := by
    push_cast
    change (n : ℝ) * (((i : ℝ) + 1) / n) = _
    field_simp
  rw [pathJump, leftLim_realStepPath_grid hn B ω ht, realStepPath_apply, hg,
    Nat.floor_natCast, Int.ceil_natCast]
  have hi : ((↑(i.val + 1) : ℤ) - 1).toNat = i.val := by omega
  rw [hi, RealWalk.partialSum, Finset.sum_range_succ]
  change (RealWalk.partialSum ω i + ω i) / B - RealWalk.partialSum ω i / B = _
  rw [add_div, add_sub_cancel_left]

private theorem pathJump_realStepPath_off_grid {n : ℕ} (hn : 0 < n) (B : ℝ)
    (ω : ℕ → ℝ) (t : unitInterval) (ht : t ∉ range (incrementTime hn)) :
    pathJump (realStepPath 1 n B ω) t = 0 := by
  by_cases ht0 : t = 0
  · subst t
    rw [pathJump, leftLim_eq_of_isBot (fun b : unitInterval => b.2.1),
      sub_self]
  have hpos : 0 < t := bot_lt_iff_ne_bot.mpr ht0
  have hz : (n : ℝ) * (t : ℝ) ∉ range (fun z : ℤ => (z : ℝ)) := by
    rintro ⟨z, hz⟩
    change (z : ℝ) = (n : ℝ) * (t : ℝ) at hz
    have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hzpos : 0 < z := by
      exact_mod_cast (hz ▸ mul_pos hnR (show 0 < (t : ℝ) from hpos))
    have hzle : z ≤ (n : ℤ) := by
      exact_mod_cast (hz ▸ (mul_le_of_le_one_right hnR.le t.2.2))
    let i : Fin n := ⟨z.toNat - 1, by omega⟩
    apply ht
    refine ⟨i, Subtype.ext ?_⟩
    change ((i.val : ℝ) + 1) / n = (t : ℝ)
    have hi : (i.val : ℤ) + 1 = z := by dsimp [i]; omega
    rw [show (i.val : ℝ) + 1 = (z : ℝ) by exact_mod_cast hi, hz]
    exact mul_div_cancel_left₀ _ hnR.ne'
  have hc := (Int.ceil_eq_floor_add_one_iff_notMem ((n : ℝ) * (t : ℝ))).mpr hz
  rw [pathJump, leftLim_realStepPath_grid hn B ω hpos, realStepPath_apply, hc]
  simp only [add_sub_cancel_right, Int.floor_toNat, sub_self]

private theorem tsum_realStepPath_jump {n : ℕ} (hn : 0 < n) (B : ℝ)
    (ω : ℕ → ℝ) (F : ℝ → ℝ) (hF : F 0 = 0) :
    (∑' t : unitInterval, F (pathJump (realStepPath 1 n B ω) t)) =
      ∑ i : Fin n, F (ω i / B) := by
  classical
  let e : Fin n ↪ unitInterval := ⟨incrementTime hn, incrementTime_injective hn⟩
  rw [tsum_eq_sum (s := Finset.univ.map e)]
  · rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg F (pathJump_realStepPath_grid hn B ω i)
  · intro t ht
    rw [pathJump_realStepPath_off_grid hn _ _ t, hF]
    simpa [e, Finset.mem_map] using ht

private theorem tsum_movingWalkPath_jump {n : ℕ} (hn : 0 < n) (a : ℕ) (B : ℝ)
    (p : Fin n → ℕ) (F : ℝ → ℝ) (hF : F 0 = 0)
    (hdrift : ∀ c (f : D 1 ℝ) t, pathJump (driftPath c f) t = pathJump f t) :
    (∑' t : unitInterval, F (pathJump (movingWalkPath a B n (extendIncrements p)) t)) =
      ∑ i : Fin n, F ((p i : ℝ) / B) := by
  rw [movingWalkPath]
  simp only [hdrift]
  rw [tsum_realStepPath_jump hn B _ F hF]
  apply Finset.sum_congr rfl
  intro i _
  rw [extendIncrements, dite_eq_left i.isLt]

end BGW.Probability.BridgeConvergence.CriticalDriftSquaresH
