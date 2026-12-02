/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Laminations.CadlagApproximationAux
import BGW.Laminations.CadlagApproximation
import BGW.Tree.Height
import Mathlib.Data.List.GetD
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Grid times of walk jumps

A positive jump of a tree step path occurs on the vertex grid. On the grid the pre-jump
value is the preceding prefix sum, and the jump is the normalized degree minus one.
-/

open Set Filter Topology
open BGW BGW.Skorokhod

namespace BGW.Laminations

noncomputable section

/-- The walk jump time of the vertex with depth-first index `i`. -/
private def walkVertexTime {n : ℕ} (i : Fin n) : unitInterval :=
  ⟨((i.1 : ℝ) + 1) / n, by
    have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
    exact ⟨by positivity, (div_le_one hn).2 (by exact_mod_cast Nat.succ_le_of_lt i.isLt)⟩⟩

private theorem walkVertexTime_pos {n : ℕ} (i : Fin n) : 0 < walkVertexTime i := by
  change 0 < ((i.1 : ℝ) + 1) / n
  have : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  positivity

private theorem walkVertexTime_injective {n : ℕ} :
    Function.Injective (walkVertexTime (n := n)) := by
  intro i j hij
  have h := congrArg Subtype.val hij
  change ((i.1 : ℝ) + 1) / n = ((j.1 : ℝ) + 1) / n at h
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
  field_simp [hn] at h
  apply Fin.ext
  exact_mod_cast (show (i.1 : ℝ) = j.1 by linarith)

private theorem leftLim_stepPath_at_positive_time (x : List ℤ) (B : ℝ) (hx : 0 < x.length)
    {u : unitInterval} (hu : 0 < u) :
    Function.leftLim (stepPath x B) u =
      ((x.take (⌈(x.length : ℝ) * (u : ℝ)⌉ - 1).toNat).sum : ℝ) / B := by
  let a : unitInterval → ℝ := fun v => x.length * (v : ℝ)
  have ha : Continuous a := continuous_const.mul continuous_subtype_val
  have hmono : StrictMono a := fun _ _ h => mul_lt_mul_of_pos_left h (Nat.cast_pos.mpr hx)
  have hlim : Tendsto a (𝓝[<] u) (𝓝[<] (a u)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with v hv using hmono hv⟩
  let _ := nhdsLT_neBot_of_exists_lt ⟨0, hu⟩
  apply leftLim_eq_of_tendsto
  have hfloor := (tendsto_floor_left_pure_ceil_sub_one (a u)).comp hlim
  change Tendsto (fun v : unitInterval => ((x.take ⌊a v⌋₊).sum : ℝ) / B)
    (𝓝[<] u) (𝓝 (((x.take (⌈a u⌉ - 1).toNat).sum : ℝ) / B))
  simpa only [Function.comp_def, Int.floor_toNat] using
    (tendsto_pure_nhds (fun j : ℤ => ((x.take j.toNat).sum : ℝ) / B) _).comp hfloor

private theorem exists_walkVertexTime_of_jump {x : List ℤ} {n : ℕ} (hx : x.length = n)
    (hn : 0 < n) {B : ℝ} {u : unitInterval} (hu : 0 < pathJump (stepPath x B) u) :
    ∃ i : Fin n, walkVertexTime i = u := by
  let a := (n : ℝ) * (u : ℝ)
  have hpos : 0 < u := pos_of_pathJump_pos (stepPath x B) hu
  have ha : 0 < a := mul_pos (Nat.cast_pos.mpr hn) hpos
  have hleft := leftLim_stepPath_at_positive_time x B (by rwa [hx]) hpos
  rw [hx] at hleft
  have hgap : (⌈a⌉ - 1).toNat ≠ ⌊a⌋₊ := by
    intro heq
    have hp : stepPath x B u = ((x.take ⌊a⌋₊).sum : ℝ) / B := by
      change ((x.take ⌊(x.length : ℝ) * (u : ℝ)⌋₊).sum : ℝ) / B = _
      rw [hx]
    rw [pathJump, hleft, hp] at hu
    change 0 < ((x.take ⌊a⌋₊).sum : ℝ) / B -
      ((x.take (⌈a⌉ - 1).toNat).sum : ℝ) / B at hu
    rw [heq, sub_self] at hu
    exact (lt_irrefl _) hu
  have hceil : ⌈a⌉ = ⌊a⌋ := by
    by_contra hne
    have hle := Int.floor_le_ceil a
    have hlt : (⌈a⌉ : ℝ) < (⌊a⌋ : ℝ) + 2 := by
      linarith [Int.ceil_lt_add_one a, Int.lt_floor_add_one a]
    have hlt' : ⌈a⌉ < ⌊a⌋ + 2 := by exact_mod_cast hlt
    have heq : ⌈a⌉ - 1 = ⌊a⌋ := by omega
    exact hgap (heq ▸ Int.floor_toNat a)
  have hval : a = (⌊a⌋₊ : ℝ) := by
    have hlo := Int.floor_le a
    have hhi := Int.le_ceil a
    rw [hceil, ← Int.natCast_floor_eq_floor ha.le] at hhi
    rw [← Int.natCast_floor_eq_floor ha.le] at hlo
    exact le_antisymm hhi hlo
  have hi : 0 < ⌊a⌋₊ := by rw [hval] at ha; exact_mod_cast ha
  have hj : ⌊a⌋₊ ≤ n := by
    exact Nat.floor_le_of_le (by
      simpa [a] using mul_le_mul_of_nonneg_left u.2.2 (Nat.cast_nonneg n))
  refine ⟨⟨⌊a⌋₊ - 1, by omega⟩, Subtype.ext ?_⟩
  change ((↑(⌊a⌋₊ - 1) : ℝ) + 1) / n = (u : ℝ)
  have hsucc : (⌊a⌋₊ - 1).succ = ⌊a⌋₊ := by omega
  rw [← Nat.cast_succ, hsucc, ← hval]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')

private theorem stepPath_jump_at_walkVertexTime (t : PlaneTree) {n : ℕ}
    (ht : t.size = n) (B : ℝ) (i : Fin n) :
    pathJump (stepPath t.increments B) (walkVertexTime i) =
      ((t.degrees.getD i.1 0 : ℝ) - 1) / B := by
  have hlen : t.increments.length = n := t.length_increments.trans ht
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hgrid : (t.increments.length : ℝ) * (walkVertexTime i : ℝ) = (i.1 + 1 : ℕ) := by
    rw [hlen]
    change (n : ℝ) * (((i.1 : ℝ) + 1) / n) = (i.1 + 1 : ℕ)
    rw [mul_div_cancel₀ _ hn.ne', Nat.cast_add, Nat.cast_one]
  have hleft := leftLim_stepPath_at_positive_time t.increments B
    (by rw [hlen]; exact Nat.zero_lt_of_lt i.isLt) (walkVertexTime_pos i)
  rw [pathJump, hleft]
  change ((t.increments.take ⌊(t.increments.length : ℝ) *
      (walkVertexTime i : ℝ)⌋₊).sum : ℝ) / B -
      ((t.increments.take (⌈(t.increments.length : ℝ) *
        (walkVertexTime i : ℝ)⌉ - 1).toNat).sum : ℝ) / B = _
  rw [hgrid, Nat.floor_natCast, Int.ceil_natCast]
  have hj : (((i.1 + 1 : ℕ) : ℤ) - 1).toNat = i.1 := by omega
  rw [hj, List.sum_take_succ t.increments i.1 (by simpa only [hlen] using i.isLt)]
  have hd : i.1 < t.degrees.length := by
    simpa only [PlaneTree.length_degrees, ht] using i.isLt
  have hi : t.increments[i.1]'(by simpa only [hlen] using i.isLt) =
      (t.degrees.getD i.1 0 : ℤ) - 1 := by
    simp only [PlaneTree.increments, List.getElem_map, List.getD_eq_getElem _ _ hd]
  rw [hi]
  push_cast
  ring

private theorem leftLim_stepPath_at_walkVertexTime (t : PlaneTree) {n : ℕ}
    (ht : t.size = n) (B : ℝ) (i : Fin n) :
    Function.leftLim (stepPath t.increments B) (walkVertexTime i) =
      (t.lukasiewicz i.1 : ℝ) / B := by
  have hlen : t.increments.length = n := t.length_increments.trans ht
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hgrid : (t.increments.length : ℝ) * (walkVertexTime i : ℝ) = (i.1 + 1 : ℕ) := by
    rw [hlen]
    change (n : ℝ) * (((i.1 : ℝ) + 1) / n) = (i.1 + 1 : ℕ)
    rw [mul_div_cancel₀ _ hn.ne', Nat.cast_add, Nat.cast_one]
  rw [leftLim_stepPath_at_positive_time t.increments B (by
      rw [hlen]
      exact Nat.zero_lt_of_lt i.isLt) (walkVertexTime_pos i),
    hgrid, Int.ceil_natCast]
  have hi : (((i.1 + 1 : ℕ) : ℤ) - 1).toNat = i.1 := by omega
  rw [hi, PlaneTree.lukasiewicz]

end

end BGW.Laminations
