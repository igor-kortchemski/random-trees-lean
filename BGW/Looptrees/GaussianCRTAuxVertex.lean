/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.ContinuumTrees.LeafMeasure
import BGW.ContinuumTrees.ContourEmbedding
import BGW.Looptrees.GaussianHeight
import BGW.Looptrees.LoopCodingGH
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Evaluation at normalized DFS ranks

Both continuous paths attain the normalized vertex heights at the same deterministic time.
-/

open BGW.PlaneTree BGW.ContinuumTrees BGW.StableTrees.TailPair
open scoped NNReal

namespace BGW.Looptrees

private theorem coe_idxTime_fin (τ : PlaneTree) (i : Fin τ.size) :
    (LeafMeasure.idxTime τ.size i : ℝ) = (i : ℝ) / τ.size := by
  have hn : (0 : ℝ) < τ.size := by exact_mod_cast τ.size_pos
  have h0 : 0 ≤ (i : ℝ) / τ.size := by positivity
  have h1 : (i : ℝ) / τ.size ≤ 1 :=
    (div_le_one hn).mpr (by exact_mod_cast i.isLt.le)
  simp only [LeafMeasure.idxTime, Set.coe_projIcc, min_eq_right h1, max_eq_right h0]

private theorem loopHeightPath_idxTime (B : ℕ → ℝ) (τ : PlaneTree) (i : Fin τ.size) :
    loopHeightPath B τ.size τ (LeafMeasure.idxTime τ.size i) =
      (1 / B τ.size) * loopHeight τ i := by
  have hn : (τ.size : ℝ) ≠ 0 := by exact_mod_cast τ.size_pos.ne'
  rw [loopHeightPath_apply, coe_idxTime_fin,
    show (τ.size : ℝ) * ((i : ℝ) / τ.size) = i by field_simp [hn],
    loopHeightLin_natCast]

private theorem treeHeightPath_idxTime (B : ℕ → ℝ) (τ : PlaneTree) (i : Fin τ.size) :
    treeHeightPath B τ.size 1 τ.toLocallyFinite (LeafMeasure.idxTime τ.size i) =
      (B τ.size / τ.size) * τ.height i := by
  have hn : (τ.size : ℝ) ≠ 0 := by exact_mod_cast τ.size_pos.ne'
  erw [treeHeightPath_toLocallyFinite]
  change (B τ.size / τ.size) * τ.heightLin
    ((τ.size : ℝ) * (LeafMeasure.idxTime τ.size i : ℝ)) = _
  rw [coe_idxTime_fin, show (τ.size : ℝ) * ((i : ℝ) / τ.size) = i by field_simp [hn],
    heightLin_natCast, heightSeq_of_lt _ i.isLt]

private theorem abs_vertexTime_loopCodingIndex_sub_le (τ : PlaneTree) (hn : 2 ≤ τ.size)
    (s : unitInterval) :
    |(FiniteTree.vertexTime τ (τ.dfsEquiv (loopCodingIndex τ s)) : ℝ) - s| ≤
      (τ.treeHeight : ℝ) / (2 * ((τ.size - 1 : ℕ) : ℝ)) + 3 / (τ.size : ℝ) := by
  let i := loopCodingIndex τ s
  have hnR : (0 : ℝ) < τ.size := by exact_mod_cast τ.size_pos
  have hnm : ((τ.size - 1 : ℕ) : ℝ) = (τ.size : ℝ) - 1 := by
    rw [Nat.cast_sub τ.size_pos, Nat.cast_one]
  have hnn : (0 : ℝ) ≤ ((τ.size - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hfloor : ⌊((τ.size - 1 : ℕ) : ℝ) * (s : ℝ)⌋₊ ≤ τ.size - 1 := by
    apply Nat.floor_le_of_le
    simpa only [mul_one] using mul_le_mul_of_nonneg_left s.property.2 hnn
  have hi : (i : ℕ) = ⌊((τ.size - 1 : ℕ) : ℝ) * (s : ℝ)⌋₊ := min_eq_left hfloor
  have hil : (i : ℝ) ≤ ((τ.size - 1 : ℕ) : ℝ) * (s : ℝ) := by
    rw [show (i : ℝ) = ((i : ℕ) : ℝ) from rfl, hi]
    exact Nat.floor_le (mul_nonneg hnn s.property.1)
  have hir : ((τ.size - 1 : ℕ) : ℝ) * (s : ℝ) < (i : ℝ) + 1 := by
    rw [show (i : ℝ) = ((i : ℕ) : ℝ) from rfl, hi]
    exact Nat.lt_floor_add_one _
  have hclock : |(i : ℝ) / τ.size - (s : ℝ)| ≤ 2 / (τ.size : ℝ) := by
    rw [show (i : ℝ) / τ.size - (s : ℝ) = ((i : ℝ) - (τ.size : ℝ) * s) / τ.size by
      field_simp [hnR.ne'], abs_div, abs_of_pos hnR]
    apply (div_le_div_iff_of_pos_right hnR).mpr
    rw [hnm] at hil hir
    exact abs_le.mpr ⟨by nlinarith [s.property.2], by nlinarith [s.property.1]⟩
  have hidx : τ.vertices.idxOf (τ.dfsEquiv i).val = i.val := by
    rw [dfsEquiv_apply_val]
    exact (nodup_vertices τ).idxOf_getElem _ _
  have hvisit := FiniteTree.abs_vertexTime_sub_dfsTime_le τ hn (τ.dfsEquiv i)
  rw [hidx] at hvisit
  have hh : ((τ.dfsEquiv i).val.length : ℝ) ≤ τ.treeHeight := by
    exact_mod_cast (show τ.height i ≤ τ.treeHeight from Finset.le_sup (Finset.mem_univ i))
  have hdepth := div_le_div_of_nonneg_right hh (by positivity :
    0 ≤ 2 * ((τ.size - 1 : ℕ) : ℝ))
  have htri := abs_sub_le (FiniteTree.vertexTime τ (τ.dfsEquiv i) : ℝ)
    ((i : ℝ) / τ.size) (s : ℝ)
  calc
    _ ≤ _ := htri
    _ ≤ (((τ.dfsEquiv i).val.length : ℝ) / (2 * ((τ.size - 1 : ℕ) : ℝ)) +
        1 / (τ.size : ℝ)) + 2 / (τ.size : ℝ) := add_le_add hvisit hclock
    _ ≤ (τ.treeHeight : ℝ) / (2 * ((τ.size - 1 : ℕ) : ℝ)) +
        1 / (τ.size : ℝ) + 2 / (τ.size : ℝ) :=
      add_le_add (add_le_add hdepth le_rfl) le_rfl
    _ = _ := by ring

end BGW.Looptrees
