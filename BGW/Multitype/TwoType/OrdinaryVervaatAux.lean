/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Multitype.TwoType.ExceptionalRootTransferPacketAux
public import BGW.Multitype.TwoType.ExceptionalRootTransferExcursionAux
import BGW.Skorokhod.VervaatComparison
import all BGW.Multitype.TwoType.ExceptionalRootTransferShiftedAux
import all BGW.Multitype.TwoType.ExceptionalRootTransferPacketAux
import all BGW.Multitype.TwoType.ExceptionalRootTransferExcursionAux

/-! Private finite-count helpers for the ordinary Vervaat transfer. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal BigOperators Topology

namespace BGW.Multitype.TwoType

private theorem ordinaryVervaatD_ofContinuous (g : C(Set.Icc (0 : ℝ) 1, ℝ))
    (hloop : g 0 = g 1) :
    BGW.Skorokhod.vervaatD (BGW.Skorokhod.ofContinuous g) =
      BGW.Skorokhod.ofContinuous (BGW.ContinuumTrees.Vervaat.vervaat ⟨g, hloop⟩) :=
  BGW.Skorokhod.vervaatD_ofContinuous g hloop

private theorem ordinaryVervaat_sum_take_residual (N k : ℕ) (x : ℕ → ℕ × ℕ) (hk : k ≤ N) :
    (((List.range N).map fun i => ((x i).2 : ℤ) - 1).take k).sum =
      ∑ i ∈ Finset.range k, (((x i).2 : ℤ) - 1) := by
  induction k with
  | zero => simp only [List.take_zero, List.sum_nil, Finset.range_zero, Finset.sum_empty]
  | succ k ih =>
    rw [List.sum_take_succ _ _ (by simp; omega), ih (by omega), Finset.sum_range_succ]
    simp [Finset.sum_sub_distrib]

private theorem ordinaryVervaat_count_pos (w : VertexType → ℕ → ℝ≥0) {N A : ℕ}
    (hc : 0 < countNormalizer w .even N A) : 0 < N := by
  by_contra hN
  have hzero : N = 0 := Nat.eq_zero_of_not_pos hN
  subst N
  let _ := isEmpty_countCell_even_zero A
  simp [countNormalizer] at hc

private theorem ordinaryVervaat_countNormalizer_eq_twoCoordinateNormalizer
    (w : VertexType → ℕ → ℝ≥0) {N : ℕ} (A : ℕ) (hN : 0 < N) :
    (N : ℝ≥0) * countNormalizer w .even N A =
      twoCoordinateNormalizer w N A (N - 1) := by
  have h := natCast_mul_orderedBlackForestNormalizer w 1 N A Nat.one_pos hN
  apply ENNReal.coe_injective
  simp only [ENNReal.coe_mul, ENNReal.coe_natCast]
  rw [countNormalizer_eq_forest_one]
  simpa using h

end BGW.Multitype.TwoType
