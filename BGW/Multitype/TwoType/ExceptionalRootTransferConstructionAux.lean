/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Multitype.TwoType.ExceptionalRootTransferPathAux

import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Positive ordinary count cells

Explicit trees with positive colour totals realize every ordinary count cell when all offspring
weights are positive. Diverging totals therefore make every bounded family of residual cells
positive on a common terminal segment.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace BGW.Multitype.TwoType

/-- A black root with one white child bearing `N-1` black leaves and `A-1` further white
leaves. It has `N` black and `A` white vertices when both totals are positive. -/
private def positiveCellTree (N A : ℕ) : BGW.PlaneTree :=
  .node (.node (List.replicate (N - 1) .leaf) :: List.replicate (A - 1) .leaf)

private theorem count_positiveCellTree (N A : ℕ) (hN : 0 < N) (hA : 0 < A) :
    count ⟨positiveCellTree N A, .even⟩ .even = N ∧
      count ⟨positiveCellTree N A, .even⟩ .odd = A := by
  have hNs : N - 1 + 1 = N := Nat.sub_add_cancel hN
  have hAs : A - 1 + 1 = A := Nat.sub_add_cancel hA
  constructor <;>
    simp [positiveCellTree, count, parityDegrees_node, BGW.PlaneTree.leaf, hNs, hAs]

private def positiveCellTree_mem (N A : ℕ)
    (hN : 0 < N) (hA : 0 < A) : CountCell .even N A :=
  ⟨⟨positiveCellTree N A, .even⟩, rfl, (count_positiveCellTree N A hN hA).1,
    (count_positiveCellTree N A hN hA).2⟩

private theorem twoTypeWeight_positiveCellTree_pos (w : VertexType → ℕ → ℝ≥0) (N A : ℕ)
    (hN : 0 < N) (hA : 0 < A) (hw : ∀ c k, 0 < w c k) :
    0 < twoTypeWeight w (positiveCellTree_mem N A hN hA).1 := by
  change 0 < (parityWeights (w .even) (w .odd) (positiveCellTree N A)).1
  rw [positiveCellTree, parityWeights_even_node]
  apply mul_pos (hw _ _)
  apply List.prod_pos
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
  simp only [List.mem_cons, List.mem_replicate] at ht
  rcases ht with rfl | ht
  · rw [parityWeights_odd_node]
    apply mul_pos (hw _ _)
    apply List.prod_pos
    intro y hy
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy
    have hsleaf : s = .leaf := (List.mem_replicate.mp hs).2
    subst s
    simp [BGW.PlaneTree.leaf, parityWeights, hw]
  · have htleaf : t = .leaf := ht.2
    subst t
    simp [BGW.PlaneTree.leaf, parityWeights, hw]

private theorem countNormalizer_pos_of_pos (w : VertexType → ℕ → ℝ≥0) (N A : ℕ)
    (hN : 0 < N) (hA : 0 < A) (hw : ∀ c k, 0 < w c k) :
    0 < countNormalizer w .even N A := by
  classical
  unfold countNormalizer
  exact Finset.sum_pos' (fun t ht => bot_le)
    ⟨positiveCellTree_mem N A hN hA, Finset.mem_univ _,
      twoTypeWeight_positiveCellTree_pos w N A hN hA hw⟩

/-- Full support and diverging colour totals yield positivity on a different tail for each
fixed box. A black root with one white child supporting the remaining black vertices and
additional white leaves realizes every strictly positive pair of totals. -/
theorem ordinaryGraftBox_eventually_pos
    (w : ℕ → VertexType → ℕ → ℝ≥0) (N A : ℕ → ℕ)
    (hN : Tendsto N atTop atTop) (hA : Tendsto A atTop atTop)
    (hw : ∀ᶠ n in atTop, ∀ c k, 0 < w n c k) (C : ℕ) :
    ∃ n₀ : ℕ, ∀ (n : Set.Ici n₀) (a U V : ℕ),
      a ≤ C → U ≤ C → V ≤ C →
        0 < countNormalizer (w n) .even (N n - 1 - V) (A n - a - U) := by
  have hNe : ∀ᶠ n in atTop, C + 1 < N n := tendsto_atTop.1 hN (C + 2)
  have hAe : ∀ᶠ n in atTop, 2 * C < A n := tendsto_atTop.1 hA (2 * C + 1)
  obtain ⟨n₀, hn₀⟩ := (hNe.and (hAe.and hw)).exists_forall_of_atTop
  refine ⟨n₀, fun n a U V ha hU hV => ?_⟩
  obtain ⟨hnN, hnA, hnw⟩ := hn₀ n n.2
  apply countNormalizer_pos_of_pos
  · omega
  · omega
  · exact hnw

end BGW.Multitype.TwoType
