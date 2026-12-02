/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.FactorizationBrownianReductions

import BGW.Combinatorics.NonCrossing.LongCycleFactorizationAuxPrefix
import BGW.Laminations.ChordCrossing
import BGW.Laminations.TreeDissectionBridgeAux

/-!
# Narrow tests for the [FerayKortchemski2018] Brownian reductions

Checks the public scaling, deterministic, counting, coding, symmetry, and joint-law interfaces
on small examples.
-/

@[expose] public section

open Set Filter Topology MeasureTheory TopologicalSpace
open BGW BGW.Combinatorics BGW.Skorokhod
open BGW.Combinatorics.NonCrossingPartition
open scoped BigOperators ENNReal NNReal Topology BGW.Laminations

namespace BGW.Laminations.LongCycleFactorization

open BGW.Laminations BGW.Combinatorics.NonCrossing
open BGW.Multitype.TwoType
open scoped BGW.Combinatorics.NonCrossing

noncomputable section

private def factorizationPathTree : PlaneTree := .node [.node [.node [.node []]]]

private def factorizationForkLeftTree : PlaneTree := .node [.node [.node []], .node []]

private def factorizationForkRightTree : PlaneTree := .node [.node [], .node [.node []]]

private noncomputable def finpartitionFixture01_2 :
    Finpartition (Finset.univ : Finset (Fin 3)) := by
  classical
  exact Finpartition.ofSetoid (Setoid.ker fun i : Fin 3 =>
    if i = 2 then (1 : Fin 2) else 0)

private theorem isNonCrossing_finpartitionFixture01_2 : IsNonCrossing finpartitionFixture01_2 := by
  intro B hB C hC a b c d hab hbc hcd
  omega

private noncomputable def factorizationFixture01_2 : NonCrossingPartition 3 :=
  ⟨finpartitionFixture01_2, isNonCrossing_finpartitionFixture01_2⟩

private noncomputable def finpartitionFixture0_12 :
    Finpartition (Finset.univ : Finset (Fin 3)) := by
  classical
  exact Finpartition.ofSetoid (Setoid.ker fun i : Fin 3 =>
    if i = 0 then (0 : Fin 2) else 1)

private theorem isNonCrossing_finpartitionFixture0_12 : IsNonCrossing finpartitionFixture0_12 := by
  intro B hB C hC a b c d hab hbc hcd
  omega

private noncomputable def factorizationFixture0_12 : NonCrossingPartition 3 :=
  ⟨finpartitionFixture0_12, isNonCrossing_finpartitionFixture0_12⟩

private theorem factorizationNonCrossing_ext {n : ℕ} {P Q : NonCrossingPartition n}
    (h : ∀ i j, j ∈ P.1.part i ↔ j ∈ Q.1.part i) : P = Q := by
  have hpart (i : Fin n) : P.1.part i = Q.1.part i := by
    ext j
    exact h i j
  apply Subtype.ext
  apply Finpartition.ext
  apply Finset.ext
  intro B
  constructor
  · intro hB
    obtain ⟨i, hi⟩ := P.1.nonempty_of_mem_parts hB
    have heq : B = Q.1.part i := (P.1.part_eq_of_mem hB hi).symm.trans (hpart i)
    rw [heq]
    exact Q.1.part_mem.mpr (Finset.mem_univ _)
  · intro hB
    obtain ⟨i, hi⟩ := Q.1.nonempty_of_mem_parts hB
    have heq : B = P.1.part i := (Q.1.part_eq_of_mem hB hi).symm.trans (hpart i).symm
    rw [heq]
    exact P.1.part_mem.mpr (Finset.mem_univ _)

private def factorizationSizedPathTree : {t : PlaneTree // t.size = 4} :=
  ⟨factorizationPathTree, by decide⟩

private theorem blackCornerPartitionOfTree_pathTree :
    blackCornerPartitionOfTree 3 factorizationSizedPathTree = factorizationFixture01_2 := by
  classical
  apply factorizationNonCrossing_ext
  intro i j
  rw [mem_blackCornerPartitionOfTree_part_iff]
  change _ ↔ j ∈ (Finpartition.ofSetoid (Setoid.ker
    fun i : Fin 3 => if i = 2 then (1 : Fin 2) else 0)).part i
  rw [Finpartition.mem_part_ofSetoid_iff_rel]
  fin_cases i <;> fin_cases j <;>
    norm_num [contourBlackCorner, contourBlackCorners, factorizationSizedPathTree, factorizationPathTree, Setoid.ker]

private theorem krewerasComplement_fixture :
    krewerasComplement factorizationFixture01_2 = factorizationFixture0_12 := by
  classical
  have ht : blackCornerDualTreeEquiv 3 factorizationFixture01_2 = factorizationSizedPathTree := by
    rw [← blackCornerPartitionOfTree_pathTree]
    exact blackCornerDualTreeEquiv_blackCornerPartitionOfTree factorizationSizedPathTree
  apply factorizationNonCrossing_ext
  intro i j
  have h := (blackCornerDualTreeEquiv_degrees factorizationFixture01_2).2.1 i j
  rw [ht] at h
  rw [h]
  change _ ↔ j ∈ (Finpartition.ofSetoid (Setoid.ker
    fun i : Fin 3 => if i = 0 then (0 : Fin 2) else 1)).part i
  rw [Finpartition.mem_part_ofSetoid_iff_rel]
  fin_cases i <;> fin_cases j <;>
    norm_num [contourWhiteCorner, contourWhiteCorners, factorizationSizedPathTree, factorizationPathTree, Setoid.ker]

/- Scaling, including derivation of the scaled criterion from the unscaled one at `c = 2`. -/
example (f : C(unitInterval, ℝ)) : continuousCompacts ((2 : ℝ) • f) = continuousCompacts f :=
  continuousCompacts_smul f (by norm_num)

example (f : C(unitInterval, ℝ)) :
    DistinctLocalMinima ((2 : ℝ) • f) ↔ DistinctLocalMinima f :=
  distinctLocalMinima_smul_iff f (by norm_num)

example
    (K : ℕ → ℕ) (P : ∀ n, NonCrossingPartition n) (hP : ∀ n, blockCount (P n) = n - K n)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop atTop)
    (hlin : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 γ))
    (f : C(unitInterval, ℝ)) (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hf : DistinctLocalMinima f) (D : ℕ → ℝ) (hD : Tendsto D atTop atTop)
    (hD1 : Tendsto (fun n => blackResidualPath (blackCornerDualTreeEquiv n (P n)).1 (D n))
      atTop (𝓝 (ofContinuous (T := 1) ((2 : ℝ) • f))))
    (hD2 : 0 < γ →
      Tendsto (fun n => whiteChildPrefixClockError (blackCornerDualTreeEquiv n (P n)).1 (K n))
        atTop (𝓝 0) ∧
      Tendsto (fun n => (treeBlackRightCornerMax (blackCornerDualTreeEquiv n (P n)).1 : ℝ) /
        (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => dottedCompacts (P n)) atTop (𝓝 (continuousCompacts f)) := by
  have h := tendsto_dottedCompacts_of_D0_D1_D2 K P hP hγ0 hγ1 hsqrt hlin
    ((2 : ℝ) • f) (by simp [hf0]) (by simp [hf1])
    ((distinctLocalMinima_smul_iff f (by norm_num)).2 hf) D hD hD1 hD2
  rwa [continuousCompacts_smul f (by norm_num : (0 : ℝ) < 2)] at h

/- Both density branches of the unscaled criterion. -/
example
    (K : ℕ → ℕ) (P : ∀ n, NonCrossingPartition n) (hP : ∀ n, blockCount (P n) = n - K n)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop atTop)
    (hlin : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 0))
    (f : C(unitInterval, ℝ)) (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hf : DistinctLocalMinima f) (D : ℕ → ℝ) (hD : Tendsto D atTop atTop)
    (hD1 : Tendsto (fun n => blackResidualPath (blackCornerDualTreeEquiv n (P n)).1 (D n))
      atTop (𝓝 (ofContinuous (T := 1) f))) :
    Tendsto (fun n => dottedCompacts (P n)) atTop (𝓝 (continuousCompacts f)) :=
  tendsto_dottedCompacts_of_D0_D1_D2 K P hP (by norm_num) (by norm_num) hsqrt hlin
    f hf0 hf1 hf D hD hD1 (fun hγ => (lt_irrefl (0 : ℝ) hγ).elim)

example
    (K : ℕ → ℕ) (P : ∀ n, NonCrossingPartition n) (hP : ∀ n, blockCount (P n) = n - K n)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop atTop)
    (hlin : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 (1 / 2 : ℝ)))
    (f : C(unitInterval, ℝ)) (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hf : DistinctLocalMinima f) (D : ℕ → ℝ) (hD : Tendsto D atTop atTop)
    (hD1 : Tendsto (fun n => blackResidualPath (blackCornerDualTreeEquiv n (P n)).1 (D n))
      atTop (𝓝 (ofContinuous (T := 1) f)))
    (hD2 : 0 < (1 / 2 : ℝ) →
      Tendsto (fun n => whiteChildPrefixClockError (blackCornerDualTreeEquiv n (P n)).1 (K n))
        atTop (𝓝 0) ∧
      Tendsto (fun n => (treeBlackRightCornerMax (blackCornerDualTreeEquiv n (P n)).1 : ℝ) /
        (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => dottedCompacts (P n)) atTop (𝓝 (continuousCompacts f)) :=
  tendsto_dottedCompacts_of_D0_D1_D2 K P hP (by norm_num) (by norm_num) hsqrt hlin
    f hf0 hf1 hf D hD hD1 hD2

/- The reindexed source-C1 criterion at `m = id` gives the stated criterion's conclusion. -/
example
    (K : ℕ → ℕ) (P : ∀ n, NonCrossingPartition n) (hP : ∀ n, blockCount (P n) = n - K n)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop atTop)
    (hlin : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 γ))
    (f : C(unitInterval, ℝ)) (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hf : DistinctIntervalMinima (ofContinuous (T := 1) f)) (D : ℕ → ℝ)
    (hD : Tendsto D atTop atTop)
    (hD1 : Tendsto (fun n => blackResidualPath (blackCornerDualTreeEquiv n (P n)).1 (D n))
      atTop (𝓝 (ofContinuous (T := 1) f)))
    (hD2 : 0 < γ →
      Tendsto (fun n => whiteChildPrefixClockError (blackCornerDualTreeEquiv n (P n)).1 (K n))
        atTop (𝓝 0) ∧
      Tendsto (fun n => (treeBlackRightCornerMax (blackCornerDualTreeEquiv n (P n)).1 : ℝ) /
        (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => dottedCompacts (P n)) atTop (𝓝 (continuousCompacts f)) :=
  tendsto_dottedCompacts_of_D0_D1_D2_of_C1_reindexed (fun n => n) tendsto_id K P hP hγ0 hγ1
    hsqrt hlin f hf0 hf1 hf D hD hD1 hD2

/- Finite block and successor computations for the dotted-relation fixtures. -/
private theorem mem_factorizationFixture01_2 (i j : Fin 3) :
    j ∈ factorizationFixture01_2.1.part i ↔ (i = 2 ↔ j = 2) := by
  classical
  change j ∈ (Finpartition.ofSetoid (Setoid.ker
    fun i : Fin 3 => if i = 2 then (1 : Fin 2) else 0)).part i ↔ _
  rw [Finpartition.mem_part_ofSetoid_iff_rel]
  fin_cases i <;> fin_cases j <;> norm_num [Setoid.ker]

private theorem mem_factorizationFixture0_12 (i j : Fin 3) :
    j ∈ factorizationFixture0_12.1.part i ↔ (i = 0 ↔ j = 0) := by
  classical
  change j ∈ (Finpartition.ofSetoid (Setoid.ker
    fun i : Fin 3 => if i = 0 then (0 : Fin 2) else 1)).part i ↔ _
  rw [Finpartition.mem_part_ofSetoid_iff_rel]
  fin_cases i <;> fin_cases j <;> norm_num [Setoid.ker]

private theorem cyclicSuccessor_eq_next {n : ℕ} {B : Finset (Fin n)} {i j : Fin n}
    (hij : i < j) (hj : j ∈ B) (hnext : ∀ k ∈ B, i < k → j ≤ k) :
    cyclicSuccessor B i = j := by
  have hne : (B.filter fun k => i < k).Nonempty :=
    ⟨j, Finset.mem_filter.mpr ⟨hj, hij⟩⟩
  rw [cyclicSuccessor_of_exists_gt hne]
  apply le_antisymm
  · exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hj, hij⟩)
  · apply Finset.le_min'
    intro k hk
    exact hnext k (Finset.mem_of_mem_filter _ hk) (Finset.mem_filter.mp hk).2

private theorem cyclicSuccessor_eq_wrap {n : ℕ} {B : Finset (Fin n)} {i j : Fin n}
    (hi : i ∈ B) (hj : j ∈ B) (hmin : ∀ k ∈ B, j ≤ k) (hmax : ∀ k ∈ B, ¬i < k) :
    cyclicSuccessor B i = j := by
  have hne : B.Nonempty := ⟨i, hi⟩
  have hempty : ¬(B.filter fun k => i < k).Nonempty := by
    rintro ⟨k, hk⟩
    exact hmax k (Finset.mem_of_mem_filter _ hk) (Finset.mem_filter.mp hk).2
  rw [cyclicSuccessor_of_not_exists_gt hne hempty]
  apply le_antisymm
  · exact Finset.min'_le _ _ hj
  · exact Finset.le_min' _ _ _ hmin

private theorem factorizationFixture01_successor (i : Fin 3) :
    cyclicSuccessor (factorizationFixture01_2.1.part i) i =
      if i = 0 then 1 else if i = 1 then 0 else 2 := by
  fin_cases i
  · apply cyclicSuccessor_eq_next (by decide)
    · exact (mem_factorizationFixture01_2 0 1).mpr (by decide)
    · intro k hk h0k
      have hk' := (mem_factorizationFixture01_2 0 k).mp hk
      fin_cases k <;> simp_all
  · refine (cyclicSuccessor_eq_wrap (i := (1 : Fin 3)) (j := (0 : Fin 3))
      ?_ ?_ ?_ ?_).trans (by decide)
    · exact (mem_factorizationFixture01_2 1 1).mpr (by decide)
    · exact (mem_factorizationFixture01_2 1 0).mpr (by decide)
    · intro k hk
      omega
    · intro k hk h1k
      have hk' := (mem_factorizationFixture01_2 1 k).mp hk
      fin_cases k <;> simp_all
  · refine (cyclicSuccessor_eq_wrap (i := (2 : Fin 3)) (j := (2 : Fin 3))
      ?_ ?_ ?_ ?_).trans (by decide)
    · exact factorizationFixture01_2.1.mem_part (Finset.mem_univ 2)
    · exact factorizationFixture01_2.1.mem_part (Finset.mem_univ 2)
    · intro k hk
      have hk' := (mem_factorizationFixture01_2 2 k).mp hk
      fin_cases k <;> simp_all
    · intro k hk h2k
      have hk' := (mem_factorizationFixture01_2 2 k).mp hk
      fin_cases k <;> simp_all

private theorem factorizationFixture0_12_successor (i : Fin 3) :
    cyclicSuccessor (factorizationFixture0_12.1.part i) i =
      if i = 0 then 0 else if i = 1 then 2 else 1 := by
  fin_cases i
  · refine (cyclicSuccessor_eq_wrap (i := (0 : Fin 3)) (j := (0 : Fin 3))
      ?_ ?_ ?_ ?_).trans (by decide)
    · exact factorizationFixture0_12.1.mem_part (Finset.mem_univ 0)
    · exact factorizationFixture0_12.1.mem_part (Finset.mem_univ 0)
    · intro k hk
      have hk' := (mem_factorizationFixture0_12 0 k).mp hk
      fin_cases k <;> simp_all
    · intro k hk h0k
      have hk' := (mem_factorizationFixture0_12 0 k).mp hk
      fin_cases k <;> simp_all
  · apply cyclicSuccessor_eq_next (by decide)
    · exact (mem_factorizationFixture0_12 1 2).mpr (by decide)
    · intro k hk h1k
      have hk' := (mem_factorizationFixture0_12 1 k).mp hk
      fin_cases k <;> simp_all
  · refine (cyclicSuccessor_eq_wrap (i := (2 : Fin 3)) (j := (1 : Fin 3))
      ?_ ?_ ?_ ?_).trans (by decide)
    · exact factorizationFixture0_12.1.mem_part (Finset.mem_univ 2)
    · exact (mem_factorizationFixture0_12 2 1).mpr (by decide)
    · intro k hk
      have hk' := (mem_factorizationFixture0_12 2 k).mp hk
      fin_cases k <;> simp_all
    · intro k hk h2k
      have hk' := (mem_factorizationFixture0_12 2 k).mp hk
      fin_cases k <;> simp_all

private theorem two_le_card_factorizationFixture01_2 (i : Fin 3) (hi : i ≠ 2) :
    2 ≤ (factorizationFixture01_2.1.part i).card := by
  apply Finset.one_lt_card.mpr
  refine ⟨0, (mem_factorizationFixture01_2 i 0).mpr (by simp [hi]), 1,
    (mem_factorizationFixture01_2 i 1).mpr (by simp [hi]), by decide⟩

private theorem two_le_card_factorizationFixture0_12 (i : Fin 3) (hi : i ≠ 0) :
    2 ≤ (factorizationFixture0_12.1.part i).card := by
  apply Finset.one_lt_card.mpr
  refine ⟨1, (mem_factorizationFixture0_12 i 1).mpr (by simp [hi]), 2,
    (mem_factorizationFixture0_12 i 2).mpr (by simp [hi]), by decide⟩

private theorem card_le_one_factorizationFixture01_2_two :
    (factorizationFixture01_2.1.part 2).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  have ha' := (mem_factorizationFixture01_2 2 a).mp ha
  have hb' := (mem_factorizationFixture01_2 2 b).mp hb
  fin_cases a <;> fin_cases b <;> simp_all

private theorem card_le_one_factorizationFixture0_12_zero :
    (factorizationFixture0_12.1.part 0).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  have ha' := (mem_factorizationFixture0_12 0 a).mp ha
  have hb' := (mem_factorizationFixture0_12 0 b).mp hb
  fin_cases a <;> fin_cases b <;> simp_all

/- The three four-vertex dual trees (`n = 3`, `K = 1`). -/
example : (parityDegrees factorizationPathTree).1 = [1, 1] ∧ blackIncrements factorizationPathTree = [0, -1] := by
  decide

example :
    (parityDegrees factorizationForkLeftTree).1 = [2, 0] ∧
      blackIncrements factorizationForkLeftTree = [0, -1] := by
  decide

example :
    (parityDegrees factorizationForkRightTree).1 = [2, 0] ∧
      blackIncrements factorizationForkRightTree = [0, -1] := by
  decide

example :
    contourBlackCorners factorizationPathTree = [[0, 0], [0, 0], []] ∧
      firstBlackCornerIndex factorizationPathTree [0, 0] = 0 ∧
      lastBlackCornerIndex factorizationPathTree [0, 0] = 1 ∧
      blackCornersRightOf factorizationPathTree [0, 0] = 1 := by
  decide

example :
    contourBlackCorners factorizationForkLeftTree = [[0, 0], [], []] ∧
      firstBlackCornerIndex factorizationForkLeftTree [0, 0] = 0 ∧
      lastBlackCornerIndex factorizationForkLeftTree [0, 0] = 0 ∧
      blackCornersRightOf factorizationForkLeftTree [0, 0] = 2 := by
  decide

example :
    contourBlackCorners factorizationForkRightTree = [[], [1, 0], []] ∧
      firstBlackCornerIndex factorizationForkRightTree [1, 0] = 1 ∧
      lastBlackCornerIndex factorizationForkRightTree [1, 0] = 1 ∧
      blackCornersRightOf factorizationForkRightTree [1, 0] = 1 := by
  decide

/- Apply the corner identity at `i = 1` on all three trees. -/
example :
    firstBlackCornerIndex factorizationPathTree (evenDepthAddresses factorizationPathTree)[1] + 1 +
        blackCornersRightOf factorizationPathTree (evenDepthAddresses factorizationPathTree)[1] =
      1 + (((parityDegrees factorizationPathTree).1.take 1).sum) :=
  firstBlackCornerIndex_add_right factorizationPathTree (by norm_num) (by decide)

example :
    firstBlackCornerIndex factorizationForkLeftTree (evenDepthAddresses factorizationForkLeftTree)[1] + 1 +
        blackCornersRightOf factorizationForkLeftTree (evenDepthAddresses factorizationForkLeftTree)[1] =
      1 + (((parityDegrees factorizationForkLeftTree).1.take 1).sum) :=
  firstBlackCornerIndex_add_right factorizationForkLeftTree (by norm_num) (by decide)

example :
    firstBlackCornerIndex factorizationForkRightTree (evenDepthAddresses factorizationForkRightTree)[1] + 1 +
        blackCornersRightOf factorizationForkRightTree (evenDepthAddresses factorizationForkRightTree)[1] =
      1 + (((parityDegrees factorizationForkRightTree).1.take 1).sum) :=
  firstBlackCornerIndex_add_right factorizationForkRightTree (by norm_num) (by decide)

/- Dotted versus vertex-augmented at `n = 3`, and the complement. -/
example :
    dottedChordRelation factorizationFixture01_2 =
      {(labelTime (0 : Fin 3), labelTime (1 : Fin 3)),
        (labelTime (1 : Fin 3), labelTime (0 : Fin 3))} := by
  ext p
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases hi2 : i = 2
    · subst i
      have hc := card_le_one_factorizationFixture01_2_two
      omega
    · fin_cases i <;> simp_all [factorizationFixture01_successor]
  · rintro (rfl | rfl)
    · exact ⟨0, two_le_card_factorizationFixture01_2 0 (by decide),
        by simp [factorizationFixture01_successor]⟩
    · exact ⟨1, two_le_card_factorizationFixture01_2 1 (by decide),
        by simp [factorizationFixture01_successor]⟩

/- The non-final singleton is a discriminating augmentation example. -/
example :
    boundaryPoint (labelTime (0 : Fin 3)) ∈ finiteCompacts factorizationFixture0_12 ∧
      boundaryPoint (labelTime (0 : Fin 3)) ∉ dottedCompacts factorizationFixture0_12 := by
  constructor
  · change boundaryPoint (labelTime (0 : Fin 3)) ∈
      (finiteCompacts factorizationFixture0_12 : Set ClosedDisk)
    rw [coe_finiteCompacts_eq_union (by norm_num) factorizationFixture0_12]
    exact Or.inr ⟨0, rfl⟩
  · have ht0 : ((labelTime (0 : Fin 3) : unitInterval) : ℝ) < 1 := by
      norm_num [labelTime]
    have ht1 : ((labelTime (1 : Fin 3) : unitInterval) : ℝ) < 1 := by
      norm_num [labelTime]
    have ht2 : labelTime (2 : Fin 3) = 1 := by
      apply Subtype.ext
      norm_num [labelTime]
    have hne00 : boundaryPoint (labelTime (0 : Fin 3)) ≠ boundaryPoint 0 := by
      intro he
      have ht := ConditionedDissection.boundaryPoint_injOn_lt_one ht0 (by norm_num) he
      have hv := congrArg (fun u : unitInterval => (u : ℝ)) ht
      norm_num [labelTime] at hv
    have hne01 : boundaryPoint (labelTime (0 : Fin 3)) ≠
        boundaryPoint (labelTime (1 : Fin 3)) := by
      intro he
      have ht := ConditionedDissection.boundaryPoint_injOn_lt_one ht0 ht1 he
      have hv := congrArg (fun u : unitInterval => (u : ℝ)) ht
      norm_num [labelTime] at hv
    have hne02 : boundaryPoint (labelTime (0 : Fin 3)) ≠
        boundaryPoint (labelTime (2 : Fin 3)) := by
      rw [ht2, ← boundaryPoint_zero_eq_one]
      exact hne00
    have hrel : dottedChordRelation factorizationFixture0_12 =
        {(labelTime (1 : Fin 3), labelTime (2 : Fin 3)),
          (labelTime (2 : Fin 3), labelTime (1 : Fin 3))} := by
      ext p
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, hi, rfl⟩
        by_cases hi0 : i = 0
        · subst i
          have hc := card_le_one_factorizationFixture0_12_zero
          omega
        · fin_cases i <;> simp_all [factorizationFixture0_12_successor]
      · rintro (rfl | rfl)
        · exact ⟨1, two_le_card_factorizationFixture0_12 1 (by decide),
            by simp [factorizationFixture0_12_successor]⟩
        · exact ⟨2, two_le_card_factorizationFixture0_12 2 (by decide),
            by simp [factorizationFixture0_12_successor]⟩
    intro hz
    change boundaryPoint (labelTime (0 : Fin 3)) ∈
      (dottedCompacts factorizationFixture0_12 : Set ClosedDisk) at hz
    rw [coe_dottedCompacts, codedSet, hrel] at hz
    rcases hz with hz | hz
    · have he := BrownianAux.endpoint_mem_segment_of_norm_one
        (BrownianAux.norm_boundaryPoint 0) (BrownianAux.norm_boundaryPoint 0)
        (BrownianAux.norm_boundaryPoint (labelTime (0 : Fin 3))) hz
      exact hne00 (Subtype.ext (he.elim id id))
    · obtain ⟨p, hz⟩ := Set.mem_iUnion.mp hz
      obtain ⟨hp, hz⟩ := Set.mem_iUnion.mp hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl
      · have he := BrownianAux.endpoint_mem_segment_of_norm_one
          (BrownianAux.norm_boundaryPoint (labelTime (1 : Fin 3)))
          (BrownianAux.norm_boundaryPoint (labelTime (2 : Fin 3)))
          (BrownianAux.norm_boundaryPoint (labelTime (0 : Fin 3))) hz
        exact he.elim (fun h => hne01 (Subtype.ext h)) (fun h => hne02 (Subtype.ext h))
      · have he := BrownianAux.endpoint_mem_segment_of_norm_one
          (BrownianAux.norm_boundaryPoint (labelTime (2 : Fin 3)))
          (BrownianAux.norm_boundaryPoint (labelTime (1 : Fin 3)))
          (BrownianAux.norm_boundaryPoint (labelTime (0 : Fin 3))) hz
        exact he.elim (fun h => hne02 (Subtype.ext h)) (fun h => hne01 (Subtype.ext h))

/- The former point remains a positive example of the time-zero fallback. -/
example : boundaryPoint (labelTime (2 : Fin 3)) ∈ dottedCompacts factorizationFixture01_2 := by
  change boundaryPoint (labelTime (2 : Fin 3)) ∈
    (dottedCompacts factorizationFixture01_2 : Set ClosedDisk)
  rw [coe_dottedCompacts]
  apply Or.inl
  have ht : labelTime (2 : Fin 3) = 1 := by
    apply Subtype.ext
    norm_num [labelTime]
  rw [ht, ← boundaryPoint_zero_eq_one]
  exact left_mem_segment ℝ _ _

example : krewerasComplement factorizationFixture01_2 = factorizationFixture0_12 :=
  krewerasComplement_fixture

example :
    dottedChordRelation factorizationFixture0_12 =
      {(labelTime (1 : Fin 3), labelTime (2 : Fin 3)),
        (labelTime (2 : Fin 3), labelTime (1 : Fin 3))} := by
  ext p
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases hi0 : i = 0
    · subst i
      have hc := card_le_one_factorizationFixture0_12_zero
      omega
    · fin_cases i <;> simp_all [factorizationFixture0_12_successor]
  · rintro (rfl | rfl)
    · exact ⟨1, two_le_card_factorizationFixture0_12 1 (by decide),
        by simp [factorizationFixture0_12_successor]⟩
    · exact ⟨2, two_le_card_factorizationFixture0_12 2 (by decide),
        by simp [factorizationFixture0_12_successor]⟩

/-! ### Prefix-law atoms at `n = 4` -/

/-- A one-letter prefix containing a transposition multiplies to it. -/
private theorem factorization_take_one_prod {g : MinimalFactorization (finRotate 4)} {a b : Fin 4}
    (hg : Equiv.swap a b ∈ g.1.1.take 1) : (g.1.1.take 1).reverse.prod = Equiv.swap a b := by
  have hlen : (g.1.1.take 1).length ≤ 1 := by simp
  rcases h : g.1.1.take 1 with _ | ⟨x, _ | ⟨y, l⟩⟩
  · simp [h] at hg
  · rw [h, List.mem_singleton] at hg
    simp [hg]
  · rw [h] at hlen
    simp at hlen

/-- Block-factor values at sizes at most two. -/
private theorem factorizationWeight_le_two {k : ℕ} (hk : k ≤ 2) :
    factorizationWeight k = 1 := by
  interval_cases k <;> norm_num [factorizationWeight]

/-- A partition of `Fin 4` with three blocks has unit block weight. -/
private theorem factorization_blockWeight_three (Q : NonCrossingPartition 4) (hQ : blockCount Q = 3) :
    blockWeight factorizationWeight Q = 1 := by
  unfold blockWeight
  apply Finset.prod_eq_one
  intro B hB
  apply factorizationWeight_le_two
  have hsum := Finset.add_sum_erase _ Finset.card hB
  rw [Q.1.sum_card_parts, Finset.card_univ, Fintype.card_fin] at hsum
  have hle : (Q.1.parts.erase B).card ≤ ∑ C ∈ Q.1.parts.erase B, C.card := by
    have h := Finset.card_nsmul_le_sum (Q.1.parts.erase B) Finset.card 1
      (fun C hC => Finset.card_pos.mpr (Q.1.nonempty_of_mem_parts (Finset.mem_of_mem_erase hC)))
    simpa using h
  rw [Finset.card_erase_of_mem hB] at hle
  change Q.1.parts.card = 3 at hQ
  omega

/-- A singleton cycle block is a fixed point. -/
private theorem factorization_fixed_of_card_one {σ : Equiv.Perm (Fin 4)} {B : Finset (Fin 4)}
    (hB : B ∈ (cyclePartition σ).parts) (h1 : B.card = 1) : ∃ i, σ i = i := by
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
  refine ⟨i, ?_⟩
  have hpart := (cyclePartition σ).part_eq_of_mem hB (Finset.mem_singleton_self i)
  have hmem : σ i ∈ (cyclePartition σ).part i :=
    (mem_cyclePartition_part_iff σ i (σ i)).mpr
      (Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl _ _))
  rw [hpart] at hmem
  exact Finset.mem_singleton.mp hmem

/-- Two fixed-point-free cycle blocks on four labels have unit block weight. -/
private theorem factorization_blockWeight_two_free (Q : NonCrossingPartition 4) {σ : Equiv.Perm (Fin 4)}
    (hQσ : Q.1 = cyclePartition σ) (hQ : blockCount Q = 2) (hfree : ∀ i, σ i ≠ i) :
    blockWeight factorizationWeight Q = 1 := by
  unfold blockWeight
  apply Finset.prod_eq_one
  intro B hB
  apply factorizationWeight_le_two
  have hsum := Finset.add_sum_erase _ Finset.card hB
  rw [Q.1.sum_card_parts, Finset.card_univ, Fintype.card_fin] at hsum
  change Q.1.parts.card = 2 at hQ
  have herase : (Q.1.parts.erase B).card = 1 := by
    rw [Finset.card_erase_of_mem hB, hQ]
  obtain ⟨C, hC⟩ := Finset.card_eq_one.mp herase
  have hCmem : C ∈ Q.1.parts := Finset.mem_of_mem_erase (hC ▸ Finset.mem_singleton_self C)
  rw [hC, Finset.sum_singleton] at hsum
  have hC1 : C.card ≠ 1 := by
    intro h1
    rw [hQσ] at hCmem
    obtain ⟨i, hi⟩ := factorization_fixed_of_card_one hCmem h1
    exact hfree i hi
  have hC0 : 1 ≤ C.card := Finset.card_pos.mpr (Q.1.nonempty_of_mem_parts hCmem)
  omega

/-- Two cycle blocks on four labels, one of them a fixed point, have block weight `3 / 2`. -/
private theorem factorization_blockWeight_two_fixed (Q : NonCrossingPartition 4) {σ : Equiv.Perm (Fin 4)}
    (hQσ : Q.1 = cyclePartition σ) (hQ : blockCount Q = 2) (h0 : σ 0 = 0) :
    blockWeight factorizationWeight Q = 3 / 2 := by
  classical
  have hpart : Q.1.part 0 = {0} := by
    rw [hQσ]
    ext j
    rw [mem_cyclePartition_part_iff, Finset.mem_singleton]
    constructor
    · intro hj
      exact (hj.eq_of_left h0).symm
    · rintro rfl
      exact Equiv.Perm.SameCycle.refl _ _
  have hB : ({0} : Finset (Fin 4)) ∈ Q.1.parts := hpart ▸ Q.1.part_mem.mpr (Finset.mem_univ 0)
  have hsum := Finset.add_sum_erase _ Finset.card hB
  rw [Q.1.sum_card_parts, Finset.card_univ, Fintype.card_fin] at hsum
  change Q.1.parts.card = 2 at hQ
  have herase : (Q.1.parts.erase {0}).card = 1 := by
    rw [Finset.card_erase_of_mem hB, hQ]
  obtain ⟨C, hC⟩ := Finset.card_eq_one.mp herase
  rw [hC, Finset.sum_singleton, Finset.card_singleton] at hsum
  unfold blockWeight
  rw [← Finset.mul_prod_erase _ _ hB, hC, Finset.prod_singleton, Finset.card_singleton,
    show C.card = 3 by omega]
  norm_num [factorizationWeight, Nat.factorial]

/-- The common computation of the two atoms. -/
private theorem factorization_atom {g : MinimalFactorization (finRotate 4)} {a b : Fin 4}
    (h : Nonempty (MinimalFactorization (finRotate 4)))
    (hg : Equiv.swap a b ∈ g.1.1.take 1) {w : ℝ≥0}
    (hw : ∀ Q : NonCrossingPartition 4,
      Q.1 = cyclePartition ((Equiv.swap a b).symm * finRotate 4) → blockCount Q = 2 →
        blockWeight factorizationWeight Q = w) :
    prefixPartitionLaw 4 1 h (prefixPartition 4 1 g) = ((w / 8 : ℝ≥0) : ℝ≥0∞) := by
  have hprod := factorization_take_one_prod hg
  have hbc : blockCount (prefixPartition 4 1 g) = 3 :=
    LongCycleFactorizationAuxPrefix.blockCount_prefixPartition_of_lt (by norm_num) g
  have hKP : (krewerasComplement (prefixPartition 4 1 g)).1 =
      cyclePartition ((Equiv.swap a b).symm * finRotate 4) := by
    rw [krewerasComplement_eq_cyclePartition, prefixPartition_eq_cyclePartition,
      increasingCyclePerm_cyclePartition (isGeodesic_prefixProduct 4 1 g), hprod]
    rfl
  have hbcK : blockCount (krewerasComplement (prefixPartition 4 1 g)) = 2 := by
    have := blockCount_krewerasComplement (by norm_num) (prefixPartition 4 1 g)
    omega
  rw [prefixPartitionLaw_apply (by norm_num) (by norm_num), factorization_blockWeight_three _ hbc,
    hw _ hKP hbcK]
  simp only [hbc, show (3 : ℕ) = 4 - 1 by norm_num, ↓reduceIte]
  congr 1
  norm_num [Nat.factorial]
  ring

/- Exact prefix-law atoms at `n = 4`: three and two factorizations respectively. -/
example (h : Nonempty (MinimalFactorization (finRotate 4)))
    (g : MinimalFactorization (finRotate 4))
    (hg : Equiv.swap (0 : Fin 4) (1 : Fin 4) ∈ g.1.1.take 1) :
    prefixPartitionLaw 4 1 h (prefixPartition 4 1 g) = (3 / 16 : ℝ≥0∞) := by
  rw [factorization_atom h hg (w := 3 / 2) fun Q hQσ hQ => factorization_blockWeight_two_fixed Q hQσ hQ (by decide)]
  rw [show ((3 / 2 : ℝ≥0) / 8) = 3 / 16 by norm_num, ENNReal.coe_div (by norm_num)]
  norm_num

example (h : Nonempty (MinimalFactorization (finRotate 4)))
    (g : MinimalFactorization (finRotate 4))
    (hg : Equiv.swap (0 : Fin 4) (2 : Fin 4) ∈ g.1.1.take 1) :
    prefixPartitionLaw 4 1 h (prefixPartition 4 1 g) = (2 / 16 : ℝ≥0∞) := by
  rw [factorization_atom h hg (w := 1) fun Q hQσ hQ => factorization_blockWeight_two_free Q hQσ hQ (by decide)]
  rw [show ((1 : ℝ≥0) / 8) = 2 / 16 by norm_num, ENNReal.coe_div (by norm_num)]
  norm_num

/- The symmetry law at the complement index. -/
example (h : Nonempty (MinimalFactorization (finRotate 3))) :
    (prefixPartitionLaw 3 1 h).map krewerasComplement = prefixPartitionLaw 3 1 h :=
  prefixPartitionLaw_map_krewerasComplement (by norm_num) h

example (h : Nonempty (MinimalFactorization (finRotate 4))) :
    (prefixPartitionLaw 4 1 h).map krewerasComplement = prefixPartitionLaw 4 2 h :=
  prefixPartitionLaw_map_krewerasComplement (by norm_num) h

example (h : Nonempty (MinimalFactorization (finRotate 4))) :
    (prefixPartitionLaw 4 2 h).map krewerasComplement = prefixPartitionLaw 4 1 h :=
  prefixPartitionLaw_map_krewerasComplement (by norm_num) h

/- Compose the complement and joint reductions, checking the common diagonal target. -/
example (K : ℕ → ℕ) (hK : ∀ᶠ n in atTop, K n < n)
    (μ : ProbabilityMeasure (NonemptyCompacts ClosedDisk))
    (hμ : ∀ᵐ L ∂(μ : Measure (NonemptyCompacts ClosedDisk)),
      ∃ f, IsCodingExcursion f ∧ L = continuousCompacts f)
    (h : Tendsto (fun n => dottedPrefixLaw n (n - K n - 1)) atTop (𝓝 μ)) :
    Tendsto (fun n => prefixChordsAndDottedPartitionLaw n (K n)) atTop (𝓝 (μ.map fun L => (L, L))) :=
  tendsto_prefixChordsAndDottedPartitionLaw_of_dottedPrefixLaw K μ hμ
    (tendsto_dottedPrefixLaw_of_complement K hK μ hμ h)

end

end BGW.Laminations.LongCycleFactorization
