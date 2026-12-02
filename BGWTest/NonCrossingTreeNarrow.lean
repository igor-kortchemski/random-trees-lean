/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Combinatorics.NonCrossingTree.ShapeLaw
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.OfMap

/-!
# Narrow consumer for noncrossing trees

Concrete clocks, round trips, cardinalities, and weighted and uniform shape-law consumers.
-/

private noncomputable local instance (m : ℕ) :
    Fintype (BGW.Combinatorics.NonCrossingTree.DecoratedPlaneTree (m + 1)) :=
  Fintype.ofEquiv _
    (BGW.Combinatorics.NonCrossingTree.noncrossingTreeEquiv_decoratedPlaneTree (Nat.succ_pos m))

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace BGW.Combinatorics.NonCrossingTree

open BGW BGW.Combinatorics.Dissection
open BGW.LocallyFinite

noncomputable section

/-- The one-vertex decorated plane tree. -/
private def acceptanceSingleton : DecoratedPlaneTree 1 :=
  ⟨⟨PlaneTree.leaf, by decide⟩, ⟨fun _ => 0, by decide⟩⟩

/-- The two-vertex decorated plane path. -/
private def acceptancePathTwo : DecoratedPlaneTree 2 :=
  ⟨⟨PlaneTree.node [PlaneTree.leaf], by decide⟩, ⟨fun _ => 0, by decide⟩⟩

/-- The three-vertex decorated plane path with zero middle label. -/
private def acceptancePathThreeZero : DecoratedPlaneTree 3 :=
  ⟨⟨PlaneTree.node [PlaneTree.node [PlaneTree.leaf]], by decide⟩,
    ⟨fun _ => 0, by decide⟩⟩

/-- The three-vertex decorated plane path with middle label one. -/
private def acceptancePathThreeOne : DecoratedPlaneTree 3 :=
  ⟨⟨PlaneTree.node [PlaneTree.node [PlaneTree.leaf]], by decide⟩,
    ⟨fun i => if i.1 = 1 then 1 else 0, by decide⟩⟩

/-- The three-vertex decorated root star. -/
private def acceptanceStarThree : DecoratedPlaneTree 3 :=
  ⟨⟨PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf], by decide⟩,
    ⟨fun _ => 0, by decide⟩⟩

/-- The four-vertex decorated plane path with both internal labels one. -/
private def acceptancePathFour : DecoratedPlaneTree 4 :=
  ⟨⟨PlaneTree.node [PlaneTree.node [PlaneTree.node [PlaneTree.leaf]]], by decide⟩,
    ⟨fun i => if i.1 = 1 ∨ i.1 = 2 then 1 else 0, by decide⟩⟩

/-- The four-vertex tree with one branching nonroot vertex of left-corner label one. -/
private def acceptanceBranchingFour : DecoratedPlaneTree 4 :=
  ⟨⟨PlaneTree.node [PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf]], by decide⟩,
    ⟨fun i => if i.1 = 1 then 1 else 0, by decide⟩⟩

private theorem clock_computation {n : ℕ} (hn : 0 < n) (D : DecoratedPlaneTree n) (i : Fin n) :
    vertexClock hn D i =
      ⟨(if i.1 = 0 then 0 else
        i.1 - foldedBefore D (vertexAddress D i) + leftSubtreeSize D i) % n,
        Nat.mod_lt _ hn⟩ := by
  apply Fin.ext
  rw [← vertexClock_val hn D i]
  exact (Nat.mod_eq_of_lt (vertexClock hn D i).2).symm

private theorem parent_computation {n : ℕ} (hn : 0 < n) (D : DecoratedPlaneTree n)
    (i : {i : Fin n // i.1 ≠ 0}) :
    parentIndex D i =
      ⟨D.1.1.vertices.idxOf (vertexAddress D i.1).dropLast % n, Nat.mod_lt _ hn⟩ := by
  apply Fin.ext
  rw [← parentIndex_val D i]
  exact (Nat.mod_eq_of_lt (parentIndex D i).2).symm

/-- The clocks of the all-zero size-three path are `0,1,2`. -/
private theorem acceptance_clocks_pathThreeZero :
    [(vertexClock (by decide) acceptancePathThreeZero 0).1,
      (vertexClock (by decide) acceptancePathThreeZero 1).1,
      (vertexClock (by decide) acceptancePathThreeZero 2).1] = [0, 1, 2] := by
  simp only [vertexClock_val]
  decide

/-- The clocks of the middle-label-one size-three path are `0,2,1`. -/
private theorem acceptance_clocks_pathThreeOne :
    [(vertexClock (by decide) acceptancePathThreeOne 0).1,
      (vertexClock (by decide) acceptancePathThreeOne 1).1,
      (vertexClock (by decide) acceptancePathThreeOne 2).1] = [0, 2, 1] := by
  simp only [vertexClock_val]
  decide

/-- The three concrete size-three fixtures have the expected embedded edge sets. -/
private theorem acceptance_edges_sizeThree :
    (leftCornerInverse (by decide) acceptancePathThreeZero).edges =
        {s(0, 1), s(1, 2)} ∧
      (leftCornerInverse (by decide) acceptancePathThreeOne).edges =
        {s(0, 2), s(1, 2)} ∧
      (leftCornerInverse (by decide) acceptanceStarThree).edges =
        {s(0, 1), s(0, 2)} := by
  simp only [leftCornerInverse, leftCornerEdges, clock_computation,
    parent_computation (by decide : 0 < 3)]
  decide

/-- The size-four path with internal labels one has the reversed embedded edge path. -/
private theorem acceptance_edges_pathFour :
    (leftCornerInverse (by decide) acceptancePathFour).edges =
      {s(0, 3), s(3, 2), s(2, 1)} := by
  simp only [leftCornerInverse, leftCornerEdges, clock_computation,
    parent_computation (by decide : 0 < 4)]
  decide

/-- The branching fixture has clocks `0,2,1,3` and the expected parent-child edges. -/
private theorem acceptance_branchingFour_clocks_edges :
    [(vertexClock (by decide) acceptanceBranchingFour 0).1,
      (vertexClock (by decide) acceptanceBranchingFour 1).1,
      (vertexClock (by decide) acceptanceBranchingFour 2).1,
      (vertexClock (by decide) acceptanceBranchingFour 3).1] = [0, 2, 1, 3] ∧
    (leftCornerInverse (by decide) acceptanceBranchingFour).edges =
      {s(0, 2), s(2, 1), s(2, 3)} := by
  simp only [leftCornerInverse, leftCornerEdges, clock_computation,
    parent_computation (by decide : 0 < 4)]
  decide

/-- Starting at the branching parent's clock zero puts its two children in the order `1 < 3`. -/
private theorem acceptance_branchingFour_cyclicOrder :
    let D := acceptanceBranchingFour
    let p : {i : Fin 4 // i.1 ≠ 0} := ⟨1, by decide⟩
    0 < (vertexClock (by decide) D 2 - vertexClock (by decide) D (parentIndex D p)).1 ∧
      (vertexClock (by decide) D 2 - vertexClock (by decide) D (parentIndex D p)).1 <
        (vertexClock (by decide) D 3 - vertexClock (by decide) D (parentIndex D p)).1 := by
  simp only [clock_computation, parent_computation (by decide : 0 < 4)]
  decide

/-- Both round trips hold on every concrete decorated fixture from sizes one through three. -/
private theorem acceptance_roundTrips_fixtures :
    (noncrossingTreeEquiv_decoratedPlaneTree (by decide)
          (leftCornerInverse (by decide) acceptanceSingleton) = acceptanceSingleton ∧
        leftCornerInverse (by decide) (noncrossingTreeEquiv_decoratedPlaneTree (by decide)
          (leftCornerInverse (by decide) acceptanceSingleton)) =
            leftCornerInverse (by decide) acceptanceSingleton) ∧
      (noncrossingTreeEquiv_decoratedPlaneTree (by decide)
          (leftCornerInverse (by decide) acceptancePathTwo) = acceptancePathTwo ∧
        leftCornerInverse (by decide) (noncrossingTreeEquiv_decoratedPlaneTree (by decide)
          (leftCornerInverse (by decide) acceptancePathTwo)) =
            leftCornerInverse (by decide) acceptancePathTwo) ∧
      (noncrossingTreeEquiv_decoratedPlaneTree (by decide)
          (leftCornerInverse (by decide) acceptancePathThreeZero) = acceptancePathThreeZero ∧
        leftCornerInverse (by decide) (noncrossingTreeEquiv_decoratedPlaneTree (by decide)
          (leftCornerInverse (by decide) acceptancePathThreeZero)) =
            leftCornerInverse (by decide) acceptancePathThreeZero) ∧
      (noncrossingTreeEquiv_decoratedPlaneTree (by decide)
          (leftCornerInverse (by decide) acceptancePathThreeOne) = acceptancePathThreeOne ∧
        leftCornerInverse (by decide) (noncrossingTreeEquiv_decoratedPlaneTree (by decide)
          (leftCornerInverse (by decide) acceptancePathThreeOne)) =
            leftCornerInverse (by decide) acceptancePathThreeOne) ∧
      (noncrossingTreeEquiv_decoratedPlaneTree (by decide)
          (leftCornerInverse (by decide) acceptanceStarThree) = acceptanceStarThree ∧
        leftCornerInverse (by decide) (noncrossingTreeEquiv_decoratedPlaneTree (by decide)
          (leftCornerInverse (by decide) acceptanceStarThree)) =
            leftCornerInverse (by decide) acceptanceStarThree) := by
  simp only [noncrossingTreeEquiv_leftCornerInverse, and_self]

/-- There is exactly one embedded singleton tree. -/
private theorem planeTree_eq_leaf_of_size_one {t : PlaneTree} (ht : t.size = 1) :
    t = PlaneTree.leaf := by
  cases t with
  | node ts =>
    rw [PlaneTree.size_node] at ht
    have hle : ts.length ≤ (ts.map PlaneTree.size).sum := by
      simpa only [List.length_map] using
        List.length_le_sum_of_one_le (ts.map PlaneTree.size) (by
          intro m hm
          obtain ⟨s, _, rfl⟩ := List.mem_map.mp hm
          exact PlaneTree.size_pos s)
    have hnil : ts = [] := List.length_eq_zero_iff.mp (by omega)
    simp [PlaneTree.leaf, hnil]

private theorem acceptance_card_noncrossingTree_one : Fintype.card (NoncrossingTree 1) = 1 := by
  rw [← Fintype.card_congr (decoratedPlaneTreeEquivNoncrossingTree Nat.zero_lt_one)]
  apply Fintype.card_eq_one_iff.mpr
  refine ⟨acceptanceSingleton, ?_⟩
  rintro ⟨⟨t, ht⟩, l⟩
  have htleaf := planeTree_eq_leaf_of_size_one ht
  subst t
  congr 1
  apply Subtype.ext
  funext i
  fin_cases i
  exact l.2.2 Nat.zero_lt_one

/-- There is exactly one embedded tree on two labels. -/
private theorem acceptance_card_noncrossingTree_two : Fintype.card (NoncrossingTree 2) = 1 := by
  rw [← Fintype.card_congr (decoratedPlaneTreeEquivNoncrossingTree (n := 2) (by omega))]
  apply Fintype.card_eq_one_iff.mpr
  refine ⟨acceptancePathTwo, ?_⟩
  rintro ⟨⟨t, ht⟩, l⟩
  have htree : t = PlaneTree.node [PlaneTree.leaf] := by
    cases t with
    | node ts =>
      rw [PlaneTree.size_node] at ht
      cases ts with
      | nil => simp at ht
      | cons s ts =>
        cases ts with
        | nil =>
          have hs : s.size = 1 := by simp at ht; omega
          rw [planeTree_eq_leaf_of_size_one hs]
        | cons r ts =>
          have hs := PlaneTree.size_pos s
          have hr := PlaneTree.size_pos r
          simp only [List.map_cons, List.sum_cons] at ht
          omega
  subst t
  congr 1
  apply Subtype.ext
  funext i
  fin_cases i
  · exact l.2.2 (by omega)
  · have hi := l.2.1 ⟨1, by omega⟩
    have hzero : l.1 ⟨1, by omega⟩ = 0 := by
      apply Nat.eq_zero_of_le_zero
      simpa [PlaneTree.degrees_node, PlaneTree.leaf] using hi
    exact hzero

/-- The three embedded trees on three labels comprise two path embeddings and one root star. -/
private theorem decoratedPlaneTree_three_cases (D : DecoratedPlaneTree 3) :
    D = acceptancePathThreeZero ∨ D = acceptancePathThreeOne ∨ D = acceptanceStarThree := by
  rcases D with ⟨⟨t, ht⟩, l⟩
  have htree : t = PlaneTree.node [PlaneTree.node [PlaneTree.leaf]] ∨
      t = PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf] := by
    cases t with
    | node ts =>
      cases ts with
      | nil => simp [PlaneTree.size_node] at ht
      | cons s ts =>
        cases ts with
        | nil =>
          have hs : s.size = 2 := by simp at ht; omega
          left
          cases s with
          | node us =>
            cases us with
            | nil => simp [PlaneTree.size_node] at hs
            | cons r us =>
              cases us with
              | nil =>
                have hr : r.size = 1 := by simp at hs; omega
                rw [planeTree_eq_leaf_of_size_one hr]
              | cons q us =>
                have hr := PlaneTree.size_pos r
                have hq := PlaneTree.size_pos q
                simp only [PlaneTree.size_node, List.map_cons, List.sum_cons] at hs
                simp only [PlaneTree.leaf] at hs ⊢
                omega
        | cons r ts =>
          cases ts with
          | nil =>
            have hsum : 1 + (s.size + r.size) = 3 := by simpa using ht
            have hsp := PlaneTree.size_pos s
            have hrp := PlaneTree.size_pos r
            have hs : s.size = 1 := by omega
            have hr : r.size = 1 := by omega
            right
            rw [planeTree_eq_leaf_of_size_one hs, planeTree_eq_leaf_of_size_one hr]
          | cons q ts =>
            have hs := PlaneTree.size_pos s
            have hr := PlaneTree.size_pos r
            have hq := PlaneTree.size_pos q
            simp only [PlaneTree.size_node, List.map_cons, List.sum_cons] at ht
            omega
  rcases htree with rfl | rfl
  · have hroot : l.1 ⟨0, by omega⟩ = 0 := l.2.2 (by omega)
    have hmid : l.1 ⟨1, by omega⟩ ≤ 1 := by
      simpa [PlaneTree.degrees_node, PlaneTree.leaf] using l.2.1 ⟨1, by omega⟩
    have hlast : l.1 ⟨2, by omega⟩ = 0 := by
      apply Nat.eq_zero_of_le_zero
      simpa [PlaneTree.degrees_node, PlaneTree.leaf] using l.2.1 ⟨2, by omega⟩
    interval_cases h : l.1 ⟨1, by omega⟩
    · left
      congr 1
      apply Subtype.ext
      funext i
      fin_cases i
      exacts [hroot, h, hlast]
    · right; left
      congr 1
      apply Subtype.ext
      funext i
      fin_cases i
      exacts [hroot, h, hlast]
  · right; right
    congr 1
    apply Subtype.ext
    funext i
    fin_cases i
    · exact l.2.2 (by omega)
    · apply Nat.eq_zero_of_le_zero
      simpa [PlaneTree.degrees_node, PlaneTree.leaf] using l.2.1 ⟨1, by omega⟩
    · apply Nat.eq_zero_of_le_zero
      simpa [PlaneTree.degrees_node, PlaneTree.leaf] using l.2.1 ⟨2, by omega⟩

private theorem acceptance_card_noncrossingTree_three : Fintype.card (NoncrossingTree 3) = 3 := by
  classical
  rw [← Fintype.card_congr (decoratedPlaneTreeEquivNoncrossingTree (n := 3) (by omega))]
  change (Finset.univ : Finset (DecoratedPlaneTree 3)).card = 3
  apply Finset.card_eq_three.mpr
  refine ⟨acceptancePathThreeZero, acceptancePathThreeOne, acceptanceStarThree,
    ?_, ?_, ?_, ?_⟩
  · intro h
    exact (by decide : (0 : ℕ) ≠ 1)
      (congrArg (fun D : DecoratedPlaneTree 3 => D.2.1 1) h)
  · intro h
    exact (by decide : (1 : ℕ) ≠ 2)
      (congrArg (fun D : DecoratedPlaneTree 3 => D.1.1.rootDegree) h)
  · intro h
    exact (by decide : (1 : ℕ) ≠ 2)
      (congrArg (fun D : DecoratedPlaneTree 3 => D.1.1.rootDegree) h)
  · ext D
    simpa only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff] using
      decoratedPlaneTree_three_cases D

/-- Every embedded singleton has the one-vertex plane-tree shape. -/
private theorem acceptance_singleton_shape (θ : NoncrossingTree 1) :
    shape Nat.zero_lt_one θ = PlaneTree.leaf := by
  have ht := size_shape Nat.zero_lt_one θ
  cases htree : shape Nat.zero_lt_one θ with
  | node ts =>
    rw [htree, PlaneTree.size_node] at ht
    have hle : ts.length ≤ (ts.map PlaneTree.size).sum := by
      simpa only [List.length_map] using
        List.length_le_sum_of_one_le (ts.map PlaneTree.size) (by
          intro m hm
          obtain ⟨s, _, rfl⟩ := List.mem_map.mp hm
          exact PlaneTree.size_pos s)
    have hnil : ts = [] := List.length_eq_zero_iff.mp (by omega)
    simp [PlaneTree.leaf, hnil]

/-- The uniform embedded singleton law is a point mass. -/
private theorem acceptance_uniformNoncrossingTreePMF_one (θ : NoncrossingTree 1) :
    uniformNoncrossingTreePMF 1 Nat.zero_lt_one θ = 1 := by
  classical
  unfold uniformNoncrossingTreePMF simplyGeneratedNoncrossingTreePMF
    BGW.Probability.weightedFinitePMFNNReal
  rw [BGW.Probability.weightedFinitePMF_apply]
  simp [noncrossingTreeWeight, planeShapeWeight,
    acceptance_card_noncrossingTree_one]

/-- The two uniform shape offspring laws are distinct already at their zero atoms. -/
private theorem test_uniformTreeRootOffspring_ne_ordinary :
    uniformTreeRootOffspring ≠ uniformTreeOrdinaryOffspring := by
  intro h
  have hzero := congrArg (fun p : PMF ℕ => p 0) h
  rw [uniformTreeRootOffspring_zero, uniformTreeOrdinaryOffspring_zero] at hzero
  exact (ENNReal.div_ne_zero.mpr ⟨by norm_num, by norm_num⟩) hzero.symm

/-- First consumer of the uniform shape-law identification at size two. -/
private theorem acceptance_uniform_shape_two :
    ((uniformNoncrossingTreePMF 2 (by omega)).map fun θ =>
      (shape (by omega) θ).toLocallyFinite).toMeasure =
        rootModifiedCondSize uniformTreeRootOffspring.toMeasure
          uniformTreeOrdinaryOffspring.toMeasure 2 := by
  exact map_uniformNoncrossingTreePMF_shape (by omega)

/-- First consumer of the uniform shape-law identification at size three. -/
private theorem acceptance_uniform_shape_three :
    ((uniformNoncrossingTreePMF 3 (by omega)).map fun θ =>
      (shape (by omega) θ).toLocallyFinite).toMeasure =
        rootModifiedCondSize uniformTreeRootOffspring.toMeasure
          uniformTreeOrdinaryOffspring.toMeasure 3 := by
  exact map_uniformNoncrossingTreePMF_shape (by omega)

private theorem uniformNoncrossingTreePMF_three_apply (θ : NoncrossingTree 3) :
    uniformNoncrossingTreePMF 3 (by omega) θ = 1 / 3 := by
  classical
  unfold uniformNoncrossingTreePMF simplyGeneratedNoncrossingTreePMF
    BGW.Probability.weightedFinitePMFNNReal
  rw [BGW.Probability.weightedFinitePMF_apply]
  simp [noncrossingTreeWeight, planeShapeWeight,
    show Fintype.card (NoncrossingTree 3) = 3 from acceptance_card_noncrossingTree_three]

/-- At size three, the uniform shape masses of the root star and plane path are `1/3` and `2/3`. -/
private theorem acceptance_uniform_shape_three_atoms :
    ((uniformNoncrossingTreePMF 3 (by omega)).map fun θ =>
        (shape (by omega) θ).toLocallyFinite).toMeasure
      {(PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf]).toLocallyFinite} = 1 / 3 ∧
    ((uniformNoncrossingTreePMF 3 (by omega)).map fun θ =>
        (shape (by omega) θ).toLocallyFinite).toMeasure
      {(PlaneTree.node [PlaneTree.node [PlaneTree.leaf]]).toLocallyFinite} = 2 / 3 := by
  classical
  let e := decoratedPlaneTreeEquivNoncrossingTree (show 0 < 3 by omega)
  have hsum (target : PlaneTree) :
      ((uniformNoncrossingTreePMF 3 (by omega)).map fun θ =>
          (shape (by omega) θ).toLocallyFinite).toMeasure {target.toLocallyFinite} =
        ∑ D : DecoratedPlaneTree 3,
          if target = D.1.1 then (1 / 3 : ℝ≥0∞) else 0 := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.map_apply,
      tsum_fintype, ← Equiv.sum_comp e]
    apply Finset.sum_congr rfl
    intro D _
    have he : shape (by omega) (e D) = D.1.1 := shape_leftCornerInverse _ _
    simp only [he, uniformNoncrossingTreePMF_three_apply,
      PlaneTree.toLocallyFinite_injective.eq_iff]
  constructor
  · rw [hsum]
    rw [Finset.sum_eq_single acceptanceStarThree]
    · have he : PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf] = acceptanceStarThree.1.1 := rfl
      rw [ite_eq_left he]
    · intro D _ hD
      rcases decoratedPlaneTree_three_cases D with rfl | rfl | rfl
      · rw [ite_eq_right]
        intro he
        exact (by decide : (2 : ℕ) ≠ 1) (congrArg PlaneTree.rootDegree he)
      · rw [ite_eq_right]
        intro he
        exact (by decide : (2 : ℕ) ≠ 1) (congrArg PlaneTree.rootDegree he)
      · exact (hD rfl).elim
    · simp
  · rw [hsum]
    rw [show (Finset.univ : Finset (DecoratedPlaneTree 3)) =
      {acceptancePathThreeZero, acceptancePathThreeOne, acceptanceStarThree} by
        ext D
        simpa only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff] using
          decoratedPlaneTree_three_cases D]
    have h01 : acceptancePathThreeZero ≠ acceptancePathThreeOne := by
      intro he
      exact (by decide : (0 : ℕ) ≠ 1) (congrArg (fun D : DecoratedPlaneTree 3 => D.2.1 1) he)
    have h02 : acceptancePathThreeZero ≠ acceptanceStarThree := by
      intro he
      exact (by decide : (1 : ℕ) ≠ 2)
        (congrArg (fun D : DecoratedPlaneTree 3 => D.1.1.rootDegree) he)
    have h12 : acceptancePathThreeOne ≠ acceptanceStarThree := by
      intro he
      exact (by decide : (1 : ℕ) ≠ 2)
        (congrArg (fun D : DecoratedPlaneTree 3 => D.1.1.rootDegree) he)
    rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simpa using h12),
      Finset.sum_singleton]
    let path := PlaneTree.node [PlaneTree.node [PlaneTree.leaf]]
    have he₀ : path = acceptancePathThreeZero.1.1 := rfl
    have he₁ : path = acceptancePathThreeOne.1.1 := rfl
    have he₂ : path ≠ acceptanceStarThree.1.1 := fun he =>
      (by decide : (1 : ℕ) ≠ 2) (congrArg PlaneTree.rootDegree he)
    change ((if path = acceptancePathThreeZero.1.1 then _ else _) +
      ((if path = acceptancePathThreeOne.1.1 then _ else _) +
        (if path = acceptanceStarThree.1.1 then _ else _))) = _
    rw [ite_eq_left he₀, ite_eq_left he₁, ite_eq_right he₂, add_zero, ← two_mul]
    simp only [div_eq_mul_inv, one_mul]

/-- Weights one, two, one at graph degrees one, two, three, and zero elsewhere. -/
private def acceptanceWeights (k : ℕ) : ℝ≥0 :=
  if k = 1 then 1 else if k = 2 then 2 else if k = 3 then 1 else 0

/-- The size-four root tilt for `a=1/8`, `b=1`, and `c=1/4`. -/
private def acceptanceRootTiltWeight (k : ℕ) : ℝ≥0∞ :=
  if k = 0 then 0 else (1 / 4 : ℝ≥0∞) * (acceptanceWeights k : ℝ≥0∞)

/-- The size-four root tilt is normalized. -/
private theorem acceptanceRootTiltWeight_hasSum : HasSum acceptanceRootTiltWeight 1 := by
  apply ENNReal.summable.hasSum_iff.mpr
  rw [tsum_eq_sum (s := Finset.range 4) (fun k hk => by
    have hk4 : 4 ≤ k := by simpa using hk
    simp [acceptanceRootTiltWeight, acceptanceWeights,
      show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega,
      show k ≠ 3 by omega])]
  norm_num [acceptanceRootTiltWeight, acceptanceWeights, Finset.sum_range_succ]
  calc
    _ = (4 : ℝ≥0∞)⁻¹ * (1 + 2 + 1) := by simp only [mul_add, mul_one]
    _ = 1 := by
      rw [show (1 + 2 + 1 : ℝ≥0∞) = 4 by norm_num]
      exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- The size-four root offspring PMF. -/
private def acceptanceRootTilt : PMF ℕ :=
  ⟨acceptanceRootTiltWeight, acceptanceRootTiltWeight_hasSum⟩

/-- The size-four ordinary tilt for `a=1/8`, `b=1`, and `c=1/4`. -/
private def acceptanceOrdinaryTiltWeight (k : ℕ) : ℝ≥0∞ :=
  (1 / 8 : ℝ≥0∞) * (k + 1 : ℝ≥0∞) * (acceptanceWeights (k + 1) : ℝ≥0∞)

/-- The size-four ordinary tilt is normalized. -/
private theorem acceptanceOrdinaryTiltWeight_hasSum : HasSum acceptanceOrdinaryTiltWeight 1 := by
  apply ENNReal.summable.hasSum_iff.mpr
  rw [tsum_eq_sum (s := Finset.range 3) (fun k hk => by
    have hk3 : 3 ≤ k := by simpa using hk
    simp [acceptanceOrdinaryTiltWeight, acceptanceWeights,
      show k ≠ 0 by omega, show k + 1 ≠ 2 by omega, show k + 1 ≠ 3 by omega])]
  norm_num [acceptanceOrdinaryTiltWeight, acceptanceWeights, Finset.sum_range_succ]
  calc
    _ = (8 : ℝ≥0∞)⁻¹ * (1 + 2 * 2 + 3) := by simp only [mul_add, mul_one, mul_assoc]
    _ = 1 := by
      rw [show (1 + 2 * 2 + 3 : ℝ≥0∞) = 8 by norm_num]
      exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- The size-four ordinary offspring PMF. -/
private def acceptanceOrdinaryTilt : PMF ℕ :=
  ⟨acceptanceOrdinaryTiltWeight, acceptanceOrdinaryTiltWeight_hasSum⟩

/-- The size-four nonuniform partition function is positive. -/
private theorem acceptance_partition_pos :
    0 < partitionFunction acceptanceWeights 4 (by omega) := by
  classical
  apply Finset.sum_pos' (fun _ _ => zero_le)
  let θ := leftCornerInverse (by decide) acceptancePathFour
  refine ⟨θ, Finset.mem_univ _, ?_⟩
  rw [noncrossingTreeWeight, show shape (by omega) θ = acceptancePathFour.1.1 by
    exact shape_leftCornerInverse _ _]
  norm_num [planeShapeWeight, acceptancePathFour, acceptanceWeights,
    PlaneTree.degrees_node, PlaneTree.leaf]

private def sizeFourShape : Fin 5 → PlaneTree :=
  let l := PlaneTree.leaf
  let p := PlaneTree.node [l]
  ![PlaneTree.node [PlaneTree.node [p]], PlaneTree.node [PlaneTree.node [l, l]],
    PlaneTree.node [p, l], PlaneTree.node [l, p], PlaneTree.node [l, l, l]]

private def sizeFourCode : Fin 12 → Fin 5 × (Fin 4 → Fin 3) :=
  ![(0, ![0, 0, 0, 0]), (0, ![0, 0, 1, 0]), (0, ![0, 1, 0, 0]), (0, ![0, 1, 1, 0]),
    (1, ![0, 0, 0, 0]), (1, ![0, 1, 0, 0]), (1, ![0, 2, 0, 0]),
    (2, ![0, 0, 0, 0]), (2, ![0, 1, 0, 0]), (3, ![0, 0, 0, 0]), (3, ![0, 0, 1, 0]),
    (4, ![0, 0, 0, 0])]

private def sizeFourFixture (i : Fin 12) : DecoratedPlaneTree 4 :=
  ⟨⟨sizeFourShape (sizeFourCode i).1,
      (show ∀ j : Fin 12, (sizeFourShape (sizeFourCode j).1).size = 4 by decide) i⟩,
    ⟨fun j => (sizeFourCode i).2 j,
      (show ∀ j : Fin 12, ∀ k : Fin 4,
        ((sizeFourCode j).2 k).1 ≤ (sizeFourShape (sizeFourCode j).1).degrees.getD k.1 0
        by decide) i,
      fun _ => (show ∀ j : Fin 12, ((sizeFourCode j).2 0).1 = 0 by decide) i⟩⟩

private theorem sizeFourShape_complete (t : PlaneTree) (ht : t.size = 4) :
    ∃ j, t = sizeFourShape j := by
  have htwo (t : PlaneTree) (h : t.size = 2) : t = PlaneTree.node [PlaneTree.leaf] := by
    cases t with
    | node ts =>
      cases ts with
      | nil => simp at h
      | cons s ts =>
        cases ts with
        | nil =>
          have hs : s.size = 1 := by simp at h; omega
          rw [planeTree_eq_leaf_of_size_one hs]
        | cons r rs =>
          have hs := PlaneTree.size_pos s
          have hr := PlaneTree.size_pos r
          simp only [PlaneTree.size_node, List.map_cons, List.sum_cons] at h
          omega
  cases t with
  | node ts =>
    cases ts with
    | nil => simp at ht
    | cons s ts =>
      cases ts with
      | nil =>
        have hs : s.size = 3 := by simp at ht; omega
        let D : DecoratedPlaneTree 3 := ⟨⟨s, hs⟩, ⟨fun _ => 0, by simp⟩⟩
        rcases decoratedPlaneTree_three_cases D with h | h | h
        · exact ⟨0, congrArg (fun D : DecoratedPlaneTree 3 => PlaneTree.node [D.1.1]) h⟩
        · exact ⟨0, congrArg (fun D : DecoratedPlaneTree 3 => PlaneTree.node [D.1.1]) h⟩
        · exact ⟨1, congrArg (fun D : DecoratedPlaneTree 3 => PlaneTree.node [D.1.1]) h⟩
      | cons r ts =>
        have hs := PlaneTree.size_pos s
        have hr := PlaneTree.size_pos r
        cases ts with
        | nil =>
          simp only [PlaneTree.size_node, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero] at ht
          by_cases h : s.size = 1
          · refine ⟨3, ?_⟩
            rw [planeTree_eq_leaf_of_size_one h, htwo r (by omega)]
            rfl
          · refine ⟨2, ?_⟩
            rw [htwo s (by omega), planeTree_eq_leaf_of_size_one (show r.size = 1 by omega)]
            rfl
        | cons q ts =>
          have hq := PlaneTree.size_pos q
          cases ts with
          | nil =>
            simp only [PlaneTree.size_node, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil, add_zero] at ht
            refine ⟨4, ?_⟩
            rw [planeTree_eq_leaf_of_size_one (show s.size = 1 by omega),
              planeTree_eq_leaf_of_size_one (show r.size = 1 by omega),
              planeTree_eq_leaf_of_size_one (show q.size = 1 by omega)]
            rfl
          | cons u us =>
            have hu := PlaneTree.size_pos u
            simp only [PlaneTree.size_node, List.map_cons, List.sum_cons] at ht
            omega

private theorem sizeFourFixture_bijective : Function.Bijective sizeFourFixture := by
  constructor
  · intro i j h
    let key (k : Fin 12) := ((sizeFourShape (sizeFourCode k).1).degrees, (sizeFourCode k).2)
    have hk : Function.Injective key := by
      unfold Function.Injective key
      decide
    apply hk
    apply Prod.ext
    · exact congrArg (fun D : DecoratedPlaneTree 4 => D.1.1.degrees) h
    · funext k
      exact Fin.ext (congrArg (fun D : DecoratedPlaneTree 4 => D.2.1 k) h)
  · rintro ⟨⟨t, ht⟩, l⟩
    obtain ⟨j, rfl⟩ := sizeFourShape_complete t ht
    have hb : ∀ j : Fin 5, ∀ i : Fin 4, i = 0 ∨ (sizeFourShape j).degrees.getD i.1 0 < 3 := by
      decide
    let f (i : Fin 4) : Fin 3 := ⟨l.1 i, by
      rcases hb j i with rfl | h
      · calc
          l.1 0 = 0 := l.2.2 (by decide)
          _ < 3 := by decide
      · exact (l.2.1 i).trans_lt h⟩
    have hc (j : Fin 5) : ∀ f : Fin 4 → Fin 3,
        (∀ i : Fin 4, (f i).1 ≤ (sizeFourShape j).degrees.getD i.1 0) →
        f 0 = 0 → ∃ k, sizeFourCode k = (j, f) := by
      fin_cases j <;> decide
    obtain ⟨k, hk⟩ := hc j f l.2.1 (Fin.ext (l.2.2 (by decide)))
    refine ⟨k, ?_⟩
    have hj : (sizeFourCode k).1 = j := congrArg Prod.fst hk
    have hf : (sizeFourCode k).2 = f := congrArg Prod.snd hk
    have hs : (sizeFourFixture k).1 = ⟨sizeFourShape j, ht⟩ :=
      Subtype.ext (congrArg sizeFourShape hj)
    have eq_of_data {s t : {t : PlaneTree // t.size = 4}} (he : s = t)
        (l : LeftCornerLabels s.1 4) (k : LeftCornerLabels t.1 4)
        (hl : ∀ i, l.1 i = k.1 i) :
        (⟨s, l⟩ : DecoratedPlaneTree 4) = ⟨t, k⟩ := by
      subst t
      exact congrArg (Sigma.mk s) (Subtype.ext (funext hl))
    exact eq_of_data hs (sizeFourFixture k).2 l
      (fun i => congrArg (fun g : Fin 4 → Fin 3 => (g i).1) hf)

/-- The size-four nonuniform main-law consumer has partition `36` and root-star mass `1/36`. -/
private theorem acceptance_nonuniform_sizeFour :
    partitionFunction acceptanceWeights 4 (by omega) = 36 ∧
      ((simplyGeneratedNoncrossingTreePMF acceptanceWeights 4 (by omega)
          acceptance_partition_pos).map fun θ =>
        (shape (by omega) θ).toLocallyFinite).toMeasure =
          rootModifiedCondSize acceptanceRootTilt.toMeasure acceptanceOrdinaryTilt.toMeasure 4 ∧
      rootModifiedCondSize acceptanceRootTilt.toMeasure acceptanceOrdinaryTilt.toMeasure 4
        {(PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf, PlaneTree.leaf]).toLocallyFinite} =
          1 / 36 ∧
      ((simplyGeneratedNoncrossingTreePMF acceptanceWeights 4 (by omega)
          acceptance_partition_pos).map fun θ =>
        (shape (by omega) θ).toLocallyFinite).toMeasure
        {(PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf, PlaneTree.leaf]).toLocallyFinite} =
          1 / 36 := by
  classical
  let p : 0 < 4 := by decide
  let e := (Equiv.ofBijective _ sizeFourFixture_bijective).trans
    (decoratedPlaneTreeEquivNoncrossingTree p)
  have he (i : Fin 12) : shape p (e i) = sizeFourShape (sizeFourCode i).1 :=
    shape_leftCornerInverse p (sizeFourFixture i)
  have hZ : partitionFunction acceptanceWeights 4 p = 36 := by
    rw [partitionFunction, ← Equiv.sum_comp e]
    simp only [noncrossingTreeWeight, he, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    norm_num [planeShapeWeight, sizeFourShape, sizeFourCode, acceptanceWeights, PlaneTree.leaf,
      PlaneTree.rootDegree_node, PlaneTree.degrees_node]
  have hmap := map_shape_eq_rootModifiedCondSize acceptanceRootTilt.toMeasure
    acceptanceOrdinaryTilt.toMeasure acceptanceWeights (1 / 8) 1 (1 / 4) (by norm_num)
    (by norm_num)
    (fun k hk => by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      change acceptanceRootTiltWeight k = _
      simp [acceptanceRootTiltWeight, hk])
    (fun k => by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      change acceptanceOrdinaryTiltWeight k = _
      simp [acceptanceOrdinaryTiltWeight])
    (by decide : 2 ≤ 4) acceptance_partition_pos
  let star := PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf, PlaneTree.leaf]
  have hstar : ((simplyGeneratedNoncrossingTreePMF acceptanceWeights 4 p
      acceptance_partition_pos).map fun θ => (shape p θ).toLocallyFinite).toMeasure
      {star.toLocallyFinite} = 1 / 36 := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.map_apply,
      tsum_fintype, ← Equiv.sum_comp e]
    rw [Finset.sum_eq_single (11 : Fin 12)]
    · have h11 : shape p (e 11) = star := he 11
      rw [h11, ite_eq_left rfl]
      unfold simplyGeneratedNoncrossingTreePMF BGW.Probability.weightedFinitePMFNNReal
      rw [BGW.Probability.weightedFinitePMF_apply, ← ENNReal.ofNNReal_finsetSum]
      change (noncrossingTreeWeight acceptanceWeights p (e 11) : ℝ≥0∞) /
        (partitionFunction acceptanceWeights 4 p : ℝ≥0∞) = _
      rw [hZ, noncrossingTreeWeight, he]
      norm_num [planeShapeWeight, sizeFourShape, sizeFourCode, acceptanceWeights, PlaneTree.leaf,
        PlaneTree.rootDegree_node, PlaneTree.degrees_node]
    · intro i _ hi
      rw [he, ite_eq_right]
      intro h
      have hdeg := congrArg PlaneTree.rootDegree (PlaneTree.toLocallyFinite_injective h)
      fin_cases i <;> simp [star, sizeFourShape, sizeFourCode] at hdeg hi
    · simp
  exact ⟨hZ, hmap, hmap ▸ hstar, hstar⟩

/-- The singleton Dirac-law consumer also computes the one-vertex atom. -/
private theorem acceptance_singleton_dirac_consumer :
    (((uniformNoncrossingTreePMF 1 Nat.zero_lt_one).map fun θ =>
        (shape Nat.zero_lt_one θ).toLocallyFinite).toMeasure =
          Measure.dirac PlaneTree.leaf.toLocallyFinite) ∧
      ((uniformNoncrossingTreePMF 1 Nat.zero_lt_one).map fun θ =>
        (shape Nat.zero_lt_one θ).toLocallyFinite).toMeasure
          {PlaneTree.leaf.toLocallyFinite} = 1 := by
  refine ⟨map_uniformNoncrossingTreePMF_shape_one, ?_⟩
  rw [map_uniformNoncrossingTreePMF_shape_one]
  simp

end

end BGW.Combinatorics.NonCrossingTree
