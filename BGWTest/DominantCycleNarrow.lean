/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Looptrees.DominantCycle

/-!
# Dominant-cycle examples

Explicit plane trees exhibit cycle distances, detached components and sharp attachment bounds.
Circle grids and scaled circles give examples of the Gromov–Hausdorff comparisons.
-/

@[expose] public section

open BGW BGW.PlaneTree BGW.Looptrees
open BGW.MetricMeasure (ScaledMetric)

namespace BGWTest

private def two := PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf]
private def rootTwo : two.Vertex := ⟨[], PlaneTree.isVertex_nil _⟩
private def chain :=
  PlaneTree.node [PlaneTree.node [PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf]]]
private def rootChain : chain.Vertex := ⟨[], PlaneTree.isVertex_nil _⟩
private def middleChain : chain.Vertex :=
  ⟨[0], by norm_num [chain, PlaneTree.IsVertex, PlaneTree.fringe?]⟩
private def wChain : chain.Vertex :=
  ⟨[0, 0], by norm_num [chain, PlaneTree.IsVertex, PlaneTree.fringe?]⟩
private def rootLeaf : PlaneTree.leaf.Vertex := ⟨[], PlaneTree.isVertex_nil _⟩

example : childCount two rootTwo.1 = 2 := rfl
example : childCount chain wChain.1 = 2 := rfl
example : (vertexCyclePoint two rootTwo 0).val.1 = [] :=
  (vertexCyclePoint_val_coe two rootTwo 0).trans rfl
example : (vertexCyclePoint two rootTwo 1).val.1 = [0] :=
  (vertexCyclePoint_val_coe two rootTwo 1).trans rfl
example : (vertexCyclePoint two rootTwo 2).val.1 = [1] :=
  (vertexCyclePoint_val_coe two rootTwo 2).trans rfl
example : (vertexCyclePoint chain wChain 0).val.1 = [0, 0] :=
  (vertexCyclePoint_val_coe chain wChain 0).trans rfl
example : (vertexCyclePoint chain wChain 1).val.1 = [0, 0, 0] :=
  (vertexCyclePoint_val_coe chain wChain 1).trans rfl
example : (vertexCyclePoint chain wChain 2).val.1 = [0, 0, 1] :=
  (vertexCyclePoint_val_coe chain wChain 2).trans rfl

example : dist (vertexCyclePoint two rootTwo 1) (vertexCyclePoint two rootTwo 2) = 1 := by
  rw [dist_vertexCyclePoint]
  change ((1 : ℕ) : ℝ) = 1
  norm_num
example : dist (vertexCyclePoint two rootTwo 0) (vertexCyclePoint two rootTwo 2) = 1 := by
  rw [dist_vertexCyclePoint]
  change ((1 : ℕ) : ℝ) = 1
  norm_num

private def childTwo (r : Fin 2) : ({rootTwo}ᶜ : Set two.Vertex) :=
  ⟨(vertexCyclePoint two rootTwo ⟨r.val + 1, by change r.val + 1 < 3; omega⟩).val, by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro h
    have ha := congrArg (fun v : two.Vertex => v.1) h
    rw [vertexCyclePoint_val_coe] at ha
    simp [cycleVertex, rootTwo] at ha⟩

example : ¬ ((PlaneTree.vertexGraph two).induce ({rootTwo}ᶜ : Set two.Vertex)).Reachable
    (childTwo 0) (childTwo 1) := by
  rw [vertexGraph_induce_compl_reachable_iff]
  change 1 ≠ 2
  decide

private theorem childSizeTwo : childComponentSize two rootTwo 0 = 1 := by
  rw [childComponentSize_of_fringe rootTwo (s := PlaneTree.leaf) (by rfl)]
  rfl

example : Nat.card {v : two.Vertex // v ≠ rootTwo ∧ cyclePosition rootTwo.1 v.1 = 1} = 1 := by
  rw [← childComponentSize_eq_natCard two rootTwo (i := 0) (by decide)]
  exact childSizeTwo

example : outsideComponentSize two rootTwo = 0 := outsideComponentSize_root two
example : outsideComponentSize chain wChain = 2 := by
  norm_num [outsideComponentSize, chain, wChain, PlaneTree.cut, PlaneTree.graft]
example : childComponentSize chain wChain 0 = 1 := by
  rw [childComponentSize_of_fringe wChain (s := PlaneTree.leaf) (by rfl)]
  rfl
private theorem largestTwo : largestDetachedSize two rootTwo = 1 := by
  apply le_antisymm
  · apply (largestDetachedSize_le_iff two rootTwo 1).mpr
    constructor
    · norm_num [outsideComponentSize, two, rootTwo, PlaneTree.cut, PlaneTree.graft]
    · intro i hi
      change i < 2 at hi
      interval_cases i <;> rfl
  · have h := childComponentSize_le_largestDetachedSize two rootTwo (i := 0)
      (by change 0 < 2; omega)
    exact h

private theorem largestChain : largestDetachedSize chain wChain = 2 := by
  apply le_antisymm
  · apply (largestDetachedSize_le_iff chain wChain 2).mpr
    constructor
    · norm_num [outsideComponentSize, chain, wChain, PlaneTree.cut, PlaneTree.graft]
    · intro i hi
      change i < 2 at hi
      interval_cases i <;> norm_num [childComponentSize, chain, wChain, PlaneTree.fringe?]
  · have h := outsideComponentSize_le_largestDetachedSize chain wChain
    norm_num [outsideComponentSize, chain, wChain, PlaneTree.cut, PlaneTree.graft] at h
    exact h

example : outsideComponentSize chain wChain + 1 +
    ∑ i ∈ Finset.range (childCount chain wChain.1), childComponentSize chain wChain i = 5 := by
  exact outsideComponentSize_add_one_add_sum_childComponentSize chain wChain

example : outsideComponentSize two rootTwo + 1 +
    ∑ i ∈ Finset.range (childCount two rootTwo.1), childComponentSize two rootTwo i = 3 :=
  outsideComponentSize_add_one_add_sum_childComponentSize two rootTwo

private theorem rootChainAttachment :
    cycleAttachment chain wChain ⟨rootChain⟩ = vertexCyclePoint chain wChain 0 := rfl

private theorem rootChainAttachmentBound :
    dist (⟨rootChain⟩ : LoopPrimePoint chain) (cycleAttachment chain wChain ⟨rootChain⟩) ≤ 2 := by
  simpa only [largestChain, Nat.cast_ofNat] using
    dist_cycleAttachment_le chain wChain ⟨rootChain⟩

example : dist (⟨rootChain⟩ : LoopPrimePoint chain) (cycleAttachment chain wChain ⟨rootChain⟩) =
    2 := by
  refine le_antisymm rootChainAttachmentBound ?_
  rw [rootChainAttachment, vertexCyclePoint_zero, dist_loopPrime_eq, dist_loopPrime_eq_sum]
  classical
  let contribution (v : chain.Vertex) :=
    cycleDist (childCount chain v.1 + 1) (cyclePosition v.1 rootChain.1)
      (cyclePosition v.1 wChain.1)
  have hne : rootChain ≠ middleChain := by
    intro h
    cases congrArg (fun v : chain.Vertex => v.1) h
  have hpair : (∑ v ∈ ({rootChain, middleChain} : Finset chain.Vertex), contribution v) = 2 := by
    exact (Finset.sum_pair hne).trans rfl
  have hsum : 2 ≤ ∑ v : chain.Vertex, contribution v := by
    rw [← hpair]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  exact_mod_cast hsum

example : outsideComponentSize PlaneTree.leaf rootLeaf = 0 :=
  outsideComponentSize_root PlaneTree.leaf

private theorem largestLeaf : largestDetachedSize PlaneTree.leaf rootLeaf = 0 := by
  norm_num [largestDetachedSize, outsideComponentSize, childComponentSize, childCount,
    PlaneTree.cut, PlaneTree.graft, rootLeaf]

example (x : LoopPrimePoint PlaneTree.leaf) : cycleAttachment PlaneTree.leaf rootLeaf x = x := by
  rcases x with ⟨⟨u, hu⟩⟩
  cases u with
  | nil => rfl
  | cons a u =>
    obtain ⟨s, hs⟩ := hu
    simp [PlaneTree.fringe?] at hs

example (c : Set.Ioi (0 : ℝ)) : letI : Fact (0 < ((1 : ℕ) : ℝ)) := ⟨by norm_num⟩
    GromovHausdorff.ghDist (ScaledMetric c (LoopPrimePoint PlaneTree.leaf))
      (ScaledMetric c (AddCircle ((1 : ℕ) : ℝ))) ≤ (c : ℝ) / 2 := by
  have hL : Fact (0 < ((childCount PlaneTree.leaf rootLeaf.1 + 1 : ℕ) : ℝ)) :=
    ⟨by positivity⟩
  have h := @ghDist_scaled_loopPrime_addCircle_le PlaneTree.leaf rootLeaf c hL
  rw [largestLeaf, Nat.cast_zero, zero_add] at h
  calc
    _ ≤ (c : ℝ) * (1 / 2) := h
    _ = (c : ℝ) / 2 := by ring

example (c : Set.Ioi (0 : ℝ)) : letI : Fact (0 < ((1 : ℕ) : ℝ)) := ⟨by norm_num⟩
    GromovHausdorff.ghDist (ScaledMetric c (LoopPoint PlaneTree.leaf))
      (ScaledMetric c (AddCircle ((1 : ℕ) : ℝ))) ≤ 3 * (c : ℝ) / 2 := by
  have hL : Fact (0 < ((childCount PlaneTree.leaf rootLeaf.1 + 1 : ℕ) : ℝ)) :=
    ⟨by positivity⟩
  have h := @ghDist_scaled_loop_addCircle_le PlaneTree.leaf rootLeaf c hL
  rw [largestLeaf, Nat.cast_zero, zero_add] at h
  calc
    _ ≤ (c : ℝ) * (3 / 2) := h
    _ = 3 * (c : ℝ) / 2 := by ring

example (c : Set.Ioi (0 : ℝ)) : letI : Fact (0 < ((3 : ℕ) : ℝ)) := ⟨by norm_num⟩
    GromovHausdorff.ghDist (ScaledMetric c (LoopPrimePoint two))
      (ScaledMetric c (AddCircle ((3 : ℕ) : ℝ))) ≤ 3 * (c : ℝ) / 2 := by
  have hL : Fact (0 < ((childCount two rootTwo.1 + 1 : ℕ) : ℝ)) := ⟨by positivity⟩
  have h := @ghDist_scaled_loopPrime_addCircle_le two rootTwo c hL
  rw [largestTwo, Nat.cast_one] at h
  calc
    _ ≤ (c : ℝ) * (1 + 1 / 2) := h
    _ = 3 * (c : ℝ) / 2 := by ring

example (c : Set.Ioi (0 : ℝ)) : letI : Fact (0 < ((3 : ℕ) : ℝ)) := ⟨by norm_num⟩
    GromovHausdorff.ghDist (ScaledMetric c (LoopPrimePoint chain))
      (ScaledMetric c (AddCircle ((3 : ℕ) : ℝ))) ≤ (c : ℝ) * (2 + 1 / 2) := by
  have hL : Fact (0 < ((childCount chain wChain.1 + 1 : ℕ) : ℝ)) := ⟨by positivity⟩
  have h := @ghDist_scaled_loopPrime_addCircle_le chain wChain c hL
  rw [largestChain, Nat.cast_ofNat] at h
  exact h

example : dist ((5 / 4 : ℝ) : AddCircle (3 : ℝ))
    (((1 : ℕ) : ℝ) : AddCircle (3 : ℝ)) = 1 / 4 := by
  calc
    _ = ‖((5 / 4 - 1 : ℝ) : AddCircle (3 : ℝ))‖ := by
      rw [dist_eq_norm, ← AddCircle.coe_sub]
      norm_num
    _ = |(5 / 4 - 1 : ℝ)| :=
      (AddCircle.norm_coe_eq_abs_iff 3 (by norm_num)).mpr (by norm_num)
    _ = 1 / 4 := by norm_num

example : dist ((1 / 2 : ℝ) : AddCircle (1 : ℝ))
    (((0 : ℕ) : ℝ) : AddCircle (1 : ℝ)) = 1 / 2 := by
  calc
    _ = ‖((1 / 2 - 0 : ℝ) : AddCircle (1 : ℝ))‖ := by
      rw [dist_eq_norm, ← AddCircle.coe_sub]
      norm_num
    _ = |(1 / 2 - 0 : ℝ)| :=
      (AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr (by norm_num)
    _ = 1 / 2 := by norm_num

example (x : AddCircle (3 : ℝ)) : ∃ j : Fin 3,
    dist x (((j : ℕ) : ℝ) : AddCircle (3 : ℝ)) ≤ 1 / 2 := exists_cycle_grid_dist_le (by norm_num) x

example : dist (((0 : ℕ) : ℝ) : AddCircle (3 : ℝ))
    (((2 : ℕ) : ℝ) : AddCircle (3 : ℝ)) = 1 := by
  have h := dist_addCircle_natCast_eq_cycleDist (0 : Fin 3) 2
  change dist (((0 : ℕ) : ℝ) : AddCircle (3 : ℝ))
    (((2 : ℕ) : ℝ) : AddCircle (3 : ℝ)) = ((1 : ℕ) : ℝ) at h
  simpa only [Nat.cast_one] using h

example (x : AddCircle ((1 : ℕ) : ℝ)) : ∃ j : Fin 1,
    dist x (((j : ℕ) : ℝ) : AddCircle ((1 : ℕ) : ℝ)) ≤ 1 / 2 :=
  exists_cycle_grid_dist_le (m := 1) Nat.one_pos x

example (c : Set.Ioi (0 : ℝ)) (x : ℝ) :
    scaledAddCircleUnitEquiv c (by norm_num : (0 : ℝ) < 3)
        (ScaledMetric.toScaled c (x : AddCircle (3 : ℝ))) =
      ScaledMetric.toScaled _ ((x * 3⁻¹ : ℝ) : AddCircle (1 : ℝ)) := by simp

example :
    let c : Set.Ioi (0 : ℝ) := ⟨2, by norm_num⟩
    let s : Set.Ioi (0 : ℝ) := ⟨6, by norm_num⟩
    dist (ScaledMetric.toScaled c ((3 / 2 : ℝ) : AddCircle (3 : ℝ)))
        (ScaledMetric.toScaled c ((0 : ℝ) : AddCircle (3 : ℝ))) =
      dist (ScaledMetric.toScaled s ((1 / 2 : ℝ) : AddCircle (1 : ℝ)))
        (ScaledMetric.toScaled s ((0 : ℝ) : AddCircle (1 : ℝ))) ∧
      dist (ScaledMetric.toScaled s ((1 / 2 : ℝ) : AddCircle (1 : ℝ)))
        (ScaledMetric.toScaled s ((0 : ℝ) : AddCircle (1 : ℝ))) = 3 := by
  let c : Set.Ioi (0 : ℝ) := ⟨2, by norm_num⟩
  let s : Set.Ioi (0 : ℝ) := ⟨6, by norm_num⟩
  have hL : (0 : ℝ) < 3 := by norm_num
  have hs : (⟨(c : ℝ) * 3, mul_pos c.2 hL⟩ : Set.Ioi (0 : ℝ)) = s := by
    apply Subtype.ext
    norm_num [c, s]
  constructor
  · have h := IsometryEquiv.dist_eq (scaledAddCircleUnitEquiv c hL)
      (ScaledMetric.toScaled c ((3 / 2 : ℝ) : AddCircle (3 : ℝ)))
      (ScaledMetric.toScaled c ((0 : ℝ) : AddCircle (3 : ℝ)))
    simp only [scaledAddCircleUnitEquiv_apply_coe, zero_mul] at h
    rw [hs, show (3 / 2 : ℝ) * 3⁻¹ = 1 / 2 by norm_num] at h
    exact h.symm
  · rw [ScaledMetric.dist_toScaled, dist_eq_norm, ← AddCircle.coe_sub, sub_zero,
      (AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr (by norm_num)]
    norm_num [s]

example (τ : PlaneTree) (n : ℕ) (hn : 0 < n) :
    let w : τ.Vertex := ⟨τ.maxDegreeVertex, τ.maxDegreeVertex_isVertex⟩
    let c : Set.Ioi (0 : ℝ) := ⟨(n : ℝ)⁻¹, inv_pos.mpr (by exact_mod_cast hn)⟩
    let s : Set.Ioi (0 : ℝ) :=
      ⟨((τ.maxDegree : ℝ) + 1) / n, div_pos (Nat.cast_add_one_pos _) (by exact_mod_cast hn)⟩
    GromovHausdorff.ghDist (ScaledMetric c (LoopPrimePoint τ))
      (ScaledMetric s (AddCircle (1 : ℝ))) ≤ ((largestDetachedSize τ w : ℝ) + 1 / 2) / n := by
  let w : τ.Vertex := ⟨τ.maxDegreeVertex, τ.maxDegreeVertex_isVertex⟩
  let c : Set.Ioi (0 : ℝ) := ⟨(n : ℝ)⁻¹, inv_pos.mpr (by exact_mod_cast hn)⟩
  let s : Set.Ioi (0 : ℝ) :=
    ⟨((τ.maxDegree : ℝ) + 1) / n, div_pos (Nat.cast_add_one_pos _) (by exact_mod_cast hn)⟩
  have h := ghDist_scaled_loopPrime_unitCircle_le τ w c
  have hk : childCount τ w.1 = τ.maxDegree := by
    rw [childCount_eq_degreeAt]
    exact τ.degreeAt_maxDegreeVertex
  rw [hk] at h
  have hs : (⟨(c : ℝ) * ((τ.maxDegree : ℝ) + 1),
      mul_pos c.2 (Nat.cast_add_one_pos _)⟩ : Set.Ioi (0 : ℝ)) = s := by
    apply Subtype.ext
    change (n : ℝ)⁻¹ * ((τ.maxDegree : ℝ) + 1) = ((τ.maxDegree : ℝ) + 1) / n
    rw [div_eq_mul_inv, mul_comm]
  rw [hs] at h
  calc
    _ ≤ (c : ℝ) * ((largestDetachedSize τ w : ℝ) + 1 / 2) := h
    _ = ((largestDetachedSize τ w : ℝ) + 1 / 2) / n := by
      change (n : ℝ)⁻¹ * _ = _
      exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm

example (τ : PlaneTree) :
    childComponentSize τ ⟨τ.maxDegreeVertex, τ.maxDegreeVertex_isVertex⟩ 0 =
      ((τ.attachedChild 1).map PlaneTree.size).getD 0 :=
  childComponentSize_maxDegreeVertex τ 0

end BGWTest
