/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.MarkedConditioning.Law

/-!
# Narrow consumer for marked degree-set conditioning

Concrete leaf, binary, even-degree and uniform-offspring examples exercise exact event
specialization, constructive support, positive and null conditioning, and conditional bridge
transport.
-/

@[expose] public section

namespace BGW.LocallyFinite

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

attribute [local instance] Classical.propDecidable

private noncomputable def uniform012Law : Measure ℕ :=
  (1 / 3 : ℝ≥0∞) • Measure.dirac 0 + (1 / 3 : ℝ≥0∞) • Measure.dirac 1 +
    (1 / 3 : ℝ≥0∞) • Measure.dirac 2

private instance : IsProbabilityMeasure uniform012Law := by
  constructor
  norm_num [uniform012Law]
  simpa only [one_div] using (ENNReal.inv_three_add_inv_three)

/-- With uniform offspring on `{0, 1, 2}`, even-degree marks, `n = 3`, `m = 1` and
`P = fun _ => True`, both conditioned masses are one. -/
example :
    (bienaymeLaw uniform012Law)[|markedSizeEvent {k : ℕ | Even k} 3 1]
        (PlaneTree.toLocallyFinite ''
          {t : PlaneTree | (fun _ : List ℤ => True) t.increments}) = 1 ∧
      (Measure.pi (fun _ : Fin 3 => uniform012Law))[|
          PlaneForest.markedForestBridges {k : ℕ | Even k} 1 3 1]
        {ω | (fun _ : List ℤ => True) (stepWord ω)} = 1 := by
  let t : PlaneTree := PlaneTree.node [PlaneTree.node [PlaneTree.leaf]]
  have ht_size : t.size = 3 := by norm_num [t]
  have ht_count : PlaneTree.treeACount {k : ℕ | Even k} t = 1 := by
    norm_num [t, PlaneTree.treeACount, PlaneTree.leaf]
  have ht_weight : PlaneTree.weight (fun d => uniform012Law {d}) t ≠ 0 := by
    norm_num [t, PlaneTree.weight, PlaneTree.leaf, uniform012Law]
  have htree : bienaymeLaw uniform012Law
      (markedSizeEvent {k : ℕ | Even k} 3 1) ≠ 0 :=
    (bienaymeLaw_markedSizeEvent_ne_zero_iff uniform012Law
      {k : ℕ | Even k} 3 1).mpr ⟨t, ht_size, ht_count, ht_weight⟩
  have hbridge : (Measure.pi (fun _ : Fin 3 => uniform012Law))
      (PlaneForest.markedForestBridges {k : ℕ | Even k} 1 3 1) ≠ 0 := by
    rw [← natCast_mul_bienaymeLaw_markedSizeEvent]
    exact mul_ne_zero (by norm_num) htree
  have htransport := cond_markedSizeEvent_bridge_of_rotation_invariant
    uniform012Law {k : ℕ | Even k} 3 1 (fun _ : List ℤ => True)
    (fun _ _ => Iff.rfl)
  have hself : (Measure.pi (fun _ : Fin 3 => uniform012Law))[|
      PlaneForest.markedForestBridges {k : ℕ | Even k} 1 3 1] Set.univ = 1 := by
    let _ : IsProbabilityMeasure ((Measure.pi (fun _ : Fin 3 => uniform012Law))[|
        PlaneForest.markedForestBridges {k : ℕ | Even k} 1 3 1]) :=
      cond_isProbabilityMeasure hbridge
    exact measure_univ
  constructor
  · rw [htransport]
    simpa using hself
  · simpa using hself

/-- The sum-minus-one event is rotation invariant and transports to the conditioned bridge. -/
example (μ : Measure ℕ) [IsProbabilityMeasure μ] (A : Set ℕ) (n m : ℕ) :
    (bienaymeLaw μ)[|markedSizeEvent A n m]
        (PlaneTree.toLocallyFinite '' {t : PlaneTree | t.increments.sum = -1}) =
      (Measure.pi (fun _ : Fin n => μ))[|PlaneForest.markedForestBridges A 1 n m]
        {ω | (stepWord ω).sum = -1} := by
  apply cond_markedSizeEvent_bridge_of_rotation_invariant μ A n m
    (fun w : List ℤ => w.sum = -1)
  intro x i
  rw [(List.rotate_perm x i).sum_eq]

/-- Leaf marks recover the existing exact event prescribing the number of degree-zero vertices. -/
theorem markedSizeEvent_singleton_zero (n m : ℕ) :
    markedSizeEvent {0} n m =
      degreeSizeEvent n 1 (fun _ => 0) (fun _ => m) := by
  ext T
  constructor
  · rintro ⟨t, rfl, ht⟩
    rw [toLocallyFinite_mem_degreeSizeEvent_iff]
    refine ⟨ht.1, ?_⟩
    intro j
    fin_cases j
    simpa only [PlaneTree.treeACount_singleton] using ht.2
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t, rfl, ht.1, ?_⟩
    have h0 := ht.2 0
    simpa only [PlaneTree.treeACount_singleton] using h0

private noncomputable def criticalBinaryLaw : Measure ℕ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2

private instance : IsProbabilityMeasure criticalBinaryLaw := by
  constructor
  norm_num [criticalBinaryLaw]
  simpa only [one_div] using (ENNReal.add_halves (1 : ℝ≥0∞))

private theorem criticalBinaryLaw_leaf_support :
    bienaymeLaw criticalBinaryLaw (markedSizeEvent {0} 3 2) ≠ 0 := by
  let t : PlaneTree := PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf]
  apply (bienaymeLaw_markedSizeEvent_ne_zero_iff criticalBinaryLaw {0} 3 2).mpr
  refine ⟨t, by norm_num [t], by norm_num [t, PlaneTree.treeACount, PlaneTree.leaf], ?_⟩
  norm_num [t, PlaneTree.weight, PlaneTree.leaf, criticalBinaryLaw]

/-- The critical binary law gives mass `1/8` to the binary tree of size three with two leaves, so
its leaf-joint conditional law is a probability measure. -/
private theorem isProbabilityMeasure_cond_markedSizeEvent_leaf_binary :
    IsProbabilityMeasure
      ((bienaymeLaw criticalBinaryLaw)[|markedSizeEvent {0} 3 2]) := by
  exact isProbabilityMeasure_cond_markedSizeEvent criticalBinaryLaw {0} 3 2
    criticalBinaryLaw_leaf_support

/-- Explicit support for the positive leaf event is witnessed by
`PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf]`. -/
private theorem bienaymeLaw_markedSizeEvent_leaf_binary_ne_zero :
    bienaymeLaw criticalBinaryLaw (markedSizeEvent {0} 3 2) ≠ 0 := by
  exact criticalBinaryLaw_leaf_support

/-- The same binary tree has three even-degree vertices and critical-binary weight `1/8`, so the
positive infinite-set event also yields a conditional probability law. -/
private theorem isProbabilityMeasure_cond_markedSizeEvent_even_binary :
    IsProbabilityMeasure
      ((bienaymeLaw criticalBinaryLaw)[|markedSizeEvent {k : ℕ | Even k} 3 3]) := by
  apply isProbabilityMeasure_cond_markedSizeEvent
  let t : PlaneTree := PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf]
  apply (bienaymeLaw_markedSizeEvent_ne_zero_iff criticalBinaryLaw
    {k : ℕ | Even k} 3 3).mpr
  refine ⟨t, by norm_num [t], by norm_num [t, PlaneTree.treeACount, PlaneTree.leaf], ?_⟩
  norm_num [t, PlaneTree.weight, PlaneTree.leaf, criticalBinaryLaw]

/-- The even degrees form an infinite non-leaf marking set. -/
theorem infinite_evenDegree_marks : Set.Infinite {k : ℕ | Even k} := by
  refine (Set.infinite_range_of_injective
    (f := fun k : ℕ => 2 * k) (by intro a b h; change 2 * a = 2 * b at h; omega)).mono ?_
  rintro k ⟨n, rfl⟩
  change Even (2 * n)
  exact ⟨n, by omega⟩

private theorem eq_leaf_of_size_one {t : PlaneTree} (ht : t.size = 1) :
    t = PlaneTree.leaf := by
  cases t with
  | node ts =>
      cases ts with
      | nil => rfl
      | cons u us =>
          have hu := u.size_pos
          simp at ht
          omega

/-- Under the binary Dirac law the joint event is empty because the unique size-one tree is a
leaf with one even-degree vertex; conditioning on it therefore gives the zero measure. -/
theorem cond_markedSizeEvent_even_binary_null :
    (bienaymeLaw (Measure.dirac 2))[|markedSizeEvent {k : ℕ | Even k} 1 0] = 0 := by
  apply cond_markedSizeEvent_eq_zero
  by_contra h
  obtain ⟨t, ht_size, ht_count, ht_weight⟩ :=
    (bienaymeLaw_markedSizeEvent_ne_zero_iff (Measure.dirac 2)
      {k : ℕ | Even k} 1 0).mp h
  have ht : t = PlaneTree.leaf := eq_leaf_of_size_one ht_size
  subst t
  norm_num [PlaneTree.treeACount, PlaneTree.leaf] at ht_count

end BGW.LocallyFinite
