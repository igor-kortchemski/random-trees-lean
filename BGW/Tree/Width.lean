/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Tree.Height

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Width of finite plane trees

The width is the largest generation size, including the root generation. The search is bounded by
one more than the edge-based height, so generations above the height are empty.

Provenance: statements and proofs adapted from the critical-trees project (arXiv:2311.06163) at
revision `96b7595`, `CriticalTrees/Tree/BreadthFirst.lean` (the width bound; the address-supremum
characterization of `treeHeight` is new), retargeted to BGW's `PlaneTree`.
-/

@[expose] public section

namespace BGW.PlaneTree

private theorem length_le_treeHeight {t : PlaneTree} {u : List ℕ}
    (hu : u ∈ t.vertices) : u.length ≤ t.treeHeight := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hu
  have hi' : i < t.size := by
    rw [← length_vertices]
    exact (List.getElem?_eq_some_iff.mp hi).1
  let j : Fin t.size := ⟨i, hi'⟩
  have hj : t.height j = u.length := by
    simp only [height, j]
    exact congrArg List.length (List.getElem?_eq_some_iff.mp hi).2
  rw [← hj]
  exact Finset.le_sup (f := t.height) (Finset.mem_univ j)

/-- Global tree height is the supremum of the lengths of all actual vertex addresses, with the
root address `[]` contributing zero. -/
theorem treeHeight_eq_vertices_sup (t : PlaneTree) :
    t.treeHeight = t.vertices.toFinset.sup List.length := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    apply Finset.le_sup (f := List.length)
    exact List.mem_toFinset.mpr (List.getElem_mem _)
  · apply Finset.sup_le
    intro u hu
    exact length_le_treeHeight (List.mem_toFinset.mp hu)

/-- The largest generation size, including the root generation and using the existing edge-based
`treeHeight` to bound the search. -/
noncomputable def treeWidth (t : PlaneTree) : ℕ :=
  (Finset.range (t.treeHeight + 1)).sup t.generationSize

/-- Every generation, including the empty generations above the height, has size at most the tree
width. -/
theorem generationSize_le_treeWidth (t : PlaneTree) (h : ℕ) :
    t.generationSize h ≤ t.treeWidth := by
  by_cases hh : h ≤ t.treeHeight
  · apply Finset.le_sup (f := t.generationSize)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hh)
  · have hz : t.generationSize h = 0 := by
      rw [generationSize, List.countP_eq_zero]
      intro u hu hlen
      have hle := length_le_treeHeight hu
      simp only [decide_eq_true_eq] at hlen
      omega
    simp [hz]

/-- The isolated root has exactly one vertex in its unique nonempty generation. -/
@[simp] theorem treeWidth_leaf : leaf.treeWidth = 1 := by
  have hh : leaf.treeHeight = 0 := by simp [treeHeight_eq_vertices_sup]
  simp [treeWidth, hh]

/-- Every plane tree has positive width because generation zero contains its root. -/
theorem one_le_treeWidth (t : PlaneTree) : 1 ≤ t.treeWidth := by
  rw [← generationSize_zero t]
  exact generationSize_le_treeWidth t 0

end BGW.PlaneTree

open scoped BigOperators

namespace BGW.PlaneTree

private theorem card_vertices_length_eq_generationSize (t : PlaneTree) (g : ℕ) :
    (t.vertices.toFinset.filter fun v => v.length = g).card = t.generationSize g := by
  have hcard := List.toFinset_card_of_nodup ((nodup_vertices t).filter
    (fun v => decide (v.length = g)))
  have hfin : (t.vertices.filter fun v => decide (v.length = g)).toFinset =
      t.vertices.toFinset.filter (fun v => v.length = g) := by
    ext v
    simp
  rw [← hfin]
  simpa only [PlaneTree.generationSize] using
    hcard.trans List.countP_eq_length_filter.symm

private theorem size_eq_sum_generationSize (t : PlaneTree) :
    t.size = ∑ h ∈ Finset.range (t.treeHeight + 1), t.generationSize h := by
  have hmaps : (t.vertices.toFinset : Set (List ℕ)).MapsTo List.length
      (Finset.range (t.treeHeight + 1)) := by
    intro u hu
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    rw [treeHeight_eq_vertices_sup]
    exact Finset.le_sup (f := List.length) hu
  calc
    t.size = t.vertices.toFinset.card := by
      rw [List.toFinset_card_of_nodup (nodup_vertices t), length_vertices]
    _ = ∑ h ∈ Finset.range (t.treeHeight + 1),
        (t.vertices.toFinset.filter fun v => v.length = h).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    _ = _ := by
      apply Finset.sum_congr rfl
      intro h _
      exact card_vertices_length_eq_generationSize t h

/-- Every finite plane tree has at most one more vertex than the product of its height and
width. The additive one accounts for the root generation; in particular the leaf satisfies the
inequality. -/
theorem size_le_one_add_treeHeight_mul_treeWidth (t : PlaneTree) :
    t.size ≤ 1 + t.treeHeight * t.treeWidth := by
  rw [size_eq_sum_generationSize, Finset.sum_range_succ', add_comm]
  calc
    t.generationSize 0 + ∑ x ∈ Finset.range t.treeHeight, t.generationSize (x + 1) ≤
        1 + ∑ _x ∈ Finset.range t.treeHeight, t.treeWidth := by
      rw [generationSize_zero]
      exact Nat.add_le_add_left (Finset.sum_le_sum fun h _ =>
        generationSize_le_treeWidth t (h + 1)) 1
    _ = 1 + t.treeHeight * t.treeWidth := by
      simp [Finset.sum_const, Nat.nsmul_eq_mul]

end BGW.PlaneTree
