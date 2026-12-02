/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Tree.BreadthFirst.WidthComparison

/-!
# Narrow checks for width and queue comparisons

These examples evaluate small trees, test the terminal queue, and force the generation witnesses
at selected processing times by using both endpoint inequalities.
-/

@[expose] public section

namespace BGW.PlaneTree

open PlaneForest

private abbrev chain3 : PlaneTree := node [node [leaf]]
private abbrev fork2 : PlaneTree := node [leaf, leaf]
private abbrev adjacent4 : PlaneTree := node [node [leaf, leaf], leaf]

example : leaf.treeWidth = 1 := by simp
private theorem chain3_treeWidth : chain3.treeWidth = 1 := by
  simp [chain3, treeWidth, treeHeight_eq_vertices_sup, vertices_node, Finset.range_add_one,
    Finset.sup_insert, generationSize_node_succ]
private theorem fork2_treeWidth : fork2.treeWidth = 2 := by
  simp [fork2, treeWidth, treeHeight_eq_vertices_sup, vertices_node, Finset.range_add_one,
    Finset.sup_insert, generationSize_node_succ]

private theorem fork2_generation_one : fork2.generationSize 1 = 2 := by
  simp [fork2, leaf, generationSize_node_succ]

private theorem fork2_generation_two : fork2.generationSize 2 = 0 := by
  simp [fork2, leaf, generationSize_node_succ]

private theorem adjacent4_generation_one : adjacent4.generationSize 1 = 2 := by
  simp [adjacent4, leaf, generationSize_node_succ]

private theorem adjacent4_generation_two : adjacent4.generationSize 2 = 2 := by
  simp [adjacent4, leaf, generationSize_node_succ]

example : leaf.maxBreadthFirstWalk = 0 := by simp
example : chain3.maxBreadthFirstWalk = 0 := by decide
example : fork2.maxBreadthFirstWalk = 1 := by decide

example : leaf.maxBreadthFirstQueue = 1 := by decide
example : chain3.maxBreadthFirstQueue = 1 := by decide
private theorem fork2_maxQueue : fork2.maxBreadthFirstQueue = 2 := by decide

example : leaf.maxBreadthFirstQueue = 1 := by
  simp only [maxBreadthFirstQueue_leaf]

example (t : PlaneTree) : t.treeWidth ≤ t.maxBreadthFirstWalk + 1 ∧
    t.maxBreadthFirstWalk + 1 ≤ 2 * t.treeWidth :=
  treeWidth_breadthFirstWalk_comparison t

example (t : PlaneTree) : t.treeWidth ≤ t.maxBreadthFirstQueue :=
  treeWidth_le_maxBreadthFirstQueue t

example (t : PlaneTree) : t.maxBreadthFirstQueue ≤ 2 * t.treeWidth :=
  maxBreadthFirstQueue_le_two_mul_treeWidth t

example (t : PlaneTree) : t.maxBreadthFirstQueue = t.maxBreadthFirstWalk + 1 :=
  maxBreadthFirstQueue_eq_maxBreadthFirstWalk_add_one t

example : queueAfter leaf.size [leaf] = [] := by simp
example : queueAfter chain3.size [chain3] = [] := by simp
example : queueAfter fork2.size [fork2] = [] := by simp

example (t : PlaneTree) : (queueAfter t.size [t]).length ≤ 2 * t.treeWidth :=
  queueAfter_length_le_two_mul_treeWidth t t.size


private theorem fork2_queue_zero : (queueAfter 0 [fork2]).length = 1 := by decide
private theorem fork2_queue_two : (queueAfter 2 [fork2]).length = 1 := by decide
private theorem adjacent4_queue_two : (queueAfter 2 [adjacent4]).length = 3 := by decide

example : (queueAfter 0 [fork2]).length ≤ fork2.generationSize 0 + fork2.generationSize 1 ∧
    (queueAfter 0 [fork2]).length ≤ 1 + 2 := by
  obtain ⟨h, hs, hn, hq⟩ := exists_generation_pair_queueAfter_length_le fork2 0 (by decide)
  have hh : h = 0 := by
    cases h with
    | zero => rfl
    | succ h =>
      simp [fork2, PlaneForest.generationStart, PlaneForest.nextGeneration] at hs
  subst h
  norm_num [fork2, PlaneForest.generationStart, PlaneForest.nextGeneration] at hn
  exact ⟨hq, by simpa only [generationSize_zero, Nat.reduceAdd, fork2_generation_one] using hq⟩

example : 1 ≤ 2 + 0 := by
  obtain ⟨h, hs, hn, hq⟩ := exists_generation_pair_queueAfter_length_le fork2 2 (by decide)
  have hh : h = 1 := by
    cases h with
    | zero =>
      norm_num [fork2, PlaneForest.generationStart, PlaneForest.nextGeneration] at hn
    | succ k =>
      cases k with
      | zero => rfl
      | succ k =>
        simp [fork2, PlaneForest.generationStart, PlaneForest.nextGeneration] at hs
        omega
  subst h
  have hq' : (queueAfter 2 [fork2]).length ≤ 2 + 0 := by
    simpa only [generationSize_zero, Nat.reduceAdd, fork2_generation_one,
      fork2_generation_two] using hq
  simpa only [fork2_queue_two] using hq'

example : 3 ≤ 2 + 2 := by
  obtain ⟨h, hs, hn, hq⟩ := exists_generation_pair_queueAfter_length_le adjacent4 2 (by decide)
  have hh : h = 1 := by
    cases h with
    | zero =>
      norm_num [adjacent4, PlaneForest.generationStart, PlaneForest.nextGeneration] at hn
    | succ k =>
      cases k with
      | zero => rfl
      | succ k =>
        simp [adjacent4, PlaneForest.generationStart, PlaneForest.nextGeneration] at hs
        omega
  subst h
  have hq' : (queueAfter 2 [adjacent4]).length ≤ 2 + 2 := by
    simpa only [Nat.reduceAdd, adjacent4_generation_one, adjacent4_generation_two] using hq
  simpa only [adjacent4_queue_two] using hq'

example : 1 ≤ 2 * 2 := by
  simpa only [fork2_queue_zero, fork2_treeWidth] using
    queueAfter_length_le_two_mul_treeWidth fork2 0

example : 2 ≤ 2 * 2 := by
  simpa only [fork2_maxQueue, fork2_treeWidth] using
    maxBreadthFirstQueue_le_two_mul_treeWidth fork2

end BGW.PlaneTree
