/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Tree.Width
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Data.List.Indexes
public import Mathlib.Basic.Real.Basic

/-!
# Breadth-first traversal of finite plane trees

A queue is an ordered forest. One step removes its first root and appends that root's children.
The resulting degree-minus-one word is a skip-free excursion, and the queue length before
exhaustion is the corresponding walk value plus one.

Provenance: statements and proofs adapted from the critical-trees project (arXiv:2311.06163) at
revision `96b7595`, `CriticalTrees/Tree/BreadthFirst.lean`, retargeted to BGW's `PlaneTree`.
-/

@[expose] public section

namespace BGW.PlaneForest

/-- One FIFO processing step removes a nonempty queue's head and appends that tree's ordered
children; an exhausted queue remains exhausted. -/
def queueStep : PlaneForest → PlaneForest
  | [] => []
  | t :: ts => ts ++ t.children

/-- Processing an empty queue leaves it empty. -/
@[simp] theorem queueStep_nil : queueStep [] = [] := rfl

/-- Processing a queue head appends its children after the previously queued trees. -/
@[simp] theorem queueStep_cons (t : PlaneTree) (ts : PlaneForest) :
    queueStep (t :: ts) = ts ++ t.children := rfl

/-- The empty forest has zero vertices. -/
@[simp] theorem size_nil : size ([] : PlaneForest) = 0 := rfl

/-- Forest size adds the size of a newly consed component. -/
@[simp] theorem size_cons (t : PlaneTree) (ts : PlaneForest) :
    size (t :: ts) = t.size + size ts := rfl

/-- Forest size is additive under ordered concatenation. -/
@[simp] theorem size_append (ts ss : PlaneForest) : size (ts ++ ss) = size ts + size ss := by
  simp [size]

/-- A forest has zero vertices exactly when it has no components. -/
@[simp] theorem size_eq_zero_iff (ts : PlaneForest) : size ts = 0 ↔ ts = [] := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [size_cons, List.cons_ne_nil, iff_false]
    have ht := PlaneTree.size_pos t
    omega

/-- One nonempty-queue processing step consumes exactly one vertex. -/
theorem size_queueStep_add_one (t : PlaneTree) (ts : PlaneForest) :
    size (queueStep (t :: ts)) + 1 = size (t :: ts) := by
  rw [queueStep_cons, size_append, size_cons]
  have ht : t.size = 1 + size t.children := by
    calc
      t.size = (PlaneTree.node t.children).size := by rw [PlaneTree.node_children]
      _ = 1 + (t.children.map PlaneTree.size).sum := PlaneTree.size_node _
      _ = 1 + size t.children := rfl
  rw [ht]
  omega

/-- The list of rooted fringe trees at their actual FIFO processing times, in breadth-first
order. -/
def breadthFirst : PlaneForest → List PlaneTree
  | [] => []
  | t :: ts => t :: breadthFirst (queueStep (t :: ts))
termination_by ts => size ts
decreasing_by
  simp_wf
  have h := size_queueStep_add_one t ts
  simp only [queueStep_cons, size_append, size_cons] at h ⊢
  omega

/-- An empty queue produces an empty breadth-first traversal. -/
@[simp] theorem breadthFirst_nil : breadthFirst [] = [] := by
  rw [breadthFirst]

/-- A nonempty traversal processes its head before the traversal of the updated queue. -/
@[simp] theorem breadthFirst_cons (t : PlaneTree) (ts : PlaneForest) :
    breadthFirst (t :: ts) = t :: breadthFirst (ts ++ t.children) := by
  rw [breadthFirst, queueStep_cons]

/-- Every vertex of every initially queued tree is processed exactly once. -/
theorem length_breadthFirst (ts : PlaneForest) : (breadthFirst ts).length = size ts := by
  induction ts using breadthFirst.induct with
  | case1 => simp
  | case2 t ts ih =>
    rw [queueStep_cons] at ih
    rw [breadthFirst_cons, List.length_cons, ih]
    have h := size_queueStep_add_one t ts
    simp only [queueStep_cons, size_append, size_cons] at h ⊢
    omega

/-- The queue remaining after a specified number of actual FIFO processing steps. -/
def queueAfter : ℕ → PlaneForest → PlaneForest
  | 0, ts => ts
  | n + 1, ts => queueAfter n (queueStep ts)

/-- Zero processing steps leave the initial queue unchanged. -/
@[simp] theorem queueAfter_zero (ts : PlaneForest) : queueAfter 0 ts = ts := rfl

/-- A successor processing count first processes one queue head. -/
@[simp] theorem queueAfter_succ (n : ℕ) (ts : PlaneForest) :
    queueAfter (n + 1) ts = queueAfter n (queueStep ts) := rfl

/-- Processing steps leave an empty queue empty. -/
@[simp] theorem queueAfter_nil (n : ℕ) : queueAfter n [] = [] := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

/-- Queue iteration adds processing counts, with the second block acting on the first block's
output. -/
theorem queueAfter_add (m n : ℕ) (ts : PlaneForest) :
    queueAfter (m + n) ts = queueAfter n (queueAfter m ts) := by
  induction m generalizing ts with
  | zero => simp
  | succ m ih =>
    simp only [Nat.succ_add, queueAfter_succ]
    exact ih (queueStep ts)

/-- The remaining total subtree size is the initial size minus the number of processing steps. -/
theorem size_queueAfter (n : ℕ) (ts : PlaneForest) :
    size (queueAfter n ts) = size ts - n := by
  induction n generalizing ts with
  | zero => simp
  | succ n ih =>
    cases ts with
    | nil => simp
    | cons t ts =>
      rw [queueAfter_succ, ih]
      have h := size_queueStep_add_one t ts
      simp only [queueStep_cons, size_append, size_cons] at h ⊢
      omega

/-- Exactly one processing step per initial vertex exhausts the queue. -/
@[simp] theorem queueAfter_size (ts : PlaneForest) : queueAfter (size ts) ts = [] := by
  apply (size_eq_zero_iff _).mp
  rw [size_queueAfter, Nat.sub_self]

/-- Before all initial vertices have been processed, the queue is nonempty. -/
theorem queueAfter_ne_nil {ts : PlaneForest} {n : ℕ} (hn : n < size ts) :
    queueAfter n ts ≠ [] := by
  intro h
  have hs := size_queueAfter n ts
  rw [h, size_nil] at hs
  omega

/-- Outdegrees in actual breadth-first processing order. -/
def breadthFirstDegrees (ts : PlaneForest) : List ℕ :=
  (breadthFirst ts).map PlaneTree.rootDegree

/-- Integer degree-minus-one increments in actual breadth-first processing order. -/
def breadthFirstIncrements (ts : PlaneForest) : List ℤ :=
  (breadthFirstDegrees ts).map (fun (d : ℕ) => (d : ℤ) - 1)

/-- The BFS increment word has one entry per initial vertex. -/
@[simp] theorem length_breadthFirstIncrements (ts : PlaneForest) :
    (breadthFirstIncrements ts).length = size ts := by
  simp [breadthFirstIncrements, breadthFirstDegrees, length_breadthFirst]

/-- The BFS degree word has one entry per initial vertex. -/
@[simp] theorem length_breadthFirstDegrees (ts : PlaneForest) :
    (breadthFirstDegrees ts).length = size ts := by
  simp [breadthFirstDegrees, length_breadthFirst]

/-- The first processed root contributes its degree-minus-one increment before the updated queue's
increments. -/
@[simp] theorem breadthFirstIncrements_cons (t : PlaneTree) (ts : PlaneForest) :
    breadthFirstIncrements (t :: ts) =
      ((t.rootDegree : ℤ) - 1) :: breadthFirstIncrements (ts ++ t.children) := by
  simp [breadthFirstIncrements, breadthFirstDegrees]

/-- Queue length is the initial component count plus the sum of all processed BFS increments. -/
theorem queue_length_eq (ts : PlaneForest) (n : ℕ) (hn : n ≤ size ts) :
    ((queueAfter n ts).length : ℤ) =
      (ts.length : ℤ) + ((breadthFirstIncrements ts).take n).sum := by
  induction n generalizing ts with
  | zero => simp
  | succ n ih =>
    cases ts with
    | nil => simp at hn
    | cons t ts =>
      have hs := size_queueStep_add_one t ts
      have hn' : n ≤ size (ts ++ t.children) := by
        simp only [queueStep_cons, size_cons] at hs hn
        omega
      rw [queueAfter_succ, queueStep_cons, ih _ hn', breadthFirstIncrements_cons,
        List.take_succ_cons, List.sum_cons]
      simp only [List.length_cons, List.length_append, Int.natCast_add, Int.natCast_one]
      change _ = _
      have hd : t.rootDegree = t.children.length := rfl
      omega

end BGW.PlaneForest

namespace BGW.PlaneTree

/-- The singleton-tree BFS exploration walk is queue length minus one, including after
exhaustion. -/
def breadthFirstWalk (t : PlaneTree) (n : ℕ) : ℤ :=
  ((PlaneForest.queueAfter n [t]).length : ℤ) - 1

/-- The singleton-queue walk starts at zero. -/
@[simp] theorem breadthFirstWalk_zero (t : PlaneTree) : t.breadthFirstWalk 0 = 0 := by
  simp [breadthFirstWalk]

/-- After processing every vertex the singleton-queue walk equals `-1`. -/
@[simp] theorem breadthFirstWalk_size (t : PlaneTree) : t.breadthFirstWalk t.size = -1 := by
  have h : PlaneForest.size [t] = t.size := by simp only [PlaneForest.size_cons,
    PlaneForest.size_nil, Nat.add_zero]
  rw [breadthFirstWalk, ← h, PlaneForest.queueAfter_size]
  rfl

/-- Before exhaustion the actual queue is nonempty, hence its walk is nonnegative. -/
theorem breadthFirstWalk_nonneg {t : PlaneTree} {n : ℕ} (hn : n < t.size) :
    0 ≤ t.breadthFirstWalk n := by
  have h := PlaneForest.queueAfter_ne_nil (ts := [t]) (by simpa using hn)
  have hl : 0 < (PlaneForest.queueAfter n [t]).length := List.length_pos_iff.mpr h
  simp only [breadthFirstWalk]
  omega

/-- The singleton-tree walk is exactly the partial sum of its BFS degree-minus-one increments. -/
theorem breadthFirstWalk_eq_sum (t : PlaneTree) (n : ℕ) (hn : n ≤ t.size) :
    t.breadthFirstWalk n = ((PlaneForest.breadthFirstIncrements [t]).take n).sum := by
  have h := PlaneForest.queue_length_eq [t] n (by simpa using hn)
  simp only [List.length_singleton, Int.natCast_one] at h
  simp only [breadthFirstWalk]
  omega

end BGW.PlaneTree

namespace BGW.PlaneForest

/-- The ordered children of all queue roots, in the order in which FIFO processing appends them. -/
def nextGeneration (ts : PlaneForest) : PlaneForest := (ts.map PlaneTree.children).flatten

/-- The number of vertices at depth `h`, summed over the components of an ordered forest. -/
def generationSize (ts : PlaneForest) (h : ℕ) : ℕ :=
  (ts.map (fun t => t.generationSize h)).sum

/-- Generation zero of a forest consists precisely of its component roots. -/
@[simp] theorem generationSize_zero (ts : PlaneForest) : generationSize ts 0 = ts.length := by
  simp [generationSize]

/-- Advancing one generation is equivalent to replacing every root by its ordered children. -/
theorem generationSize_succ (ts : PlaneForest) (h : ℕ) :
    generationSize ts (h + 1) = generationSize (nextGeneration ts) h := by
  simp only [generationSize, nextGeneration, List.map_flatten, List.sum_flatten,
    List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro t _
  conv_lhs => rw [← PlaneTree.node_children t]
  exact PlaneTree.generationSize_node_succ t.children h

/-- Processing all roots of an initial queue segment leaves the later queue followed by exactly
those roots' children. -/
theorem queueAfter_length_append (ts ss : PlaneForest) :
    queueAfter ts.length (ts ++ ss) = ss ++ nextGeneration ts := by
  induction ts generalizing ss with
  | nil => simp [nextGeneration]
  | cons t ts ih =>
    simp only [List.length_cons, List.cons_append, queueAfter_succ, queueStep_cons]
    rw [List.append_assoc, ih]
    simp [nextGeneration, List.append_assoc]

/-- Processing every root currently in a queue leaves precisely its next generation. -/
@[simp] theorem queueAfter_length (ts : PlaneForest) :
    queueAfter ts.length ts = nextGeneration ts := by
  simpa using queueAfter_length_append ts []

/-- The forest of fringe trees rooted at a specified generation. -/
def frontier : ℕ → PlaneForest → PlaneForest
  | 0, ts => ts
  | h + 1, ts => frontier h (nextGeneration ts)

/-- The number of earlier vertices processed before a specified generation begins. -/
def generationStart : ℕ → PlaneForest → ℕ
  | 0, _ => 0
  | h + 1, ts => ts.length + generationStart h (nextGeneration ts)

/-- At a generation boundary the actual FIFO queue is exactly that generation's frontier. -/
theorem queueAfter_generationStart (h : ℕ) (ts : PlaneForest) :
    queueAfter (generationStart h ts) ts = frontier h ts := by
  induction h generalizing ts with
  | zero => rfl
  | succ h ih =>
    rw [generationStart, queueAfter_add, queueAfter_length, ih]
    rfl

/-- Frontier length is exactly the corresponding generation size. -/
theorem length_frontier (h : ℕ) (ts : PlaneForest) :
    (frontier h ts).length = generationSize ts h := by
  induction h generalizing ts with
  | zero => simp [frontier]
  | succ h ih =>
    rw [frontier, ih, generationSize_succ]

private theorem size_eq_length_add_size_nextGeneration (ts : PlaneForest) :
    size ts = ts.length + size (nextGeneration ts) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [size_cons, List.length_cons, nextGeneration, List.map_cons, List.flatten_cons,
      size_append]
    change t.size + size ts = (ts.length + 1) + (size t.children + size (nextGeneration ts))
    have ht : t.size = 1 + size t.children := by
      calc
        t.size = (PlaneTree.node t.children).size := by rw [PlaneTree.node_children]
        _ = 1 + (t.children.map PlaneTree.size).sum := PlaneTree.size_node _
        _ = 1 + size t.children := rfl
    rw [ih, ht]
    change 1 + size t.children + (ts.length + size (nextGeneration ts)) =
      (ts.length + 1) + (size t.children + size (nextGeneration ts))
    omega

/-- A nonempty generation starts strictly before all initial vertices have been processed. -/
theorem generationStart_lt_size {h : ℕ} {ts : PlaneForest}
    (hh : generationSize ts h ≠ 0) : generationStart h ts < size ts := by
  induction h generalizing ts with
  | zero =>
    cases ts with
    | nil => simp at hh
    | cons t ts =>
      simp only [generationStart]
      have ht := PlaneTree.size_pos t
      simp only [size_cons]
      omega
  | succ h ih =>
    have hh' : generationSize (nextGeneration ts) h ≠ 0 := by
      rw [← generationSize_succ]
      exact hh
    have hs := ih hh'
    have hsize := size_eq_length_add_size_nextGeneration ts
    simp only [generationStart]
    omega

end BGW.PlaneForest

namespace BGW.PlaneTree

/-- The greatest actual queue length before the final processing step. -/
def maxBreadthFirstQueue (t : PlaneTree) : ℕ :=
  (Finset.range t.size).sup (fun i => (PlaneForest.queueAfter i [t]).length)

/-- The greatest nonnegative BFS walk value before exhaustion. -/
def maxBreadthFirstWalk (t : PlaneTree) : ℕ :=
  (Finset.range t.size).sup (fun i => (t.breadthFirstWalk i).toNat)

/-- Every generation appears as the entire queue at its generation boundary, so its size is at most
the maximum actual queue length. -/
theorem generationSize_le_maxBreadthFirstQueue (t : PlaneTree) (h : ℕ) :
    t.generationSize h ≤ t.maxBreadthFirstQueue := by
  by_cases hh : PlaneForest.generationSize [t] h = 0
  · have hz : t.generationSize h = 0 := by simpa [PlaneForest.generationSize] using hh
    simp [hz]
  · have hi := PlaneForest.generationStart_lt_size (ts := [t]) hh
    have hi' : PlaneForest.generationStart h [t] < t.size := by simpa using hi
    have hg : t.generationSize h = PlaneForest.generationSize [t] h := by
      simp [PlaneForest.generationSize]
    rw [hg, ← PlaneForest.length_frontier h [t], ← PlaneForest.queueAfter_generationStart]
    exact Finset.le_sup (f := fun i => (PlaneForest.queueAfter i [t]).length)
      (Finset.mem_range.mpr hi')

/-- Tree width is bounded by the largest actual pre-exhaustion queue length. -/
theorem treeWidth_le_maxBreadthFirstQueue (t : PlaneTree) :
    t.treeWidth ≤ t.maxBreadthFirstQueue := by
  apply Finset.sup_le
  intro h _
  exact generationSize_le_maxBreadthFirstQueue t h

/-- Before exhaustion, queue length is exactly walk value plus one. -/
theorem queue_length_eq_breadthFirstWalk_add_one {t : PlaneTree} {i : ℕ}
    (hi : i < t.size) :
    (PlaneForest.queueAfter i [t]).length = (t.breadthFirstWalk i).toNat + 1 := by
  have hw := breadthFirstWalk_nonneg hi
  have hto := Int.toNat_of_nonneg hw
  simp only [breadthFirstWalk] at hw hto ⊢
  omega

/-- Deterministic BFS width estimate: the queue offset adds one to the maximum walk. -/
theorem treeWidth_le_maxBreadthFirstWalk_add_one (t : PlaneTree) :
    t.treeWidth ≤ t.maxBreadthFirstWalk + 1 := by
  apply le_trans (treeWidth_le_maxBreadthFirstQueue t)
  apply Finset.sup_le
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [queue_length_eq_breadthFirstWalk_add_one hi']
  exact Nat.add_le_add_right (Finset.le_sup (f := fun i => (t.breadthFirstWalk i).toNat)
    (Finset.mem_range.mpr hi')) 1

/-- Some actual BFS prefix before exhaustion witnesses the real-valued width bound. -/
theorem exists_breadthFirst_prefix_width_bound (t : PlaneTree) :
    ∃ i : ℕ, i < t.size ∧ (t.treeWidth : ℝ) ≤
      ((((PlaneForest.breadthFirstIncrements [t]).take i).sum : ℤ) : ℝ) + 1 := by
  have hn : (Finset.range t.size).Nonempty := by
    rw [Finset.nonempty_range_iff]
    exact (PlaneTree.size_pos t).ne'
  obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup (Finset.range t.size) hn
    (fun i => (t.breadthFirstWalk i).toNat)
  have hi' := Finset.mem_range.mp hi
  have hnat : t.treeWidth ≤ (t.breadthFirstWalk i).toNat + 1 := by
    rw [← hmax]
    exact treeWidth_le_maxBreadthFirstWalk_add_one t
  refine ⟨i, hi', ?_⟩
  rw [← breadthFirstWalk_eq_sum t i hi'.le]
  calc
    (t.treeWidth : ℝ) ≤ (((t.breadthFirstWalk i).toNat + 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    _ = ((t.breadthFirstWalk i : ℤ) : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_one]
      congr 1
      exact_mod_cast Int.toNat_of_nonneg (breadthFirstWalk_nonneg hi')

/-- The isolated root has maximum pre-exhaustion BFS walk zero. -/
@[simp] theorem maxBreadthFirstWalk_leaf : leaf.maxBreadthFirstWalk = 0 := by
  simp [maxBreadthFirstWalk]

/-- The leaf is a counterexample to the unshifted counterpart of
`treeWidth_le_maxBreadthFirstWalk_add_one`: its width is `1` and its maximum BFS walk is `0`. -/
theorem source_width_bound_fails : ¬ leaf.treeWidth ≤ leaf.maxBreadthFirstWalk := by
  simp

end BGW.PlaneTree

namespace BGW.PlaneForest

/-- Every initially queued tree contributes one net downward BFS increment. -/
theorem sum_breadthFirstIncrements (ts : PlaneForest) :
    (breadthFirstIncrements ts).sum = -(ts.length : ℤ) := by
  have h := queue_length_eq ts (size ts) (Nat.le_refl _)
  rw [queueAfter_size] at h
  simp only [List.length_nil, Int.natCast_zero] at h
  have ht : (breadthFirstIncrements ts).take (size ts) = breadthFirstIncrements ts :=
    List.take_of_length_le (by simp)
  rw [ht] at h
  omega

/-- No BFS increment is smaller than `-1`. -/
theorem neg_one_le_breadthFirstIncrement {ts : PlaneForest} {x : ℤ}
    (hx : x ∈ breadthFirstIncrements ts) : -1 ≤ x := by
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp hx
  omega

end BGW.PlaneForest

namespace BGW.PlaneTree

/-- The singleton-tree BFS increment word has total sum `-1`. -/
theorem sum_breadthFirstIncrements (t : PlaneTree) :
    (PlaneForest.breadthFirstIncrements [t]).sum = -1 := by
  simpa using PlaneForest.sum_breadthFirstIncrements [t]

/-- Every strict prefix of a tree's BFS increment word has nonnegative sum. -/
theorem sum_take_breadthFirstIncrements_nonneg (t : PlaneTree) {i : ℕ}
    (hi : i < t.size) :
    0 ≤ ((PlaneForest.breadthFirstIncrements [t]).take i).sum := by
  rw [← breadthFirstWalk_eq_sum t i hi.le]
  exact breadthFirstWalk_nonneg hi

/-- Even after exhaustion the queue walk never drops below its terminal value `-1`. -/
theorem neg_one_le_breadthFirstWalk (t : PlaneTree) (i : ℕ) :
    -1 ≤ t.breadthFirstWalk i := by
  simp only [breadthFirstWalk]
  omega

/-- One BFS increment word has exactly one entry per tree vertex. -/
theorem length_breadthFirstIncrements_singleton (t : PlaneTree) :
    (PlaneForest.breadthFirstIncrements [t]).length = t.size := by
  simpa only [PlaneForest.size_cons, PlaneForest.size_nil, Nat.add_zero] using
    PlaneForest.length_breadthFirstIncrements [t]

end BGW.PlaneTree
