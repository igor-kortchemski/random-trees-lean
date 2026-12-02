/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Tree.BreadthFirst.Basic

/-!
# Tree width and the breadth-first queue

The queue inside a generation consists of unprocessed roots of that generation followed by
already produced roots of the next generation. Consequently every queue has length at most the
sum of two adjacent generation sizes, and hence at most twice the tree width. The maximal actual
queue length is the maximal breadth-first walk value plus one.
-/

@[expose] public section

namespace BGW.PlaneForest

private theorem generationStart_succ (h : ℕ) (ts : PlaneForest) :
    generationStart (h + 1) ts = generationStart h ts + generationSize ts h := by
  induction h generalizing ts with
  | zero => simp [generationStart]
  | succ h ih =>
    change ts.length + generationStart (h + 1) (nextGeneration ts) =
      (ts.length + generationStart h (nextGeneration ts)) + generationSize ts (h + 1)
    rw [ih, generationSize_succ, Nat.add_assoc]

private theorem size_le_generationStart_of_generationSize_eq_zero (h : ℕ)
    (ts : PlaneForest) (hh : generationSize ts h = 0) :
    size ts ≤ generationStart h ts := by
  have hf : frontier h ts = [] := by
    rw [← List.length_eq_zero_iff, length_frontier, hh]
  have hq := queueAfter_generationStart h ts
  rw [hf] at hq
  have hs := size_queueAfter (generationStart h ts) ts
  rw [hq, size_nil] at hs
  omega

private theorem size_le_generationStart_or_le (h : ℕ) (ts : PlaneForest) :
    size ts ≤ generationStart h ts ∨ h ≤ generationStart h ts := by
  induction h generalizing ts with
  | zero => exact Or.inr (Nat.zero_le _)
  | succ h ih =>
    rw [generationStart_succ]
    rcases ih ts with hs | hh
    · exact Or.inl (Nat.le_add_right_of_le hs)
    · by_cases hg : generationSize ts h = 0
      · exact Or.inl (Nat.le_add_right_of_le
          (size_le_generationStart_of_generationSize_eq_zero h ts hg))
      · exact Or.inr (by omega)

private theorem exists_generationStart_succ_gt (ts : PlaneForest) (i : ℕ)
    (hi : i < size ts) : ∃ h : ℕ, i < generationStart (h + 1) ts := by
  refine ⟨i, ?_⟩
  rcases size_le_generationStart_or_le (i + 1) ts with hs | hh
  · omega
  · omega

private theorem queueAfter_eq_drop_append_nextGeneration_take (ts : PlaneForest)
    {k : ℕ} (hk : k ≤ ts.length) :
    queueAfter k ts = ts.drop k ++ nextGeneration (ts.take k) := by
  induction k generalizing ts with
  | zero => simp [nextGeneration]
  | succ k ih =>
    cases ts with
    | nil => simp at hk
    | cons t ts =>
      have hk' : k ≤ ts.length := by simpa using hk
      have hk'' : k ≤ (ts ++ t.children).length := by simp; omega
      rw [queueAfter_succ, queueStep_cons, ih _ hk'']
      simp only [List.take_succ_cons, List.drop_succ_cons, nextGeneration, List.map_cons,
        List.flatten_cons]
      rw [List.take_append_of_le_length hk', List.drop_append_of_le_length hk']
      simp only [List.append_assoc]

private theorem nextGeneration_take_append_drop (ts : PlaneForest) (k : ℕ) :
    nextGeneration (ts.take k) ++ nextGeneration (ts.drop k) = nextGeneration ts := by
  calc
    nextGeneration (ts.take k) ++ nextGeneration (ts.drop k) =
        nextGeneration (ts.take k ++ ts.drop k) := by
      unfold nextGeneration
      rw [← List.flatten_append, ← List.map_append]
    _ = nextGeneration ts := by rw [List.take_append_drop]

private theorem queueAfter_length_le_of_le_length (ts : PlaneForest) {k : ℕ}
    (hk : k ≤ ts.length) :
    (queueAfter k ts).length ≤ ts.length + (nextGeneration ts).length := by
  rw [queueAfter_eq_drop_append_nextGeneration_take ts hk, List.length_append]
  have hd : (ts.drop k).length ≤ ts.length := by rw [List.length_drop]; omega
  have hn := congrArg List.length (nextGeneration_take_append_drop ts k)
  simp only [List.length_append] at hn
  omega

private theorem nextGeneration_frontier (h : ℕ) (ts : PlaneForest) :
    nextGeneration (frontier h ts) = frontier (h + 1) ts := by
  induction h generalizing ts with
  | zero => rfl
  | succ h ih => exact ih (nextGeneration ts)

end BGW.PlaneForest

namespace BGW.PlaneTree

/-- At every actual BFS processing time, the generation containing that time and the next
generation bound the queue length. The proof uses the frontier at the first boundary, splits it at
the offset within the current generation, and applies the existing generation-start API. -/
theorem exists_generation_pair_queueAfter_length_le (t : PlaneTree) (i : ℕ)
    (hi : i < t.size) :
    ∃ h : ℕ, PlaneForest.generationStart h [t] ≤ i ∧
      i < PlaneForest.generationStart (h + 1) [t] ∧
      (PlaneForest.queueAfter i [t]).length ≤
        t.generationSize h + t.generationSize (h + 1) := by
  have hi' : i < PlaneForest.size [t] := by simpa using hi
  let hex := PlaneForest.exists_generationStart_succ_gt [t] i hi'
  let h := Nat.find hex
  have hnext : i < PlaneForest.generationStart (h + 1) [t] := Nat.find_spec hex
  have hdef : h = Nat.find hex := rfl
  have hprev : PlaneForest.generationStart h [t] ≤ i := by
    by_cases hh : h = 0
    · simp [hh, PlaneForest.generationStart]
    · have hk : h - 1 < Nat.find hex := by rw [← hdef]; omega
      have hnot := Nat.find_min hex hk
      have heq : h - 1 + 1 = h := by omega
      rw [← heq]
      exact Nat.le_of_not_gt hnot
  refine ⟨h, hprev, hnext, ?_⟩
  have hk : i - PlaneForest.generationStart h [t] <
      (PlaneForest.frontier h [t]).length := by
    rw [PlaneForest.length_frontier]
    rw [PlaneForest.generationStart_succ] at hnext
    omega
  have hqueue := PlaneForest.queueAfter_length_le_of_le_length
    (PlaneForest.frontier h [t]) hk.le
  have hs : PlaneForest.generationStart h [t] +
      (i - PlaneForest.generationStart h [t]) = i := by omega
  rw [← hs, PlaneForest.queueAfter_add, PlaneForest.queueAfter_generationStart]
  rw [PlaneForest.nextGeneration_frontier, PlaneForest.length_frontier,
    PlaneForest.length_frontier] at hqueue
  simpa [PlaneForest.generationSize] using hqueue

/-- Every BFS queue (the exhausted queue has length zero) has length at most twice the tree
width. This is the pointwise form of the two-adjacent-generations argument in [Kortchemski2017]. -/
theorem queueAfter_length_le_two_mul_treeWidth (t : PlaneTree) (i : ℕ) :
    (PlaneForest.queueAfter i [t]).length ≤ 2 * t.treeWidth := by
  by_cases hi : i < t.size
  · obtain ⟨h, -, -, hqueue⟩ := exists_generation_pair_queueAfter_length_le t i hi
    exact hqueue.trans (by
      have hh := generationSize_le_treeWidth t h
      have hh' := generationSize_le_treeWidth t (h + 1)
      omega)
  · have hs : PlaneForest.size (PlaneForest.queueAfter i [t]) = 0 := by
      rw [PlaneForest.size_queueAfter]
      simp only [PlaneForest.size_cons, PlaneForest.size_nil, Nat.add_zero]
      omega
    rw [(PlaneForest.size_eq_zero_iff _).mp hs]
    simp

/-- The upper bound of [Kortchemski2017], `1 + max W^bfs ≤ 2W`, proved by maximizing the actual
queue
estimate over
`i < t.size` and converting queue length to walk value plus one. -/
theorem maxBreadthFirstWalk_add_one_le_two_mul_treeWidth (t : PlaneTree) :
    t.maxBreadthFirstWalk + 1 ≤ 2 * t.treeWidth := by
  have hw : 1 ≤ 2 * t.treeWidth := by have := one_le_treeWidth t; omega
  have hs : t.maxBreadthFirstWalk ≤ 2 * t.treeWidth - 1 := by
    rw [maxBreadthFirstWalk]
    apply Finset.sup_le
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hq := queueAfter_length_le_two_mul_treeWidth t i
    rw [queue_length_eq_breadthFirstWalk_add_one hi'] at hq
    omega
  omega

/-- The complete [Kortchemski2017] comparison in source notation: `W ≤ 1 + max W^bfs ≤ 2W`. The
lower bound is
the existing `treeWidth_le_maxBreadthFirstWalk_add_one`; the upper bound comes from two adjacent
generations. -/
theorem treeWidth_breadthFirstWalk_comparison (t : PlaneTree) :
    t.treeWidth ≤ t.maxBreadthFirstWalk + 1 ∧
      t.maxBreadthFirstWalk + 1 ≤ 2 * t.treeWidth := by
  exact ⟨treeWidth_le_maxBreadthFirstWalk_add_one t,
    maxBreadthFirstWalk_add_one_le_two_mul_treeWidth t⟩

/-- The maximal actual queue length is maximal BFS walk plus one. Both suprema use exactly the
same nonempty index set `Finset.range t.size`; the terminal empty queue is excluded. -/
theorem maxBreadthFirstQueue_eq_maxBreadthFirstWalk_add_one (t : PlaneTree) :
    t.maxBreadthFirstQueue = t.maxBreadthFirstWalk + 1 := by
  apply le_antisymm
  · rw [maxBreadthFirstQueue]
    apply Finset.sup_le
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [queue_length_eq_breadthFirstWalk_add_one hi']
    exact Nat.add_le_add_right (Finset.le_sup
      (f := fun i => (t.breadthFirstWalk i).toNat) (Finset.mem_range.mpr hi')) 1
  · have hp : 1 ≤ t.maxBreadthFirstQueue :=
      (one_le_treeWidth t).trans (treeWidth_le_maxBreadthFirstQueue t)
    have hs : t.maxBreadthFirstWalk ≤ t.maxBreadthFirstQueue - 1 := by
      rw [maxBreadthFirstWalk]
      apply Finset.sup_le
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hq : (PlaneForest.queueAfter i [t]).length ≤ t.maxBreadthFirstQueue :=
        Finset.le_sup (f := fun i => (PlaneForest.queueAfter i [t]).length)
          (Finset.mem_range.mpr hi')
      rw [queue_length_eq_breadthFirstWalk_add_one hi'] at hq
      omega
    omega

/-- The maximal actual queue length is at most twice the width. The matching lower bound is the
existing `treeWidth_le_maxBreadthFirstQueue`. -/
theorem maxBreadthFirstQueue_le_two_mul_treeWidth (t : PlaneTree) :
    t.maxBreadthFirstQueue ≤ 2 * t.treeWidth := by
  rw [maxBreadthFirstQueue_eq_maxBreadthFirstWalk_add_one]
  exact maxBreadthFirstWalk_add_one_le_two_mul_treeWidth t

/-- The singleton tree has actual queue lengths `[1]`, hence maximal queue one. -/
@[simp] theorem maxBreadthFirstQueue_leaf : leaf.maxBreadthFirstQueue = 1 := by
  rw [maxBreadthFirstQueue_eq_maxBreadthFirstWalk_add_one, maxBreadthFirstWalk_leaf]

end BGW.PlaneTree
