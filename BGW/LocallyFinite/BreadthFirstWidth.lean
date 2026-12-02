/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Tree.BreadthFirst.WidthComparison
public import BGW.LocallyFinite.BreadthFirstLaw

/-!
# Width and queue events under size conditioning

The breadth-first increment code transports every finite-plane-tree event from the conditioned
Bienaymé law to the conditioned excursion law. Applying this transport to the maximal queue and
using the deterministic width comparisons gives two-sided tail bounds for width and maximal queue.
No measurability structure on finite plane trees or nondegeneracy assumption on the offspring law
is needed; at null sizes the conditioned measures are zero.
-/

@[expose] public section

namespace BGW.LocallyFinite

open MeasureTheory ProbabilityTheory
open scoped ENNReal

private theorem le_maxBreadthFirstQueue_iff_exists (t : PlaneTree) (x : ℕ) :
    x ≤ t.maxBreadthFirstQueue ↔
      ∃ i < t.size, (x : ℤ) ≤
        ((PlaneForest.breadthFirstIncrements [t]).take i).sum + 1 := by
  have hqueue : ∀ {i : ℕ}, i < t.size →
      (((PlaneForest.queueAfter i [t]).length : ℕ) : ℤ) =
        ((PlaneForest.breadthFirstIncrements [t]).take i).sum + 1 := by
    intro i hi
    have h := PlaneForest.queue_length_eq [t] i (by simpa using hi.le)
    simp only [List.length_singleton, Int.natCast_one] at h
    omega
  constructor
  · intro hx
    have hn : (Finset.range t.size).Nonempty := by
      rw [Finset.nonempty_range_iff]
      exact (PlaneTree.size_pos t).ne'
    obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup (Finset.range t.size) hn
      (fun i => (PlaneForest.queueAfter i [t]).length)
    have hi' := Finset.mem_range.mp hi
    have hxi : x ≤ (PlaneForest.queueAfter i [t]).length := by
      rw [← hmax]
      exact hx
    refine ⟨i, hi', ?_⟩
    have hxi' : (x : ℤ) ≤ ((PlaneForest.queueAfter i [t]).length : ℕ) := by
      exact_mod_cast hxi
    exact hxi'.trans_eq (hqueue hi')
  · rintro ⟨i, hi, hx⟩
    have hx' : (x : ℤ) ≤ ((PlaneForest.queueAfter i [t]).length : ℕ) :=
      hx.trans_eq (hqueue hi).symm
    have hxi : x ≤ (PlaneForest.queueAfter i [t]).length := by exact_mod_cast hx'
    exact hxi.trans (Finset.le_sup
      (f := fun i => (PlaneForest.queueAfter i [t]).length) (Finset.mem_range.mpr hi))

/-- Every finite-plane-tree event is transferred to its image under the BFS increment code. The
product law is on `Fin n → ℕ`, the `n` i.i.d. offspring numbers; `stepWord` reads these as
integer increments `offspring - 1`, and `countExcursions n` is the single-excursion event of
length `n`.
The set `A` need not be measurable: `PlaneTree` has no measurable space. The left event is a
measurable preimage in the countable count-vector space, and the right event is a measurable
countable image. The conditioned excursion law evaluates a measurable preimage under `stepWord`,
and the conditioned tree law evaluates a measurable countable image under
`PlaneTree.toLocallyFinite`. Words outside the range of `stepWord`, including those of length
different from `n`, do not contribute.
The BFS increment code on plane trees is injective,
so the word-event indicator at a coded tree equals the original indicator. Both sides vanish at
`n = 0` and at null sizes by `cond_pi_countExcursions_eq_zero` and `cond_sizeEvent_eq_zero`.
Supply `(n := n)` when the expected type does not determine it. -/
theorem cond_pi_countExcursions_breadthFirst_tree_event
    (μ : Measure ℕ) [IsProbabilityMeasure μ] {n : ℕ} (A : Set PlaneTree) :
    (Measure.pi fun _ : Fin n => μ)[|countExcursions n]
        (stepWord ⁻¹' ((fun t : PlaneTree =>
          PlaneForest.breadthFirstIncrements [t]) '' A)) =
      (bienaymeLaw μ)[|sizeEvent n] (PlaneTree.toLocallyFinite '' A) := by
  rw [cond_pi_countExcursions_word_event_breadthFirst, cond_sizeEvent_image_eq_tsum]
  refine tsum_congr fun t => ?_
  by_cases hA : t.1 ∈ A
  · have himg : PlaneForest.breadthFirstIncrements [t.1] ∈
        (fun t : PlaneTree => PlaneForest.breadthFirstIncrements [t]) '' A :=
      ⟨t.1, hA, rfl⟩
    simp only [Set.indicator_of_mem himg, Set.indicator_of_mem hA, Pi.one_apply]
  · have hnimg : PlaneForest.breadthFirstIncrements [t.1] ∉
        (fun t : PlaneTree => PlaneForest.breadthFirstIncrements [t]) '' A := by
      rintro ⟨s, hs, hst⟩
      apply hA
      have h : s = t.1 := PlaneTree.breadthFirstIncrements_injective hst
      exact h ▸ hs
    simp only [Set.indicator_of_notMem hnimg, Set.indicator_of_notMem hA]

/-- The conditioned size-law mass of the maximal-queue event equals its conditioned excursion-law
mass, expressed directly as a walk event. The existential ranges over the `n` actual processing
times, and the `+ 1` is the queue/walk shift. Both sides vanish at null sizes. -/
theorem cond_sizeEvent_queue_ge_eq_cond_pi_countExcursions
    (μ : Measure ℕ) [IsProbabilityMeasure μ] {n : ℕ} (x : ℕ) :
    (bienaymeLaw μ)[|sizeEvent n]
        (PlaneTree.toLocallyFinite '' {t | x ≤ t.maxBreadthFirstQueue}) =
      (Measure.pi fun _ : Fin n => μ)[|countExcursions n]
        {ω | ∃ i < n, (x : ℤ) ≤ ((stepWord ω).take i).sum + 1} := by
  change _ = (Measure.pi fun _ : Fin n => μ)[|countExcursions n]
    (stepWord ⁻¹' {w | ∃ i < n, (x : ℤ) ≤ (w.take i).sum + 1})
  rw [cond_pi_countExcursions_word_event_breadthFirst μ
    {w | ∃ i < n, (x : ℤ) ≤ (w.take i).sum + 1}, cond_sizeEvent_image_eq_tsum]
  refine tsum_congr fun t => ?_
  by_cases hq : t.1 ∈ {t : PlaneTree | x ≤ t.maxBreadthFirstQueue}
  · have hw : PlaneForest.breadthFirstIncrements [t.1] ∈
        {w | ∃ i < n, (x : ℤ) ≤ (w.take i).sum + 1} := by
      obtain ⟨i, hi, hx⟩ := (le_maxBreadthFirstQueue_iff_exists t.1 x).mp hq
      exact ⟨i, by simpa only [t.2] using hi, hx⟩
    simp only [Set.indicator_of_mem hw, Set.indicator_of_mem hq, Pi.one_apply]
  · have hw : PlaneForest.breadthFirstIncrements [t.1] ∉
        {w | ∃ i < n, (x : ℤ) ≤ (w.take i).sum + 1} := by
      intro h
      obtain ⟨i, hi, hx⟩ := h
      apply hq
      exact (le_maxBreadthFirstQueue_iff_exists t.1 x).mpr
        ⟨i, by simpa only [t.2] using hi, hx⟩
    simp only [Set.indicator_of_notMem hw, Set.indicator_of_notMem hq]

/-- Under actual size conditioning, `P(max queue ≥ x) ≤ P(2W ≥ x)`. In particular, replacing
`x` by `2y` gives `P(max queue ≥ 2y) ≤ P(W ≥ y)` with no ceiling-division convention. -/
theorem cond_sizeEvent_queue_le_two_mul_width
    (μ : Measure ℕ) [IsProbabilityMeasure μ] {n : ℕ} (x : ℕ) :
    (bienaymeLaw μ)[|sizeEvent n]
        (PlaneTree.toLocallyFinite '' {t | x ≤ t.maxBreadthFirstQueue}) ≤
      (bienaymeLaw μ)[|sizeEvent n]
        (PlaneTree.toLocallyFinite '' {t | x ≤ 2 * t.treeWidth}) := by
  apply measure_mono
  rintro T ⟨t, ht, rfl⟩
  exact ⟨t, ht.trans (PlaneTree.maxBreadthFirstQueue_le_two_mul_treeWidth t), rfl⟩

/-- Conversely, under actual size conditioning, `P(W ≥ x) ≤ P(max queue ≥ x)`. -/
theorem cond_sizeEvent_width_le_queue
    (μ : Measure ℕ) [IsProbabilityMeasure μ] {n : ℕ} (x : ℕ) :
    (bienaymeLaw μ)[|sizeEvent n] (PlaneTree.toLocallyFinite '' {t | x ≤ t.treeWidth}) ≤
      (bienaymeLaw μ)[|sizeEvent n]
        (PlaneTree.toLocallyFinite '' {t | x ≤ t.maxBreadthFirstQueue}) := by
  apply measure_mono
  rintro T ⟨t, ht, rfl⟩
  exact ⟨t, ht.trans (PlaneTree.treeWidth_le_maxBreadthFirstQueue t), rfl⟩

/-- The queue tail bound transported to the conditioned BFS law: the conditioned BFS mass of the
queue event is at most the conditioned size-law mass of the `2W` event. -/
theorem cond_pi_countExcursions_breadthFirst_queue_le_two_mul_width
    (μ : Measure ℕ) [IsProbabilityMeasure μ] {n : ℕ} (x : ℕ) :
    (Measure.pi fun _ : Fin n => μ)[|countExcursions n]
        (stepWord ⁻¹' ((fun t : PlaneTree => PlaneForest.breadthFirstIncrements [t]) ''
          {t | x ≤ t.maxBreadthFirstQueue})) ≤
      (bienaymeLaw μ)[|sizeEvent n]
        (PlaneTree.toLocallyFinite '' {t | x ≤ 2 * t.treeWidth}) := by
  rw [cond_pi_countExcursions_breadthFirst_tree_event]
  exact cond_sizeEvent_queue_le_two_mul_width μ x

/-- The reverse tail bound transported to the conditioned BFS law: the conditioned size-law mass
of the width event is at most the conditioned BFS mass of the same queue event as in
`cond_pi_countExcursions_breadthFirst_queue_le_two_mul_width`. -/
theorem cond_pi_countExcursions_width_le_breadthFirst_queue
    (μ : Measure ℕ) [IsProbabilityMeasure μ] {n : ℕ} (x : ℕ) :
    (bienaymeLaw μ)[|sizeEvent n] (PlaneTree.toLocallyFinite '' {t | x ≤ t.treeWidth}) ≤
      (Measure.pi fun _ : Fin n => μ)[|countExcursions n]
        (stepWord ⁻¹' ((fun t : PlaneTree => PlaneForest.breadthFirstIncrements [t]) ''
          {t | x ≤ t.maxBreadthFirstQueue})) := by
  rw [cond_pi_countExcursions_breadthFirst_tree_event]
  exact cond_sizeEvent_width_le_queue μ x

end BGW.LocallyFinite
