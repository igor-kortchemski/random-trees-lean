/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.ExcursionLaw
public import BGW.Tree.BreadthFirst.Weight

/-!
# Breadth-first code under size conditioning

This module identifies the law of the breadth-first code under actual tree-size conditioning
through
* `stepWord_countsOfWord_breadthFirstIncrements`;
* `cond_pi_countExcursions_singleton_breadthFirst_code`;
* `cond_pi_countExcursions_apply_eq_tsum_breadthFirst`;
* `cond_pi_countExcursions_word_event_breadthFirst`; and
* `conditioned_breadthFirst_depthFirst_count_events`.

The left side is iid offspring counts conditioned on the first-passage excursion event. The right
side is the constructed locally finite Bienaymé law conditioned on actual tree size, summed over
finite-plane-tree representatives. No measurability structure on `PlaneTree`, probability
normalization at an inadmissible size, criticality, or aperiodicity is introduced. Both sides are
zero at `n = 0` and at sizes of zero BGW mass.
-/

@[expose] public section

namespace BGW.LocallyFinite

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Decoding a size-`n` tree's BFS increment code to offspring counts and re-encoding
returns the original code. -/
theorem stepWord_countsOfWord_breadthFirstIncrements {n : ℕ}
    (t : PlaneTree) (ht : t.size = n) :
    stepWord (countsOfWord n (PlaneForest.breadthFirstIncrements [t])) =
      PlaneForest.breadthFirstIncrements [t] := by
  exact stepWord_countsOfWord
    (by rw [PlaneTree.length_breadthFirstIncrements_singleton, ht])
    fun _ hx => PlaneForest.neg_one_le_breadthFirstIncrement hx

/-- At the BFS count vector of a size-`n` tree, the atom of the conditioned iid excursion
law equals the atom of that tree under the genuinely size-conditioned Bienaymé law. This includes
zero masses at null sizes. -/
theorem cond_pi_countExcursions_singleton_breadthFirst_code
    (μ : Measure ℕ) [IsProbabilityMeasure μ] {n : ℕ}
    (t : PlaneTree) (ht : t.size = n) :
    (Measure.pi fun _ : Fin n => μ)[|countExcursions n]
        {countsOfWord n (PlaneForest.breadthFirstIncrements [t])} =
      (bienaymeLaw μ)[|sizeEvent n] {t.toLocallyFinite} := by
  have hw := stepWord_countsOfWord_breadthFirstIncrements t ht
  have hmem : countsOfWord n (PlaneForest.breadthFirstIncrements [t]) ∈ countExcursions n := by
    rw [← stepWord_mem_excursions_iff, hw]
    exact ⟨PlaneTree.isTreeExcursion_breadthFirstIncrements t,
      by rw [PlaneTree.length_breadthFirstIncrements_singleton, ht]⟩
  rw [cond_pi_countExcursions_singleton, Set.indicator_of_mem hmem,
    ← walkWeight_stepWord (fun d => μ {d}), hw, PlaneTree.walkWeight_breadthFirstIncrements,
    pi_countExcursions, cond_sizeEvent_singleton, ite_eq_left ht]

/-- For every count-vector event, its conditioned excursion mass is the sum over size-`n`
trees of their genuine size-conditioned atoms times the event indicator at the BFS count vector.
-/
theorem cond_pi_countExcursions_apply_eq_tsum_breadthFirst
    (μ : Measure ℕ) [IsProbabilityMeasure μ] {n : ℕ}
    (A : Set (Fin n → ℕ)) :
    (Measure.pi fun _ : Fin n => μ)[|countExcursions n] A =
      ∑' t : {t : PlaneTree // t.size = n},
        (bienaymeLaw μ)[|sizeEvent n] {t.1.toLocallyFinite} *
          Set.indicator A 1
            (countsOfWord n (PlaneForest.breadthFirstIncrements [t.1])) := by
  set ν := (Measure.pi fun _ : Fin n => μ)[|countExcursions n] with hν
  set f : {t : PlaneTree // t.size = n} → (Fin n → ℕ) :=
    fun t => countsOfWord n (PlaneForest.breadthFirstIncrements [t.1]) with hf
  have hinj : Function.Injective f := fun t t' h => by
    have h' := congrArg stepWord h
    simp only [hf, stepWord_countsOfWord_breadthFirstIncrements _ t.2,
      stepWord_countsOfWord_breadthFirstIncrements _ t'.2] at h'
    exact Subtype.ext (PlaneTree.breadthFirstIncrements_injective h')
  have hrange : Function.support (Set.indicator A fun ω => ν {ω}) ⊆ Set.range f := by
    intro ω hω
    have hne : ν {ω} ≠ 0 := fun h => hω (by
      by_cases hA : ω ∈ A
      · rw [Set.indicator_of_mem hA, h]
      · rw [Set.indicator_of_notMem hA])
    have hmem : ω ∈ countExcursions n := by
      by_contra h
      apply hne
      rw [hν, cond_pi_countExcursions_singleton, Set.indicator_of_notMem h]
    obtain ⟨t, ht, -⟩ :=
      (PlaneTree.isTreeExcursion_iff_existsUnique_breadthFirst (stepWord ω)).mp hmem
    have hsize : t.size = n := by
      rw [← PlaneTree.length_breadthFirstIncrements_singleton, ht]
      simp [stepWord]
    refine ⟨⟨t, hsize⟩, ?_⟩
    simp only [hf, ht, countsOfWord_stepWord]
  rw [← Measure.tsum_indicator_apply_singleton ν A (Set.to_countable _).measurableSet,
    ← hinj.tsum_eq hrange]
  refine tsum_congr fun t => ?_
  have hat : ν {f t} = (bienaymeLaw μ)[|sizeEvent n] {t.1.toLocallyFinite} :=
    cond_pi_countExcursions_singleton_breadthFirst_code μ t.1 t.2
  by_cases hA : f t ∈ A
  · rw [Set.indicator_of_mem hA, Set.indicator_of_mem
      (show countsOfWord n (PlaneForest.breadthFirstIncrements [t.1]) ∈ A from hA), hat,
      Pi.one_apply, mul_one]
  · rw [Set.indicator_of_notMem hA, Set.indicator_of_notMem
      (show countsOfWord n (PlaneForest.breadthFirstIncrements [t.1]) ∉ A from hA), mul_zero]

/-- For every set `A` of integer walk words, the conditioned excursion mass of
`stepWord ⁻¹' A ⊆ (Fin n → ℕ)` is the sum over size-`n` trees of their
size-conditioned atoms times the indicator of `A` at the tree's BFS increment word. All masses
are in `ℝ≥0∞`, and both sides are `0` at null sizes. The size `n` is implicit and must be
supplied with `(n := n)` when it is not determined by the expected type. -/
theorem cond_pi_countExcursions_word_event_breadthFirst
    (μ : Measure ℕ) [IsProbabilityMeasure μ] {n : ℕ}
    (A : Set (List ℤ)) :
    (Measure.pi fun _ : Fin n => μ)[|countExcursions n] (stepWord ⁻¹' A) =
      ∑' t : {t : PlaneTree // t.size = n},
        (bienaymeLaw μ)[|sizeEvent n] {t.1.toLocallyFinite} *
          Set.indicator A 1 (PlaneForest.breadthFirstIncrements [t.1]) := by
  rw [cond_pi_countExcursions_apply_eq_tsum_breadthFirst]
  refine tsum_congr fun t => ?_
  change _ * Set.indicator A 1
    (stepWord (countsOfWord n (PlaneForest.breadthFirstIncrements [t.1]))) = _
  rw [stepWord_countsOfWord_breadthFirstIncrements _ t.2]

/-- With `PlaneTree.increments` as the depth-first increment code and
`PlaneForest.breadthFirstIncrements [t]` as the breadth-first one, the two count-vector masses
of every event `A` under actual size conditioning coincide (both are `0` at null sizes). This is
an equality of summed masses, not a termwise equality of codes, and assumes no admissibility or
criticality. -/
theorem conditioned_breadthFirst_depthFirst_count_events
    (μ : Measure ℕ) [IsProbabilityMeasure μ] {n : ℕ}
    (A : Set (Fin n → ℕ)) :
    (∑' t : {t : PlaneTree // t.size = n},
      (bienaymeLaw μ)[|sizeEvent n] {t.1.toLocallyFinite} *
        Set.indicator A 1
          (countsOfWord n (PlaneForest.breadthFirstIncrements [t.1]))) =
    ∑' t : {t : PlaneTree // t.size = n},
      (bienaymeLaw μ)[|sizeEvent n] {t.1.toLocallyFinite} *
        Set.indicator A 1 (countsOfWord n t.1.increments) := by
  rw [← cond_pi_countExcursions_apply_eq_tsum_breadthFirst,
    cond_pi_countExcursions_apply_eq_tsum]

end BGW.LocallyFinite
