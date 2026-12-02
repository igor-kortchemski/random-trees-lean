/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Tree.ReverseLexWalk
public import BGW.LocallyFinite.MirrorSizeLaw
public import BGW.StableTrees.Scalar.ConditionedSupremumTail

/-!
# Reverse-lexicographic and combined coding tails

Theorem 17 of [Kortchemski2017] bounds the supremum of each depth-first coding path after exact
size conditioning. Mirror transport gives the reverse-lexicographic estimate with the constants
of the lexicographic estimate. The combined statement also includes the breadth-first code and
uses one pair of constants for all three paths.
-/

@[expose] public section

namespace BGW.StableTrees.Scalar

open MeasureTheory ProbabilityTheory
open BGW.LocallyFinite

private theorem reverseLex_supremum_event_eq_mirror_image (x : ℝ) :
    {t : PlaneTree | ∃ i ≤ t.size, x ≤ ((t.reverseLexWalk i : ℤ) : ℝ)} =
      PlaneTree.mirror ''
        {t : PlaneTree | ∃ i ≤ t.size, x ≤ ((t.lukasiewicz i : ℤ) : ℝ)} := by
  ext t
  constructor
  · rintro ⟨i, hi, hx⟩
    refine ⟨t.mirror, ⟨i, ?_, ?_⟩, PlaneTree.mirror_mirror t⟩
    · rwa [PlaneTree.size_mirror]
    · rwa [← PlaneTree.reverseLexWalk_eq_lukasiewicz_mirror]
  · rintro ⟨s, ⟨i, hi, hx⟩, rfl⟩
    refine ⟨i, ?_, ?_⟩
    · rwa [PlaneTree.size_mirror]
    · rwa [PlaneTree.reverseLexWalk_eq_lukasiewicz_mirror, PlaneTree.mirror_mirror]

/-- [Kortchemski2017], Theorem 17, reverse-lexicographic case. For `0 < δ < α / (α - 1)`, one pair
`C₁, C₂ > 0` bounds the reverse-lexicographic walk supremum at every size of positive exact-size
mass and every `u ≥ 0`, on the scale `a n`. Periodic offspring laws are included on their admissible
sizes. The supremum includes `i = 0`, a strengthening of the printed `1 ≤ i ≤ n` range;
for the leaf at `u = 0`, including zero makes the event full. At a size of zero mass,
`cond_sizeEvent_eq_zero` makes the conditioned law the zero measure, so the premise of positive
exact-size mass selects the sizes where the conditional is a probability law. -/
theorem exists_exactSizeReverseLexSupremum_tail_bounds {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) {δ : ℝ} (hδ : 0 < δ) (hδα : δ < α / (α - 1)) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ (n : ℕ) (u : ℝ),
      bienaymeLaw μ.toMeasure (sizeEvent n) ≠ 0 → 0 ≤ u →
      ((bienaymeLaw μ.toMeasure)[|sizeEvent n]).real
          (PlaneTree.toLocallyFinite ''
            {t | ∃ i ≤ t.size, u * a n ≤ ((t.reverseLexWalk i : ℤ) : ℝ)}) ≤
        C₁ * Real.exp (-C₂ * u ^ δ) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, htail⟩ := exists_exactSizeCodingSupremum_tail_bounds h hδ hδα
  refine ⟨C₁, C₂, hC₁, hC₂, fun n u hn hu => ?_⟩
  rw [measureReal_def, reverseLex_supremum_event_eq_mirror_image, cond_sizeEvent_mirror]
  exact (htail n u hn hu).1

/-- [Kortchemski2017], Theorem 17, all three codes. One pair `C₁, C₂ > 0` serves the lexicographic,
reverse-lexicographic and breadth-first paths simultaneously, at every size of positive exact-size
mass and every `u ≥ 0`. The reverse inequality uses exactly the same constants as the corresponding
lexicographic and breadth-first inequalities. Periodic offspring laws are included on their
admissible sizes. Each supremum includes `i = 0`, a strengthening of the printed
`1 ≤ i ≤ n` range; for the leaf at `u = 0`, including zero makes the event full. At a size of zero
mass, `cond_sizeEvent_eq_zero` makes the conditioned law the zero measure, so the premise of
positive exact-size mass selects the sizes where the conditional is a probability law. -/
theorem exists_exactSizeAllCodingSupremum_tail_bounds {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) {δ : ℝ} (hδ : 0 < δ) (hδα : δ < α / (α - 1)) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ (n : ℕ) (u : ℝ),
      bienaymeLaw μ.toMeasure (sizeEvent n) ≠ 0 → 0 ≤ u →
      ((bienaymeLaw μ.toMeasure)[|sizeEvent n]).real
          (PlaneTree.toLocallyFinite ''
            {t | ∃ i ≤ t.size, u * a n ≤ ((t.lukasiewicz i : ℤ) : ℝ)}) ≤
        C₁ * Real.exp (-C₂ * u ^ δ) ∧
      ((bienaymeLaw μ.toMeasure)[|sizeEvent n]).real
          (PlaneTree.toLocallyFinite ''
            {t | ∃ i ≤ t.size, u * a n ≤ ((t.reverseLexWalk i : ℤ) : ℝ)}) ≤
        C₁ * Real.exp (-C₂ * u ^ δ) ∧
      ((bienaymeLaw μ.toMeasure)[|sizeEvent n]).real
          (PlaneTree.toLocallyFinite ''
            {t | ∃ i ≤ t.size, u * a n ≤ ((t.breadthFirstWalk i : ℤ) : ℝ)}) ≤
        C₁ * Real.exp (-C₂ * u ^ δ) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, htail⟩ := exists_exactSizeCodingSupremum_tail_bounds h hδ hδα
  refine ⟨C₁, C₂, hC₁, hC₂, fun n u hn hu => ?_⟩
  obtain ⟨hlex, hbfs⟩ := htail n u hn hu
  refine ⟨hlex, ?_, hbfs⟩
  rw [measureReal_def, reverseLex_supremum_event_eq_mirror_image, cond_sizeEvent_mirror]
  exact hlex

end BGW.StableTrees.Scalar
