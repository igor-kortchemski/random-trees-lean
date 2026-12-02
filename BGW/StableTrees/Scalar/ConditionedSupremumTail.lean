/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.Scalar.WalkMinimumTail
public import BGW.LocallyFinite.ExcursionLaw
public import BGW.LocallyFinite.BreadthFirstWidth
public import BGW.Tree.Height
public import BGW.Tree.DegreeStatistics

import all BGW.StableTrees.Scalar.ConditionedSupremumTailAuxGeometry
import all BGW.StableTrees.Scalar.ConditionedSupremumTailAuxBridge
import all BGW.StableTrees.Scalar.ConditionedSupremumTailAuxLaw
import BGW.LocallyFinite.BridgeStatistics

/-!
# Supremum tails for size-conditioned stable trees

Uniform stretched-exponential bounds for the excursion supremum transfer to both coding
paths, the width, and the maximum outdegree. See [Kortchemski2017], Theorems 1, 3, 9 and 17.
-/

@[expose] public section

namespace BGW.StableTrees.Scalar

open MeasureTheory ProbabilityTheory
open BGW.LocallyFinite
open scoped ENNReal

private theorem excursion_supremum_le_bridge_range (μ : PMF ℕ) (n : ℕ) (x : ℝ) :
    ((Measure.pi fun _ : Fin n => μ.toMeasure)[|countExcursions n]).real
      {ω | ∃ i ≤ n, x ≤ ((((stepWord ω).take i).sum : ℤ) : ℝ)} ≤
    ((Measure.pi fun _ : Fin n => μ.toMeasure)[|countBridges n]).real
      {ω | ∃ j : ℕ, hasRange (x + 1) ((stepWord ω).rotate j)} := by
  let P (w : List ℤ) := ∃ j : ℕ, hasRange (x + 1) (w.rotate j)
  rw [← lex_supremum_mass_eq, measureReal_def, measureReal_def,
    conditioned_bridge_rotation_invariant_event μ.toMeasure P
      (exists_rotate_hasRange_iff (x + 1))]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  rintro _ ⟨t, ⟨i, hi, hx⟩, rfl⟩
  apply (toLocallyFinite_mem_finiteIncrementEvent_iff P t).2
  refine ⟨0, ?_⟩
  rw [List.rotate_zero]
  refine ⟨i, by simpa only [PlaneTree.length_increments] using hi,
    t.increments.length, le_rfl, ?_⟩
  have ht : prefixLevel t.increments t.increments.length = -1 := by
    simp only [prefixLevel, List.take_length, PlaneTree.sum_increments, Int.cast_neg, Int.cast_one]
  rw [ht]
  change x ≤ prefixLevel t.increments i at hx
  linarith only [hx]

private theorem excursion_one_supremum_null (μ : PMF ℕ) {x : ℝ} (hx : 0 < x) :
    ((Measure.pi fun _ : Fin 1 => μ.toMeasure)[|countExcursions 1]).real
      {ω | ∃ i ≤ 1, x ≤ ((((stepWord ω).take i).sum : ℤ) : ℝ)} = 0 := by
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr
  rw [← cond_inter_self (Set.to_countable (countExcursions 1)).measurableSet]
  have he : countExcursions 1 ∩
      {ω | ∃ i ≤ 1, x ≤ ((((stepWord ω).take i).sum : ℤ) : ℝ)} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro ω ⟨hω, i, hi, h⟩
    have hs : (stepWord ω).sum = -1 := hω.2.1
    have hw : stepWord ω = [-1] := by
      simp only [stepWord, List.ofFn_succ, List.ofFn_zero, List.sum_cons, List.sum_nil,
        add_zero] at hs ⊢
      rw [hs]
    interval_cases i <;> simp [hw] at h <;> linarith
  rw [he, measure_empty]

/-- [Kortchemski2017], Theorem 9. For `0 < δ < α / (α - 1)` there are `C₁, C₂ > 0` such that, at
every size `n` of positive exact-size mass and every `u ≥ 0`, the walk conditioned to be a tree
excursion of length `n` (`ζ₁ = n`) satisfies `P(max_{0 ≤ i ≤ n} W_i ≥ u a_n) ≤ C₁ exp (-C₂ u^δ)`.
Periodic offspring laws are included, on their admissible sizes. Here
`(Measure.pi fun _ => μ.toMeasure)[|countExcursions n]` is `ProbabilityTheory.cond`, the
normalized excursion law; under the premise it is a probability measure
(`isProbabilityMeasure_cond_pi_countExcursions`). At a size of zero mass it is the zero
measure (`cond_pi_countExcursions_eq_zero`) and the bound would hold trivially, so the
premise only restricts the statement to admissible sizes; it forces `1 ≤ n`. -/
theorem exists_conditionedWalkSupremum_tail_bounds {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) {δ : ℝ} (hδ : 0 < δ) (hδα : δ < α / (α - 1)) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ (n : ℕ) (u : ℝ),
      bienaymeLaw μ.toMeasure (sizeEvent n) ≠ 0 → 0 ≤ u →
      ((Measure.pi fun _ : Fin n => μ.toMeasure)[|countExcursions n]).real
          {ω | ∃ i ≤ n, u * a n ≤ ((((stepWord ω).take i).sum : ℤ) : ℝ)} ≤
        C₁ * Real.exp (-C₂ * u ^ δ) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hfree⟩ := exists_walkMinimum_tail_bounds h hδ hδα
  obtain ⟨D, hD, hratio⟩ := exists_bridge_width_ratio h
  let c := C₂ / (4 : ℝ) ^ δ
  let C := max (4 * D * C₁) 1
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨C, c, zero_lt_one.trans_le (le_max_right _ _), hc, fun n u hnpos hu => ?_⟩
  have hn : 1 ≤ n := by
    by_contra hn
    have hn0 : n = 0 := by omega
    simp [hn0, sizeEvent_zero] at hnpos
  have han := h.pos n hn
  rcases eq_or_lt_of_le hu with rfl | hu'
  · let := isProbabilityMeasure_cond_pi_countExcursions μ.toMeasure hnpos
    simp [Real.zero_rpow hδ.ne', C]
  rcases eq_or_lt_of_le hn with rfl | hn'
  · rw [excursion_one_supremum_null μ (mul_pos hu' han)]
    exact mul_nonneg (zero_le_one.trans (le_max_right _ _)) (Real.exp_nonneg _)
  have hden := bridge_endpoint_pos hn hnpos
  have hhalf (m : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
      (walkVecLaw μ m).real {v | hasDrop (u * a n / 4) (List.ofFn v)} ≤
        C₁ * Real.exp (-c * u ^ δ) := by
    have hsub : {v : Fin m → ℤ | hasDrop (u * a n / 4) (List.ofFn v)} ⊆
        {v | ∃ k ≤ m, ((((List.ofFn v).take k).sum : ℤ) : ℝ) ≤ -(u / 4 * a m)} := by
      rintro v ⟨k, hk, hp⟩
      have hm' := mul_le_mul_of_nonneg_left (h.monotone hmn) hu
      exact ⟨k, by simpa only [List.length_ofFn] using hk, hp.trans (by linarith)⟩
    calc
      _ ≤ _ := measureReal_mono hsub
      _ ≤ C₁ * Real.exp (-C₂ * (u / 4) ^ δ) := hfree m _ hm (by positivity)
      _ = _ := by
        rw [Real.div_rpow hu (by norm_num)]
        congr 2
        dsimp [c]
        ring
  have hm := hhalf (n / 2) (by omega) (by omega)
  have hr := hhalf (n - n / 2) (by omega) (by omega)
  refine (excursion_supremum_le_bridge_range μ n (u * a n)).trans ?_
  refine (bridge_four_blocks_le μ hn' hden (fun r hr hc => hratio n r hn hr hc hden)).trans ?_
  calc
    _ ≤ (4 * D * C₁) * Real.exp (-c * u ^ δ) := by
      have hDm := mul_le_mul_of_nonneg_left hm hD.le
      have hDr := mul_le_mul_of_nonneg_left hr hD.le
      linarith only [hDm, hDr]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)

/-- [Kortchemski2017], Theorem 17, for the lexicographic code `PlaneTree.lukasiewicz` and the
breadth-first code `PlaneTree.breadthFirstWalk`; the reverse-lexicographic code of that
theorem is not covered. For `0 < δ < α / (α - 1)` one pair `C₁, C₂ > 0` serves both codes,
every size `n` of positive exact-size mass and every `u ≥ 0`: under the size-conditioned
Bienaymé law, `P(max_{0 ≤ i ≤ n} W^∗_i ≥ u a_n) ≤ C₁ exp (-C₂ u^δ)` for `∗ ∈ {lex, bfs}`.
Here `ν[|sizeEvent n]`, with `ν = bienaymeLaw μ.toMeasure`, is `ProbabilityTheory.cond`, the
normalized measure `(ν (sizeEvent n))⁻¹ • ν.restrict (sizeEvent n)`. At a size of zero mass it
is the zero measure (`cond_sizeEvent_eq_zero`) and the bound would hold trivially, so the
premise only restricts the statement to admissible sizes; it forces `1 ≤ n`. -/
theorem exists_exactSizeCodingSupremum_tail_bounds {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) {δ : ℝ} (hδ : 0 < δ) (hδα : δ < α / (α - 1)) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ (n : ℕ) (u : ℝ),
      bienaymeLaw μ.toMeasure (sizeEvent n) ≠ 0 → 0 ≤ u →
      ((bienaymeLaw μ.toMeasure)[|sizeEvent n]).real
          (PlaneTree.toLocallyFinite ''
            {t | ∃ i ≤ t.size, u * a n ≤ ((t.lukasiewicz i : ℤ) : ℝ)}) ≤
        C₁ * Real.exp (-C₂ * u ^ δ) ∧
      ((bienaymeLaw μ.toMeasure)[|sizeEvent n]).real
          (PlaneTree.toLocallyFinite ''
            {t | ∃ i ≤ t.size, u * a n ≤ ((t.breadthFirstWalk i : ℤ) : ℝ)}) ≤
        C₁ * Real.exp (-C₂ * u ^ δ) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, htail⟩ := exists_conditionedWalkSupremum_tail_bounds h hδ hδα
  refine ⟨C₁, C₂, hC₁, hC₂, fun n u hn hu => ⟨?_, ?_⟩⟩
  · rw [lex_supremum_mass_eq]
    exact htail n u hn hu
  · exact (bfs_supremum_mass_le μ n (u * a n)).trans (htail n u hn hu)

/-- [Kortchemski2017], Theorem 1. For `0 < γ < α / (α - 1)` there are `C₁, C₂ > 0` such
that, at every size `n` of positive exact-size mass and every `u ≥ 0`, the width of the size-`n`
conditioned Bienaymé tree satisfies `P(W(τ_n) ≥ u a_n) ≤ C₁ exp (-C₂ u^γ)`. Small `u`, where
the breadth-first queue's additive one is not absorbed, is included. Here `ν[|sizeEvent n]`,
with `ν = bienaymeLaw μ.toMeasure`, is `ProbabilityTheory.cond`, the normalized measure
`(ν (sizeEvent n))⁻¹ • ν.restrict (sizeEvent n)`. At a size of zero mass it is the zero
measure (`cond_sizeEvent_eq_zero`) and the bound would hold trivially, so the premise only
restricts the statement to admissible sizes; it forces `1 ≤ n`. -/
theorem exists_exactSizeWidth_tail_bounds {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) {γ : ℝ} (hγ : 0 < γ) (hγα : γ < α / (α - 1)) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ (n : ℕ) (u : ℝ),
      bienaymeLaw μ.toMeasure (sizeEvent n) ≠ 0 → 0 ≤ u →
      ((bienaymeLaw μ.toMeasure)[|sizeEvent n]).real
          (PlaneTree.toLocallyFinite '' {t | u * a n ≤ (t.treeWidth : ℝ)}) ≤
        C₁ * Real.exp (-C₂ * u ^ γ) := by
  obtain ⟨C, c, hC, hc, htail⟩ := exists_exactSizeCodingSupremum_tail_bounds h hγ hγα
  refine exactSize_event_tail_with_one (h.pos 1 le_rfl) h.monotone hγ hC hc
    (B := fun n u => PlaneTree.toLocallyFinite ''
      {t | ∃ i ≤ t.size, u * a n ≤ ((t.breadthFirstWalk i : ℤ) : ℝ)})
    (fun n u hu => ?_) (fun n u hn hu => (htail n u hn hu).2)
  apply Set.image_mono
  intro t ht
  obtain ⟨i, hi, hw⟩ := PlaneTree.exists_breadthFirst_prefix_width_bound t
  rw [← PlaneTree.breadthFirstWalk_eq_sum t i hi.le] at hw
  change u * a n ≤ (t.treeWidth : ℝ) at ht
  exact ⟨i, hi.le, by nlinarith only [hw, ht, hu]⟩

/-- [Kortchemski2017], Theorem 3. For `0 < δ < α / (α - 1)` there are `C₁, C₂ > 0` such
that, at every size `n` of positive exact-size mass and every `u ≥ 0`, the maximum outdegree of
the size-`n` conditioned Bienaymé tree satisfies `P(Δ(τ_n) ≥ u a_n) ≤ C₁ exp (-C₂ u^δ)`.
Here `ν[|sizeEvent n]`, with `ν = bienaymeLaw μ.toMeasure`, is `ProbabilityTheory.cond`, the
normalized measure `(ν (sizeEvent n))⁻¹ • ν.restrict (sizeEvent n)`. At a size of zero mass
it is the zero measure (`cond_sizeEvent_eq_zero`) and the bound would hold trivially, so the
premise only restricts the statement to admissible sizes; it forces `1 ≤ n`. -/
theorem exists_exactSizeMaxDegree_tail_bounds {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) {δ : ℝ} (hδ : 0 < δ) (hδα : δ < α / (α - 1)) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ (n : ℕ) (u : ℝ),
      bienaymeLaw μ.toMeasure (sizeEvent n) ≠ 0 → 0 ≤ u →
      ((bienaymeLaw μ.toMeasure)[|sizeEvent n]).real
          (PlaneTree.toLocallyFinite '' {t | u * a n ≤ (t.maxDegree : ℝ)}) ≤
        C₁ * Real.exp (-C₂ * u ^ δ) := by
  obtain ⟨C, c, hC, hc, htail⟩ := exists_exactSizeCodingSupremum_tail_bounds h hδ hδα
  refine exactSize_event_tail_with_one (h.pos 1 le_rfl) h.monotone hδ hC hc
    (B := fun n u => PlaneTree.toLocallyFinite ''
      {t | ∃ i ≤ t.size, u * a n ≤ ((t.lukasiewicz i : ℤ) : ℝ)})
    (fun n u hu => ?_) (fun n u hn hu => (htail n u hn hu).1)
  apply Set.image_mono
  intro t ht
  obtain ⟨i, hi, hd⟩ := exists_lex_prefix_degree_bound t
  change u * a n ≤ (t.maxDegree : ℝ) at ht
  exact ⟨i, hi, by nlinarith only [hd, ht, hu]⟩

end BGW.StableTrees.Scalar
