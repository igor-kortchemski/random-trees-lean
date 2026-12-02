/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.LocallyFinite.BreadthFirstWidth
import BGW.LocallyFinite.SizeConditioning
import BGW.Tree.Height
import BGW.Tree.DegreeStatistics
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Transfer of excursion tails to finite-tree events

See [Kortchemski2017], Theorems 1, 3 and 17.
-/

namespace BGW.StableTrees.Scalar

open MeasureTheory ProbabilityTheory BGW.LocallyFinite

private theorem lex_supremum_mass_eq (μ : PMF ℕ) (n : ℕ) (x : ℝ) :
    ((bienaymeLaw μ.toMeasure)[|sizeEvent n]).real
      (PlaneTree.toLocallyFinite '' {t | ∃ i ≤ t.size, x ≤ ((t.lukasiewicz i : ℤ) : ℝ)}) =
    ((Measure.pi fun _ : Fin n => μ.toMeasure)[|countExcursions n]).real
      {ω | ∃ i ≤ n, x ≤ ((((stepWord ω).take i).sum : ℤ) : ℝ)} := by
  simp only [measureReal_def, cond_sizeEvent_image_eq_tsum, cond_pi_countExcursions_apply_eq_tsum]
  congr 1
  apply tsum_congr
  intro t
  congr 1
  have he : stepWord (countsOfWord n t.1.increments) = t.1.increments :=
    stepWord_countsOfWord_increments t.1 t.2
  have hind : (∃ i ≤ t.1.size, x ≤ ((t.1.lukasiewicz i : ℤ) : ℝ)) ↔
      ∃ i ≤ n,
        x ≤ ((((stepWord (countsOfWord n t.1.increments)).take i).sum : ℤ) : ℝ) := by
    simp only [he, PlaneTree.lukasiewicz, t.2]
  by_cases h : ∃ i ≤ t.1.size, x ≤ ((t.1.lukasiewicz i : ℤ) : ℝ)
  · have hm : countsOfWord n t.1.increments ∈
        {ω : Fin n → ℕ | ∃ i ≤ n, x ≤ ((((stepWord ω).take i).sum : ℤ) : ℝ)} :=
      hind.mp h
    rw [Set.indicator_of_mem (show t.1 ∈ _ from h), Set.indicator_of_mem hm]
    rfl
  · rw [Set.indicator_of_notMem (show t.1 ∉ _ from h),
      Set.indicator_of_notMem (show countsOfWord n t.1.increments ∉ _ from
        fun hp => h (hind.mpr hp))]

private theorem bfs_supremum_mass_le (μ : PMF ℕ) (n : ℕ) (x : ℝ) :
    ((bienaymeLaw μ.toMeasure)[|sizeEvent n]).real
      (PlaneTree.toLocallyFinite ''
        {t | ∃ i ≤ t.size, x ≤ ((t.breadthFirstWalk i : ℤ) : ℝ)}) ≤
    ((Measure.pi fun _ : Fin n => μ.toMeasure)[|countExcursions n]).real
      {ω | ∃ i ≤ n, x ≤ ((((stepWord ω).take i).sum : ℤ) : ℝ)} := by
  rw [measureReal_def, ← cond_pi_countExcursions_breadthFirst_tree_event μ.toMeasure (n := n)]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro ω ⟨t, ⟨i, hi, hx⟩, he⟩
  have hn : t.size = n := by
    have hl := congrArg List.length he
    simpa only [PlaneTree.length_breadthFirstIncrements_singleton, stepWord, List.length_ofFn]
      using hl
  have he' : PlaneForest.breadthFirstIncrements [t] = stepWord ω := he
  refine ⟨i, hi.trans_eq hn, ?_⟩
  rwa [← he', ← PlaneTree.breadthFirstWalk_eq_sum t i hi]

private theorem exists_lex_prefix_degree_bound (t : PlaneTree) :
    ∃ i ≤ t.size, (t.maxDegree : ℝ) ≤ ((t.lukasiewicz i : ℤ) : ℝ) + 1 := by
  have hne : t.degrees ≠ [] := by
    intro hz
    have hl := PlaneTree.length_degrees t
    rw [hz, List.length_nil] at hl
    exact (PlaneTree.size_pos t).ne' hl.symm
  have hmem : t.maxDegree ∈ t.degrees :=
    BGW.Probability.WordStatistics.listMaxDegree_mem hne
  obtain ⟨i, hi, hdeg⟩ := List.getElem_of_mem hmem
  have hit : i < t.size := by simpa only [PlaneTree.length_degrees] using hi
  have hii : i < t.increments.length := by simpa only [PlaneTree.length_increments] using hit
  have hnonneg := (PlaneTree.isTreeExcursion_increments t).2.2 i hii
  have hstep : t.increments[i] = (t.maxDegree : ℤ) - 1 := by
    simp only [PlaneTree.increments, List.getElem_map, hdeg]
  refine ⟨i + 1, hit, ?_⟩
  have hsum : t.lukasiewicz (i + 1) = (t.increments.take i).sum + (t.maxDegree : ℤ) - 1 := by
    rw [PlaneTree.lukasiewicz, List.take_add_one, List.getElem?_eq_getElem hii,
      Option.toList_some, List.sum_append, List.sum_singleton, hstep]
    omega
  exact_mod_cast (show (t.maxDegree : ℤ) ≤ t.lukasiewicz (i + 1) + 1 by omega)

private theorem exactSize_event_tail_with_one {μ : PMF ℕ} {a : ℕ → ℝ} {δ C c : ℝ}
    (ha : 0 < a 1) (hmono : Monotone a) (hδ : 0 < δ) (hC : 0 < C) (hc : 0 < c)
    {A B : ℕ → ℝ → Set Tree}
    (hsub : ∀ n u, 2 ≤ u * a n → A n u ⊆ B n (u / 2))
    (hB : ∀ n u, bienaymeLaw μ.toMeasure (sizeEvent n) ≠ 0 → 0 ≤ u →
      ((bienaymeLaw μ.toMeasure)[|sizeEvent n]).real (B n u) ≤ C * Real.exp (-c * u ^ δ)) :
    ∃ K k : ℝ, 0 < K ∧ 0 < k ∧ ∀ n u,
      bienaymeLaw μ.toMeasure (sizeEvent n) ≠ 0 → 0 ≤ u →
      ((bienaymeLaw μ.toMeasure)[|sizeEvent n]).real (A n u) ≤ K * Real.exp (-k * u ^ δ) := by
  let k := c / (2 : ℝ) ^ δ
  have hk : 0 < k := by dsimp [k]; positivity
  let U := 2 / a 1
  let K := max C (Real.exp (k * U ^ δ))
  refine ⟨K, k, hC.trans_le (le_max_left _ _), hk, fun n u hn hu => ?_⟩
  by_cases ht : 2 ≤ u * a n
  · calc
      _ ≤ ((bienaymeLaw μ.toMeasure)[|sizeEvent n]).real (B n (u / 2)) :=
        measureReal_mono (hsub _ _ ht)
      _ ≤ C * Real.exp (-c * (u / 2) ^ δ) := hB n _ hn (by positivity)
      _ = C * Real.exp (-k * u ^ δ) := by
        rw [Real.div_rpow hu (by norm_num)]
        congr 2
        dsimp [k]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)
  · have hn' : 1 ≤ n := by
      by_contra hn'
      have hn0 : n = 0 := by omega
      simp [hn0, sizeEvent_zero] at hn
    have hU : u ≤ U := (le_div_iff₀ ha).2 <|
      (mul_le_mul_of_nonneg_left (hmono hn') hu).trans (le_of_not_ge ht)
    let := isProbabilityMeasure_cond_sizeEvent μ.toMeasure hn
    calc
      _ ≤ 1 := measureReal_le_one
      _ ≤ Real.exp (k * U ^ δ) * Real.exp (-k * u ^ δ) := by
        rw [← Real.exp_add]
        apply Real.one_le_exp
        have hpow := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu hU hδ.le) hk.le
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)

end BGW.StableTrees.Scalar
