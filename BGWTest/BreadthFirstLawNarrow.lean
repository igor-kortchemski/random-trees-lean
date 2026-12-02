/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.BreadthFirstLaw

/-!
# Narrow checks for the breadth-first excursion law

Explicit finite trees test the atoms, count events, and word events for the uniform offspring law
on `{0, 1, 2}`. Separate checks cover deterministic leaf offspring, null sizes with a nonempty tree
subtype, the empty size-zero subtype, and a size-five comparison of breadth-first and depth-first
codes. The independent numerical computations use the underlying atom formulas and finite sums;
the interface equalities are then checked as separate conjuncts.
-/

@[expose] public section

namespace BGW.LocallyFinite

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

private noncomputable def threeAtomLaw : Measure ℕ :=
  (1 / 3 : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2)

private theorem threeAtomLaw_probability : IsProbabilityMeasure threeAtomLaw := by
  refine ⟨?_⟩
  norm_num [threeAtomLaw, Measure.smul_apply, smul_eq_mul]
  change (3 : ℝ≥0∞)⁻¹ + 3⁻¹ + 3⁻¹ = 1
  calc
    _ = 3⁻¹ * 3 := by ring
    _ = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private local instance threeAtomLawProbability : IsProbabilityMeasure threeAtomLaw :=
  threeAtomLaw_probability

private def chain2 : PlaneTree := PlaneTree.node [PlaneTree.leaf]
private def chain3 : PlaneTree := PlaneTree.node [chain2]
private def fork3 : PlaneTree := PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf]

private theorem chain3_size : chain3.size = 3 := by simp [chain3, chain2]
private theorem fork3_size : fork3.size = 3 := by simp [fork3]
private theorem chain3_bfs : PlaneForest.breadthFirstIncrements [chain3] = [0, 0, -1] := by
  simp [chain3, chain2, PlaneTree.leaf, PlaneForest.breadthFirstIncrements,
    PlaneForest.breadthFirstDegrees]
private theorem fork3_bfs : PlaneForest.breadthFirstIncrements [fork3] = [1, -1, -1] := by
  simp [fork3, PlaneTree.leaf, PlaneForest.breadthFirstIncrements,
    PlaneForest.breadthFirstDegrees]
private theorem chain3_dfs : chain3.increments = [0, 0, -1] := by decide
private theorem fork3_dfs : fork3.increments = [1, -1, -1] := by decide

private theorem chain3_weight :
    PlaneTree.weight (fun d => threeAtomLaw {d}) chain3 = (1 / 3 : ℝ≥0∞) ^ 3 := by
  norm_num [chain3, chain2, PlaneTree.weight_node, PlaneTree.leaf, threeAtomLaw,
    Measure.smul_apply, smul_eq_mul, Pi.single_apply]
  ring

private theorem fork3_weight :
    PlaneTree.weight (fun d => threeAtomLaw {d}) fork3 = (1 / 3 : ℝ≥0∞) ^ 3 := by
  norm_num [fork3, PlaneTree.weight_node, PlaneTree.leaf, threeAtomLaw,
    Measure.smul_apply, smul_eq_mul, Pi.single_apply]
  ring

private theorem eq_leaf_of_size_eq_one {t : PlaneTree} (ht : t.size = 1) :
    t = PlaneTree.leaf := by
  cases t with
  | node ts =>
    cases ts with
    | nil => rfl
    | cons s ss =>
      have hs := PlaneTree.size_pos s
      simp only [PlaneTree.size_node, List.map_cons, List.sum_cons] at ht
      omega

private theorem eq_chain2_of_size_eq_two {t : PlaneTree} (ht : t.size = 2) :
    t = chain2 := by
  cases t with
  | node ts =>
    cases ts with
    | nil => simp at ht
    | cons s ss =>
      cases ss with
      | nil =>
        have hs : s.size = 1 := by
          simp only [PlaneTree.size_node, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil] at ht
          omega
        rw [eq_leaf_of_size_eq_one hs]
        rfl
      | cons u us =>
        have hs := PlaneTree.size_pos s
        have hu := PlaneTree.size_pos u
        simp only [PlaneTree.size_node, List.map_cons, List.sum_cons] at ht
        omega

private theorem size3_cases (t : PlaneTree) (ht : t.size = 3) : t = chain3 ∨ t = fork3 := by
  cases t with
  | node ts =>
    cases ts with
    | nil => simp at ht
    | cons s ss =>
      cases ss with
      | nil =>
        have hs : s.size = 2 := by
          simp only [PlaneTree.size_node, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil] at ht
          omega
        exact Or.inl (by rw [eq_chain2_of_size_eq_two hs]; rfl)
      | cons u us =>
        cases us with
        | nil =>
          have hs := PlaneTree.size_pos s
          have hu := PlaneTree.size_pos u
          have hs1 : s.size = 1 := by
            simp only [PlaneTree.size_node, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil] at ht
            omega
          have hu1 : u.size = 1 := by
            simp only [PlaneTree.size_node, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil] at ht
            omega
          exact Or.inr (by rw [eq_leaf_of_size_eq_one hs1, eq_leaf_of_size_eq_one hu1]; rfl)
        | cons v vs =>
          have hs := PlaneTree.size_pos s
          have hu := PlaneTree.size_pos u
          have hv := PlaneTree.size_pos v
          simp only [PlaneTree.size_node, List.map_cons, List.sum_cons] at ht
          omega

private theorem chain3_ne_fork3 : chain3 ≠ fork3 := by
  intro h
  have hc := congrArg PlaneTree.increments h
  norm_num [chain3_dfs, fork3_dfs] at hc

private theorem tsum_size3 (f : {t : PlaneTree // t.size = 3} → ℝ≥0∞) :
    ∑' t, f t = f ⟨chain3, chain3_size⟩ + f ⟨fork3, fork3_size⟩ := by
  classical
  rw [tsum_eq_sum (s := {⟨chain3, chain3_size⟩, ⟨fork3, fork3_size⟩}) ?_]
  · exact Finset.sum_pair (fun h => chain3_ne_fork3 (congrArg Subtype.val h))
  · intro t ht
    rcases size3_cases t.1 t.2 with h | h
    · have heq : t = ⟨chain3, chain3_size⟩ := Subtype.ext h
      exact (ht (by simp [heq])).elim
    · have heq : t = ⟨fork3, fork3_size⟩ := Subtype.ext h
      exact (ht (by simp [heq])).elim

private theorem three_size_mass : bienaymeLaw threeAtomLaw (sizeEvent 3) = 2 / 27 := by
  classical
  rw [bienaymeLaw_sizeEvent, tsum_eq_sum (s := {chain3, fork3}) ?_]
  · rw [Finset.sum_pair chain3_ne_fork3, chain3_weight, fork3_weight]
    simp [chain3_size, fork3_size]
    norm_num [pow_succ, div_eq_mul_inv, ← ENNReal.mul_inv]
    ring
  · intro t ht
    have hsize : t.size ≠ 3 := by
      intro h
      rcases size3_cases t h with rfl | rfl <;> simp at ht
    simp [hsize]


private theorem three_conditioned_weight :
    ((1 / 3 : ℝ≥0∞) ^ 3) / (2 / 27) = 1 / 2 := by
  norm_num [pow_succ, div_eq_mul_inv, ← ENNReal.mul_inv]
  calc
    (27 : ℝ≥0∞) * (2 * 27⁻¹) = 2 * (27 * 27⁻¹) := by ring
    _ = 2 := by rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]

private theorem chain3_left_atom :
    (Measure.pi fun _ : Fin 3 => threeAtomLaw)[|countExcursions 3]
        {countsOfWord 3 (PlaneForest.breadthFirstIncrements [chain3])} = 1 / 2 := by
  have hw := stepWord_countsOfWord_breadthFirstIncrements chain3 chain3_size
  have hmem : countsOfWord 3 (PlaneForest.breadthFirstIncrements [chain3]) ∈
      countExcursions 3 := by
    rw [← stepWord_mem_excursions_iff, hw]
    exact ⟨PlaneTree.isTreeExcursion_breadthFirstIncrements chain3,
      by rw [PlaneTree.length_breadthFirstIncrements_singleton, chain3_size]⟩
  rw [cond_pi_countExcursions_singleton, Set.indicator_of_mem hmem,
    ← walkWeight_stepWord (fun d => threeAtomLaw {d}), hw,
    PlaneTree.walkWeight_breadthFirstIncrements, chain3_weight, pi_countExcursions,
    three_size_mass]
  exact three_conditioned_weight

private theorem fork3_left_atom :
    (Measure.pi fun _ : Fin 3 => threeAtomLaw)[|countExcursions 3]
        {countsOfWord 3 (PlaneForest.breadthFirstIncrements [fork3])} = 1 / 2 := by
  have hw := stepWord_countsOfWord_breadthFirstIncrements fork3 fork3_size
  have hmem : countsOfWord 3 (PlaneForest.breadthFirstIncrements [fork3]) ∈
      countExcursions 3 := by
    rw [← stepWord_mem_excursions_iff, hw]
    exact ⟨PlaneTree.isTreeExcursion_breadthFirstIncrements fork3,
      by rw [PlaneTree.length_breadthFirstIncrements_singleton, fork3_size]⟩
  rw [cond_pi_countExcursions_singleton, Set.indicator_of_mem hmem,
    ← walkWeight_stepWord (fun d => threeAtomLaw {d}), hw,
    PlaneTree.walkWeight_breadthFirstIncrements, fork3_weight, pi_countExcursions,
    three_size_mass]
  exact three_conditioned_weight

private theorem chain3_right_atom :
    (bienaymeLaw threeAtomLaw)[|sizeEvent 3] {chain3.toLocallyFinite} = 1 / 2 := by
  rw [cond_sizeEvent_singleton, ite_eq_left chain3_size, chain3_weight, three_size_mass]
  exact three_conditioned_weight

private theorem fork3_right_atom :
    (bienaymeLaw threeAtomLaw)[|sizeEvent 3] {fork3.toLocallyFinite} = 1 / 2 := by
  rw [cond_sizeEvent_singleton, ite_eq_left fork3_size, fork3_weight, three_size_mass]
  exact three_conditioned_weight

example :
    (Measure.pi fun _ : Fin 3 => threeAtomLaw)[|countExcursions 3]
        {countsOfWord 3 (PlaneForest.breadthFirstIncrements [chain3])} = 1 / 2 ∧
      (bienaymeLaw threeAtomLaw)[|sizeEvent 3] {chain3.toLocallyFinite} = 1 / 2 ∧
      (Measure.pi fun _ : Fin 3 => threeAtomLaw)[|countExcursions 3]
        {countsOfWord 3 (PlaneForest.breadthFirstIncrements [chain3])} =
      (bienaymeLaw threeAtomLaw)[|sizeEvent 3] {chain3.toLocallyFinite} :=
  ⟨chain3_left_atom, chain3_right_atom,
    cond_pi_countExcursions_singleton_breadthFirst_code threeAtomLaw chain3 chain3_size⟩

example :
    (Measure.pi fun _ : Fin 3 => threeAtomLaw)[|countExcursions 3]
        {countsOfWord 3 (PlaneForest.breadthFirstIncrements [fork3])} = 1 / 2 ∧
      (bienaymeLaw threeAtomLaw)[|sizeEvent 3] {fork3.toLocallyFinite} = 1 / 2 ∧
      (Measure.pi fun _ : Fin 3 => threeAtomLaw)[|countExcursions 3]
        {countsOfWord 3 (PlaneForest.breadthFirstIncrements [fork3])} =
      (bienaymeLaw threeAtomLaw)[|sizeEvent 3] {fork3.toLocallyFinite} :=
  ⟨fork3_left_atom, fork3_right_atom,
    cond_pi_countExcursions_singleton_breadthFirst_code threeAtomLaw fork3 fork3_size⟩

private def chain3Counts : Fin 3 → ℕ :=
  countsOfWord 3 (PlaneForest.breadthFirstIncrements [chain3])

private def fork3Counts : Fin 3 → ℕ :=
  countsOfWord 3 (PlaneForest.breadthFirstIncrements [fork3])

private theorem chain3Counts_zero : chain3Counts 0 = 1 := by
  unfold chain3Counts countsOfWord
  rw [chain3_bfs]
  norm_num

private theorem fork3Counts_zero : fork3Counts 0 = 2 := by
  unfold fork3Counts countsOfWord
  rw [fork3_bfs]
  norm_num

private theorem chain3Counts_mem : chain3Counts ∈ countExcursions 3 := by
  rw [← stepWord_mem_excursions_iff]
  change stepWord (countsOfWord 3 (PlaneForest.breadthFirstIncrements [chain3])) ∈ _
  rw [stepWord_countsOfWord_breadthFirstIncrements chain3 chain3_size]
  exact ⟨PlaneTree.isTreeExcursion_breadthFirstIncrements chain3,
    by rw [PlaneTree.length_breadthFirstIncrements_singleton, chain3_size]⟩

private theorem fork3Counts_mem : fork3Counts ∈ countExcursions 3 := by
  rw [← stepWord_mem_excursions_iff]
  change stepWord (countsOfWord 3 (PlaneForest.breadthFirstIncrements [fork3])) ∈ _
  rw [stepWord_countsOfWord_breadthFirstIncrements fork3 fork3_size]
  exact ⟨PlaneTree.isTreeExcursion_breadthFirstIncrements fork3,
    by rw [PlaneTree.length_breadthFirstIncrements_singleton, fork3_size]⟩

private theorem countExcursions3_cases {ω : Fin 3 → ℕ} (hω : ω ∈ countExcursions 3) :
    ω = chain3Counts ∨ ω = fork3Counts := by
  obtain ⟨t, ht, -⟩ :=
    (PlaneTree.isTreeExcursion_iff_existsUnique_breadthFirst (stepWord ω)).mp hω
  have hsize : t.size = 3 := by
    rw [← PlaneTree.length_breadthFirstIncrements_singleton, ht]
    simp [stepWord]
  have hcounts : countsOfWord 3 (PlaneForest.breadthFirstIncrements [t]) = ω := by
    rw [ht, countsOfWord_stepWord]
  rcases size3_cases t hsize with rfl | rfl
  · exact Or.inl hcounts.symm
  · exact Or.inr hcounts.symm

private theorem three_count_event_left :
    (Measure.pi fun _ : Fin 3 => threeAtomLaw)[|countExcursions 3] {ω | ω 0 = 2} =
      1 / 2 := by
  have hset : countExcursions 3 ∩ {ω : Fin 3 → ℕ | ω 0 = 2} = {fork3Counts} := by
    ext ω
    constructor
    · rintro ⟨hω, hA⟩
      rcases countExcursions3_cases hω with rfl | rfl
      · norm_num [chain3Counts_zero] at hA
      · simp
    · intro hω
      rw [Set.mem_singleton_iff] at hω
      subst ω
      exact ⟨fork3Counts_mem, fork3Counts_zero⟩
  rw [cond_apply (Set.to_countable _).measurableSet, hset, Measure.pi_singleton,
    ← walkWeight_stepWord (fun d => threeAtomLaw {d})]
  change _ * walkWeight (fun d => threeAtomLaw {d}) (stepWord
    (countsOfWord 3 (PlaneForest.breadthFirstIncrements [fork3]))) = _
  rw [stepWord_countsOfWord_breadthFirstIncrements fork3 fork3_size,
    PlaneTree.walkWeight_breadthFirstIncrements, fork3_weight, pi_countExcursions,
    three_size_mass, ← ENNReal.div_eq_inv_mul]
  exact three_conditioned_weight

private theorem three_count_event_right :
    (∑' t : {t : PlaneTree // t.size = 3},
      (bienaymeLaw threeAtomLaw)[|sizeEvent 3] {t.1.toLocallyFinite} *
        Set.indicator {ω : Fin 3 → ℕ | ω 0 = 2} 1
          (countsOfWord 3 (PlaneForest.breadthFirstIncrements [t.1]))) = 1 / 2 := by
  rw [tsum_size3]
  rw [chain3_right_atom, fork3_right_atom]
  change (1 / 2) * Set.indicator _ 1 chain3Counts +
    (1 / 2) * Set.indicator _ 1 fork3Counts = 1 / 2
  simp [Set.indicator, chain3Counts_zero, fork3Counts_zero]

example :
    (Measure.pi fun _ : Fin 3 => threeAtomLaw)[|countExcursions 3] {ω | ω 0 = 2} =
      ∑' t : {t : PlaneTree // t.size = 3},
        (bienaymeLaw threeAtomLaw)[|sizeEvent 3] {t.1.toLocallyFinite} *
          Set.indicator {ω : Fin 3 → ℕ | ω 0 = 2} 1
            (countsOfWord 3 (PlaneForest.breadthFirstIncrements [t.1])) :=
  cond_pi_countExcursions_apply_eq_tsum_breadthFirst threeAtomLaw _

private theorem three_word_event_left :
    (Measure.pi fun _ : Fin 3 => threeAtomLaw)[|countExcursions 3]
      (stepWord ⁻¹' {x : List ℤ | x.head? = some 1}) = 1 / 2 := by
  have hset : countExcursions 3 ∩
      stepWord ⁻¹' {x : List ℤ | x.head? = some 1} = {fork3Counts} := by
    ext ω
    constructor
    · rintro ⟨hω, hA⟩
      rcases countExcursions3_cases hω with rfl | rfl
      · exfalso
        change (stepWord chain3Counts).head? = some 1 at hA
        change (stepWord (countsOfWord 3
          (PlaneForest.breadthFirstIncrements [chain3]))).head? = some 1 at hA
        rw [stepWord_countsOfWord_breadthFirstIncrements chain3 chain3_size,
          chain3_bfs] at hA
        norm_num at hA
      · simp
    · intro hω
      rw [Set.mem_singleton_iff] at hω
      subst ω
      refine ⟨fork3Counts_mem, ?_⟩
      change (stepWord fork3Counts).head? = some 1
      change (stepWord (countsOfWord 3
        (PlaneForest.breadthFirstIncrements [fork3]))).head? = some 1
      rw [stepWord_countsOfWord_breadthFirstIncrements fork3 fork3_size, fork3_bfs]
      rfl
  rw [cond_apply (Set.to_countable _).measurableSet, hset, Measure.pi_singleton,
    ← walkWeight_stepWord (fun d => threeAtomLaw {d})]
  change _ * walkWeight (fun d => threeAtomLaw {d}) (stepWord
    (countsOfWord 3 (PlaneForest.breadthFirstIncrements [fork3]))) = _
  rw [stepWord_countsOfWord_breadthFirstIncrements fork3 fork3_size,
    PlaneTree.walkWeight_breadthFirstIncrements, fork3_weight, pi_countExcursions,
    three_size_mass, ← ENNReal.div_eq_inv_mul]
  exact three_conditioned_weight

private theorem three_word_event_right :
    (∑' t : {t : PlaneTree // t.size = 3},
      (bienaymeLaw threeAtomLaw)[|sizeEvent 3] {t.1.toLocallyFinite} *
        Set.indicator {x : List ℤ | x.head? = some 1} 1
          (PlaneForest.breadthFirstIncrements [t.1])) = 1 / 2 := by
  rw [tsum_size3, chain3_right_atom, fork3_right_atom, chain3_bfs, fork3_bfs]
  simp [Set.indicator]

example :
    (Measure.pi fun _ : Fin 3 => threeAtomLaw)[|countExcursions 3]
      (stepWord ⁻¹' {x : List ℤ | x.head? = some 1}) =
      ∑' t : {t : PlaneTree // t.size = 3},
        (bienaymeLaw threeAtomLaw)[|sizeEvent 3] {t.1.toLocallyFinite} *
          Set.indicator {x : List ℤ | x.head? = some 1} 1
            (PlaneForest.breadthFirstIncrements [t.1]) :=
  cond_pi_countExcursions_word_event_breadthFirst threeAtomLaw _

example :
    (Measure.pi fun _ : Fin 3 => threeAtomLaw)[|countExcursions 3] {chain3Counts} =
      ∑' t : {t : PlaneTree // t.size = 3},
        (bienaymeLaw threeAtomLaw)[|sizeEvent 3] {t.1.toLocallyFinite} *
          Set.indicator {chain3Counts} 1
            (countsOfWord 3 (PlaneForest.breadthFirstIncrements [t.1])) := by
  exact cond_pi_countExcursions_apply_eq_tsum_breadthFirst threeAtomLaw _

example :
    (Measure.pi fun _ : Fin 3 => threeAtomLaw)[|countExcursions 3] {fork3Counts} =
      ∑' t : {t : PlaneTree // t.size = 3},
        (bienaymeLaw threeAtomLaw)[|sizeEvent 3] {t.1.toLocallyFinite} *
          Set.indicator {fork3Counts} 1
            (countsOfWord 3 (PlaneForest.breadthFirstIncrements [t.1])) := by
  exact cond_pi_countExcursions_apply_eq_tsum_breadthFirst threeAtomLaw _

example :
    (Measure.pi fun _ : Fin 3 => threeAtomLaw)[|countExcursions 3]
      (stepWord ⁻¹' {[0, 0, -1]}) =
      ∑' t : {t : PlaneTree // t.size = 3},
        (bienaymeLaw threeAtomLaw)[|sizeEvent 3] {t.1.toLocallyFinite} *
          Set.indicator {[0, 0, -1]} 1
            (PlaneForest.breadthFirstIncrements [t.1]) := by
  rw [← chain3_bfs]
  exact cond_pi_countExcursions_word_event_breadthFirst threeAtomLaw _

example :
    (Measure.pi fun _ : Fin 3 => threeAtomLaw)[|countExcursions 3]
      (stepWord ⁻¹' {[1, -1, -1]}) =
      ∑' t : {t : PlaneTree // t.size = 3},
        (bienaymeLaw threeAtomLaw)[|sizeEvent 3] {t.1.toLocallyFinite} *
          Set.indicator {[1, -1, -1]} 1
            (PlaneForest.breadthFirstIncrements [t.1]) := by
  rw [← fork3_bfs]
  exact cond_pi_countExcursions_word_event_breadthFirst threeAtomLaw _

private theorem chain2_size : chain2.size = 2 := by simp [chain2]

private theorem chain2_bfs : PlaneForest.breadthFirstIncrements [chain2] = [0, -1] := by
  simp [chain2, PlaneTree.leaf, PlaneForest.breadthFirstIncrements,
    PlaneForest.breadthFirstDegrees]

private def chain2Counts : Fin 2 → ℕ := fun i => if i = 0 then 1 else 0

private theorem chain2_counts_code :
    countsOfWord 2 (PlaneForest.breadthFirstIncrements [chain2]) = chain2Counts := by
  rw [chain2_bfs]
  funext i
  fin_cases i <;> decide

private theorem chain2Counts_list : List.ofFn chain2Counts = [1, 0] := by decide

private theorem dirac_zero_size_mass_one :
    bienaymeLaw (Measure.dirac 0) (sizeEvent 1) = 1 := by
  classical
  rw [bienaymeLaw_sizeEvent, tsum_eq_single PlaneTree.leaf]
  · simp
  · intro t ht
    by_cases hsize : t.size = 1
    · exact (ht (eq_leaf_of_size_eq_one hsize)).elim
    · simp [hsize]

private theorem dirac_zero_size_mass_two :
    bienaymeLaw (Measure.dirac 0) (sizeEvent 2) = 0 := by
  classical
  rw [bienaymeLaw_sizeEvent, ENNReal.tsum_eq_zero]
  intro t
  by_cases ht : t.size = 2
  · rw [ite_eq_left ht, eq_chain2_of_size_eq_two ht]
    simp [chain2, PlaneTree.weight_node, PlaneTree.leaf]
  · simp [ht]

private theorem dirac_zero_leaf_left :
    (Measure.pi fun _ : Fin 1 => (Measure.dirac 0 : Measure ℕ))[|countExcursions 1]
      {countsOfWord 1 (PlaneForest.breadthFirstIncrements [PlaneTree.leaf])} = 1 := by
  have hw := stepWord_countsOfWord_breadthFirstIncrements (n := 1) PlaneTree.leaf (by simp)
  have hmem : countsOfWord 1 (PlaneForest.breadthFirstIncrements [PlaneTree.leaf]) ∈
      countExcursions 1 := by
    rw [← stepWord_mem_excursions_iff, hw]
    exact ⟨PlaneTree.isTreeExcursion_breadthFirstIncrements PlaneTree.leaf, by simp⟩
  rw [cond_pi_countExcursions_singleton, Set.indicator_of_mem hmem,
    ← walkWeight_stepWord (fun d => (Measure.dirac 0 : Measure ℕ) {d}), hw,
    PlaneTree.walkWeight_breadthFirstIncrements, PlaneTree.weight_leaf, pi_countExcursions,
    dirac_zero_size_mass_one]
  simp

private theorem dirac_zero_leaf_right :
    (bienaymeLaw (Measure.dirac 0))[|sizeEvent 1] {PlaneTree.leaf.toLocallyFinite} = 1 := by
  rw [cond_sizeEvent_singleton, ite_eq_left (by simp), PlaneTree.weight_leaf,
    dirac_zero_size_mass_one]
  simp

example :
    (Measure.pi fun _ : Fin 1 => (Measure.dirac 0 : Measure ℕ))[|countExcursions 1]
      {countsOfWord 1 (PlaneForest.breadthFirstIncrements [PlaneTree.leaf])} = 1 ∧
    (bienaymeLaw (Measure.dirac 0))[|sizeEvent 1] {PlaneTree.leaf.toLocallyFinite} = 1 ∧
    (Measure.pi fun _ : Fin 1 => (Measure.dirac 0 : Measure ℕ))[|countExcursions 1]
      {countsOfWord 1 (PlaneForest.breadthFirstIncrements [PlaneTree.leaf])} =
    (bienaymeLaw (Measure.dirac 0))[|sizeEvent 1] {PlaneTree.leaf.toLocallyFinite} :=
  ⟨dirac_zero_leaf_left, dirac_zero_leaf_right,
    cond_pi_countExcursions_singleton_breadthFirst_code (Measure.dirac 0)
      PlaneTree.leaf (by simp)⟩

private theorem dirac_zero_cond_size_two :
    (bienaymeLaw (Measure.dirac 0))[|sizeEvent 2] = 0 :=
  cond_sizeEvent_eq_zero (Measure.dirac 0) dirac_zero_size_mass_two

private theorem dirac_zero_chain2_left :
    (Measure.pi fun _ : Fin 2 => (Measure.dirac 0 : Measure ℕ))[|countExcursions 2]
      {chain2Counts} = 0 := by
  rw [← chain2_counts_code]
  have hzero := cond_pi_countExcursions_eq_zero (Measure.dirac 0) dirac_zero_size_mass_two
  rw [hzero]
  simp

private theorem dirac_zero_chain2_right :
    (bienaymeLaw (Measure.dirac 0))[|sizeEvent 2] {chain2.toLocallyFinite} = 0 := by
  rw [dirac_zero_cond_size_two]
  simp

example : Nonempty {t : PlaneTree // t.size = 2} := ⟨⟨chain2, chain2_size⟩⟩

example :
    (Measure.pi fun _ : Fin 2 => (Measure.dirac 0 : Measure ℕ))[|countExcursions 2]
      {chain2Counts} =
    (bienaymeLaw (Measure.dirac 0))[|sizeEvent 2] {chain2.toLocallyFinite} := by
  rw [← chain2_counts_code]
  exact cond_pi_countExcursions_singleton_breadthFirst_code (Measure.dirac 0) chain2 chain2_size

private theorem dirac_zero_count_sum_two (A : Set (Fin 2 → ℕ)) :
    (∑' t : {t : PlaneTree // t.size = 2},
      (bienaymeLaw (Measure.dirac 0))[|sizeEvent 2] {t.1.toLocallyFinite} *
        Set.indicator A 1 (countsOfWord 2 (PlaneForest.breadthFirstIncrements [t.1]))) = 0 := by
  rw [ENNReal.tsum_eq_zero]
  intro t
  rw [dirac_zero_cond_size_two]
  simp

private theorem dirac_zero_word_sum_two (A : Set (List ℤ)) :
    (∑' t : {t : PlaneTree // t.size = 2},
      (bienaymeLaw (Measure.dirac 0))[|sizeEvent 2] {t.1.toLocallyFinite} *
        Set.indicator A 1 (PlaneForest.breadthFirstIncrements [t.1])) = 0 := by
  rw [ENNReal.tsum_eq_zero]
  intro t
  rw [dirac_zero_cond_size_two]
  simp

private theorem size_zero_count_sides (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (A : Set (Fin 0 → ℕ)) :
    (Measure.pi fun _ : Fin 0 => μ)[|countExcursions 0] A = 0 ∧
      (∑' t : {t : PlaneTree // t.size = 0},
        (bienaymeLaw μ)[|sizeEvent 0] {t.1.toLocallyFinite} *
          Set.indicator A 1
            (countsOfWord 0 (PlaneForest.breadthFirstIncrements [t.1]))) = 0 := by
  have hmass : bienaymeLaw μ (sizeEvent 0) = 0 := by rw [sizeEvent_zero, measure_empty]
  constructor
  · rw [cond_pi_countExcursions_eq_zero μ hmass]
    simp
  · rw [ENNReal.tsum_eq_zero]
    intro t
    exact ((PlaneTree.size_pos t.1).ne' t.2).elim

private theorem size_zero_word_sides (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (A : Set (List ℤ)) :
    (Measure.pi fun _ : Fin 0 => μ)[|countExcursions 0] (stepWord ⁻¹' A) = 0 ∧
      (∑' t : {t : PlaneTree // t.size = 0},
        (bienaymeLaw μ)[|sizeEvent 0] {t.1.toLocallyFinite} *
          Set.indicator A 1 (PlaneForest.breadthFirstIncrements [t.1])) = 0 := by
  have hmass : bienaymeLaw μ (sizeEvent 0) = 0 := by rw [sizeEvent_zero, measure_empty]
  constructor
  · rw [cond_pi_countExcursions_eq_zero μ hmass]
    simp
  · rw [ENNReal.tsum_eq_zero]
    intro t
    exact ((PlaneTree.size_pos t.1).ne' t.2).elim

example (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    (Measure.pi fun _ : Fin 0 => μ)[|countExcursions 0] Set.univ =
      (∑' t : {t : PlaneTree // t.size = 0},
        (bienaymeLaw μ)[|sizeEvent 0] {t.1.toLocallyFinite} *
          Set.indicator Set.univ 1
            (countsOfWord 0 (PlaneForest.breadthFirstIncrements [t.1]))) ∧
    (Measure.pi fun _ : Fin 0 => μ)[|countExcursions 0] Set.univ = 0 ∧
      (∑' t : {t : PlaneTree // t.size = 0},
        (bienaymeLaw μ)[|sizeEvent 0] {t.1.toLocallyFinite} *
          Set.indicator Set.univ 1
            (countsOfWord 0 (PlaneForest.breadthFirstIncrements [t.1]))) = 0 :=
  ⟨cond_pi_countExcursions_apply_eq_tsum_breadthFirst μ Set.univ,
    (size_zero_count_sides μ Set.univ).1, (size_zero_count_sides μ Set.univ).2⟩

example (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    (Measure.pi fun _ : Fin 0 => μ)[|countExcursions 0] ∅ =
      (∑' t : {t : PlaneTree // t.size = 0},
        (bienaymeLaw μ)[|sizeEvent 0] {t.1.toLocallyFinite} *
          Set.indicator ∅ 1
            (countsOfWord 0 (PlaneForest.breadthFirstIncrements [t.1]))) ∧
    (Measure.pi fun _ : Fin 0 => μ)[|countExcursions 0] ∅ = 0 ∧
      (∑' t : {t : PlaneTree // t.size = 0},
        (bienaymeLaw μ)[|sizeEvent 0] {t.1.toLocallyFinite} *
          Set.indicator ∅ 1
            (countsOfWord 0 (PlaneForest.breadthFirstIncrements [t.1]))) = 0 :=
  ⟨cond_pi_countExcursions_apply_eq_tsum_breadthFirst μ ∅,
    (size_zero_count_sides μ ∅).1, (size_zero_count_sides μ ∅).2⟩

example (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    (Measure.pi fun _ : Fin 0 => μ)[|countExcursions 0] (stepWord ⁻¹' Set.univ) =
      (∑' t : {t : PlaneTree // t.size = 0},
        (bienaymeLaw μ)[|sizeEvent 0] {t.1.toLocallyFinite} *
          Set.indicator Set.univ 1 (PlaneForest.breadthFirstIncrements [t.1])) ∧
    (Measure.pi fun _ : Fin 0 => μ)[|countExcursions 0] (stepWord ⁻¹' Set.univ) = 0 ∧
      (∑' t : {t : PlaneTree // t.size = 0},
        (bienaymeLaw μ)[|sizeEvent 0] {t.1.toLocallyFinite} *
          Set.indicator Set.univ 1 (PlaneForest.breadthFirstIncrements [t.1])) = 0 :=
  ⟨cond_pi_countExcursions_word_event_breadthFirst μ Set.univ,
    (size_zero_word_sides μ Set.univ).1, (size_zero_word_sides μ Set.univ).2⟩

example (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    (Measure.pi fun _ : Fin 0 => μ)[|countExcursions 0] (stepWord ⁻¹' ∅) =
      (∑' t : {t : PlaneTree // t.size = 0},
        (bienaymeLaw μ)[|sizeEvent 0] {t.1.toLocallyFinite} *
          Set.indicator ∅ 1 (PlaneForest.breadthFirstIncrements [t.1])) ∧
    (Measure.pi fun _ : Fin 0 => μ)[|countExcursions 0] (stepWord ⁻¹' ∅) = 0 ∧
      (∑' t : {t : PlaneTree // t.size = 0},
        (bienaymeLaw μ)[|sizeEvent 0] {t.1.toLocallyFinite} *
          Set.indicator ∅ 1 (PlaneForest.breadthFirstIncrements [t.1])) = 0 :=
  ⟨cond_pi_countExcursions_word_event_breadthFirst μ ∅,
    (size_zero_word_sides μ ∅).1, (size_zero_word_sides μ ∅).2⟩

private def comparisonTree : PlaneTree := PlaneTree.node [chain2, chain2]
private def comparisonTree' : PlaneTree := PlaneTree.node [chain3, PlaneTree.leaf]

private theorem comparisonTree_size : comparisonTree.size = 5 := by
  simp [comparisonTree, chain2]

private theorem comparisonTree'_size : comparisonTree'.size = 5 := by
  simp [comparisonTree', chain3, chain2]

private theorem comparisonTree_dfs :
    comparisonTree.increments = [1, 0, -1, 0, -1] := by decide

private theorem comparisonTree_bfs :
    PlaneForest.breadthFirstIncrements [comparisonTree] = [1, 0, 0, -1, -1] := by
  simp [comparisonTree, chain2, PlaneTree.leaf, PlaneForest.breadthFirstIncrements,
    PlaneForest.breadthFirstDegrees]

private theorem comparisonTree'_dfs :
    comparisonTree'.increments = [1, 0, 0, -1, -1] := by decide

private theorem comparisonTree'_bfs :
    PlaneForest.breadthFirstIncrements [comparisonTree'] = [1, 0, -1, 0, -1] := by
  simp [comparisonTree', chain3, chain2, PlaneTree.leaf,
    PlaneForest.breadthFirstIncrements, PlaneForest.breadthFirstDegrees]

private theorem comparisonTree_ne : comparisonTree ≠ comparisonTree' := by
  intro h
  have hc := congrArg PlaneTree.increments h
  norm_num [comparisonTree_dfs, comparisonTree'_dfs] at hc

private theorem comparison_code :
    comparisonTree'.increments = PlaneForest.breadthFirstIncrements [comparisonTree] := by
  rw [comparisonTree'_dfs, comparisonTree_bfs]

private theorem comparisonTree_weight :
    PlaneTree.weight (fun d => threeAtomLaw {d}) comparisonTree =
      (1 / 3 : ℝ≥0∞) ^ 5 := by
  norm_num [comparisonTree, chain2, PlaneTree.weight_node, PlaneTree.leaf, threeAtomLaw,
    Measure.smul_apply, smul_eq_mul, Pi.single_apply]
  ring

private theorem comparisonTree'_weight :
    PlaneTree.weight (fun d => threeAtomLaw {d}) comparisonTree' =
      (1 / 3 : ℝ≥0∞) ^ 5 := by
  norm_num [comparisonTree', chain3, chain2, PlaneTree.weight_node, PlaneTree.leaf,
    threeAtomLaw, Measure.smul_apply, smul_eq_mul, Pi.single_apply]
  ring

private theorem comparison_atoms_agree :
    (bienaymeLaw threeAtomLaw)[|sizeEvent 5] {comparisonTree.toLocallyFinite} =
      (bienaymeLaw threeAtomLaw)[|sizeEvent 5] {comparisonTree'.toLocallyFinite} := by
  rw [cond_sizeEvent_singleton, ite_eq_left comparisonTree_size, comparisonTree_weight,
    cond_sizeEvent_singleton, ite_eq_left comparisonTree'_size, comparisonTree'_weight]

private def comparisonCounts : Fin 5 → ℕ :=
  countsOfWord 5 (PlaneForest.breadthFirstIncrements [comparisonTree])

private theorem comparison_left_sum :
    (∑' t : {t : PlaneTree // t.size = 5},
      (bienaymeLaw threeAtomLaw)[|sizeEvent 5] {t.1.toLocallyFinite} *
        Set.indicator {comparisonCounts} 1
          (countsOfWord 5 (PlaneForest.breadthFirstIncrements [t.1]))) =
      (bienaymeLaw threeAtomLaw)[|sizeEvent 5] {comparisonTree.toLocallyFinite} := by
  classical
  rw [tsum_eq_single ⟨comparisonTree, comparisonTree_size⟩]
  · simp [comparisonCounts]
  · intro t ht
    have hnot : countsOfWord 5 (PlaneForest.breadthFirstIncrements [t.1]) ∉
        ({comparisonCounts} : Set (Fin 5 → ℕ)) := by
      intro hmem
      have h : countsOfWord 5 (PlaneForest.breadthFirstIncrements [t.1]) =
          countsOfWord 5 (PlaneForest.breadthFirstIncrements [comparisonTree]) := hmem
      apply ht
      apply Subtype.ext
      apply PlaneTree.breadthFirstIncrements_injective
      change PlaneForest.breadthFirstIncrements [t.1] =
        PlaneForest.breadthFirstIncrements [comparisonTree]
      have hs := congrArg stepWord h
      rwa [stepWord_countsOfWord_breadthFirstIncrements t.1 t.2,
        stepWord_countsOfWord_breadthFirstIncrements comparisonTree comparisonTree_size] at hs
    rw [Set.indicator_of_notMem hnot, mul_zero]

private theorem comparison_right_sum :
    (∑' t : {t : PlaneTree // t.size = 5},
      (bienaymeLaw threeAtomLaw)[|sizeEvent 5] {t.1.toLocallyFinite} *
        Set.indicator {comparisonCounts} 1 (countsOfWord 5 t.1.increments)) =
      (bienaymeLaw threeAtomLaw)[|sizeEvent 5] {comparisonTree'.toLocallyFinite} := by
  classical
  rw [tsum_eq_single ⟨comparisonTree', comparisonTree'_size⟩]
  · rw [comparison_code]
    simp [comparisonCounts]
  · intro t ht
    have hnot : countsOfWord 5 t.1.increments ∉
        ({comparisonCounts} : Set (Fin 5 → ℕ)) := by
      intro hmem
      have h : countsOfWord 5 t.1.increments =
          countsOfWord 5 (PlaneForest.breadthFirstIncrements [comparisonTree]) := hmem
      apply ht
      apply Subtype.ext
      apply PlaneTree.increments_injective
      calc
        t.1.increments = stepWord (countsOfWord 5 t.1.increments) :=
          (stepWord_countsOfWord_increments t.1 t.2).symm
        _ = stepWord (countsOfWord 5
            (PlaneForest.breadthFirstIncrements [comparisonTree])) := congrArg stepWord h
        _ = PlaneForest.breadthFirstIncrements [comparisonTree] :=
          stepWord_countsOfWord_breadthFirstIncrements comparisonTree comparisonTree_size
        _ = comparisonTree'.increments := comparison_code.symm
    rw [Set.indicator_of_notMem hnot, mul_zero]

example :
    (∑' t : {t : PlaneTree // t.size = 5},
      (bienaymeLaw threeAtomLaw)[|sizeEvent 5] {t.1.toLocallyFinite} *
        Set.indicator {comparisonCounts} 1
          (countsOfWord 5 (PlaneForest.breadthFirstIncrements [t.1]))) =
      (bienaymeLaw threeAtomLaw)[|sizeEvent 5] {comparisonTree.toLocallyFinite} ∧
    (∑' t : {t : PlaneTree // t.size = 5},
      (bienaymeLaw threeAtomLaw)[|sizeEvent 5] {t.1.toLocallyFinite} *
        Set.indicator {comparisonCounts} 1 (countsOfWord 5 t.1.increments)) =
      (bienaymeLaw threeAtomLaw)[|sizeEvent 5] {comparisonTree'.toLocallyFinite} ∧
    (bienaymeLaw threeAtomLaw)[|sizeEvent 5] {comparisonTree.toLocallyFinite} =
      (bienaymeLaw threeAtomLaw)[|sizeEvent 5] {comparisonTree'.toLocallyFinite} ∧
    (∑' t : {t : PlaneTree // t.size = 5},
      (bienaymeLaw threeAtomLaw)[|sizeEvent 5] {t.1.toLocallyFinite} *
        Set.indicator {comparisonCounts} 1
          (countsOfWord 5 (PlaneForest.breadthFirstIncrements [t.1]))) =
      ∑' t : {t : PlaneTree // t.size = 5},
        (bienaymeLaw threeAtomLaw)[|sizeEvent 5] {t.1.toLocallyFinite} *
          Set.indicator {comparisonCounts} 1 (countsOfWord 5 t.1.increments) :=
  ⟨comparison_left_sum, comparison_right_sum, comparison_atoms_agree,
    conditioned_breadthFirst_depthFirst_count_events threeAtomLaw {comparisonCounts}⟩

end BGW.LocallyFinite
