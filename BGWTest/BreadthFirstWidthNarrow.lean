/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.BreadthFirstWidth

/-!
# Narrow checks for width and queue events under size conditioning

For the uniform offspring law on `{0, 1, 2}`, finite enumeration independently evaluates the
size-three chain and fork atoms and all the event masses used by the comparison theorems. Further
checks cover the word event, deterministic leaf offspring, null sizes, and the absence of a
measurable-space instance on finite plane trees.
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
private theorem chain3_queue : chain3.maxBreadthFirstQueue = 1 := by decide
private theorem fork3_queue : fork3.maxBreadthFirstQueue = 2 := by decide

private theorem chain3_width : chain3.treeWidth = 1 := by
  simp [chain3, chain2, PlaneTree.treeWidth, PlaneTree.treeHeight_eq_vertices_sup,
    PlaneTree.vertices_node, Finset.range_add_one, Finset.sup_insert,
    PlaneTree.generationSize_node_succ]

private theorem fork3_width : fork3.treeWidth = 2 := by
  simp [fork3, PlaneTree.treeWidth, PlaneTree.treeHeight_eq_vertices_sup,
    PlaneTree.vertices_node, Finset.range_add_one, Finset.sup_insert,
    PlaneTree.generationSize_node_succ]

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

private theorem chain3_atom :
    (bienaymeLaw threeAtomLaw)[|sizeEvent 3] {chain3.toLocallyFinite} = 1 / 2 := by
  rw [cond_sizeEvent_singleton, ite_eq_left chain3_size, chain3_weight, three_size_mass]
  exact three_conditioned_weight

private theorem fork3_atom :
    (bienaymeLaw threeAtomLaw)[|sizeEvent 3] {fork3.toLocallyFinite} = 1 / 2 := by
  rw [cond_sizeEvent_singleton, ite_eq_left fork3_size, fork3_weight, three_size_mass]
  exact three_conditioned_weight

private theorem cond_image_eq_tsum
    (μ : Measure ℕ) [IsProbabilityMeasure μ] {n : ℕ} (A : Set PlaneTree) :
    (bienaymeLaw μ)[|sizeEvent n] (PlaneTree.toLocallyFinite '' A) =
      ∑' t : {t : PlaneTree // t.size = n},
        (bienaymeLaw μ)[|sizeEvent n] {t.1.toLocallyFinite} *
          Set.indicator A 1 t.1 := by
  have hB : MeasurableSet (PlaneTree.toLocallyFinite '' A) :=
    ((Set.to_countable A).image _).measurableSet
  have hmeas : MeasurableSet (sizeEvent n ∩ PlaneTree.toLocallyFinite '' A) :=
    (measurableSet_sizeEvent n).inter hB
  have hsub : sizeEvent n ∩ PlaneTree.toLocallyFinite '' A ⊆
      {T | FiniteVertices T} := fun _ h => h.1.1
  have hrestrict : bienaymeLaw μ (sizeEvent n ∩ PlaneTree.toLocallyFinite '' A) =
      (bienaymeLaw μ).restrict {T | FiniteVertices T}
        (sizeEvent n ∩ PlaneTree.toLocallyFinite '' A) := by
    rw [Measure.restrict_apply hmeas, Set.inter_eq_left.mpr hsub]
  refine Eq.trans ?_ (tsum_subtype {t : PlaneTree | t.size = n}
    (fun t => (bienaymeLaw μ)[|sizeEvent n] {t.toLocallyFinite} *
      Set.indicator A 1 t)).symm
  rw [cond_apply (measurableSet_sizeEvent n), hrestrict,
    bienaymeLaw_restrict_finiteVertices, Measure.sum_apply _ hmeas, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun t => ?_
  rw [Measure.smul_apply, Measure.dirac_apply' _ hmeas, smul_eq_mul]
  by_cases ht : t.size = n
  · have htn : t ∈ {t : PlaneTree | t.size = n} := ht
    by_cases hA : t ∈ A
    · have hmem : t.toLocallyFinite ∈ sizeEvent n ∩ PlaneTree.toLocallyFinite '' A :=
        ⟨(toLocallyFinite_mem_sizeEvent_iff t n).mpr ht, ⟨t, hA, rfl⟩⟩
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem htn,
        Set.indicator_of_mem hA, cond_sizeEvent_singleton, ite_eq_left ht,
        ENNReal.div_eq_inv_mul]
      simp only [Pi.one_apply, mul_one]
    · have hnB : t.toLocallyFinite ∉ PlaneTree.toLocallyFinite '' A := by
        rintro ⟨s, hs, hst⟩
        apply hA
        have h : s = t := PlaneTree.toLocallyFinite_injective hst
        exact h ▸ hs
      have hnmem : t.toLocallyFinite ∉ sizeEvent n ∩ PlaneTree.toLocallyFinite '' A :=
        fun h => hnB h.2
      rw [Set.indicator_of_notMem hnmem, Set.indicator_of_mem htn,
        Set.indicator_of_notMem hA]
      simp only [mul_zero]
  · have hns : t.toLocallyFinite ∉ sizeEvent n := fun h =>
      ht ((toLocallyFinite_mem_sizeEvent_iff t n).mp h)
    have hnmem : t.toLocallyFinite ∉ sizeEvent n ∩ PlaneTree.toLocallyFinite '' A :=
      fun h => hns h.1
    rw [Set.indicator_of_notMem hnmem,
      Set.indicator_of_notMem (s := {t : PlaneTree | t.size = n}) ht]
    simp only [mul_zero]

private theorem three_tree_event (A : Set PlaneTree) :
    (bienaymeLaw threeAtomLaw)[|sizeEvent 3] (PlaneTree.toLocallyFinite '' A) =
      (1 / 2 : ℝ≥0∞) * Set.indicator A 1 chain3 +
        (1 / 2 : ℝ≥0∞) * Set.indicator A 1 fork3 := by
  rw [cond_image_eq_tsum, tsum_size3, chain3_atom, fork3_atom]

private theorem three_bfs_event (A : Set PlaneTree) :
    (Measure.pi fun _ : Fin 3 => threeAtomLaw)[|countExcursions 3]
        (stepWord ⁻¹' ((fun t : PlaneTree => PlaneForest.breadthFirstIncrements [t]) '' A)) =
      (1 / 2 : ℝ≥0∞) * Set.indicator
          ((fun t : PlaneTree => PlaneForest.breadthFirstIncrements [t]) '' A) 1
          (PlaneForest.breadthFirstIncrements [chain3]) +
        (1 / 2 : ℝ≥0∞) * Set.indicator
          ((fun t : PlaneTree => PlaneForest.breadthFirstIncrements [t]) '' A) 1
          (PlaneForest.breadthFirstIncrements [fork3]) := by
  rw [cond_pi_countExcursions_word_event_breadthFirst, tsum_size3, chain3_atom, fork3_atom]

private theorem bfs_mem_image_iff (A : Set PlaneTree) (t : PlaneTree) :
    PlaneForest.breadthFirstIncrements [t] ∈
        (fun s : PlaneTree => PlaneForest.breadthFirstIncrements [s]) '' A ↔ t ∈ A := by
  constructor
  · rintro ⟨s, hs, hst⟩
    have h : s = t := PlaneTree.breadthFirstIncrements_injective hst
    exact h ▸ hs
  · exact fun ht => ⟨t, ht, rfl⟩

private theorem queue_mass_two :
    (bienaymeLaw threeAtomLaw)[|sizeEvent 3]
        (PlaneTree.toLocallyFinite '' {t | 2 ≤ t.maxBreadthFirstQueue}) = 1 / 2 := by
  rw [three_tree_event]
  simp [Set.indicator, chain3_queue, fork3_queue]

private theorem queue_mass_three :
    (bienaymeLaw threeAtomLaw)[|sizeEvent 3]
        (PlaneTree.toLocallyFinite '' {t | 3 ≤ t.maxBreadthFirstQueue}) = 0 := by
  rw [three_tree_event]
  simp [Set.indicator, chain3_queue, fork3_queue]

private theorem queue_mass_four :
    (bienaymeLaw threeAtomLaw)[|sizeEvent 3]
        (PlaneTree.toLocallyFinite '' {t | 4 ≤ t.maxBreadthFirstQueue}) = 0 := by
  rw [three_tree_event]
  simp [Set.indicator, chain3_queue, fork3_queue]

private theorem queue_mass_five :
    (bienaymeLaw threeAtomLaw)[|sizeEvent 3]
        (PlaneTree.toLocallyFinite '' {t | 5 ≤ t.maxBreadthFirstQueue}) = 0 := by
  rw [three_tree_event]
  simp [Set.indicator, chain3_queue, fork3_queue]

private theorem width_mass_two :
    (bienaymeLaw threeAtomLaw)[|sizeEvent 3]
        (PlaneTree.toLocallyFinite '' {t | 2 ≤ t.treeWidth}) = 1 / 2 := by
  rw [three_tree_event]
  simp [Set.indicator, chain3_width, fork3_width]

private theorem width_mass_three :
    (bienaymeLaw threeAtomLaw)[|sizeEvent 3]
        (PlaneTree.toLocallyFinite '' {t | 3 ≤ t.treeWidth}) = 0 := by
  rw [three_tree_event]
  simp [Set.indicator, chain3_width, fork3_width]

private theorem width_mass_four :
    (bienaymeLaw threeAtomLaw)[|sizeEvent 3]
        (PlaneTree.toLocallyFinite '' {t | 4 ≤ t.treeWidth}) = 0 := by
  rw [three_tree_event]
  simp [Set.indicator, chain3_width, fork3_width]

private theorem width_mass_five :
    (bienaymeLaw threeAtomLaw)[|sizeEvent 3]
        (PlaneTree.toLocallyFinite '' {t | 5 ≤ t.treeWidth}) = 0 := by
  rw [three_tree_event]
  simp [Set.indicator, chain3_width, fork3_width]

private theorem two_width_mass_two :
    (bienaymeLaw threeAtomLaw)[|sizeEvent 3]
        (PlaneTree.toLocallyFinite '' {t | 2 ≤ 2 * t.treeWidth}) = 1 := by
  rw [three_tree_event]
  simp [Set.indicator, chain3_width, fork3_width]
  calc
    (2 : ℝ≥0∞)⁻¹ + 2⁻¹ = 2 * 2⁻¹ := by ring
    _ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

private theorem two_width_mass_three :
    (bienaymeLaw threeAtomLaw)[|sizeEvent 3]
        (PlaneTree.toLocallyFinite '' {t | 3 ≤ 2 * t.treeWidth}) = 1 / 2 := by
  rw [three_tree_event]
  simp [Set.indicator, chain3_width, fork3_width]

private theorem two_width_mass_four :
    (bienaymeLaw threeAtomLaw)[|sizeEvent 3]
        (PlaneTree.toLocallyFinite '' {t | 4 ≤ 2 * t.treeWidth}) = 1 / 2 := by
  rw [three_tree_event]
  simp [Set.indicator, chain3_width, fork3_width]

private theorem two_width_mass_five :
    (bienaymeLaw threeAtomLaw)[|sizeEvent 3]
        (PlaneTree.toLocallyFinite '' {t | 5 ≤ 2 * t.treeWidth}) = 0 := by
  rw [three_tree_event]
  simp [Set.indicator, chain3_width, fork3_width]

private theorem bfs_queue_mass_two :
    (Measure.pi fun _ : Fin 3 => threeAtomLaw)[|countExcursions 3]
        (stepWord ⁻¹' ((fun t : PlaneTree => PlaneForest.breadthFirstIncrements [t]) ''
          {t | 2 ≤ t.maxBreadthFirstQueue})) = 1 / 2 := by
  rw [three_bfs_event]
  simp only [Set.indicator]
  simp only [bfs_mem_image_iff]
  norm_num [chain3_queue, fork3_queue]

private theorem bfs_queue_mass_three :
    (Measure.pi fun _ : Fin 3 => threeAtomLaw)[|countExcursions 3]
        (stepWord ⁻¹' ((fun t : PlaneTree => PlaneForest.breadthFirstIncrements [t]) ''
          {t | 3 ≤ t.maxBreadthFirstQueue})) = 0 := by
  rw [three_bfs_event]
  simp only [Set.indicator]
  simp only [bfs_mem_image_iff]
  norm_num [chain3_queue, fork3_queue]

private theorem bfs_queue_mass_four :
    (Measure.pi fun _ : Fin 3 => threeAtomLaw)[|countExcursions 3]
        (stepWord ⁻¹' ((fun t : PlaneTree => PlaneForest.breadthFirstIncrements [t]) ''
          {t | 4 ≤ t.maxBreadthFirstQueue})) = 0 := by
  rw [three_bfs_event]
  simp only [Set.indicator]
  simp only [bfs_mem_image_iff]
  norm_num [chain3_queue, fork3_queue]

private theorem bfs_queue_mass_five :
    (Measure.pi fun _ : Fin 3 => threeAtomLaw)[|countExcursions 3]
        (stepWord ⁻¹' ((fun t : PlaneTree => PlaneForest.breadthFirstIncrements [t]) ''
          {t | 5 ≤ t.maxBreadthFirstQueue})) = 0 := by
  rw [three_bfs_event]
  simp only [Set.indicator]
  simp only [bfs_mem_image_iff]
  norm_num [chain3_queue, fork3_queue]

example :
    (Measure.pi fun _ : Fin 3 => threeAtomLaw)[|countExcursions 3]
        (stepWord ⁻¹' ((fun t : PlaneTree => PlaneForest.breadthFirstIncrements [t]) ''
          {t | 2 ≤ t.maxBreadthFirstQueue})) =
      (bienaymeLaw threeAtomLaw)[|sizeEvent 3]
        (PlaneTree.toLocallyFinite '' {t | 2 ≤ t.maxBreadthFirstQueue}) :=
  cond_pi_countExcursions_breadthFirst_tree_event threeAtomLaw _

example :
    (bienaymeLaw threeAtomLaw)[|sizeEvent 3]
        (PlaneTree.toLocallyFinite '' {t | 2 ≤ t.maxBreadthFirstQueue}) =
      (Measure.pi fun _ : Fin 3 => threeAtomLaw)[|countExcursions 3]
        {ω | ∃ i < 3, (2 : ℤ) ≤ ((stepWord ω).take i).sum + 1} :=
  cond_sizeEvent_queue_ge_eq_cond_pi_countExcursions threeAtomLaw 2

example :
    (Measure.pi fun _ : Fin 3 => threeAtomLaw)[|countExcursions 3]
        (stepWord ⁻¹' {w | ∃ i < 3, (2 : ℤ) ≤ (w.take i).sum + 1}) =
      ∑' t : {t : PlaneTree // t.size = 3},
        (bienaymeLaw threeAtomLaw)[|sizeEvent 3] {t.1.toLocallyFinite} *
          Set.indicator {w | ∃ i < 3, (2 : ℤ) ≤ (w.take i).sum + 1} 1
            (PlaneForest.breadthFirstIncrements [t.1]) :=
  cond_pi_countExcursions_word_event_breadthFirst threeAtomLaw _

example : [1, -1, -1] ∈ {w : List ℤ | ∃ i < 3, (2 : ℤ) ≤ (w.take i).sum + 1} := by
  exact ⟨1, by norm_num, by norm_num⟩

example : [0, 0, -1] ∉ {w : List ℤ | ∃ i < 3, (2 : ℤ) ≤ (w.take i).sum + 1} := by
  rintro ⟨i, hi, hx⟩
  interval_cases i <;> norm_num at hx

example :
    (bienaymeLaw threeAtomLaw)[|sizeEvent 3]
        (PlaneTree.toLocallyFinite '' {t | 2 ≤ t.maxBreadthFirstQueue}) ≤
      (bienaymeLaw threeAtomLaw)[|sizeEvent 3]
        (PlaneTree.toLocallyFinite '' {t | 2 ≤ 2 * t.treeWidth}) := by
  simpa only [queue_mass_two, two_width_mass_two] using
    cond_sizeEvent_queue_le_two_mul_width threeAtomLaw (n := 3) 2

example :
    (bienaymeLaw threeAtomLaw)[|sizeEvent 3]
        (PlaneTree.toLocallyFinite '' {t | 2 ≤ t.treeWidth}) ≤
      (bienaymeLaw threeAtomLaw)[|sizeEvent 3]
        (PlaneTree.toLocallyFinite '' {t | 2 ≤ t.maxBreadthFirstQueue}) := by
  simpa only [width_mass_two, queue_mass_two] using
    cond_sizeEvent_width_le_queue threeAtomLaw (n := 3) 2

example :
    (Measure.pi fun _ : Fin 3 => threeAtomLaw)[|countExcursions 3]
        (stepWord ⁻¹' ((fun t : PlaneTree => PlaneForest.breadthFirstIncrements [t]) ''
          {t | 2 ≤ t.maxBreadthFirstQueue})) ≤
      (bienaymeLaw threeAtomLaw)[|sizeEvent 3]
        (PlaneTree.toLocallyFinite '' {t | 2 ≤ 2 * t.treeWidth}) := by
  simpa only [bfs_queue_mass_two, two_width_mass_two] using
    cond_pi_countExcursions_breadthFirst_queue_le_two_mul_width threeAtomLaw (n := 3) 2

example :
    (bienaymeLaw threeAtomLaw)[|sizeEvent 3]
        (PlaneTree.toLocallyFinite '' {t | 2 ≤ t.treeWidth}) ≤
      (Measure.pi fun _ : Fin 3 => threeAtomLaw)[|countExcursions 3]
        (stepWord ⁻¹' ((fun t : PlaneTree => PlaneForest.breadthFirstIncrements [t]) ''
          {t | 2 ≤ t.maxBreadthFirstQueue})) := by
  simpa only [width_mass_two, bfs_queue_mass_two] using
    cond_pi_countExcursions_width_le_breadthFirst_queue threeAtomLaw (n := 3) 2

example :
    (bienaymeLaw threeAtomLaw)[|sizeEvent 3]
        (PlaneTree.toLocallyFinite '' {t | 3 ≤ t.maxBreadthFirstQueue}) ≤
      (bienaymeLaw threeAtomLaw)[|sizeEvent 3]
        (PlaneTree.toLocallyFinite '' {t | 3 ≤ 2 * t.treeWidth}) := by
  simpa only [queue_mass_three, two_width_mass_three] using
    cond_sizeEvent_queue_le_two_mul_width threeAtomLaw (n := 3) 3

example :
    (bienaymeLaw threeAtomLaw)[|sizeEvent 3]
        (PlaneTree.toLocallyFinite '' {t | 3 ≤ t.treeWidth}) ≤
      (bienaymeLaw threeAtomLaw)[|sizeEvent 3]
        (PlaneTree.toLocallyFinite '' {t | 3 ≤ t.maxBreadthFirstQueue}) := by
  simpa only [width_mass_three, queue_mass_three] using
    cond_sizeEvent_width_le_queue threeAtomLaw (n := 3) 3

example :
    (Measure.pi fun _ : Fin 3 => threeAtomLaw)[|countExcursions 3]
        (stepWord ⁻¹' ((fun t : PlaneTree => PlaneForest.breadthFirstIncrements [t]) ''
          {t | 3 ≤ t.maxBreadthFirstQueue})) ≤
      (bienaymeLaw threeAtomLaw)[|sizeEvent 3]
        (PlaneTree.toLocallyFinite '' {t | 3 ≤ 2 * t.treeWidth}) := by
  simpa only [bfs_queue_mass_three, two_width_mass_three] using
    cond_pi_countExcursions_breadthFirst_queue_le_two_mul_width threeAtomLaw (n := 3) 3

example :
    (bienaymeLaw threeAtomLaw)[|sizeEvent 3]
        (PlaneTree.toLocallyFinite '' {t | 3 ≤ t.treeWidth}) ≤
      (Measure.pi fun _ : Fin 3 => threeAtomLaw)[|countExcursions 3]
        (stepWord ⁻¹' ((fun t : PlaneTree => PlaneForest.breadthFirstIncrements [t]) ''
          {t | 3 ≤ t.maxBreadthFirstQueue})) := by
  simpa only [width_mass_three, bfs_queue_mass_three] using
    cond_pi_countExcursions_width_le_breadthFirst_queue threeAtomLaw (n := 3) 3

example :
    (bienaymeLaw threeAtomLaw)[|sizeEvent 3]
        (PlaneTree.toLocallyFinite '' {t | 4 ≤ t.maxBreadthFirstQueue}) ≤
      (bienaymeLaw threeAtomLaw)[|sizeEvent 3]
        (PlaneTree.toLocallyFinite '' {t | 4 ≤ 2 * t.treeWidth}) := by
  simpa only [queue_mass_four, two_width_mass_four] using
    cond_sizeEvent_queue_le_two_mul_width threeAtomLaw (n := 3) 4

example :
    (bienaymeLaw threeAtomLaw)[|sizeEvent 3]
        (PlaneTree.toLocallyFinite '' {t | 4 ≤ t.treeWidth}) ≤
      (bienaymeLaw threeAtomLaw)[|sizeEvent 3]
        (PlaneTree.toLocallyFinite '' {t | 4 ≤ t.maxBreadthFirstQueue}) := by
  simpa only [width_mass_four, queue_mass_four] using
    cond_sizeEvent_width_le_queue threeAtomLaw (n := 3) 4

example :
    (Measure.pi fun _ : Fin 3 => threeAtomLaw)[|countExcursions 3]
        (stepWord ⁻¹' ((fun t : PlaneTree => PlaneForest.breadthFirstIncrements [t]) ''
          {t | 4 ≤ t.maxBreadthFirstQueue})) ≤
      (bienaymeLaw threeAtomLaw)[|sizeEvent 3]
        (PlaneTree.toLocallyFinite '' {t | 4 ≤ 2 * t.treeWidth}) := by
  simpa only [bfs_queue_mass_four, two_width_mass_four] using
    cond_pi_countExcursions_breadthFirst_queue_le_two_mul_width threeAtomLaw (n := 3) 4

example :
    (bienaymeLaw threeAtomLaw)[|sizeEvent 3]
        (PlaneTree.toLocallyFinite '' {t | 4 ≤ t.treeWidth}) ≤
      (Measure.pi fun _ : Fin 3 => threeAtomLaw)[|countExcursions 3]
        (stepWord ⁻¹' ((fun t : PlaneTree => PlaneForest.breadthFirstIncrements [t]) ''
          {t | 4 ≤ t.maxBreadthFirstQueue})) := by
  simpa only [width_mass_four, bfs_queue_mass_four] using
    cond_pi_countExcursions_width_le_breadthFirst_queue threeAtomLaw (n := 3) 4

example :
    (bienaymeLaw threeAtomLaw)[|sizeEvent 3]
        (PlaneTree.toLocallyFinite '' {t | 5 ≤ t.maxBreadthFirstQueue}) ≤
      (bienaymeLaw threeAtomLaw)[|sizeEvent 3]
        (PlaneTree.toLocallyFinite '' {t | 5 ≤ 2 * t.treeWidth}) := by
  simpa only [queue_mass_five, two_width_mass_five] using
    cond_sizeEvent_queue_le_two_mul_width threeAtomLaw (n := 3) 5

example :
    (bienaymeLaw threeAtomLaw)[|sizeEvent 3]
        (PlaneTree.toLocallyFinite '' {t | 5 ≤ t.treeWidth}) ≤
      (bienaymeLaw threeAtomLaw)[|sizeEvent 3]
        (PlaneTree.toLocallyFinite '' {t | 5 ≤ t.maxBreadthFirstQueue}) := by
  simpa only [width_mass_five, queue_mass_five] using
    cond_sizeEvent_width_le_queue threeAtomLaw (n := 3) 5

example :
    (Measure.pi fun _ : Fin 3 => threeAtomLaw)[|countExcursions 3]
        (stepWord ⁻¹' ((fun t : PlaneTree => PlaneForest.breadthFirstIncrements [t]) ''
          {t | 5 ≤ t.maxBreadthFirstQueue})) ≤
      (bienaymeLaw threeAtomLaw)[|sizeEvent 3]
        (PlaneTree.toLocallyFinite '' {t | 5 ≤ 2 * t.treeWidth}) := by
  simpa only [bfs_queue_mass_five, two_width_mass_five] using
    cond_pi_countExcursions_breadthFirst_queue_le_two_mul_width threeAtomLaw (n := 3) 5

example :
    (bienaymeLaw threeAtomLaw)[|sizeEvent 3]
        (PlaneTree.toLocallyFinite '' {t | 5 ≤ t.treeWidth}) ≤
      (Measure.pi fun _ : Fin 3 => threeAtomLaw)[|countExcursions 3]
        (stepWord ⁻¹' ((fun t : PlaneTree => PlaneForest.breadthFirstIncrements [t]) ''
          {t | 5 ≤ t.maxBreadthFirstQueue})) := by
  simpa only [width_mass_five, bfs_queue_mass_five] using
    cond_pi_countExcursions_width_le_breadthFirst_queue threeAtomLaw (n := 3) 5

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

private theorem dirac_zero_leaf :
    (bienaymeLaw (Measure.dirac 0))[|sizeEvent 1] {PlaneTree.leaf.toLocallyFinite} = 1 := by
  rw [cond_sizeEvent_singleton, ite_eq_left (by simp), PlaneTree.weight_leaf,
    dirac_zero_size_mass_one]
  simp

private theorem dirac_zero_queue_mass_two :
    (bienaymeLaw (Measure.dirac 0))[|sizeEvent 1]
        (PlaneTree.toLocallyFinite '' {t | 2 ≤ t.maxBreadthFirstQueue}) = 0 := by
  classical
  rw [cond_image_eq_tsum, tsum_eq_single ⟨PlaneTree.leaf, by simp⟩]
  · rw [dirac_zero_leaf]
    simp [Set.indicator]
  · intro t ht
    exact (ht (Subtype.ext (eq_leaf_of_size_eq_one t.2))).elim

private theorem dirac_zero_two_width_mass_two :
    (bienaymeLaw (Measure.dirac 0))[|sizeEvent 1]
        (PlaneTree.toLocallyFinite '' {t | 2 ≤ 2 * t.treeWidth}) = 1 := by
  classical
  rw [cond_image_eq_tsum, tsum_eq_single ⟨PlaneTree.leaf, by simp⟩]
  · rw [dirac_zero_leaf]
    simp [Set.indicator]
  · intro t ht
    exact (ht (Subtype.ext (eq_leaf_of_size_eq_one t.2))).elim

example :
    (bienaymeLaw (Measure.dirac 0))[|sizeEvent 1]
        (PlaneTree.toLocallyFinite '' {t | 2 ≤ t.maxBreadthFirstQueue}) <
      (bienaymeLaw (Measure.dirac 0))[|sizeEvent 1]
        (PlaneTree.toLocallyFinite '' {t | 2 ≤ 2 * t.treeWidth}) := by
  rw [dirac_zero_queue_mass_two, dirac_zero_two_width_mass_two]
  norm_num

private theorem dirac_zero_cond_size_two :
    (bienaymeLaw (Measure.dirac 0))[|sizeEvent 2] = 0 :=
  cond_sizeEvent_eq_zero (Measure.dirac 0) dirac_zero_size_mass_two

example : Nonempty {t : PlaneTree // t.size = 2} := ⟨⟨chain2, by simp [chain2]⟩⟩

example :
    (Measure.pi fun _ : Fin 2 => (Measure.dirac 0 : Measure ℕ))[|countExcursions 2]
        (stepWord ⁻¹' ((fun t : PlaneTree => PlaneForest.breadthFirstIncrements [t]) ''
          {t | 2 ≤ t.maxBreadthFirstQueue})) =
      (bienaymeLaw (Measure.dirac 0))[|sizeEvent 2]
        (PlaneTree.toLocallyFinite '' {t | 2 ≤ t.maxBreadthFirstQueue}) :=
  cond_pi_countExcursions_breadthFirst_tree_event (Measure.dirac 0) _

example :
    (Measure.pi fun _ : Fin 2 => (Measure.dirac 0 : Measure ℕ))[|countExcursions 2]
        (stepWord ⁻¹' ((fun t : PlaneTree => PlaneForest.breadthFirstIncrements [t]) ''
          {t | 2 ≤ t.maxBreadthFirstQueue})) = 0 ∧
      (bienaymeLaw (Measure.dirac 0))[|sizeEvent 2]
        (PlaneTree.toLocallyFinite '' {t | 2 ≤ t.maxBreadthFirstQueue}) = 0 := by
  rw [cond_pi_countExcursions_eq_zero (Measure.dirac 0) dirac_zero_size_mass_two,
    dirac_zero_cond_size_two]
  simp

example
    (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    (Measure.pi fun _ : Fin 0 => μ)[|countExcursions 0]
        (stepWord ⁻¹' ((fun t : PlaneTree => PlaneForest.breadthFirstIncrements [t]) ''
          {t | 2 ≤ t.maxBreadthFirstQueue})) =
      (bienaymeLaw μ)[|sizeEvent 0]
        (PlaneTree.toLocallyFinite '' {t | 2 ≤ t.maxBreadthFirstQueue}) :=
  cond_pi_countExcursions_breadthFirst_tree_event μ _

example (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    (bienaymeLaw μ)[|sizeEvent 0]
        (PlaneTree.toLocallyFinite '' {t | 2 ≤ t.maxBreadthFirstQueue}) =
      (Measure.pi fun _ : Fin 0 => μ)[|countExcursions 0]
        {ω | ∃ i < 0, (2 : ℤ) ≤ ((stepWord ω).take i).sum + 1} :=
  cond_sizeEvent_queue_ge_eq_cond_pi_countExcursions μ 2

example (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    (bienaymeLaw μ)[|sizeEvent 0]
        (PlaneTree.toLocallyFinite '' {t | 2 ≤ t.maxBreadthFirstQueue}) ≤
      (bienaymeLaw μ)[|sizeEvent 0]
        (PlaneTree.toLocallyFinite '' {t | 2 ≤ 2 * t.treeWidth}) :=
  cond_sizeEvent_queue_le_two_mul_width μ 2

example (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    (bienaymeLaw μ)[|sizeEvent 0]
        (PlaneTree.toLocallyFinite '' {t | 2 ≤ t.treeWidth}) ≤
      (bienaymeLaw μ)[|sizeEvent 0]
        (PlaneTree.toLocallyFinite '' {t | 2 ≤ t.maxBreadthFirstQueue}) :=
  cond_sizeEvent_width_le_queue μ 2

example (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    (Measure.pi fun _ : Fin 0 => μ)[|countExcursions 0]
        (stepWord ⁻¹' ((fun t : PlaneTree => PlaneForest.breadthFirstIncrements [t]) ''
          {t | 2 ≤ t.maxBreadthFirstQueue})) ≤
      (bienaymeLaw μ)[|sizeEvent 0]
        (PlaneTree.toLocallyFinite '' {t | 2 ≤ 2 * t.treeWidth}) :=
  cond_pi_countExcursions_breadthFirst_queue_le_two_mul_width μ 2

example (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    (bienaymeLaw μ)[|sizeEvent 0]
        (PlaneTree.toLocallyFinite '' {t | 2 ≤ t.treeWidth}) ≤
      (Measure.pi fun _ : Fin 0 => μ)[|countExcursions 0]
        (stepWord ⁻¹' ((fun t : PlaneTree => PlaneForest.breadthFirstIncrements [t]) ''
          {t | 2 ≤ t.maxBreadthFirstQueue})) :=
  cond_pi_countExcursions_width_le_breadthFirst_queue μ 2

example (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    (bienaymeLaw μ)[|sizeEvent 0]
        (PlaneTree.toLocallyFinite '' {t | 2 ≤ t.maxBreadthFirstQueue}) = 0 ∧
      (bienaymeLaw μ)[|sizeEvent 0]
        (PlaneTree.toLocallyFinite '' {t | 2 ≤ t.treeWidth}) = 0 ∧
      (bienaymeLaw μ)[|sizeEvent 0]
        (PlaneTree.toLocallyFinite '' {t | 2 ≤ 2 * t.treeWidth}) = 0 ∧
      (Measure.pi fun _ : Fin 0 => μ)[|countExcursions 0]
        (stepWord ⁻¹' ((fun t : PlaneTree => PlaneForest.breadthFirstIncrements [t]) ''
          {t | 2 ≤ t.maxBreadthFirstQueue})) = 0 ∧
      (Measure.pi fun _ : Fin 0 => μ)[|countExcursions 0]
        {ω | ∃ i < 0, (2 : ℤ) ≤ ((stepWord ω).take i).sum + 1} = 0 := by
  have hmass : bienaymeLaw μ (sizeEvent 0) = 0 := by rw [sizeEvent_zero, measure_empty]
  rw [cond_sizeEvent_eq_zero μ hmass, cond_pi_countExcursions_eq_zero μ hmass]
  simp

example : True := by
  fail_if_success have _inst : MeasurableSpace BGW.PlaneTree := inferInstance
  trivial

end BGW.LocallyFinite
