/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.ForestHeight
public import BGW.Tree.ForestCycle
public import BGW.LocallyFinite.Atoms

/-!
# Finite-forest size events

A finite forest has a fixed number of components and a total number of vertices. The product
BGW law of a forest gives its size event the corresponding finite forest weight, including the
convention that an empty forest has weight one exactly at size zero. This product-mass identity
identifies the forest-size probability used in Kemperman's formula in [Kortchemski2012]; that
formula also contains the walk endpoint probability and the factor `j / p`.
-/

@[expose] public section

namespace BGW.LocallyFinite

open Filter MeasureTheory ProbabilityTheory
open BGW
open scoped ENNReal BigOperators Topology

/-- A forest of `j` finite trees with `p` vertices in total. -/
def forestSizeEvent (j p : ℕ) : Set (Fin j → Tree) :=
  {F | ∃ ts : Fin j → PlaneTree, (∑ i, (ts i).size = p) ∧
    F = fun i => (ts i).toLocallyFinite}

/-- The finite-forest size event is measurable. -/
theorem measurableSet_forestSizeEvent (j p : ℕ) : MeasurableSet (forestSizeEvent j p) := by
  let e : (Fin j → PlaneTree) → (Fin j → Tree) := fun ts i => (ts i).toLocallyFinite
  rw [show forestSizeEvent j p = e '' {ts | ∑ i, (ts i).size = p} by
    ext F
    constructor
    · rintro ⟨ts, hts, rfl⟩
      exact ⟨ts, hts, rfl⟩
    · rintro ⟨ts, hts, rfl⟩
      exact ⟨ts, hts, rfl⟩]
  exact (Set.to_countable _).image _ |>.measurableSet

private theorem forestWeight_eq_tsum_fin (p : ℕ → ℝ≥0∞) (j n : ℕ) :
    forestWeight p j n = ∑' ts : Fin j → PlaneTree,
      if (∑ i, (ts i).size) = n then ∏ i, PlaneTree.weight p (ts i) else 0 := by
  unfold forestWeight
  rw [← List.equivSigmaTuple.symm.tsum_eq, ENNReal.tsum_sigma']
  have h : ∀ k : ℕ, (∑' ts : Fin k → PlaneTree,
      if (List.ofFn ts).length = j ∧ PlaneForest.size (List.ofFn ts) = n then
        ((List.ofFn ts).map (PlaneTree.weight p)).prod else 0) =
      if k = j then ∑' ts : Fin j → PlaneTree,
        if (∑ i, (ts i).size) = n then ∏ i, PlaneTree.weight p (ts i) else 0 else 0 := by
    intro k
    by_cases hk : k = j
    · subst k
      simp only [List.length_ofFn, true_and, ↓reduceIte, List.map_ofFn, List.prod_ofFn]
      apply tsum_congr
      intro ts
      simp [PlaneForest.size, List.sum_ofFn]
    · simp [hk]
  simp only [List.equivSigmaTuple_symm_apply]
  simp_rw [h]
  exact tsum_ite_eq j _

private theorem forestLaw_forestSizeEvent_tsum (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (j p : ℕ) : forestLaw μ j (forestSizeEvent j p) = ∑' ts : Fin j → PlaneTree,
      if (∑ i, (ts i).size) = p then ∏ i, PlaneTree.weight (fun d => μ {d}) (ts i) else 0 := by
  let e : (Fin j → PlaneTree) → (Fin j → Tree) := fun ts i => (ts i).toLocallyFinite
  have he : Function.Injective e := by
    intro ts ss h
    funext i
    exact PlaneTree.toLocallyFinite_injective (congrFun h i)
  let S : Set (Fin j → PlaneTree) := {ts | (∑ i, (ts i).size) = p}
  have hset : forestSizeEvent j p = ⋃ ts : S, {e ts} := by
    ext F
    constructor
    · rintro ⟨ts, hts, rfl⟩
      exact Set.mem_iUnion.mpr ⟨⟨ts, hts⟩, rfl⟩
    · intro hF
      obtain ⟨ts, hts⟩ := Set.mem_iUnion.mp hF
      rw [Set.mem_singleton_iff] at hts
      subst hts
      exact ⟨ts.1, ts.2, rfl⟩
  rw [hset, measure_iUnion]
  · rw [tsum_subtype S (fun ts => forestLaw μ j {e ts})]
    apply tsum_congr
    intro ts
    by_cases hts : (∑ i, (ts i).size) = p
    · rw [Set.indicator_of_mem (show ts ∈ S from hts), ite_eq_left hts]
      simp only [forestLaw, Measure.pi_singleton, e, bienaymeLaw_toLocallyFinite]
    · have hts' : ts ∉ S := hts
      rw [Set.indicator_of_notMem hts', ite_eq_right hts]
  · intro s t hst
    apply Set.disjoint_singleton.mpr
    intro heq
    apply hst
    apply Subtype.ext
    exact he heq
  · intro ts
    exact measurableSet_singleton _

/-- The independent `j`-tree law assigns total-size `p` its exact forest weight,
including the empty-forest convention. -/
theorem forestLaw_forestSizeEvent (μ : Measure ℕ) [IsProbabilityMeasure μ] (j p : ℕ) :
    forestLaw μ j (forestSizeEvent j p) = forestWeight (fun d => μ {d}) j p := by
  rw [forestLaw_forestSizeEvent_tsum, forestWeight_eq_tsum_fin]

end BGW.LocallyFinite
