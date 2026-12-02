/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.LocallyFinite.RootModified
import BGW.Combinatorics.NonCrossingTree.Basic
import BGW.GeneratingFunction
import BGW.Tree.Finite
import Mathlib.Data.List.GetD
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Root-modified atoms for the noncrossing-tree shape law

The tilt contributes the same scalar to every tree of the given size.
-/

namespace BGW.Combinatorics.NonCrossingTree

open BGW BGW.LocallyFinite MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

private theorem prod_scalar_pow (a b : ℝ≥0∞) (ds : List ℕ) :
    (ds.map (fun k => a * b ^ k)).prod = a ^ ds.length * b ^ ds.sum := by
  induction ds with
  | nil => simp
  | cons k ds ih =>
    rw [List.map_cons, List.prod_cons, ih, List.length_cons, List.sum_cons, pow_succ', pow_add]
    ac_rfl

private theorem rootModifiedLaw_atom_of_tilt (μ₀ μ : Measure ℕ)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ] (w : ℕ → ℝ≥0)
    (a b c : ℝ≥0∞)
    (hμ₀ : ∀ k : ℕ, k ≠ 0 → μ₀ {k} = c * (w k : ℝ≥0∞) * b ^ k)
    (hμ : ∀ k : ℕ, μ {k} = a * (k + 1 : ℝ≥0∞) * (w (k + 1) : ℝ≥0∞) * b ^ k)
    (t : PlaneTree) (ht : t.rootDegree ≠ 0) :
    rootModifiedLaw μ₀ μ {t.toLocallyFinite} =
      (c * a ^ (t.size - 1) * b ^ (t.size - 1)) * (w t.rootDegree : ℝ≥0∞) *
        (t.degrees.tail.map fun k : ℕ =>
          ((k : ℝ≥0∞) + 1) * (w (k + 1) : ℝ≥0∞)).prod := by
  cases t with
  | node ts =>
    let ds := (ts.map PlaneTree.degrees).flatten
    have hlen : ds.length = (PlaneTree.node ts).size - 1 := by
      have hl := PlaneTree.length_degrees (PlaneTree.node ts)
      simp only [PlaneTree.degrees_node, List.length_cons] at hl
      change ds.length + 1 = _ at hl
      omega
    have hsum : ts.length + ds.sum = (PlaneTree.node ts).size - 1 := by
      have hs := PlaneTree.sum_degrees_add_one (PlaneTree.node ts)
      simp only [PlaneTree.degrees_node, List.sum_cons] at hs
      change ts.length + ds.sum + 1 = _ at hs
      omega
    have hroot : ts.length ≠ 0 := by simpa using ht
    let v : ℕ → ℝ≥0∞ := fun k => (k + 1 : ℝ≥0∞) * (w (k + 1) : ℝ≥0∞)
    have hfactor (k : ℕ) : μ {k} = (a * b ^ k) * v k := by
      rw [hμ]
      unfold v
      ac_rfl
    rw [rootModifiedLaw_toLocallyFinite]
    simp only [PlaneTree.children_node, PlaneTree.rootDegree_node, hμ₀ _ hroot,
      PlaneTree.degrees_node, List.tail_cons]
    change c * (w ts.length : ℝ≥0∞) * b ^ ts.length *
      (ts.map fun s => (s.degrees.map (fun k => μ {k})).prod).prod = _
    have hflat : (ts.map fun s => (s.degrees.map (fun k => μ {k})).prod).prod =
        (ds.map fun k => μ {k}).prod := by
      simp only [ds, List.map_flatten, List.prod_flatten, List.map_map]
      rfl
    rw [hflat]
    simp_rw [hfactor]
    rw [List.prod_map_mul, prod_scalar_pow, hlen, ← hsum, pow_add b ts.length ds.sum]
    change c * (w ts.length : ℝ≥0∞) * b ^ ts.length *
        (a ^ (ts.length + ds.sum) * b ^ ds.sum * (ds.map v).prod) =
      c * a ^ (ts.length + ds.sum) * (b ^ ts.length * b ^ ds.sum) *
        (w ts.length : ℝ≥0∞) * (ds.map v).prod
    ac_rfl


private def cornerChoices (t : PlaneTree) (m : ℕ) :
    LeftCornerLabels t (m + 1) ≃ ((i : Fin m) → Fin (t.degrees.getD (i.1 + 1) 0 + 1)) where
  toFun l i := ⟨l.1 i.succ, Nat.lt_succ_of_le (l.2.1 i.succ)⟩
  invFun f := ⟨Fin.cases 0 (fun i => (f i).1), by
    constructor
    · intro i
      refine Fin.cases (by simp) (fun j => ?_) i
      simpa using Nat.le_of_lt_succ (f j).2
    · intro h
      rfl⟩
  left_inv l := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (l.2.2 (Nat.succ_pos m)).symm
    · simp
  right_inv f := by
    funext i
    apply Fin.ext
    simp

private theorem rootDegree_ne_zero_of_size {t : PlaneTree} (ht : 2 ≤ t.size) :
    t.rootDegree ≠ 0 := by
  cases t with
  | node ts =>
    cases ts with
    | nil => simp at ht
    | cons a ts => simp

private theorem degrees_tail_ofFn {t : PlaneTree} {m : ℕ} (ht : t.size = m + 1) :
    (List.ofFn fun i : Fin m => t.degrees.getD (i.1 + 1) 0) = t.degrees.tail := by
  have hdeg := PlaneTree.length_degrees t
  rw [ht] at hdeg
  apply List.ext_getElem (by simp [hdeg])
  intro j hj hj'
  rw [List.getElem_ofFn, List.getD_eq_getElem _ _ (by omega)]
  simp

private theorem prod_degrees_tail {t : PlaneTree} {m : ℕ} (ht : t.size = m + 1)
    {M : Type*} [CommMonoid M] (f : ℕ → M) :
    (∏ i : Fin m, f (t.degrees.getD (i.1 + 1) 0)) = (t.degrees.tail.map f).prod := by
  rw [← List.prod_ofFn, ← degrees_tail_ofFn ht, List.map_ofFn]
  rfl

private theorem corner_count {t : PlaneTree} {m : ℕ} [Fintype (LeftCornerLabels t (m + 1))]
    (ht : t.size = m + 1) :
    ((Fintype.card (LeftCornerLabels t (m + 1)) : ℕ) : ℝ≥0∞) =
      (t.degrees.tail.map (fun k : ℕ => (k : ℝ≥0∞) + 1)).prod := by
  rw [Fintype.card_congr (cornerChoices t m), Fintype.card_pi]
  simp only [Fintype.card_fin, Nat.cast_prod, Nat.cast_add, Nat.cast_one]
  exact prod_degrees_tail ht (fun k : ℕ => (k : ℝ≥0∞) + 1)

private theorem coe_prod_weight (w : ℕ → ℝ≥0) (ds : List ℕ) :
    ((ds.map fun k => w (k + 1)).prod : ℝ≥0∞) =
      (ds.map fun k => (w (k + 1) : ℝ≥0∞)).prod := by
  induction ds with
  | nil => simp
  | cons d ds ih => simp [ih]

private theorem measure_inter_sizeEvent (ν : Measure Tree) (n : ℕ) (A : Set Tree)
    (hA : MeasurableSet A) [DecidablePred (fun v => v ∈ A)] :
    ν (A ∩ sizeEvent n) = ∑ t : {t : PlaneTree // t.size = n},
      if t.1.toLocallyFinite ∈ A then ν {t.1.toLocallyFinite} else 0 := by
  classical
  have hU : A ∩ sizeEvent n =
      ⋃ t : {t : PlaneTree // t.size = n}, A ∩ {t.1.toLocallyFinite} := by
    rw [sizeEvent_eq_image]
    ext T
    constructor
    · rintro ⟨hTA, t, ht, rfl⟩
      exact Set.mem_iUnion.mpr ⟨⟨t, ht⟩, hTA, rfl⟩
    · intro hT
      obtain ⟨t, hTA, hTt⟩ := Set.mem_iUnion.mp hT
      exact ⟨hTA, t.1, t.2, (Set.mem_singleton_iff.mp hTt).symm⟩
  rw [hU, measure_iUnion, tsum_fintype]
  · apply Finset.sum_congr rfl
    intro t _
    by_cases ht : t.1.toLocallyFinite ∈ A
    · rw [ite_eq_left ht, Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr ht)]
    · rw [ite_eq_right ht, Set.inter_singleton_eq_empty.mpr ht, measure_empty]
  · intro t s hts
    exact (Set.disjoint_singleton.mpr (fun h => hts
      (Subtype.ext (PlaneTree.toLocallyFinite_injective h)))).mono
      Set.inter_subset_right Set.inter_subset_right
  · exact fun t => hA.inter (measurableSet_singleton _)

private theorem weighted_pmf_map_apply {X Y : Type*} [Fintype X] [MeasurableSpace Y]
    (p : PMF X) (f : X → Y) (A : Set Y) (hA : MeasurableSet A)
    [DecidablePred (fun y => y ∈ A)] :
    (p.map f).toMeasure A = ∑ x, if f x ∈ A then p x else 0 := by
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSingletonClass X := ⟨fun _ => trivial⟩
  rw [PMF.toMeasure_map_apply _ _ _ (measurable_of_countable _) hA, PMF.toMeasure_apply_fintype]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : f x ∈ A <;> simp [Set.indicator, hx]

private theorem ordinary_tilt_ne_zero (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (w : ℕ → ℝ≥0) {a b : ℝ≥0∞}
    (hμ : ∀ k : ℕ, μ {k} = a * (k + 1 : ℝ≥0∞) * (w (k + 1) : ℝ≥0∞) * b ^ k) :
    a ≠ 0 := by
  rintro rfl
  have h := BGW.tsum_measure_singleton μ
  simp [hμ] at h

end BGW.Combinatorics.NonCrossingTree
