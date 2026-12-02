/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.MarkedConditioning.Law
public import BGW.LocallyFinite.DegreeConditioning

/-!
# Joint conditioning on several marked degree counts

This module states the finite size/count cyclic law and conditional transport for a finite
family of marked outdegree sets. Repetitions and overlaps are allowed.

For `A : Fin r → Set ℕ` and `m : Fin r → ℕ`, the cell consists of finite trees of size `n`
with exactly `m j` vertices of outdegree in `A j`, for every `j`. There is no nonemptiness,
positivity, disjointness or pairwise-distinctness assumption on the sets. On offspring words,
each coordinate is counted once in every set containing its value, so overlapping marks are
not summed into one statistic and no inclusion-exclusion convention is introduced.
`jointMarkedBridges` is the intersection of the existing `countBridges` with these vector
constraints. The cyclic factor is exactly `n`, as in MarkedCount and DegreeConditioning;
there is no change of normalization and no lattice-period assumption.

With `r = 0`, the tree cell and bridge recover the existing size event and size bridge. At
`n = 0`, both cells are empty. On either nonempty cell, an empty mark set forces its target
count to be zero.

Conditional measures are Mathlib's actual normalized conditionals. Probability and full-cell
statements require positive cell mass. Conditional transport also takes positive cell mass;
its rotation-invariant test event may be arbitrary. Empty and zero-mass cells are not packaged
as probability laws. The asymptotic CLT and Gaussian covariance are deliberately absent.

[KortchemskiMarzouk2015NonCrossing] (arXiv:1503.09174, lines 1319 and 1349--1356) motivates the
block counts and identifies the vector coordinates with degree-set counts in the conditioned tree.
The variance statement at lines 1351--1353 is outside this formalization.
-/

@[expose] public section

namespace BGW.LocallyFinite

open MeasureTheory ProbabilityTheory
open StableTrees.LeafConditioning (finiteTreeEvent measurableSet_finiteTreeEvent)
open scoped ENNReal BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

/-- Finite trees of size `n` with the prescribed vector of marked outdegree counts. This is the
finite-cell input to [KortchemskiMarzouk2015NonCrossing] lines 1349--1350 and the degree-count
identification at line 1356. -/
def jointMarkedSizeEvent (n r : ℕ) (A : Fin r → Set ℕ) (m : Fin r → ℕ) : Set Tree :=
  finiteTreeEvent (fun t : PlaneTree =>
    t.size = n ∧ ∀ j, PlaneTree.treeACount (A j) t = m j)

/-- Membership in a joint marked size/count cell is the size and vector-count condition on its
finite-plane-tree representative. -/
theorem toLocallyFinite_mem_jointMarkedSizeEvent_iff (t : PlaneTree) (n r : ℕ)
    (A : Fin r → Set ℕ) (m : Fin r → ℕ) :
    t.toLocallyFinite ∈ jointMarkedSizeEvent n r A m ↔
      t.size = n ∧ ∀ j, PlaneTree.treeACount (A j) t = m j := by
  constructor
  · rintro ⟨u, hu, h⟩
    have hut : u = t := PlaneTree.toLocallyFinite_injective hu
    subst u
    exact h
  · intro h
    exact ⟨t, rfl, h⟩

/-- Every joint marked size/count cell is measurable. -/
theorem measurableSet_jointMarkedSizeEvent (n r : ℕ) (A : Fin r → Set ℕ)
    (m : Fin r → ℕ) : MeasurableSet (jointMarkedSizeEvent n r A m) := by
  exact measurableSet_finiteTreeEvent _

/-- A joint marked size/count cell refines the existing exact-size event. -/
theorem jointMarkedSizeEvent_subset_sizeEvent (n r : ℕ) (A : Fin r → Set ℕ)
    (m : Fin r → ℕ) : jointMarkedSizeEvent n r A m ⊆ sizeEvent n := by
  rintro T ⟨t, rfl, ht⟩
  exact (toLocallyFinite_mem_sizeEvent_iff t n).mpr ht.1

/-- Offspring vectors on the existing size bridge with the prescribed marked-count vector.
Overlapping sets impose simultaneous constraints, not a sum of their counts.
[KortchemskiMarzouk2015NonCrossing] lines
1349--1350. -/
def jointMarkedBridges (n r : ℕ) (A : Fin r → Set ℕ) (m : Fin r → ℕ) :
    Set (Fin n → ℕ) :=
  countBridges n ∩ {ω | ∀ j, BGW.wordACount (A j) (stepWord ω) = m j}

/-- The mass of a joint marked cell is the finite-tree product-weight sum. This supplies the
finite count/size identity behind [KortchemskiMarzouk2015NonCrossing] lines 1349--1350 and 1356. -/
theorem bienaymeLaw_jointMarkedSizeEvent (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (n r : ℕ) (A : Fin r → Set ℕ) (m : Fin r → ℕ) :
    bienaymeLaw μ (jointMarkedSizeEvent n r A m) =
      ∑' t : {t : PlaneTree // t.size = n}, PlaneTree.weight (fun d => μ {d}) t.val *
        (if ∀ j, PlaneTree.treeACount (A j) t.val = m j then 1 else 0) := by
  classical
  have hA := measurableSet_jointMarkedSizeEvent n r A m
  have hsub : jointMarkedSizeEvent n r A m ⊆ {T | FiniteVertices T} :=
    fun T hT => (jointMarkedSizeEvent_subset_sizeEvent n r A m hT).1
  have h : bienaymeLaw μ (jointMarkedSizeEvent n r A m) =
      (bienaymeLaw μ).restrict {T | FiniteVertices T} (jointMarkedSizeEvent n r A m) := by
    rw [Measure.restrict_apply hA, Set.inter_eq_left.mpr hsub]
  rw [h, bienaymeLaw_restrict_finiteVertices, Measure.sum_apply _ hA]
  trans ∑' t : PlaneTree, Set.indicator {t : PlaneTree | t.size = n}
    (fun t => PlaneTree.weight (fun d => μ {d}) t *
      (if ∀ j, PlaneTree.treeACount (A j) t = m j then 1 else 0)) t
  · apply tsum_congr
    intro t
    rw [Measure.smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul]
    by_cases hn : t.size = n
    · by_cases hm : ∀ j, PlaneTree.treeACount (A j) t = m j
      · simp [Set.indicator, hn, hm, toLocallyFinite_mem_jointMarkedSizeEvent_iff]
      · simp [Set.indicator, hn, hm, toLocallyFinite_mem_jointMarkedSizeEvent_iff]
    · simp [Set.indicator, hn, toLocallyFinite_mem_jointMarkedSizeEvent_iff]
  · exact (tsum_subtype {t : PlaneTree | t.size = n} _).symm

/-- A joint marked cell has positive mass exactly when some finite tree of the requested size
and count vector has nonzero product weight. This is the positive-cell support interface for
[KortchemskiMarzouk2015NonCrossing] lines 1349--1350 and 1356. -/
theorem bienaymeLaw_jointMarkedSizeEvent_ne_zero_iff
    (μ : Measure ℕ) [IsProbabilityMeasure μ] (n r : ℕ)
    (A : Fin r → Set ℕ) (m : Fin r → ℕ) :
    bienaymeLaw μ (jointMarkedSizeEvent n r A m) ≠ 0 ↔
      ∃ t : PlaneTree, t.size = n ∧ (∀ j, PlaneTree.treeACount (A j) t = m j) ∧
        PlaneTree.weight (fun d => μ {d}) t ≠ 0 := by
  rw [Ne, bienaymeLaw_jointMarkedSizeEvent, ENNReal.tsum_eq_zero]
  push Not
  constructor
  · rintro ⟨t, ht⟩
    by_cases hm : ∀ j, PlaneTree.treeACount (A j) t.val = m j
    · exact ⟨t.val, t.property, hm, by simpa [hm] using ht⟩
    · exact absurd (by simp [hm]) ht
  · rintro ⟨t, hn, hm, ht⟩
    exact ⟨⟨t, hn⟩, by simpa [hm] using ht⟩

/-- The joint marked Kemperman identity: size times cell mass is the mass of the corresponding
vector-constrained offspring bridge. Repeated and overlapping sets are permitted. This is the
finite identity from [KortchemskiMarzouk2015NonCrossing] lines 1349--1350 and 1356. -/
theorem natCast_mul_bienaymeLaw_jointMarkedSizeEvent
    (μ : Measure ℕ) [IsProbabilityMeasure μ] (n r : ℕ)
    (A : Fin r → Set ℕ) (m : Fin r → ℕ) :
    (n : ℝ≥0∞) * bienaymeLaw μ (jointMarkedSizeEvent n r A m) =
      Measure.pi (fun _ : Fin n => μ) (jointMarkedBridges n r A m) := by
  classical
  rw [bienaymeLaw_jointMarkedSizeEvent]
  let g : List ℤ → ℝ≥0∞ := fun x =>
    if ∀ j, BGW.wordACount (A j) x = m j then 1 else 0
  calc
    (n : ℝ≥0∞) * (∑' t : {t : PlaneTree // t.size = n},
        PlaneTree.weight (fun d => μ {d}) t.val *
          (if ∀ j, PlaneTree.treeACount (A j) t.val = m j then 1 else 0)) =
        ∑' q : {t : PlaneTree // t.size = n} × Fin n,
          PlaneTree.weight (fun d => μ {d}) q.1.val * g (q.1.val.increments.rotate q.2) := by
      simp only [g, BGW.wordACount_rotate, PlaneTree.wordACount_increments]
      rw [ENNReal.tsum_prod', ← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro t
      simp [tsum_fintype]
    _ = ∑' x : List ℤ, Set.indicator (BGW.bridgeWords n)
        (fun x => BGW.walkWeight (fun d => μ {d}) x * g x) x := by
      rw [BGW.tsum_shift_weight_mul]
    _ = ∑' ω : Fin n → ℕ, Set.indicator (BGW.countBridges n)
        (fun ω => (∏ i, μ {ω i}) * g (BGW.stepWord ω)) ω := by
      rw [BGW.tsum_bridgeWords_walkWeight_mul]
    _ = ∑' ω : Fin n → ℕ, Set.indicator (jointMarkedBridges n r A m)
        (fun ω => ∏ i, μ {ω i}) ω := by
      apply tsum_congr
      intro ω
      by_cases hb : ω ∈ BGW.countBridges n
      · by_cases hm : ∀ j, BGW.wordACount (A j) (BGW.stepWord ω) = m j
        · simp [Set.indicator, jointMarkedBridges, hb, hm, g]
        · simp [Set.indicator, jointMarkedBridges, hb, hm, g]
      · simp [Set.indicator, jointMarkedBridges, hb]
    _ = Measure.pi (fun _ : Fin n => μ) (jointMarkedBridges n r A m) := by
      rw [pi_eq_tsum_indicator]

/-- At positive cell mass, the conditional Bienaymé law on a joint marked size/count cell is a
probability measure. [KortchemskiMarzouk2015NonCrossing] lines 1349--1350 and 1356. -/
theorem isProbabilityMeasure_cond_jointMarkedSizeEvent
    (μ : Measure ℕ) [IsProbabilityMeasure μ] {n r : ℕ}
    {A : Fin r → Set ℕ} {m : Fin r → ℕ}
    (h : bienaymeLaw μ (jointMarkedSizeEvent n r A m) ≠ 0) :
    IsProbabilityMeasure ((bienaymeLaw μ)[|jointMarkedSizeEvent n r A m]) := by
  exact cond_isProbabilityMeasure h

/-- At positive cell mass, the conditional Bienaymé law assigns mass one to its joint marked
size/count cell. [KortchemskiMarzouk2015NonCrossing] lines 1349--1350 and 1356. -/
theorem cond_jointMarkedSizeEvent_self (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {n r : ℕ} {A : Fin r → Set ℕ} {m : Fin r → ℕ}
    (h : bienaymeLaw μ (jointMarkedSizeEvent n r A m) ≠ 0) :
    (bienaymeLaw μ)[|jointMarkedSizeEvent n r A m]
      (jointMarkedSizeEvent n r A m) = 1 := by
  exact cond_apply_self h (measure_ne_top _ _)

private theorem bienaymeLaw_jointMarkedSizeEvent_inter_image (μ : Measure ℕ)
    [IsProbabilityMeasure μ] (n r : ℕ) (A : Fin r → Set ℕ) (m : Fin r → ℕ)
    (P : List ℤ → Prop) :
    bienaymeLaw μ (jointMarkedSizeEvent n r A m ∩
        PlaneTree.toLocallyFinite '' {t : PlaneTree | P t.increments}) =
      ∑' t : {t : PlaneTree // t.size = n}, PlaneTree.weight (fun d => μ {d}) t.val *
        (if (∀ j, PlaneTree.treeACount (A j) t.val = m j) ∧ P t.val.increments then 1 else 0) := by
  classical
  let E := jointMarkedSizeEvent n r A m ∩
    PlaneTree.toLocallyFinite '' {t : PlaneTree | P t.increments}
  have hP (t : PlaneTree) :
      t.toLocallyFinite ∈ PlaneTree.toLocallyFinite '' {t : PlaneTree | P t.increments} ↔
        P t.increments := PlaneTree.toLocallyFinite_injective.mem_set_image
  have hA : MeasurableSet E :=
    (measurableSet_jointMarkedSizeEvent n r A m).inter
      (((Set.to_countable {t : PlaneTree | P t.increments}).image _).measurableSet)
  have hsub : E ⊆ {T | FiniteVertices T} := fun T hT =>
    (jointMarkedSizeEvent_subset_sizeEvent n r A m hT.1).1
  have h : bienaymeLaw μ E = (bienaymeLaw μ).restrict {T | FiniteVertices T} E := by
    rw [Measure.restrict_apply hA, Set.inter_eq_left.mpr hsub]
  change bienaymeLaw μ E = _
  rw [h, bienaymeLaw_restrict_finiteVertices, Measure.sum_apply _ hA]
  trans ∑' t : PlaneTree, Set.indicator {t : PlaneTree | t.size = n}
    (fun t => PlaneTree.weight (fun d => μ {d}) t *
      (if (∀ j, PlaneTree.treeACount (A j) t = m j) ∧ P t.increments then 1 else 0)) t
  · apply tsum_congr
    intro t
    rw [Measure.smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul]
    by_cases hn : t.size = n
    · by_cases hm : ∀ j, PlaneTree.treeACount (A j) t = m j
      · by_cases hp : P t.increments
        · simp [E, Set.indicator, hn, hm, hp,
            toLocallyFinite_mem_jointMarkedSizeEvent_iff, hP]
        · simp [E, Set.indicator, hn, hm, hp,
            toLocallyFinite_mem_jointMarkedSizeEvent_iff, hP]
      · simp [E, Set.indicator, hn, hm, toLocallyFinite_mem_jointMarkedSizeEvent_iff]
    · simp [E, Set.indicator, hn, toLocallyFinite_mem_jointMarkedSizeEvent_iff]
  · exact (tsum_subtype {t : PlaneTree | t.size = n} _).symm

private theorem natCast_mul_jointMarked_numerator (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (n r : ℕ) (A : Fin r → Set ℕ) (m : Fin r → ℕ) (P : List ℤ → Prop)
    (hrot : ∀ (x : List ℤ) (i : ℕ), P (x.rotate i) ↔ P x) :
    (n : ℝ≥0∞) * bienaymeLaw μ (jointMarkedSizeEvent n r A m ∩
        PlaneTree.toLocallyFinite '' {t : PlaneTree | P t.increments}) =
      Measure.pi (fun _ : Fin n => μ)
        (jointMarkedBridges n r A m ∩ {ω | P (BGW.stepWord ω)}) := by
  classical
  rw [bienaymeLaw_jointMarkedSizeEvent_inter_image]
  let g : List ℤ → ℝ≥0∞ := fun x =>
    if (∀ j, BGW.wordACount (A j) x = m j) ∧ P x then 1 else 0
  calc
    (n : ℝ≥0∞) * (∑' t : {t : PlaneTree // t.size = n},
        PlaneTree.weight (fun d => μ {d}) t.val *
          (if (∀ j, PlaneTree.treeACount (A j) t.val = m j) ∧
            P t.val.increments then 1 else 0)) =
        ∑' q : {t : PlaneTree // t.size = n} × Fin n,
          PlaneTree.weight (fun d => μ {d}) q.1.val * g (q.1.val.increments.rotate q.2) := by
      simp only [g, BGW.wordACount_rotate, PlaneTree.wordACount_increments, hrot]
      rw [ENNReal.tsum_prod', ← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro t
      simp [tsum_fintype]
    _ = ∑' x : List ℤ, Set.indicator (BGW.bridgeWords n)
        (fun x => BGW.walkWeight (fun d => μ {d}) x * g x) x := by
      rw [BGW.tsum_shift_weight_mul]
    _ = ∑' ω : Fin n → ℕ, Set.indicator (BGW.countBridges n)
        (fun ω => (∏ i, μ {ω i}) * g (BGW.stepWord ω)) ω := by
      rw [BGW.tsum_bridgeWords_walkWeight_mul]
    _ = ∑' ω : Fin n → ℕ, Set.indicator
        (jointMarkedBridges n r A m ∩ {ω | P (BGW.stepWord ω)})
        (fun ω => ∏ i, μ {ω i}) ω := by
      apply tsum_congr
      intro ω
      by_cases hb : ω ∈ BGW.countBridges n
      · by_cases hm : ∀ j, BGW.wordACount (A j) (BGW.stepWord ω) = m j
        · by_cases hp : P (BGW.stepWord ω)
          · simp [Set.indicator, jointMarkedBridges, hb, hm, hp, g]
          · simp [Set.indicator, jointMarkedBridges, hb, hm, hp, g]
        · simp [Set.indicator, jointMarkedBridges, hb, hm, g]
      · simp [Set.indicator, jointMarkedBridges, hb]
    _ = Measure.pi (fun _ : Fin n => μ)
        (jointMarkedBridges n r A m ∩ {ω | P (BGW.stepWord ω)}) := by
      rw [pi_eq_tsum_indicator]

/-- On a positive-mass joint marked cell, cyclic transport identifies the conditional mass of a
rotation-invariant finite-tree event with the corresponding conditional offspring-bridge mass.
The size and all marked counts remain fixed on both sides. The positive tree-cell mass forces
`0 < n` and, by the cyclic identity, positive bridge-cell mass. [KortchemskiMarzouk2015NonCrossing]
lines 1349--1350 and 1356.
-/
theorem cond_jointMarkedSizeEvent_bridge_of_rotation_invariant
    (μ : Measure ℕ) [IsProbabilityMeasure μ] {n r : ℕ}
    {A : Fin r → Set ℕ} {m : Fin r → ℕ}
    (h : bienaymeLaw μ (jointMarkedSizeEvent n r A m) ≠ 0)
    (P : List ℤ → Prop) (hrot : ∀ (x : List ℤ) (i : ℕ), P (x.rotate i) ↔ P x) :
    (bienaymeLaw μ)[|jointMarkedSizeEvent n r A m]
        (PlaneTree.toLocallyFinite '' {t : PlaneTree | P t.increments}) =
      (Measure.pi (fun _ : Fin n => μ))[|jointMarkedBridges n r A m]
        {ω | P (stepWord ω)} := by
  classical
  have hn : n ≠ 0 := by
    rintro rfl
    have hE : jointMarkedSizeEvent 0 r A m = ∅ := Set.eq_empty_of_subset_empty
      (sizeEvent_zero ▸ jointMarkedSizeEvent_subset_sizeEvent 0 r A m)
    exact h (by simp [hE])
  rw [cond_apply (measurableSet_jointMarkedSizeEvent n r A m),
    cond_apply (Set.to_countable _).measurableSet,
    ← natCast_mul_bienaymeLaw_jointMarkedSizeEvent μ n r A m,
    ← natCast_mul_jointMarked_numerator μ n r A m P hrot]
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn
  have hntop : (n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top n
  rw [ENNReal.mul_inv (Or.inl hn0) (Or.inl hntop)]
  calc
    (bienaymeLaw μ (jointMarkedSizeEvent n r A m))⁻¹ *
        bienaymeLaw μ (jointMarkedSizeEvent n r A m ∩
          PlaneTree.toLocallyFinite '' {t : PlaneTree | P t.increments}) =
        (n : ℝ≥0∞)⁻¹ * (n : ℝ≥0∞) *
          ((bienaymeLaw μ (jointMarkedSizeEvent n r A m))⁻¹ *
            bienaymeLaw μ (jointMarkedSizeEvent n r A m ∩
              PlaneTree.toLocallyFinite '' {t : PlaneTree | P t.increments})) := by
      rw [ENNReal.inv_mul_cancel hn0 hntop, one_mul]
    _ = _ := by ring

/-- Repeating one mark set with one repeated target count gives exactly the one-mark
size/count cell. This is the repeated-set case of [KortchemskiMarzouk2015NonCrossing] lines
1349--1350. -/
theorem jointMarkedSizeEvent_pair_repeat (A : Set ℕ) (n m : ℕ) :
    jointMarkedSizeEvent n 2 (fun _ => A) (fun _ => m) = markedSizeEvent A n m := by
  ext T
  constructor
  · rintro ⟨t, rfl, ht⟩
    exact (toLocallyFinite_mem_markedSizeEvent_iff A n m t).mpr
      ⟨ht.1, ht.2 0⟩
  · rintro ⟨t, rfl, ht⟩
    rw [toLocallyFinite_mem_jointMarkedSizeEvent_iff]
    refine ⟨ht.1, ?_⟩
    intro j
    fin_cases j <;> exact ht.2

/-- Repeating one mark set with unequal target counts gives the empty cell. There is no hidden
assumption that coordinates of [KortchemskiMarzouk2015NonCrossing] lines 1349--1350 are distinct or
disjoint. -/
theorem jointMarkedSizeEvent_pair_repeat_of_ne (A : Set ℕ) (n m₁ m₂ : ℕ)
    (h : m₁ ≠ m₂) :
    jointMarkedSizeEvent n 2 (fun _ => A) ![m₁, m₂] = ∅ := by
  ext T
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨t, rfl, ht⟩
  exact h ((ht.2 0).symm.trans (ht.2 1))

end

end BGW.LocallyFinite
