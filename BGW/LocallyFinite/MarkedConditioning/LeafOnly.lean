/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.LeafOnlyTree
public import BGW.LocallyFinite.Atoms
public import BGW.LocallyFinite.FiniteTreeEvent
public import BGW.Tree.Weight
public import BGW.Probability.WeightedFinite
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Bienaymé trees conditioned on fixed leaf count without unary vertices

The finite fixed-leaf carrier supports normalized product weights and transport by mirroring.
Its law is the Bienaymé measure conditioned on the corresponding finite-tree event. When unary
offspring has mass zero, the same statements hold for conditioning only on the leaf count.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section

namespace BGW.LocallyFinite

open BGW.StableTrees.LeafConditioning (finiteTreeEvent toLocallyFinite_mem_finiteTreeEvent_iff)
open scoped BGW.LocallyFinite Classical

/-- The product offspring weight of a fixed-leaf tree, for an arbitrary weight sequence. -/
def leafOnlyWeight (w : ℕ → ℝ≥0∞) {n : ℕ} (t : LeafOnlyTree n) : ℝ≥0∞ :=
  BGW.PlaneTree.weight w t.1

/-- The fixed-leaf weight unfolds to the product weight of the underlying tree. -/
theorem leafOnlyWeight_def (w : ℕ → ℝ≥0∞) {n : ℕ} (t : LeafOnlyTree n) :
    leafOnlyWeight w t = BGW.PlaneTree.weight w t.1 := rfl

/-- The total fixed-leaf weight, as a sum over the class. -/
def leafOnlyNormalizer (w : ℕ → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  ∑' t : LeafOnlyTree n, leafOnlyWeight w t

/-- The fixed-leaf normalizer is the finite sum over the class. Open the `BGW.LocallyFinite`
scope for the `Fintype` instance. -/
theorem leafOnlyNormalizer_eq_sum (w : ℕ → ℝ≥0∞) (n : ℕ) :
    leafOnlyNormalizer w n = ∑ t : LeafOnlyTree n, leafOnlyWeight w t := by
  rw [leafOnlyNormalizer, tsum_fintype]

/-- Mirroring preserves the fixed-leaf weight. -/
@[simp] theorem leafOnlyWeight_mirror (w : ℕ → ℝ≥0∞) {n : ℕ} (t : LeafOnlyTree n) :
    leafOnlyWeight w t.mirror = leafOnlyWeight w t := by
  exact BGW.PlaneTree.weight_mirror w t.1

/-- The normalizer is positive exactly when some tree in the class has nonzero weight. -/
theorem leafOnlyNormalizer_pos_iff (w : ℕ → ℝ≥0∞) (n : ℕ) :
    0 < leafOnlyNormalizer w n ↔ ∃ t : LeafOnlyTree n, leafOnlyWeight w t ≠ 0 := by
  simp only [leafOnlyNormalizer, pos_iff_ne_zero, ne_eq, ENNReal.tsum_eq_zero, not_forall]

/-- A positive fixed-leaf normalizer forces a nonzero leaf weight. -/
theorem apply_zero_ne_zero_of_leafOnlyNormalizer_pos (w : ℕ → ℝ≥0∞) {n : ℕ}
    (h : 0 < leafOnlyNormalizer w n) : w 0 ≠ 0 := by
  obtain ⟨t, ht⟩ := (leafOnlyNormalizer_pos_iff w n).mp h
  cases n with
  | zero =>
    have hsize := BGW.PlaneTree.size_add_one_le_two_mul_degreeCount_zero t.1 t.2.2
    rw [t.2.1] at hsize
    omega
  | succ n =>
    apply (BGW.PlaneTree.weight_ne_zero_iff w t.1).mp ht 0
    apply List.count_pos_iff.mp
    change 0 < t.1.degreeCount 0
    rw [t.2.1]
    exact Nat.succ_pos n

private theorem list_prod_ne_top (l : List ℝ≥0∞) (h : ∀ a ∈ l, a ≠ ∞) : l.prod ≠ ∞ := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons]
    exact ENNReal.mul_ne_top (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))

/-- Offspring probabilities make every fixed-leaf weight finite. -/
theorem leafOnlyWeight_ne_top (μ : PMF ℕ) {n : ℕ} (t : LeafOnlyTree n) :
    leafOnlyWeight μ t ≠ ∞ := by
  apply list_prod_ne_top
  intro a ha
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp ha
  exact μ.apply_ne_top d

/-- Offspring probabilities make the fixed-leaf normalizer finite. -/
theorem leafOnlyNormalizer_ne_top (μ : PMF ℕ) (n : ℕ) : leafOnlyNormalizer μ n ≠ ∞ := by
  rw [leafOnlyNormalizer_eq_sum]
  exact ENNReal.sum_ne_top.mpr (fun t _ => leafOnlyWeight_ne_top μ t)

/-- The normalized fixed-leaf law, defined when the normalizer is positive. -/
def leafOnlyPMF (μ : PMF ℕ) (n : ℕ) (h : 0 < leafOnlyNormalizer μ n) :
    PMF (LeafOnlyTree n) :=
  BGW.Probability.weightedFinitePMF (leafOnlyWeight μ)
    (by rw [← leafOnlyNormalizer_eq_sum]; exact h.ne')
    (by rw [← leafOnlyNormalizer_eq_sum]; exact leafOnlyNormalizer_ne_top μ n)

/-- Atom formula for the fixed-leaf law. -/
theorem leafOnlyPMF_apply (μ : PMF ℕ) (n : ℕ) (h : 0 < leafOnlyNormalizer μ n)
    (t : LeafOnlyTree n) :
    leafOnlyPMF μ n h t = leafOnlyWeight μ t / leafOnlyNormalizer μ n := by
  rw [leafOnlyPMF, BGW.Probability.weightedFinitePMF_apply, ← leafOnlyNormalizer_eq_sum]

/-- The fixed-leaf law is invariant under mirroring. -/
theorem map_leafOnlyPMF_mirror (μ : PMF ℕ) (n : ℕ) (h : 0 < leafOnlyNormalizer μ n) :
    (leafOnlyPMF μ n h).map LeafOnlyTree.mirror = leafOnlyPMF μ n h := by
  unfold leafOnlyPMF
  exact (BGW.Probability.map_weightedFinitePMF (LeafOnlyTree.mirrorEquiv n)
    (leafOnlyWeight μ) (leafOnlyWeight μ) (fun t => leafOnlyWeight_mirror μ t)
    (by rw [← leafOnlyNormalizer_eq_sum]; exact h.ne')
    (by rw [← leafOnlyNormalizer_eq_sum]; exact leafOnlyNormalizer_ne_top μ n)
    (by rw [← leafOnlyNormalizer_eq_sum]; exact h.ne')
    (by rw [← leafOnlyNormalizer_eq_sum]; exact leafOnlyNormalizer_ne_top μ n)).2

/-- The event that the tree is finite with `n` leaves and no vertex of outdegree one. -/
def leafOnlyEvent (n : ℕ) : Set Tree :=
  finiteTreeEvent fun t => t.degreeCount 0 = n ∧ t.degreeCount 1 = 0

private theorem weight_toMeasure (μ : PMF ℕ) (t : BGW.PlaneTree) :
    BGW.PlaneTree.weight (fun d => μ.toMeasure {d}) t = BGW.PlaneTree.weight μ t := by
  congr 1
  funext d
  exact μ.toMeasure_apply_singleton d (measurableSet_singleton d)

private theorem bienaymeLaw_atom (μ : PMF ℕ) (t : BGW.PlaneTree) :
    bienaymeLaw μ.toMeasure {t.toLocallyFinite} = BGW.PlaneTree.weight μ t := by
  exact (bienaymeLaw_toLocallyFinite μ.toMeasure t).trans (weight_toMeasure μ t)

private theorem finiteTreeEvent_eq_iUnion (Q : BGW.PlaneTree → Prop) :
    finiteTreeEvent Q = ⋃ t : {t : BGW.PlaneTree // Q t}, {t.1.toLocallyFinite} := by
  ext T
  constructor
  · rintro ⟨t, rfl, ht⟩
    exact Set.mem_iUnion.mpr ⟨⟨t, ht⟩, rfl⟩
  · intro hT
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hT
    have hT' : T = t.1.toLocallyFinite := by simpa only [Set.mem_singleton_iff] using ht
    subst T
    exact ⟨t.1, rfl, t.2⟩

/-- The Bienaymé mass of the fixed-leaf no-unary event is the tree normalizer. -/
theorem bienaymeLaw_leafOnlyEvent (μ : PMF ℕ) (n : ℕ) :
    bienaymeLaw μ.toMeasure (leafOnlyEvent n) = leafOnlyNormalizer μ n := by
  rw [leafOnlyEvent, finiteTreeEvent_eq_iUnion]
  rw [measure_iUnion (fun s t hst => Set.disjoint_singleton.mpr fun h =>
    hst (Subtype.ext (BGW.PlaneTree.toLocallyFinite_injective h)))
    (fun _ => measurableSet_singleton _)]
  exact tsum_congr (fun t => bienaymeLaw_atom μ t.1)

private theorem bienaymeLaw_inter_leafOnlyEvent (μ : PMF ℕ) (n : ℕ)
    (A : Set Tree) (hA : MeasurableSet A) :
    bienaymeLaw μ.toMeasure (A ∩ leafOnlyEvent n) =
      ∑' t : LeafOnlyTree n,
        if t.1.toLocallyFinite ∈ A then BGW.PlaneTree.weight μ t.1 else 0 := by
  classical
  have hset : A ∩ leafOnlyEvent n =
      ⋃ t : LeafOnlyTree n, A ∩ {t.1.toLocallyFinite} := by
    rw [leafOnlyEvent, finiteTreeEvent_eq_iUnion, Set.inter_iUnion]
  rw [hset]
  rw [measure_iUnion (fun s t hst =>
    (Set.disjoint_singleton.mpr fun h =>
      hst (Subtype.ext (BGW.PlaneTree.toLocallyFinite_injective h))).mono
      Set.inter_subset_right Set.inter_subset_right)
    (fun _ => hA.inter (measurableSet_singleton _))]
  apply tsum_congr
  intro t
  by_cases ht : t.1.toLocallyFinite ∈ A
  · rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr ht), bienaymeLaw_atom, ite_eq_left ht]
  · rw [Set.inter_singleton_eq_empty.mpr ht, measure_empty, ite_eq_right ht]

/-- The fixed-leaf law is the Bienaymé law conditioned on its defining event. -/
theorem map_leafOnlyPMF_toMeasure_eq_cond_leafOnlyEvent (μ : PMF ℕ) (n : ℕ)
    (h : 0 < leafOnlyNormalizer μ n) :
    ((leafOnlyPMF μ n h).map fun t => t.1.toLocallyFinite).toMeasure =
      (bienaymeLaw μ.toMeasure)[|leafOnlyEvent n] := by
  classical
  have hE : MeasurableSet (leafOnlyEvent n) :=
    BGW.StableTrees.LeafConditioning.measurableSet_finiteTreeEvent _
  ext A hA
  calc
    ((leafOnlyPMF μ n h).map fun t => t.1.toLocallyFinite).toMeasure A =
        ∑' t : LeafOnlyTree n,
          if t.1.toLocallyFinite ∈ A then leafOnlyPMF μ n h t else 0 := by
      rw [PMF.toMeasure_apply _ hA]
      calc
        _ = ∑' T : Tree, if T ∈ A then ∑' t : LeafOnlyTree n,
            if T = t.1.toLocallyFinite then leafOnlyPMF μ n h t else 0 else 0 := by
          apply tsum_congr
          intro T
          by_cases hT : T ∈ A
          · rw [Set.indicator_of_mem hT, ite_eq_left hT]
            convert PMF.map_apply (fun t : LeafOnlyTree n => t.1.toLocallyFinite)
              (leafOnlyPMF μ n h) T using 1
            apply tsum_congr
            intro t
            split_ifs <;> rfl
          · rw [Set.indicator_of_notMem hT, ite_eq_right hT]
        _ = ∑' T : Tree, ∑' t : LeafOnlyTree n, if T ∈ A then
            (if T = t.1.toLocallyFinite then leafOnlyPMF μ n h t else 0) else 0 := by
          apply tsum_congr
          intro T
          by_cases hT : T ∈ A <;> simp [hT]
        _ = _ := by
          rw [ENNReal.tsum_comm]
          apply tsum_congr
          intro t
          rw [tsum_eq_single t.1.toLocallyFinite]
          · simp
          · intro T hT
            simp [hT]
    _ = ∑' t : LeafOnlyTree n,
        if t.1.toLocallyFinite ∈ A then
          BGW.PlaneTree.weight μ t.1 / leafOnlyNormalizer μ n else 0 := by
      apply tsum_congr
      intro t
      by_cases ht : t.1.toLocallyFinite ∈ A
      · rw [ite_eq_left ht, ite_eq_left ht, leafOnlyPMF_apply, leafOnlyWeight_def]
      · rw [ite_eq_right ht, ite_eq_right ht]
    _ = (∑' t : LeafOnlyTree n,
        if t.1.toLocallyFinite ∈ A then BGW.PlaneTree.weight μ t.1 else 0) /
          leafOnlyNormalizer μ n := by
      rw [tsum_fintype, tsum_fintype]
      simp only [ENNReal.div_eq_inv_mul]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : t.1.toLocallyFinite ∈ A
      · rw [ite_eq_left ht, ite_eq_left ht, mul_comm]
      · rw [ite_eq_right ht, ite_eq_right ht, mul_zero]
    _ = (bienaymeLaw μ.toMeasure)[|leafOnlyEvent n] A := by
      rw [cond_apply hE, bienaymeLaw_leafOnlyEvent, Set.inter_comm,
        bienaymeLaw_inter_leafOnlyEvent μ n A hA, ENNReal.div_eq_inv_mul, mul_comm]

/-- Conditional atoms on the fixed-leaf no-unary event; both sides vanish at zero mass. -/
theorem cond_leafOnlyEvent_singleton (μ : PMF ℕ) (n : ℕ) (t : BGW.PlaneTree) :
    (bienaymeLaw μ.toMeasure)[|leafOnlyEvent n] {t.toLocallyFinite} =
      if t.degreeCount 0 = n ∧ t.degreeCount 1 = 0 then
        BGW.PlaneTree.weight μ t / leafOnlyNormalizer μ n else 0 := by
  have hE : MeasurableSet (leafOnlyEvent n) :=
    BGW.StableTrees.LeafConditioning.measurableSet_finiteTreeEvent _
  rw [cond_apply hE, bienaymeLaw_leafOnlyEvent]
  by_cases ht : t.degreeCount 0 = n ∧ t.degreeCount 1 = 0
  · have hmem : t.toLocallyFinite ∈ leafOnlyEvent n :=
      (toLocallyFinite_mem_finiteTreeEvent_iff _ t).mpr ht
    rw [ite_eq_left ht, Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hmem),
      bienaymeLaw_atom, ENNReal.div_eq_inv_mul]
  · have hmem : t.toLocallyFinite ∉ leafOnlyEvent n := fun hmem =>
      ht ((toLocallyFinite_mem_finiteTreeEvent_iff _ t).mp hmem)
    rw [ite_eq_right ht, Set.inter_singleton_eq_empty.mpr hmem, measure_empty, mul_zero]

private theorem bienaymeLaw_inter_finiteTreeEvent (μ : PMF ℕ) (Q : BGW.PlaneTree → Prop)
    (A : Set Tree) (hA : MeasurableSet A) :
    bienaymeLaw μ.toMeasure (A ∩ finiteTreeEvent Q) = ∑' t : BGW.PlaneTree,
      if t.toLocallyFinite ∈ A ∧ Q t then BGW.PlaneTree.weight μ t else 0 := by
  classical
  have hE : MeasurableSet (finiteTreeEvent Q) :=
    BGW.StableTrees.LeafConditioning.measurableSet_finiteTreeEvent _
  have hsub : A ∩ finiteTreeEvent Q ⊆ {T : Tree | FiniteVertices T} := by
    rintro T ⟨hT, s, hs, hQ⟩
    rw [← hs]
    exact s.finiteVertices_toLocallyFinite
  have h : bienaymeLaw μ.toMeasure (A ∩ finiteTreeEvent Q) =
      (bienaymeLaw μ.toMeasure).restrict {T : Tree | FiniteVertices T}
        (A ∩ finiteTreeEvent Q) := by
    rw [Measure.restrict_apply (hA.inter hE), Set.inter_eq_left.mpr hsub]
  rw [h, bienaymeLaw_restrict_finiteVertices, Measure.sum_apply _ (hA.inter hE)]
  apply tsum_congr
  intro t
  rw [Measure.smul_apply, Measure.dirac_apply' _ (hA.inter hE), smul_eq_mul]
  by_cases ht : t.toLocallyFinite ∈ A ∧ Q t
  · have hmem : t.toLocallyFinite ∈ A ∩ finiteTreeEvent Q :=
      ⟨ht.1, (toLocallyFinite_mem_finiteTreeEvent_iff Q t).mpr ht.2⟩
    rw [Set.indicator_of_mem hmem, ite_eq_left ht, weight_toMeasure]
    simp
  · have hmem : t.toLocallyFinite ∉ A ∩ finiteTreeEvent Q := by
      intro h
      exact ht ⟨h.1, (toLocallyFinite_mem_finiteTreeEvent_iff Q t).mp h.2⟩
    rw [Set.indicator_of_notMem hmem, ite_eq_right ht]
    simp

/-- Without unary offspring, restricting the Bienaymé law to the leaf event is the same as
restricting it to the no-unary leaf event. -/
theorem restrict_leafCountEvent_eq_restrict_leafOnlyEvent (μ : PMF ℕ)
    (hμ1 : μ 1 = 0) (n : ℕ) :
    (bienaymeLaw μ.toMeasure).restrict (leafCountEvent n) =
      (bienaymeLaw μ.toMeasure).restrict (leafOnlyEvent n) := by
  ext A hA
  rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
  change bienaymeLaw μ.toMeasure
      (A ∩ finiteTreeEvent (fun t => t.degreeCount 0 = n)) =
    bienaymeLaw μ.toMeasure
      (A ∩ finiteTreeEvent (fun t => t.degreeCount 0 = n ∧ t.degreeCount 1 = 0))
  rw [bienaymeLaw_inter_finiteTreeEvent μ (fun t => t.degreeCount 0 = n) A hA,
    bienaymeLaw_inter_finiteTreeEvent μ
      (fun t => t.degreeCount 0 = n ∧ t.degreeCount 1 = 0) A hA]
  apply tsum_congr
  intro t
  by_cases ht : t.toLocallyFinite ∈ A
  · by_cases hzero : t.degreeCount 0 = n
    · by_cases hone : t.degreeCount 1 = 0
      · simp [ht, hzero, hone]
      · have hmem : 1 ∈ t.degrees := by
          apply List.count_pos_iff.mp
          change 0 < t.degreeCount 1
          omega
        have hw : BGW.PlaneTree.weight μ t = 0 :=
          (BGW.PlaneTree.weight_eq_zero_iff μ t).mpr ⟨1, hmem, hμ1⟩
        simp [ht, hzero, hone, hw]
    · simp [ht, hzero]
  · simp [ht]

/-- Without unary offspring, the Bienaymé mass of the leaf event is the tree normalizer. -/
theorem bienaymeLaw_leafCountEvent (μ : PMF ℕ) (hμ1 : μ 1 = 0) (n : ℕ) :
    bienaymeLaw μ.toMeasure (leafCountEvent n) = leafOnlyNormalizer μ n := by
  have h := congrArg (fun ν : Measure Tree => ν Set.univ)
    (restrict_leafCountEvent_eq_restrict_leafOnlyEvent μ hμ1 n)
  rw [Measure.restrict_apply MeasurableSet.univ, Measure.restrict_apply MeasurableSet.univ] at h
  simpa only [Set.univ_inter, bienaymeLaw_leafOnlyEvent] using h

/-- Without unary offspring, positive leaf-event mass is a positive tree normalizer. -/
theorem leafOnlyNormalizer_pos_of_leafCountEvent_pos (μ : PMF ℕ) (hμ1 : μ 1 = 0) {n : ℕ}
    (h : 0 < bienaymeLaw μ.toMeasure (leafCountEvent n)) : 0 < leafOnlyNormalizer μ n := by
  rwa [bienaymeLaw_leafCountEvent μ hμ1 n] at h

private theorem cond_leafCountEvent_eq_cond_leafOnlyEvent (μ : PMF ℕ)
    (hμ1 : μ 1 = 0) (n : ℕ) :
    (bienaymeLaw μ.toMeasure)[|leafCountEvent n] =
      (bienaymeLaw μ.toMeasure)[|leafOnlyEvent n] := by
  simp only [ProbabilityTheory.cond, restrict_leafCountEvent_eq_restrict_leafOnlyEvent μ hμ1 n,
    bienaymeLaw_leafCountEvent μ hμ1 n, bienaymeLaw_leafOnlyEvent]

/-- The fixed-leaf law is Bienaymé conditioning on `n` leaves when `μ 1 = 0`; this is the
conditioning step of [CurienHaasKortchemski2015], Proposition `prop:GW`. -/
theorem map_leafOnlyPMF_toMeasure_eq_cond_leafCountEvent (μ : PMF ℕ) (hμ1 : μ 1 = 0) (n : ℕ)
    (h : 0 < leafOnlyNormalizer μ n) :
    ((leafOnlyPMF μ n h).map fun t => t.1.toLocallyFinite).toMeasure =
      (bienaymeLaw μ.toMeasure)[|leafCountEvent n] := by
  rw [cond_leafCountEvent_eq_cond_leafOnlyEvent μ hμ1 n]
  exact map_leafOnlyPMF_toMeasure_eq_cond_leafOnlyEvent μ n h

/-- Leaf-conditioned atoms when `μ 1 = 0`: trees with a unary vertex have mass zero, and both
sides vanish at zero mass. -/
theorem cond_leafCountEvent_singleton (μ : PMF ℕ) (hμ1 : μ 1 = 0) (n : ℕ)
    (t : BGW.PlaneTree) :
    (bienaymeLaw μ.toMeasure)[|leafCountEvent n] {t.toLocallyFinite} =
      if t.degreeCount 0 = n ∧ t.degreeCount 1 = 0 then
        BGW.PlaneTree.weight μ t / leafOnlyNormalizer μ n else 0 := by
  rw [cond_leafCountEvent_eq_cond_leafOnlyEvent μ hμ1 n]
  exact cond_leafOnlyEvent_singleton μ n t

end BGW.LocallyFinite
