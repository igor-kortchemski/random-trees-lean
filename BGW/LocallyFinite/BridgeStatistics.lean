/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Tree.DegreeStatistics
public import BGW.LocallyFinite.BridgeLaw
public import BGW.LocallyFinite.FiniteTreeEvent
public import Mathlib.Data.List.Rotate

/-!
# Rotation-invariant degree statistics on conditioned bridges

Finite-tree increment and degree events are embedded in the locally finite carrier through
`BGW.LocallyFinite.FiniteTreeEvent`. For rotation-invariant increment predicates, and for
permutation-invariant degree predicates, the size-conditioned Bienaymé law agrees with the law
of independent offspring counts conditioned to form a bridge. This includes null sizes, where
both conditional measures vanish. The joint law of the maximum and multiplicity-preserving second
maximum is an exact consequence; no transport statement is made for the ordered deleted word.
Provenance: donor `arXiv-2503.07530v2`.
Revision: `a406f0387164ec7ce22108a97aa634c129b6b8c8`.
Sources:
`SubcriticalCauchy/DegreeStatistics.lean`.
`SubcriticalCauchy/MaxDegree.lean`.
`SubcriticalCauchy/BienaymeBridgeStatistics.lean`.
`SubcriticalCauchy/ConditionedDegreeStatistics.lean`.
`SubcriticalCauchy/DeleteMaximum.lean`.
-/

@[expose] public section

namespace BGW.LocallyFinite

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open BGW.Probability.WordStatistics

noncomputable section

attribute [local instance] Classical.propDecidable

/-- Finite trees whose DFS increment word satisfies `P`, embedded in the actual carrier. -/
def finiteIncrementEvent (P : List ℤ → Prop) : Set Tree :=
  BGW.StableTrees.LeafConditioning.finiteTreeEvent (fun t => P t.increments)

/-- Membership of an embedded finite tree in an increment event is exactly its source predicate. -/
theorem toLocallyFinite_mem_finiteIncrementEvent_iff
    (P : List ℤ → Prop) (t : PlaneTree) :
    t.toLocallyFinite ∈ finiteIncrementEvent P ↔ P t.increments := by
  constructor
  · rintro ⟨s, hs, hP⟩
    have hst : s = t := PlaneTree.toLocallyFinite_injective hs
    simpa [hst] using hP
  · intro hP
    exact ⟨t, rfl, hP⟩

/-- A size-conditioned event is the sum of its finite-tree atoms, including at null sizes. -/
private theorem conditioned_apply_eq_tsum (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (n : ℕ) (A : Set Tree) (hA : MeasurableSet A) :
    (bienaymeLaw μ)[|sizeEvent n] A =
      ∑' t : {t : PlaneTree // t.size = n},
        (bienaymeLaw μ)[|sizeEvent n] {t.1.toLocallyFinite} *
          (if t.1.toLocallyFinite ∈ A then 1 else 0) := by
  have hdecomp : sizeEvent n ∩ A =
      ⋃ t : {t : PlaneTree // t.size = n}, ({t.1.toLocallyFinite} : Set Tree) ∩ A := by
    ext T
    constructor
    · rintro ⟨hsize, hTA⟩
      obtain ⟨t, rfl⟩ := (exists_toLocallyFinite_iff T).mpr hsize.1
      have ht : t.size = n := (toLocallyFinite_mem_sizeEvent_iff t n).mp hsize
      exact Set.mem_iUnion.mpr ⟨⟨t, ht⟩, rfl, hTA⟩
    · intro hT
      obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hT
      obtain ⟨hTt, hTA⟩ := ht
      have hTeq : T = t.1.toLocallyFinite := Set.mem_singleton_iff.mp hTt
      subst T
      exact ⟨(toLocallyFinite_mem_sizeEvent_iff t.1 n).mpr t.2, hTA⟩
  rw [cond_apply (measurableSet_sizeEvent n), hdecomp, measure_iUnion
    (fun s t hst => (pairwise_disjoint_singleton_toLocallyFinite
      (fun h => hst (Subtype.ext h))).mono
        Set.inter_subset_left Set.inter_subset_left)
    (fun _ => (measurableSet_singleton _).inter hA), ← ENNReal.tsum_mul_left]
  refine tsum_congr fun t => ?_
  rw [cond_apply (measurableSet_sizeEvent n)]
  by_cases ht : t.1.toLocallyFinite ∈ A
  · rw [Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr ht),
      Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr
        ((toLocallyFinite_mem_sizeEvent_iff t.1 n).mpr t.2))]
    simp [ht]
  · rw [Set.singleton_inter_eq_empty.mpr ht,
      Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr
        ((toLocallyFinite_mem_sizeEvent_iff t.1 n).mpr t.2))]
    simp [ht]

/-- The atomic formula specialized to an increment event. -/
private theorem conditioned_finiteIncrementEvent (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (n : ℕ) (P : List ℤ → Prop) :
    (bienaymeLaw μ)[|sizeEvent n] (finiteIncrementEvent P) =
      ∑' t : {t : PlaneTree // t.size = n},
        (bienaymeLaw μ)[|sizeEvent n] {t.1.toLocallyFinite} *
          (if P t.1.increments then 1 else 0) := by
  rw [conditioned_apply_eq_tsum μ n (finiteIncrementEvent P)
    (BGW.StableTrees.LeafConditioning.measurableSet_finiteTreeEvent _)]
  refine tsum_congr fun t => ?_
  simp only [toLocallyFinite_mem_finiteIncrementEvent_iff]

/-- Decoding the counts of a rotated finite-tree increment word returns that word. -/
private theorem stepWord_countsOfWord_rotated_increments {n : ℕ}
    (t : PlaneTree) (ht : t.size = n) (i : ℕ) :
    stepWord (countsOfWord n (t.increments.rotate i)) = t.increments.rotate i := by
  apply stepWord_countsOfWord
  · simp [PlaneTree.length_increments, ht]
  · intro a ha
    exact PlaneTree.neg_one_le_increment t (List.mem_rotate.mp ha)

/-- A rotation-invariant increment event has equal mass under the conditioned bridge and the
actual size-conditioned Bienaymé law; null sizes require no extra hypothesis. -/
theorem conditioned_bridge_rotation_invariant_event
    (μ : Measure ℕ) [IsProbabilityMeasure μ] {n : ℕ}
    (P : List ℤ → Prop)
    (hrot : ∀ (x : List ℤ) (i : ℕ), P (x.rotate i) ↔ P x) :
    (Measure.pi fun _ : Fin n => μ)[|countBridges n] {ω | P (stepWord ω)} =
      (bienaymeLaw μ)[|sizeEvent n] (finiteIncrementEvent P) := by
  rw [BGW.cond_pi_countBridges_apply_eq_tsum, conditioned_finiteIncrementEvent,
    ENNReal.tsum_prod']
  refine tsum_congr fun t => ?_
  have hind (i : Fin n) :
      Set.indicator {ω | P (stepWord ω)} (1 : (Fin n → ℕ) → ℝ≥0∞)
          (countsOfWord n (t.1.increments.rotate i)) =
        if P t.1.increments then (1 : ℝ≥0∞) else 0 := by
    simp only [Set.indicator_apply, Pi.one_apply, Set.mem_ofPred_eq,
      stepWord_countsOfWord_rotated_increments t.1 t.2 i]
    exact if_congr (hrot _ _) rfl rfl
  refine (tsum_congr fun i : Fin n => congrArg
    (fun c : ℝ≥0∞ => (n : ℝ≥0∞)⁻¹ *
      (bienaymeLaw μ)[|sizeEvent n] {t.1.toLocallyFinite} * c) (hind i)).trans ?_
  rw [tsum_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn : (n : ℝ≥0∞) ≠ 0 := by
    rw [Nat.cast_ne_zero, ← t.2]
    exact (PlaneTree.size_pos t.1).ne'
  calc
    (n : ℝ≥0∞) * ((n : ℝ≥0∞)⁻¹ *
        (bienaymeLaw μ)[|sizeEvent n] {t.1.toLocallyFinite} *
          (if P t.1.increments then 1 else 0)) =
      ((n : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹) *
        ((bienaymeLaw μ)[|sizeEvent n] {t.1.toLocallyFinite} *
          (if P t.1.increments then 1 else 0)) := by ring
    _ = _ := by rw [ENNReal.mul_inv_cancel hn (ENNReal.natCast_ne_top n), one_mul]

/-- Decode integer increments to counts, totalized off the increment range by `Int.toNat`. -/
def wordDegrees (x : List ℤ) : List ℕ := x.map (fun z => (z + 1).toNat)

/-- Decoding the increments of a finite tree returns its DFS degree word. -/
private theorem wordDegrees_increments (t : PlaneTree) : wordDegrees t.increments = t.degrees := by
  simp [wordDegrees, PlaneTree.increments, List.map_map, Function.comp_def]

/-- Decoding the step word of an offspring vector returns its list of entries. -/
private theorem wordDegrees_stepWord {n : ℕ} (ω : Fin n → ℕ) :
    wordDegrees (stepWord ω) = List.ofFn ω := by
  simp [wordDegrees, stepWord, List.map_ofFn, Function.comp_def]

/-- Decoding increments commutes with rotation. -/
private theorem wordDegrees_rotate (x : List ℤ) (i : ℕ) :
    wordDegrees (x.rotate i) = (wordDegrees x).rotate i := by
  exact List.map_rotate _ _ _

/-- The event that a finite tree's degree list satisfies `Q`, on the actual carrier. -/
def finiteDegreeEvent (Q : List ℕ → Prop) : Set Tree :=
  BGW.StableTrees.LeafConditioning.finiteTreeEvent (fun t => Q t.degrees)

/-- Degree-list events are increment events after decoding. -/
theorem finiteDegreeEvent_eq_finiteIncrementEvent (Q : List ℕ → Prop) :
    finiteDegreeEvent Q = finiteIncrementEvent (fun x => Q (wordDegrees x)) := by
  unfold finiteDegreeEvent finiteIncrementEvent
  congr 1
  funext t
  change Q t.degrees = Q (wordDegrees t.increments)
  rw [wordDegrees_increments]

/-- Membership of an embedded finite tree in a degree event is exactly its source predicate. -/
theorem toLocallyFinite_mem_finiteDegreeEvent_iff (Q : List ℕ → Prop) (t : PlaneTree) :
    t.toLocallyFinite ∈ finiteDegreeEvent Q ↔ Q t.degrees := by
  rw [finiteDegreeEvent_eq_finiteIncrementEvent,
    toLocallyFinite_mem_finiteIncrementEvent_iff, wordDegrees_increments]

/-- A permutation-invariant degree-list event has the same mass under the conditioned iid bridge
and under the actual size-conditioned Bienaymé tree. -/
theorem bridge_degree_permutation_event
    (μ : Measure ℕ) [IsProbabilityMeasure μ] {n : ℕ}
    (Q : List ℕ → Prop)
    (hperm : ∀ ds es : List ℕ, ds.Perm es → (Q ds ↔ Q es)) :
    (Measure.pi fun _ : Fin n => μ)[|countBridges n] {ω | Q (List.ofFn ω)} =
      (bienaymeLaw μ)[|sizeEvent n] (finiteDegreeEvent Q) := by
  have hrot : ∀ (x : List ℤ) (i : ℕ),
      Q (wordDegrees (x.rotate i)) ↔ Q (wordDegrees x) := by
    intro x i
    rw [wordDegrees_rotate]
    exact hperm _ _ (List.rotate_perm _ _)
  rw [finiteDegreeEvent_eq_finiteIncrementEvent]
  simpa only [wordDegrees_stepWord] using
    conditioned_bridge_rotation_invariant_event μ (fun x => Q (wordDegrees x)) hrot

/-- Finite trees whose multiplicity-preserving top-two degree pair lies in `A`. -/
def finiteDegreePairEvent (A : Set (ℕ × ℕ)) : Set Tree :=
  BGW.StableTrees.LeafConditioning.finiteTreeEvent
    (fun t => (PlaneTree.maxDegree t, PlaneTree.secondMaxDegree t) ∈ A)

/-- The top-two tree event is the corresponding list-statistic degree event. -/
private theorem finiteDegreePairEvent_eq (A : Set (ℕ × ℕ)) :
    finiteDegreePairEvent A = finiteDegreeEvent
      (fun ds => (listMaxDegree ds, listSecondMaxDegree ds) ∈ A) := by
  rfl

/-- **Joint top-two law.** For every set of pairs, the actual size-conditioned Bienaymé law of
`(maximum, second maximum)` equals its law under the iid counts conditioned to form a bridge. -/
theorem conditioned_degree_pair_event (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {n : ℕ} (A : Set (ℕ × ℕ)) :
    (bienaymeLaw μ)[|sizeEvent n] (finiteDegreePairEvent A) =
      (Measure.pi fun _ : Fin n => μ)[|countBridges n]
        {ω | (listMaxDegree (List.ofFn ω), listSecondMaxDegree (List.ofFn ω)) ∈ A} := by
  rw [finiteDegreePairEvent_eq]
  symm
  apply bridge_degree_permutation_event μ
    (fun ds => (listMaxDegree ds, listSecondMaxDegree ds) ∈ A)
  intro ds es hperm
  rw [listMaxDegree_perm hperm, listSecondMaxDegree_perm hperm]

/-- The largest-degree event law follows from the joint top-two law. -/
theorem conditioned_maxDegree_event (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {n : ℕ} (A : Set ℕ) :
    (bienaymeLaw μ)[|sizeEvent n]
        (PlaneTree.toLocallyFinite '' {t | PlaneTree.maxDegree t ∈ A}) =
      (Measure.pi fun _ : Fin n => μ)[|countBridges n]
        {ω | listMaxDegree (List.ofFn ω) ∈ A} := by
  have hset : PlaneTree.toLocallyFinite '' {t | PlaneTree.maxDegree t ∈ A} =
      finiteDegreePairEvent {p | p.1 ∈ A} := by
    ext T
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, rfl, ht⟩
    · rintro ⟨t, rfl, ht⟩
      exact ⟨t, ht, rfl⟩
  rw [hset]
  simpa only [Set.mem_ofPred_eq] using conditioned_degree_pair_event μ (n := n) {p | p.1 ∈ A}

/-- The second-largest-degree event law follows from the joint top-two law and retains ties. -/
theorem conditioned_secondMaxDegree_event (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {n : ℕ} (A : Set ℕ) :
    (bienaymeLaw μ)[|sizeEvent n]
        (PlaneTree.toLocallyFinite '' {t | PlaneTree.secondMaxDegree t ∈ A}) =
      (Measure.pi fun _ : Fin n => μ)[|countBridges n]
        {ω | listSecondMaxDegree (List.ofFn ω) ∈ A} := by
  have hset : PlaneTree.toLocallyFinite '' {t | PlaneTree.secondMaxDegree t ∈ A} =
      finiteDegreePairEvent {p | p.2 ∈ A} := by
    ext T
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, rfl, ht⟩
    · rintro ⟨t, rfl, ht⟩
      exact ⟨t, ht, rfl⟩
  rw [hset]
  simpa only [Set.mem_ofPred_eq] using conditioned_degree_pair_event μ (n := n) {p | p.2 ∈ A}

end

end BGW.LocallyFinite
