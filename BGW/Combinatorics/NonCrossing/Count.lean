/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.NonCrossing.Weight
public import BGW.Tree.DegreeCount
public import BGW.Tree.Tilting
public import BGW.LocallyFinite.SizeConditioning
public import BGW.LocallyFinite.WalkLaw

/-!
# Bridge mass and block-count enumeration

The Kemperman identities for size and degree counts give two enumerative consequences for
non-crossing partitions: the mass of the bridge event under an exponentially tilted offspring
law, and the cardinality of bridge words with prescribed degree counts. The tree-partition
correspondence transfers the latter identity to block counts.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace BGW.Combinatorics.NonCrossingPartition

private theorem bienaymeLaw_sizeEvent_eq_tilt (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (w : ℕ → ℝ≥0) (a b : ℝ≥0∞)
    (hμ : ∀ k, μ {k} = a * b ^ k * (withUnitLeaf w k : ℝ≥0∞)) (n : ℕ) :
    LocallyFinite.bienaymeLaw μ (LocallyFinite.sizeEvent (n + 1)) =
      a ^ (n + 1) * b ^ n * (partitionFunction w n : ℝ≥0∞) := by
  rw [LocallyFinite.bienaymeLaw_sizeEvent]
  simp_rw [hμ, PlaneTree.weight_tilt]
  calc
    _ = a ^ (n + 1) * b ^ n * ∑' t : PlaneTree,
        if t.size = n + 1 then PlaneTree.weight (fun k => (withUnitLeaf w k : ℝ≥0∞)) t else 0 := by
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro t
      by_cases ht : t.size = n + 1
      · simp [ht]
      · simp [ht]
    _ = a ^ (n + 1) * b ^ n * ∑' t : {t : PlaneTree // t.size = n + 1},
        PlaneTree.weight (fun k => (withUnitLeaf w k : ℝ≥0∞)) t.1 := by
      congr 1
      convert (tsum_subtype {t : PlaneTree | t.size = n + 1}
        (fun t => PlaneTree.weight (fun k => (withUnitLeaf w k : ℝ≥0∞)) t)).symm using 1 <;>
        simp only [Set.indicator, Set.mem_ofPred_eq] ; rfl
    _ = _ := by rw [tsum_fintype, ← partitionFunction_eq_sum_weight]

/-- The bridge event of `n + 1` independent offspring variables has mass `(n + 1) a^(n+1) b^n Z_n`
under the tilt hypothesis (no condition on `a` and `b` is needed). -/
theorem pi_countBridges_eq (μ : Measure ℕ) [IsProbabilityMeasure μ] (w : ℕ → ℝ≥0)
    (a b : ℝ≥0∞) (hμ : ∀ k, μ {k} = a * b ^ k * (withUnitLeaf w k : ℝ≥0∞)) (n : ℕ) :
    Measure.pi (fun _ : Fin (n + 1) => μ) (countBridges (n + 1)) =
      (n + 1 : ℝ≥0∞) * (a ^ (n + 1) * b ^ n * (partitionFunction w n : ℝ≥0∞)) := by
  rw [← LocallyFinite.natCast_mul_bienaymeLaw_sizeEvent_eq_pi μ (n + 1),
    bienaymeLaw_sizeEvent_eq_tilt μ w a b hμ n]
  simp only [Nat.cast_add, Nat.cast_one]

private theorem finite_sizeCountBridges {n r : ℕ} (ks cs : Fin r → ℕ) :
    {ω : Fin (n + 1) → ℕ |
      ∑ i, ω i = n ∧ ∀ j, (List.ofFn ω).count (ks j) = cs j}.Finite := by
  apply (Set.Finite.pi' (fun _ : Fin (n + 1) => Set.finite_le_nat n)).subset
  intro ω hω i
  change ω i ≤ n
  calc
    ω i ≤ ∑ j, ω j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    _ = n := hω.1

private theorem tsum_indicator_const_ncard {ι : Type*} {S : Set ι} (hS : S.Finite)
    (c : ℝ≥0∞) : ∑' i, S.indicator (fun _ => c) i = (S.ncard : ℝ≥0∞) * c := by
  rw [tsum_eq_sum (s := hS.toFinset) (fun i hi =>
      Set.indicator_of_notMem (fun h => hi (hS.mem_toFinset.mpr h)) _),
    Finset.sum_congr rfl (fun i hi => Set.indicator_of_mem (hS.mem_toFinset.mp hi) _),
    Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card S hS]

/-- **(ix)** A derived marked counting identity, motivated by [KortchemskiMarzouk2015NonCrossing]
    §3.2 (l. 1245): `n + 1` times the
number of non-crossing partitions of `Fin n` with prescribed numbers of blocks of sizes `ks j ≥ 1`
    is
the number of sequences of `n + 1` natural numbers summing to `n` with the same numbers of entries
`ks j`. This is not the explicit multinomial (Kreweras) formula. -/
theorem card_sizeCounts (n r : ℕ) (ks cs : Fin r → ℕ) (hks : ∀ j, 1 ≤ ks j) :
    {ω : Fin (n + 1) → ℕ | ∑ i, ω i = n ∧ ∀ j, (List.ofFn ω).count (ks j) = cs j}.Finite ∧
      (n + 1) * Fintype.card {P : NonCrossingPartition n // ∀ j, P.sizeCount (ks j) = cs j} =
        {ω : Fin (n + 1) → ℕ | ∑ i, ω i = n ∧ ∀ j, (List.ofFn ω).count (ks j) = cs j}.ncard := by
  classical
  let S : Set (Fin (n + 1) → ℕ) :=
    {ω | ∑ i, ω i = n ∧ ∀ j, (List.ofFn ω).count (ks j) = cs j}
  have hS : S.Finite := finite_sizeCountBridges ks cs
  have hbridge : countBridges (n + 1) ∩
      {ω | ∀ j, (List.ofFn ω).count (ks j) = cs j} = S := by
    ext ω
    simp only [countBridges, Set.mem_inter_iff, Set.mem_ofPred_eq, S]
    constructor
    · rintro ⟨hsum, hcount⟩
      exact ⟨Nat.add_right_cancel hsum, hcount⟩
    · rintro ⟨hsum, hcount⟩
      exact ⟨congrArg (· + 1) hsum, hcount⟩
  have hK := PlaneTree.natCast_mul_tsum_weight_degreeCounts
    (fun _ => (1 : ℝ≥0∞)) (n + 1) r ks cs
  rw [hbridge] at hK
  have hright : (∑' ω : Fin (n + 1) → ℕ,
      S.indicator (fun _ => ∏ _ : Fin (n + 1), (1 : ℝ≥0∞)) ω) = (S.ncard : ℝ≥0∞) := by
    simpa using tsum_indicator_const_ncard hS 1
  have hcount : (n + 1 : ℝ≥0∞) *
      (Fintype.card {t : {t : PlaneTree // t.size = n + 1} //
        ∀ j, t.1.degreeCount (ks j) = cs j} : ℝ≥0∞) = (S.ncard : ℝ≥0∞) := by
    calc
      _ = (n + 1 : ℝ≥0∞) * (∑' t : {t : PlaneTree // t.size = n + 1},
          PlaneTree.weight (fun _ => (1 : ℝ≥0∞)) t.1 *
            (if ∀ j, t.1.degreeCount (ks j) = cs j then 1 else 0)) := by
        simp [tsum_fintype, PlaneTree.weight, Fintype.card_subtype]
      _ = ∑' ω : Fin (n + 1) → ℕ,
          S.indicator (fun _ => ∏ _ : Fin (n + 1), (1 : ℝ≥0∞)) ω := by
        simpa only [Nat.cast_add, Nat.cast_one] using hK
      _ = _ := hright
  have hcard : Fintype.card {P : NonCrossingPartition n // ∀ j, P.sizeCount (ks j) = cs j} =
      Fintype.card {t : {t : PlaneTree // t.size = n + 1} //
        ∀ j, t.1.degreeCount (ks j) = cs j} := by
    apply Fintype.card_congr
    exact (equivPlaneTree n).subtypeEquiv (fun P => by
      constructor
      · intro h j
        rw [← sizeCount_eq_degreeCount P (hks j)]
        exact h j
      · intro h j
        rw [sizeCount_eq_degreeCount P (hks j)]
        exact h j)
  refine ⟨hS, ?_⟩
  change (n + 1) * Fintype.card {P : NonCrossingPartition n //
    ∀ j, P.sizeCount (ks j) = cs j} = S.ncard
  rw [hcard]
  exact (Nat.cast_inj (R := ℝ≥0∞)).mp (by
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hcount)

end BGW.Combinatorics.NonCrossingPartition
