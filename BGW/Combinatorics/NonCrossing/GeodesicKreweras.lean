/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.MinimalTranspositionFactorization
public import BGW.Combinatorics.NonCrossing.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Vector
public import Mathlib.GroupTheory.Perm.Cycle.Factors
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.List

import all BGW.Combinatorics.NonCrossing.GeodesicKrewerasAux2

/-!
# Geodesic permutations, Kreweras complements, and factorization prefixes

Products use Lean's right-to-left convention, while stored words are multiplied in paper order by
reversing them. The long cycle is `finRotate n`. Prefixes are total: empty prefixes give the
identity and saturated prefixes give the long cycle. The labelled Kreweras permutation is
`σ.symm * finRotate n`; its comparison with a reversed suffix product is only a count statement.
Biane's correspondence is in [FerayKortchemski2018], §2.2, and the Kreweras complement is
equation (eq:K) there. The prefix and factorization-count applications use the proof of
Proposition 1.1 in [FerayKortchemski2018].
-/

@[expose] public section

open BGW BGW.Combinatorics
open BGW.Combinatorics.NonCrossingPartition
open scoped BigOperators

namespace BGW.Combinatorics.NonCrossing

noncomputable section

open scoped BGW.Combinatorics.NonCrossing

/-- The permutation with the prescribed cycle blocks and every cycle increasingly oriented.
Blocks are ordered only to form a product; their disjoint cyclic factors commute. -/
noncomputable def increasingCyclePerm {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) : Equiv.Perm (Fin n) :=
  (P.parts.toList.map fun B =>
    List.formPerm (B.sort (· ≤ ·))).prod

/-- Increasing cycles recover the prescribed partition, in particular for a noncrossing one. -/
theorem cyclePartition_increasingCyclePerm {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    cyclePartition (increasingCyclePerm P) = P := by
  classical
  have hpart (i : Fin n) : (cyclePartition (increasingCyclePerm P)).part i = P.part i := by
    ext j
    rw [mem_cyclePartition_part_iff]
    change (P.parts.toList.map fun B => List.formPerm (B.sort (· ≤ ·))).prod.SameCycle i j ↔ _
    rw [sameCycle_increasingProduct_iff]
    constructor
    · rintro ⟨B, hB, hiB, hjB⟩
      have hBi : P.part i = B := P.part_eq_of_mem hB hiB
      rwa [hBi]
    · intro hj
      exact ⟨P.part i, P.part_mem.mpr (Finset.mem_univ i),
        P.mem_part (Finset.mem_univ i), hj⟩
  apply Finpartition.ext
  ext B
  constructor
  · intro hB
    obtain ⟨i, hi⟩ := (cyclePartition (increasingCyclePerm P)).nonempty_of_mem_parts hB
    rw [← (cyclePartition (increasingCyclePerm P)).part_eq_of_mem hB hi, hpart]
    exact P.part_mem.mpr (Finset.mem_univ i)
  · intro hB
    obtain ⟨i, hi⟩ := P.nonempty_of_mem_parts hB
    rw [← P.part_eq_of_mem hB hi, ← hpart]
    exact (cyclePartition (increasingCyclePerm P)).part_mem.mpr (Finset.mem_univ i)

/-- A permutation is geodesic if it is a prefix of a minimal factorization of the long cycle.
The empty prefix is allowed, so the identity is geodesic for every `n`. At `n = 0` and
`n = 1`, the unique permutation is geodesic via the empty word. -/
def IsGeodesic {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ f : MinimalFactorization (finRotate n),
    (f.1.1.take (n - (cyclePartition σ).parts.card)).reverse.prod = σ

/-- Increasing cycles on a noncrossing partition are geodesic for the long cycle. -/
theorem isGeodesic_increasingCyclePerm {n : ℕ} (P : NonCrossingPartition n) :
    IsGeodesic (increasingCyclePerm P.1) := by
  unfold IsGeodesic
  rw [cyclePartition_increasingCyclePerm]
  have h := isGeodesic_increasingCyclePerm_aux P
  change ∃ f : MinimalFactorization (finRotate n),
    (f.1.1.take (n - (cyclePartition (increasingCyclePerm P.1)).parts.card)).reverse.prod =
      increasingCyclePerm P.1 at h
  rw [cyclePartition_increasingCyclePerm] at h
  exact h

/-- A geodesic permutation is the unique increasingly oriented representative of its cycles. -/
theorem increasingCyclePerm_cyclePartition {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : IsGeodesic σ) : increasingCyclePerm (cyclePartition σ) = σ := by
  obtain ⟨f, hf⟩ := hσ
  rw [← hf]
  exact (isGood_prefixProduct f).2

/-- The cycle partition of a geodesic permutation is noncrossing: this is the forward direction
of Biane's correspondence in [FerayKortchemski2018], §2.2 (Non-crossing partitions), citing
Biane 1997, Theorem 1. -/
theorem isNonCrossing_cyclePartition_of_isGeodesic {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : IsGeodesic σ) : IsNonCrossing (cyclePartition σ) := by
  obtain ⟨f, hf⟩ := hσ
  rw [← hf]
  exact (isGood_prefixProduct f).1

/-- The paper-order Kreweras operation `σ ↦ cσ⁻¹`, translated to Lean products. -/
def krewerasPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  σ.symm * finRotate n

/-- The second Kreweras application is conjugation translated from the paper's product order. -/
theorem krewerasPerm_krewerasPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    krewerasPerm (krewerasPerm σ) = (finRotate n).symm * σ * finRotate n := by
  change ((σ⁻¹ * finRotate n)⁻¹ * finRotate n) =
    (finRotate n)⁻¹ * σ * finRotate n
  group

/-- The raw cycle partition underlying the Kreweras complement of a noncrossing partition
([FerayKortchemski2018], equation (eq:K)). -/
private noncomputable def krewerasComplementPartition {n : ℕ} (P : NonCrossingPartition n) :
    Finpartition (Finset.univ : Finset (Fin n)) :=
  cyclePartition (krewerasPerm (increasingCyclePerm P.1))

private lemma krewerasPerm_eq_conj_of_mul_eq_finRotate {n : ℕ}
    {σ τ : Equiv.Perm (Fin n)} (hτσ : τ * σ = finRotate n) :
    krewerasPerm σ = σ.symm * τ * σ := by
  have hτ : τ = finRotate n * σ.symm := by
    rw [← hτσ]
    change τ = τ * σ * σ⁻¹
    group
  rw [hτ]
  change σ⁻¹ * finRotate n = σ⁻¹ * (finRotate n * σ⁻¹) * σ
  group

private lemma card_parts_krewerasPerm_of_mul_eq_finRotate {n : ℕ}
    {σ τ : Equiv.Perm (Fin n)} (hτσ : τ * σ = finRotate n) :
    (cyclePartition (krewerasPerm σ)).parts.card = (cyclePartition τ).parts.card := by
  classical
  rw [krewerasPerm_eq_conj_of_mul_eq_finRotate hτσ]
  exact card_parts_cyclePartition_conj τ σ.symm

private lemma isGeodesic_krewerasPerm {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : IsGeodesic σ) : IsGeodesic (krewerasPerm σ) := by
  classical
  obtain ⟨f, hf⟩ := hσ
  let p := f.1.1.take (n - (cyclePartition σ).parts.card)
  let s := f.1.1.drop (n - (cyclePartition σ).parts.card)
  let τ := s.reverse.prod
  have hp : p.reverse.prod = σ := hf
  have hτσ : τ * σ = finRotate n := by
    rw [← hp]
    change s.reverse.prod * p.reverse.prod = finRotate n
    rw [← List.prod_append, ← List.reverse_append, List.take_append_drop, f.2.2]
  have hmap (l : List (Equiv.Perm (Fin n))) :
      (l.map (fun ρ => σ⁻¹ * ρ * σ)).prod =
        σ⁻¹ * l.prod * σ := by
    induction l with
    | nil => simp
    | cons ρ l ih => simp only [List.map_cons, List.prod_cons, ih]; group
  let w := (s ++ p).map (fun ρ => σ⁻¹ * ρ * σ)
  have hlen : p.length + s.length = n - 1 := by
    have h := congrArg List.length (List.take_append_drop
      (n - (cyclePartition σ).parts.card) f.1.1)
    rw [List.length_append, length_minimalFactorization_finRotate f] at h
    exact h
  have hwlen : w.length = n - 1 := by
    simp only [w, List.length_map, List.length_append]
    omega
  have hwdefect : w.length = n - (cyclePartition (finRotate n)).parts.card := by
    rw [card_parts_finRotate]
    split_ifs with hn
    · subst n
      simpa using hwlen
    · exact hwlen
  have hwprod : w.reverse.prod = finRotate n := by
    dsimp only [w]
    rw [← List.map_reverse, hmap, List.reverse_append, List.prod_append,
      show p.reverse.prod = σ from hp, show s.reverse.prod = τ from rfl]
    calc
      σ⁻¹ * (σ * τ) * σ = τ * σ := by group
      _ = finRotate n := hτσ

  have hwswaps : ∀ ρ ∈ w, ρ.IsSwap := by
    intro ρ hρ
    obtain ⟨κ, hκ, rfl⟩ := List.mem_map.mp hρ
    have hκ' : κ ∈ f.1.1 := by
      rcases List.mem_append.mp hκ with hκ | hκ
      · exact List.mem_of_mem_drop hκ
      · exact List.mem_of_mem_take hκ
    obtain ⟨a, b, hab, rfl⟩ := f.2.1 κ hκ'
    refine ⟨σ⁻¹ a, σ⁻¹ b, σ⁻¹.injective.ne hab, ?_⟩
    rw [Equiv.mul_swap_eq_swap_mul]
    group
  refine ⟨⟨⟨w, hwdefect⟩, hwswaps, hwprod⟩, ?_⟩
  have hlens := lengths_take_drop_minimalFactorization
    (K := n - (cyclePartition σ).parts.card) f
  have hslen : s.length = n - (cyclePartition τ).parts.card := hlens.2
  have hcard : n - (cyclePartition (krewerasPerm σ)).parts.card = s.length := by
    rw [card_parts_krewerasPerm_of_mul_eq_finRotate hτσ, hslen]
  change (w.take (n - (cyclePartition (krewerasPerm σ)).parts.card)).reverse.prod =
    krewerasPerm σ
  rw [hcard]
  change (((s ++ p).map (fun ρ => σ⁻¹ * ρ * σ)).take s.length).reverse.prod =
    krewerasPerm σ
  rw [List.map_append, List.take_append_of_le_length (by simp)]
  rw [List.take_of_length_le (by simp)]
  rw [← List.map_reverse, hmap]
  exact (krewerasPerm_eq_conj_of_mul_eq_finRotate hτσ).symm

/-- Kreweras complementation preserves noncrossingness. -/
private theorem isNonCrossing_krewerasComplementPartition {n : ℕ}
    (P : NonCrossingPartition n) :
    IsNonCrossing (krewerasComplementPartition P) := by
  exact isNonCrossing_cyclePartition_of_isGeodesic
    (isGeodesic_krewerasPerm (isGeodesic_increasingCyclePerm P))

/-- The Kreweras complement, transported to noncrossing partitions by increasing cycles. -/
@[no_expose]
noncomputable def krewerasComplement {n : ℕ} (P : NonCrossingPartition n) :
    NonCrossingPartition n :=
  ⟨krewerasComplementPartition P, isNonCrossing_krewerasComplementPartition P⟩

/-- The underlying partition of the Kreweras complement is the cycle partition of
`krewerasPerm` of the increasing representative. -/
theorem krewerasComplement_eq_cyclePartition {n : ℕ} (P : NonCrossingPartition n) :
    (krewerasComplement P).1 =
      cyclePartition (krewerasPerm (increasingCyclePerm P.1)) := by
  rfl

/-- Increasing cycles are the geodesic representative of the Kreweras complement. -/
theorem increasingCyclePerm_krewerasComplement {n : ℕ} (P : NonCrossingPartition n) :
    increasingCyclePerm (krewerasComplement P).1 =
      krewerasPerm (increasingCyclePerm P.1) := by
  exact increasingCyclePerm_cyclePartition
    (isGeodesic_krewerasPerm (isGeodesic_increasingCyclePerm P))

/-- For positive `n`, the two complementary block counts sum to `n + 1`. For `n = 0`, the
complement of the empty partition is empty and the block-count sum is zero. -/
theorem blockCount_krewerasComplement {n : ℕ} (hn : 1 ≤ n) (P : NonCrossingPartition n) :
    blockCount P + blockCount (krewerasComplement P) = n + 1 := by
  classical
  obtain ⟨f, hf⟩ := isGeodesic_increasingCyclePerm P
  let σ := increasingCyclePerm P.1
  let p := f.1.1.take (n - (cyclePartition σ).parts.card)
  let s := f.1.1.drop (n - (cyclePartition σ).parts.card)
  let τ := s.reverse.prod
  have hp : p.reverse.prod = σ := hf
  have hτσ : τ * σ = finRotate n := by
    rw [← hp]
    change s.reverse.prod * p.reverse.prod = finRotate n
    rw [← List.prod_append, ← List.reverse_append, List.take_append_drop, f.2.2]
  have hlens := lengths_take_drop_minimalFactorization
    (K := n - (cyclePartition σ).parts.card) f
  rw [hp] at hlens
  have hplen : p.length = n - (cyclePartition σ).parts.card := hlens.1
  have hslen : s.length = n - (cyclePartition τ).parts.card := hlens.2
  have hlen : p.length + s.length = n - 1 := by
    have h := congrArg List.length (List.take_append_drop
      (n - (cyclePartition σ).parts.card) f.1.1)
    rw [List.length_append, length_minimalFactorization_finRotate f] at h
    exact h
  have hσparts : (cyclePartition σ).parts.card = P.1.parts.card :=
    congrArg (fun R => R.parts.card) (cyclePartition_increasingCyclePerm P.1)
  have hKparts : (cyclePartition (krewerasPerm σ)).parts.card =
      (cyclePartition τ).parts.card := card_parts_krewerasPerm_of_mul_eq_finRotate hτσ
  have hσle : (cyclePartition σ).parts.card ≤ n := by
    simpa using (cyclePartition σ).card_parts_le_card
  have hτle : (cyclePartition τ).parts.card ≤ n := by
    simpa using (cyclePartition τ).card_parts_le_card
  change P.1.parts.card + (krewerasComplement P).1.parts.card = n + 1
  rw [krewerasComplement_eq_cyclePartition]
  change P.1.parts.card + (cyclePartition (krewerasPerm σ)).parts.card = n + 1
  rw [hKparts, ← hσparts]
  omega

/-- The literal reversed suffix product `c * σ.symm` and the Kreweras permutation
`σ.symm * c` have equally many minimal factorizations. This count-only identification does not
replace either labelled permutation by the other. -/
theorem card_minimalFactorization_finRotate_mul_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Fintype.card (MinimalFactorization (finRotate n * σ.symm)) =
      Fintype.card (MinimalFactorization (krewerasPerm σ)) := by
  classical
  have h := card_minimalFactorization_conj (krewerasPerm σ) (finRotate n)
  have heq : finRotate n * (σ.symm * finRotate n) * (finRotate n)⁻¹ =
      finRotate n * σ.symm := by group
  unfold krewerasPerm at h
  rw [heq] at h
  exact h

/-- The raw cycle partition of the first `K` paper word factors. The zero prefix is the identity;
`List.take` saturates beyond the word length. -/
private noncomputable def prefixPartitionRaw (n K : ℕ)
    (f : MinimalFactorization (finRotate n)) :
    Finpartition (Finset.univ : Finset (Fin n)) :=
  cyclePartition (f.1.1.take K).reverse.prod

/-- Every prefix product of a minimal long-cycle factorization is geodesic, including the empty
prefix and every prefix saturated at or beyond the full word length. -/
theorem isGeodesic_prefixProduct (n K : ℕ)
    (f : MinimalFactorization (finRotate n)) :
    IsGeodesic (f.1.1.take K).reverse.prod := by
  refine ⟨f, ?_⟩
  have h := (lengths_take_drop_minimalFactorization (K := K) f).1
  rw [← h, List.length_take]
  by_cases hK : K ≤ f.1.1.length
  · rw [min_eq_left hK]
  · have hKl : f.1.1.length ≤ K := by omega
    rw [min_eq_right hKl, List.take_of_length_le hKl,
      List.take_of_length_le (le_refl _)]

/-- A prefix of a minimal long-cycle factorization has noncrossing cycle blocks. -/
private theorem isNonCrossing_prefixPartitionRaw (n K : ℕ)
    (f : MinimalFactorization (finRotate n)) : IsNonCrossing (prefixPartitionRaw n K f) := by
  exact isNonCrossing_cyclePartition_of_isGeodesic (isGeodesic_prefixProduct n K f)

/-- The noncrossing cycle partition of the first `K` factors. -/
@[no_expose]
noncomputable def prefixPartition (n K : ℕ)
    (f : MinimalFactorization (finRotate n)) : NonCrossingPartition n :=
  ⟨prefixPartitionRaw n K f, isNonCrossing_prefixPartitionRaw n K f⟩

/-- The underlying partition of a prefix is the cycle partition of its reversed product. -/
theorem prefixPartition_eq_cyclePartition (n K : ℕ)
    (f : MinimalFactorization (finRotate n)) :
    (prefixPartition n K f).1 = cyclePartition (f.1.1.take K).reverse.prod := by
  rfl

end

end BGW.Combinatorics.NonCrossing
