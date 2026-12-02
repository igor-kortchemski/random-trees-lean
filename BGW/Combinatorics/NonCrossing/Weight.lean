/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.NonCrossing.TreeEquiv
public import BGW.Tree.Weight
public import BGW.Tree.DegreeCount
public import BGW.Tree.Finite

import BGW.Tree.Excursion
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Count

/-!
# Statistics and weights of non-crossing partitions

The block-minimum word identifies blocks with internal vertices of the associated plane tree.
This gives the degree statistics, the degree-product formula for block weights and the tree-sum
formula for partition functions. It also yields the exact admissibility criterion and elementary
boundary evaluations.
-/

@[expose] public section

open scoped ENNReal NNReal

namespace BGW.Combinatorics.NonCrossingPartition

private abbrev IsBlockMinimum {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (i : Fin n) : Prop := ∀ j ∈ P.part i, i ≤ j

private def wordEntry {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) (i : Fin n) : ℕ :=
  if IsBlockMinimum P i then (P.part i).card else 0

private def minimumEquiv {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    P.parts ≃ {i : Fin n // IsBlockMinimum P i} where
  toFun B := ⟨B.1.min' (P.nonempty_of_mem_parts B.2), by
    have hm : B.1.min' (P.nonempty_of_mem_parts B.2) ∈ B.1 := B.1.min'_mem _
    have hp : P.part (B.1.min' (P.nonempty_of_mem_parts B.2)) = B.1 :=
      P.part_eq_of_mem B.2 hm
    change ∀ j ∈ P.part (B.1.min' (P.nonempty_of_mem_parts B.2)), _ ≤ j
    rw [hp]
    exact fun j hj => B.1.min'_le _ hj⟩
  invFun i := ⟨P.part i.1, P.part_mem.mpr (Finset.mem_univ _)⟩
  left_inv B := by
    apply Subtype.ext
    change P.part (B.1.min' (P.nonempty_of_mem_parts B.2)) = B.1
    exact P.part_eq_of_mem B.2 (B.1.min'_mem _)
  right_inv i := by
    apply Subtype.ext
    apply le_antisymm
    · exact Finset.min'_le _ _ (P.mem_part (Finset.mem_univ _))
    · exact i.2 _ ((P.part i.1).min'_mem (P.part_nonempty.mpr (Finset.mem_univ _)))

private lemma part_minimumEquiv {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (B : P.parts) : P.part (minimumEquiv P B : Fin n) = B.1 := by
  exact P.part_eq_of_mem B.2 (B.1.min'_mem (P.nonempty_of_mem_parts B.2))

private lemma wordEntry_minimumEquiv {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (B : P.parts) :
    wordEntry P (minimumEquiv P B : Fin n) = B.1.card := by
  change (if IsBlockMinimum P (minimumEquiv P B : Fin n) then
    (P.part (minimumEquiv P B : Fin n)).card else 0) = B.1.card
  split_ifs with h
  · rw [part_minimumEquiv]
  · exact (h (minimumEquiv P B).2).elim

private lemma wordEntry_eq {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (i : Fin n) : wordEntry P i =
      if IsBlockMinimum P i then (P.part i).card else 0 := rfl

private lemma countP_eq_sum_map {α : Type*} (l : List α) (p : α → Bool) :
    (l.map fun a => if p a = true then 1 else 0).sum = l.countP p := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases h : p a <;> simp [h, ih, Nat.add_comm]

private lemma countP_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (p : α → Bool) :
    (List.ofFn f).countP p = (Finset.univ.filter fun i => p (f i) = true).card := by
  rw [← countP_eq_sum_map, List.map_ofFn, List.sum_ofFn]
  exact (Finset.card_filter _ _).symm

private lemma card_parts_filter_eq_card_labels {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (q : ℕ → Prop) [DecidablePred q]
    (hq : ¬ q 0) :
    (P.parts.filter fun B => q B.card).card =
      (Finset.univ.filter fun i => q (wordEntry P i)).card := by
  classical
  apply Finset.card_bij (s := P.parts.filter fun B => q B.card)
    (t := Finset.univ.filter fun i => q (wordEntry P i))
    (fun B hB => (minimumEquiv P ⟨B, (Finset.mem_filter.mp hB).1⟩ : Fin n))
  · intro B hB
    have hB' := Finset.mem_filter.mp hB
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [wordEntry_minimumEquiv]
    exact hB'.2
  · intro B₁ h₁ B₂ h₂ h
    have hp := congrArg (fun i : Fin n => P.part i) h
    simp only [part_minimumEquiv] at hp
    exact hp
  · intro i hi
    have hi' : IsBlockMinimum P i := by
      by_contra hmin
      have hz : wordEntry P i = 0 := by simp [wordEntry, hmin]
      exact hq (by simpa [hz] using (Finset.mem_filter.mp hi).2)
    let B : P.parts := ⟨P.part i, P.part_mem.mpr (Finset.mem_univ _)⟩
    refine ⟨B.1, Finset.mem_filter.mpr ⟨B.2, ?_⟩, ?_⟩
    · have he : wordEntry P i = (P.part i).card := by
        exact ite_eq_left hi'
      change q (P.part i).card
      rw [← he]
      exact (Finset.mem_filter.mp hi).2
    · exact congrArg Subtype.val ((minimumEquiv P).apply_symm_apply ⟨i, hi'⟩)

private lemma countP_blockWord {n : ℕ} (P : NonCrossingPartition n) (q : ℕ → Bool)
    (hq : q 0 = false) :
    (blockWord P.1).countP q = (P.1.parts.filter fun B => q B.card = true).card := by
  classical
  rw [blockWord, List.countP_append, countP_ofFn, List.countP_singleton, hq]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  convert (card_parts_filter_eq_card_labels P.1 (fun k => q k = true) (by simp [hq])).symm using 1
  apply congrArg Finset.card
  ext i
  simp only [wordEntry, IsBlockMinimum]
  rfl

private lemma prod_labels_eq_prod_parts {n : ℕ} {M : Type*} [CommMonoid M]
    (P : Finpartition (Finset.univ : Finset (Fin n))) (f : ℕ → M) (hf : f 0 = 1) :
    (∏ i : Fin n, f (wordEntry P i)) = ∏ B ∈ P.parts, f B.card := by
  classical
  let e := minimumEquiv P
  calc
    (∏ i : Fin n, f (wordEntry P i)) =
        ∏ i ∈ Finset.univ.filter (IsBlockMinimum P), f (wordEntry P i) := by
      symm
      apply Finset.prod_subset (Finset.subset_univ _)
      intro i hi hni
      simp only [Finset.mem_filter, hi, true_and] at hni
      simp [wordEntry, hni, hf]
    _ = ∏ i : {i : Fin n // IsBlockMinimum P i}, f (wordEntry P i.1) := by
      rw [Finset.prod_subtype (p := IsBlockMinimum P) _ (by simp)]
    _ = ∏ B : P.parts, f (wordEntry P (e B : Fin n)) := by
      exact (Fintype.prod_equiv e (fun B => f (wordEntry P (e B : Fin n)))
        (fun i => f (wordEntry P i.1)) (fun B => rfl)).symm
    _ = ∏ B : P.parts, f B.1.card := by
      apply Finset.prod_congr rfl
      intro B hB
      exact congrArg f (wordEntry_minimumEquiv P B)
    _ = ∏ B ∈ P.parts, f B.card := Finset.prod_coe_sort P.parts (fun B => f B.card)

/-- **(ii)** Blocks of size `k ≥ 1` are vertices of outdegree `k`. -/
theorem sizeCount_eq_degreeCount {n : ℕ} (P : NonCrossingPartition n) {k : ℕ} (hk : 1 ≤ k) :
    P.sizeCount k = (equivPlaneTree n P).1.degreeCount k := by
  rw [BGW.PlaneTree.degreeCount, degrees_equivPlaneTree, List.count_eq_countP]
  change P.sizeCount k = (blockWord P.1).countP (fun d => d == k)
  rw [countP_blockWord P (fun d => d == k) (by simp; omega)]
  simp only [sizeCount, beq_iff_eq]

/-- **(ii)** Blocks with size in a set `A` of positive integers are vertices with outdegree in `A`. -/
theorem blockCountIn_eq_countP {n : ℕ} (P : NonCrossingPartition n) (A : Set ℕ)
    [DecidablePred (· ∈ A)] (hA : ∀ k ∈ A, 1 ≤ k) :
    P.blockCountIn A = (equivPlaneTree n P).1.degrees.countP (fun k => decide (k ∈ A)) := by
  rw [degrees_equivPlaneTree, countP_blockWord P (fun k => decide (k ∈ A)) (by
    simp only [decide_eq_false_iff_not]
    intro h
    have := hA 0 h
    omega)]
  rfl

/-- **(ii)** Blocks are internal vertices. -/
theorem blockCount_add_degreeCount_zero {n : ℕ} (P : NonCrossingPartition n) :
    P.blockCount + (equivPlaneTree n P).1.degreeCount 0 = n + 1 := by
  rw [BGW.PlaneTree.degreeCount, degrees_equivPlaneTree, ← length_blockWord P.1]
  have hb : P.blockCount = (blockWord P.1).countP (fun k => decide (k ≠ 0)) := by
    rw [countP_blockWord P (fun k => decide (k ≠ 0)) (by simp)]
    unfold blockCount
    congr 1
    symm
    apply Finset.filter_true_of_mem
    intro B hB
    simp only [decide_eq_true_eq]
    exact Finset.card_ne_zero.mpr (P.1.nonempty_of_mem_parts hB)
  rw [hb, List.count_eq_countP]
  have hlen := (blockWord P.1).length_eq_countP_add_countP (fun k => decide (k ≠ 0))
  rw [hlen]
  congr 1
  apply List.countP_congr
  intro k hk
  simp

/-- **(ii)** The block of the first label is the set of children of the root. -/
theorem card_part_zero {n : ℕ} (P : NonCrossingPartition n) (hn : 0 < n) :
    (P.1.part ⟨0, hn⟩).card = (equivPlaneTree n P).1.rootDegree := by
  have hd := degrees_equivPlaneTree P
  cases ht : (equivPlaneTree n P).1 with
  | node ts =>
    rw [PlaneTree.rootDegree_node]
    have hd' : ts.length :: (ts.map PlaneTree.degrees).flatten = blockWord P.1 := by
      simpa only [ht, PlaneTree.degrees_node] using hd
    have hh := congrArg List.head? hd'
    simp only [List.head?_cons] at hh
    have hb : (blockWord P.1).head? = some (wordEntry P.1 ⟨0, hn⟩) := by
      cases n with
      | zero => omega
      | succ n => simp [blockWord, wordEntry, IsBlockMinimum]
    have hs := Option.some.inj (hh.trans hb)
    have he : wordEntry P.1 ⟨0, hn⟩ = (P.1.part ⟨0, hn⟩).card := by
      unfold wordEntry
      exact ite_eq_left (by
        intro j hj
        change (0 : ℕ) ≤ j.1
        exact Nat.zero_le _)
    rw [he] at hs
    exact hs.symm

/-- The weight sequence with its value at `0` replaced by `1` (the paper's convention `w(0) = 1`). -/
def withUnitLeaf (w : ℕ → ℝ≥0) : ℕ → ℝ≥0 := Function.update w 0 1

/-- The weight `Ω^w(P) = ∏_{B ∈ P} w(|B|)` of a non-crossing partition
    ([KortchemskiMarzouk2015NonCrossing] l. 188). -/
def blockWeight (w : ℕ → ℝ≥0) {n : ℕ} (P : NonCrossingPartition n) : ℝ≥0 :=
  ∏ B ∈ P.1.parts, w B.card

/-- The partition function `Σ_{P ∈ NC_n} Ω^w(P)` ([KortchemskiMarzouk2015NonCrossing] l. 190). -/
noncomputable def partitionFunction (w : ℕ → ℝ≥0) (n : ℕ) : ℝ≥0 :=
  ∑ P : NonCrossingPartition n, blockWeight w P

/-- **Main result (iii).** The block weight of `P` is the degree-product weight of its tree. -/
theorem weight_eq_blockWeight (w : ℕ → ℝ≥0) {n : ℕ} (P : NonCrossingPartition n) :
    PlaneTree.weight (fun k => (withUnitLeaf w k : ℝ≥0∞)) (equivPlaneTree n P).1 =
      (blockWeight w P : ℝ≥0∞) := by
  rw [PlaneTree.weight, degrees_equivPlaneTree, blockWord, List.map_append, List.prod_append]
  simp only [List.map_ofFn, List.prod_ofFn, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, Function.comp_apply]
  have hu : (withUnitLeaf w 0 : ℝ≥0∞) = 1 := by
    simp [withUnitLeaf]
  rw [hu, mul_one]
  change _ = ((∏ B ∈ P.1.parts, w B.card : ℝ≥0) : ℝ≥0∞)
  rw [ENNReal.ofNNReal_finsetProd]
  calc
    _ = ∏ B ∈ P.1.parts, (withUnitLeaf w B.card : ℝ≥0∞) :=
      prod_labels_eq_prod_parts P.1 (fun k => (withUnitLeaf w k : ℝ≥0∞)) hu
    _ = _ := by
      apply Finset.prod_congr rfl
      intro B hB
      rw [withUnitLeaf, Function.update_of_ne]
      exact (Finset.card_ne_zero.mpr (P.1.nonempty_of_mem_parts hB))

/-- **Main result (iii).** The partition function is the total weight of plane trees with `n + 1`
vertices. -/
theorem partitionFunction_eq_sum_weight (w : ℕ → ℝ≥0) (n : ℕ) :
    (partitionFunction w n : ℝ≥0∞) =
      ∑ t : {t : PlaneTree // t.size = n + 1},
        PlaneTree.weight (fun k => (withUnitLeaf w k : ℝ≥0∞)) t.1 := by
  rw [partitionFunction, ENNReal.ofNNReal_finsetSum]
  exact Fintype.sum_equiv (equivPlaneTree n)
    (fun P => (blockWeight w P : ℝ≥0∞))
    (fun t => PlaneTree.weight (fun k => (withUnitLeaf w k : ℝ≥0∞)) t.1)
    (fun P => (weight_eq_blockWeight w P).symm)

/-- **(vi)** Exact admissibility: the partition function is positive iff `n` is a sum of block sizes
of positive weight (the empty sum allowed). -/
theorem partitionFunction_pos_iff (w : ℕ → ℝ≥0) (n : ℕ) :
    0 < partitionFunction w n ↔ ∃ l : List ℕ, l.sum = n ∧ ∀ k ∈ l, 0 < k ∧ 0 < w k := by
  classical
  constructor
  · intro h
    rw [partitionFunction, Finset.sum_pos_iff] at h
    obtain ⟨P, hP, hwP⟩ := h
    let l := P.1.parts.toList.map Finset.card
    refine ⟨l, ?_, ?_⟩
    · have hs := P.1.sum_card_parts
      simp only [l] at *
      simpa using hs
    · intro k hk
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hk
      have hBparts : B ∈ P.1.parts := Finset.mem_toList.mp hB
      have hcard : 0 < B.card := Finset.card_pos.mpr (P.1.nonempty_of_mem_parts hBparts)
      refine ⟨hcard, ?_⟩
      have hprod : 0 < ∏ C ∈ P.1.parts, w C.card := hwP
      have hwne : w B.card ≠ 0 := by
        intro hz
        rw [Finset.prod_eq_zero hBparts hz] at hprod
        exact (lt_irrefl 0 hprod)
      exact pos_iff_ne_zero.mpr hwne
  · rintro ⟨l, hsum, hl⟩
    let ds := l ++ List.replicate (n + 1 - l.length) 0
    let xs := ds.map (fun d : ℕ => (d : ℤ) - 1)
    have hlen : ds.length = n + 1 := by
      dsimp [ds]
      rw [List.length_append, List.length_replicate]
      have hle : l.length ≤ n := by
        calc
          l.length ≤ l.sum := List.length_le_sum_of_one_le l (by
            intro k hk
            exact (hl k hk).1)
          _ = n := hsum
      omega
    have hds : ∀ d ∈ ds, 0 ≤ d := by omega
    have hnonneg : ∀ i < xs.length, 0 ≤ (xs.take i).sum := by
      intro i hi
      rw [← List.map_take]
      have htake : ((ds.take i).map (fun d : ℕ => (d : ℤ) - 1)).sum =
          ((ds.take i).sum : ℤ) - ((ds.take i).length : ℤ) := by
        generalize ds.take i = u
        induction u with
        | nil => simp
        | cons d u ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add,
            Int.natCast_one, ih]
          omega
      rw [htake]
      have hilen : (ds.take i).length = i := by
        rw [List.length_take, Nat.min_eq_left]
        have hi' : i < ds.length := by simpa only [xs, List.length_map] using hi
        exact Nat.le_of_lt hi'
      rw [hilen]
      have hbound : i ≤ (ds.take i).sum := by
        by_cases hil : i ≤ l.length
        · rw [show ds.take i = l.take i by
            simp only [ds, List.take_append_of_le_length hil]]
          calc
            i = (l.take i).length := by
              rw [List.length_take, Nat.min_eq_left hil]
            _ ≤ (l.take i).sum := List.length_le_sum_of_one_le _ (by
              intro k hk
              exact (hl k (List.mem_of_mem_take hk)).1)
        · have hli : l.length ≤ i := by omega
          have hi_ds : i < ds.length := by simpa only [xs, List.length_map] using hi
          have hrep : i - l.length ≤ n + 1 - l.length := by
            rw [hlen] at hi_ds
            omega
          rw [show ds.take i = l ++ List.replicate (i - l.length) 0 by
            simp only [ds, List.take_append, List.take_of_length_le hli, List.take_replicate,
              Nat.min_eq_left hrep]]
          simp only [List.sum_append, List.sum_replicate, smul_zero, add_zero, hsum]
          have hi' : i < ds.length := by simpa only [xs, List.length_map] using hi
          omega
      omega
    have hx : IsTreeExcursion xs := by
      refine ⟨?_, ?_, hnonneg⟩
      · intro x hxmem
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hxmem
        omega
      · dsimp [xs]
        rw [show (ds.map (fun d : ℕ => (d : ℤ) - 1)).sum =
          (ds.sum : ℤ) - ds.length by
            induction ds with
            | nil => simp
            | cons d ds ih => simp only [List.map_cons, List.sum_cons, List.length_cons,
              Int.natCast_add, Int.natCast_one, ih]; omega]
        have hdsum : ds.sum = n := by simp [ds, hsum]
        rw [hdsum, hlen]
        omega
    obtain ⟨t, ht⟩ := PlaneTree.exists_ofIncrements?_eq_some xs hx
    have hcode := PlaneTree.ofIncrements?_eq_some_iff.mp ht
    change t.degrees.map (fun d : ℕ => (d : ℤ) - 1) = xs at hcode
    have hdeg : t.degrees = ds := by
      apply List.map_injective_iff.mpr
        (show Function.Injective (fun d : ℕ => (d : ℤ) - 1) from by
          intro a b hab
          have hab' : (a : ℤ) = (b : ℤ) := sub_left_inj.mp hab
          exact_mod_cast hab')
      exact hcode
    have htsize : t.size = n + 1 := by
      rw [← PlaneTree.length_degrees t, hdeg, hlen]
    have hwt : PlaneTree.weight (fun k => (withUnitLeaf w k : ℝ≥0∞)) t ≠ 0 := by
      rw [PlaneTree.weight_ne_zero_iff]
      intro d hd
      rw [hdeg] at hd
      have hdpos : 0 < d ∨ d = 0 := by omega
      rcases hdpos with hdpos | rfl
      · have hdl : d ∈ l := by
          rcases List.mem_append.mp hd with hdl | hdr
          · exact hdl
          · have := List.eq_of_mem_replicate hdr
            omega
        rw [withUnitLeaf, Function.update_of_ne (by omega : d ≠ 0)]
        exact_mod_cast (hl d hdl).2.ne'
      · simp [withUnitLeaf]
    have hsumt : 0 < ∑ u : {u : PlaneTree // u.size = n + 1},
        PlaneTree.weight (fun k => (withUnitLeaf w k : ℝ≥0∞)) u.1 := by
      rw [Finset.sum_pos_iff]
      exact ⟨⟨t, htsize⟩, Finset.mem_univ _, pos_iff_ne_zero.mpr hwt⟩
    rw [← partitionFunction_eq_sum_weight] at hsumt
    exact_mod_cast hsumt

private lemma parts_eq_empty_zero (P : NonCrossingPartition 0) : P.1.parts = ∅ := by
  apply Finpartition.parts_eq_empty_iff.mpr
  simp

private lemma eq_zero (P Q : NonCrossingPartition 0) : P = Q := by
  apply Subtype.ext
  apply Finpartition.ext
  rw [parts_eq_empty_zero P, parts_eq_empty_zero Q]

/-- **(vii)** Small cases. -/
theorem partitionFunction_zero (w : ℕ → ℝ≥0) : partitionFunction w 0 = 1 := by
  classical
  let P : NonCrossingPartition 0 := ⟨Finpartition.empty _, by
    simp [IsNonCrossing, Finpartition.empty_parts]⟩
  let _ : Unique (NonCrossingPartition 0) := { default := P, uniq := fun Q => eq_zero Q P }
  rw [partitionFunction, Fintype.sum_unique]
  simp [blockWeight, parts_eq_empty_zero]

private lemma part_zero_eq_univ_one (P : NonCrossingPartition 1) :
    P.1.part 0 = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro x
  have hx : x = 0 := Subsingleton.elim _ _
  rw [hx]
  exact P.1.mem_part (Finset.mem_univ _)

private lemma parts_eq_singleton_univ_one (P : NonCrossingPartition 1) :
    P.1.parts = {Finset.univ} := by
  apply Finset.eq_singleton_iff_nonempty_unique_mem.mpr
  refine ⟨⟨P.1.part 0, P.1.part_mem.mpr (Finset.mem_univ _)⟩, ?_⟩
  intro B hB
  rw [← part_zero_eq_univ_one P]
  obtain ⟨b, hb⟩ := P.1.nonempty_of_mem_parts hB
  have hb0 : b = 0 := Subsingleton.elim _ _
  subst b
  exact (P.1.part_eq_of_mem hB hb).symm

private lemma eq_one (P Q : NonCrossingPartition 1) : P = Q := by
  apply Subtype.ext
  apply Finpartition.ext
  rw [parts_eq_singleton_univ_one P, parts_eq_singleton_univ_one Q]

/-- **(vii)** One label. -/
theorem partitionFunction_one (w : ℕ → ℝ≥0) : partitionFunction w 1 = w 1 := by
  classical
  let P : NonCrossingPartition 1 := ⟨Finpartition.indiscrete (by simp [Finset.ext_iff]), by
    intro B hB C hC a b c d hab hbc hcd ha hc hb hd
    rw [Finpartition.indiscrete_parts] at hB hC
    simp only [Finset.mem_singleton] at hB hC
    rw [hB, hC]⟩
  let _ : Unique (NonCrossingPartition 1) := { default := P, uniq := fun Q => eq_one Q P }
  rw [partitionFunction, Fintype.sum_unique]
  simp [blockWeight, parts_eq_singleton_univ_one]

private def discreteTwo : NonCrossingPartition 2 := ⟨⊥, by
  intro B hB C hC a b c d hab hbc hcd ha hc hb hd
  rw [Finpartition.parts_bot] at hB hC
  simp only [Finset.mem_map] at hB hC
  obtain ⟨x, hx, rfl⟩ := hB
  obtain ⟨y, hy, rfl⟩ := hC
  simp_all
  omega⟩

private def indiscreteTwo : NonCrossingPartition 2 :=
  ⟨Finpartition.indiscrete (by simp [Finset.ext_iff]), by
    intro B hB C hC a b c d hab hbc hcd ha hc hb hd
    rw [Finpartition.indiscrete_parts] at hB hC
    simp only [Finset.mem_singleton] at hB hC
    rw [hB, hC]⟩

private lemma discreteTwo_or_indiscreteTwo (P : NonCrossingPartition 2) :
    P = discreteTwo ∨ P = indiscreteTwo := by
  fin_cases P
  · exact Or.inl (by rfl)
  · exact Or.inr (by rfl)

private lemma blockWeight_discreteTwo (w : ℕ → ℝ≥0) :
    blockWeight w discreteTwo = w 1 ^ 2 := by
  change (∏ B ∈ (⊥ : Finpartition (Finset.univ : Finset (Fin 2))).parts, w B.card) = _
  rw [Finpartition.parts_bot]
  simp [Finset.univ_fin2, pow_two]

private lemma blockWeight_indiscreteTwo (w : ℕ → ℝ≥0) :
    blockWeight w indiscreteTwo = w 2 := by
  change (∏ B ∈ (Finpartition.indiscrete (by simp [Finset.ext_iff] :
    (Finset.univ : Finset (Fin 2)) ≠ ∅)).parts, w B.card) = _
  rw [Finpartition.indiscrete_parts]
  simp

/-- **(vii)** Two labels: the discrete partition and the one-block partition. -/
theorem partitionFunction_two (w : ℕ → ℝ≥0) : partitionFunction w 2 = w 1 ^ 2 + w 2 := by
  classical
  rw [partitionFunction, ← Finset.sum_erase_add _ _ (Finset.mem_univ discreteTwo),
    Finset.sum_eq_single indiscreteTwo]
  · rw [blockWeight_discreteTwo, blockWeight_indiscreteTwo, add_comm]
  · intro P hP hne
    rcases discreteTwo_or_indiscreteTwo P with rfl | rfl
    · simp at hP
    · exact (hne rfl).elim
  · intro h
    exact (h (by decide)).elim

private def discretePartition (n : ℕ) : NonCrossingPartition n := ⟨⊥, by
  intro B hB C hC a b c d hab hbc hcd ha hc hb hd
  rw [Finpartition.parts_bot] at hB hC
  simp only [Finset.mem_map] at hB hC
  obtain ⟨x, hx, rfl⟩ := hB
  obtain ⟨y, hy, rfl⟩ := hC
  simp_all
  omega⟩

private lemma eq_discretePartition_iff {n : ℕ} (P : NonCrossingPartition n) :
    P = discretePartition n ↔ ∀ B ∈ P.1.parts, B.card = 1 := by
  constructor
  · rintro rfl B hB
    change B ∈ (⊥ : Finpartition (Finset.univ : Finset (Fin n))).parts at hB
    rw [Finpartition.parts_bot] at hB
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hB
    simp
  · intro h
    apply Subtype.ext
    apply Finpartition.ext
    ext B
    constructor
    · intro hB
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (h B hB)
      rw [show (discretePartition n).1 = (⊥ : Finpartition (Finset.univ : Finset (Fin n))) from rfl,
        Finpartition.parts_bot]
      simp
    · intro hB
      change B ∈ (⊥ : Finpartition (Finset.univ : Finset (Fin n))).parts at hB
      rw [Finpartition.parts_bot] at hB
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hB
      have hp := h (P.1.part x) (P.1.part_mem.mpr (Finset.mem_univ _))
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hp
      have hxy : x = y := by
        have hxmem : x ∈ P.1.part x := P.1.mem_part (Finset.mem_univ _)
        rw [hy] at hxmem
        simpa using hxmem
      subst y
      change {x} ∈ P.1.parts
      rw [← hy]
      exact P.1.part_mem.mpr (Finset.mem_univ _)

private lemma blockWeight_indicator_one {n : ℕ} (P : NonCrossingPartition n) :
    blockWeight (fun k => if k = 1 then 1 else 0) P =
      if ∀ B ∈ P.1.parts, B.card = 1 then 1 else 0 := by
  classical
  unfold blockWeight
  split_ifs with h
  · apply Finset.prod_eq_one
    intro B hB
    simp [h B hB]
  · push Not at h
    obtain ⟨B, hB, hcard⟩ := h
    apply Finset.prod_eq_zero hB
    simp [hcard]

/-- **(vii)** Only singletons allowed (`𝒜 = {1}`). -/
theorem partitionFunction_indicator_one (n : ℕ) :
    partitionFunction (fun k => if k = 1 then 1 else 0) n = 1 := by
  classical
  rw [partitionFunction, Finset.sum_eq_single (discretePartition n)]
  · rw [blockWeight_indicator_one, ite_eq_left]
    exact (eq_discretePartition_iff (discretePartition n)).mp rfl
  · intro P hP hne
    rw [blockWeight_indicator_one, ite_eq_right]
    intro h
    exact hne ((eq_discretePartition_iff P).mpr h)
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- **(vii)** No positive weight: no partition of a nonempty set has positive weight. -/
theorem partitionFunction_eq_zero_of_forall (w : ℕ → ℝ≥0) (hw : ∀ k, 1 ≤ k → w k = 0) {n : ℕ}
    (hn : 0 < n) : partitionFunction w n = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro P hP
  unfold blockWeight
  let i : Fin n := ⟨0, hn⟩
  apply Finset.prod_eq_zero (P.1.part_mem.mpr (Finset.mem_univ i))
  apply hw
  exact Finset.card_pos.mpr (P.1.part_nonempty.mpr (Finset.mem_univ i))

end BGW.Combinatorics.NonCrossingPartition
