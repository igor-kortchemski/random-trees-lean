/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Order.Partition.Finpartition

/-!
# Non-crossing partitions

Non-crossing partitions of `Fin n` (the labels `1, …, n` of Kortchemski–Marzouk, *Simply generated
non-crossing partitions*, arXiv:1503.09174, shifted by one), their block statistics, and the
block-minimum word, which records the size of each block at its least element.

The predicate `IsNonCrossing` is the alternating-quadruple form of the paper's definition (convex
hulls of the blocks pairwise disjoint, l. 175; non-crossing chords, l. 349); the geometric equivalence
is not formalized. This module depends on no tree or probability theory.
-/

@[expose] public section

namespace BGW.Combinatorics

/-- A partition of `Fin n` is non-crossing if no two distinct blocks alternate: there are no
`a < b < c < d` with `a, c` in one block and `b, d` in another. This is the paper's definition
(convex hulls of the blocks pairwise disjoint, [KortchemskiMarzouk2015NonCrossing] l. 175;
    equivalently, non-crossing chords,
l. 349) for `n` points in convex position; that geometric equivalence is not formalized. -/
def IsNonCrossing {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) : Prop :=
  ∀ B ∈ P.parts, ∀ C ∈ P.parts, ∀ a b c d : Fin n,
    a < b → b < c → c < d → a ∈ B → c ∈ B → b ∈ C → d ∈ C → B = C

instance decidablePredIsNonCrossing {n : ℕ} : DecidablePred (IsNonCrossing (n := n)) := fun P => by
  unfold IsNonCrossing; infer_instance

/-- Non-crossing partitions of `Fin n` (the paper's `NC_n`, with labels shifted by one). -/
abbrev NonCrossingPartition (n : ℕ) : Type :=
  {P : Finpartition (Finset.univ : Finset (Fin n)) // IsNonCrossing P}

/-- The block-minimum word of a partition of `Fin n`: for `i < n`, the size of the block of `i` if
`i` is its least element and `0` otherwise, followed by a final `0`. -/
def blockWord {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) : List ℕ :=
  List.ofFn (fun i : Fin n => if ∀ j ∈ P.part i, i ≤ j then (P.part i).card else 0) ++ [0]

namespace NonCrossingPartition

/-- The number of blocks. -/
def blockCount {n : ℕ} (P : NonCrossingPartition n) : ℕ := P.1.parts.card

/-- The number of blocks of size `k`. -/
def sizeCount {n : ℕ} (P : NonCrossingPartition n) (k : ℕ) : ℕ :=
  (P.1.parts.filter (fun B => B.card = k)).card

/-- The number of blocks whose size lies in `A` (the paper's `ζ_A`,
    [KortchemskiMarzouk2015NonCrossing] l. 1319). -/
def blockCountIn {n : ℕ} (P : NonCrossingPartition n) (A : Set ℕ) [DecidablePred (· ∈ A)] : ℕ :=
  (P.1.parts.filter (fun B => B.card ∈ A)).card

end NonCrossingPartition

end BGW.Combinatorics
