/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Laminations.Finite
import BGW.Laminations.Continuous

/-!
# Narrow consumer examples: laminations of the closed disk

The only BGW imports are `BGW.Laminations.Finite` and `BGW.Laminations.Continuous`. The examples check the boundary
parametrization, the finite laminations of non-crossing partitions (including the `n = 0` singleton fallback),
continuous codings and the closedness of the set of laminations.
-/

@[expose] public section

open Set Filter Topology
open TopologicalSpace

namespace BGW.Laminations

example : boundaryPoint 0 = boundaryPoint 1 := boundaryPoint_zero_eq_one

example (P : Combinatorics.NonCrossingPartition 0) :
    (finiteCompacts P : Set ClosedDisk) = {boundaryPoint 0} := finiteCompacts_zero P

example {n : ℕ} (P : Combinatorics.NonCrossingPartition n) :
    (finiteCompacts P : Set ClosedDisk) = codedSet (finiteChordRelation P) :=
  coe_finiteCompacts P

example {n : ℕ} (hn : 0 < n) (P : Combinatorics.NonCrossingPartition n) :
    codedSet (finiteChordRelation P) = ⋃ p ∈ finiteChordRelation P, chord p.1 p.2 :=
  codedSet_finiteChordRelation_of_pos hn P

example {n : ℕ} (P : Combinatorics.NonCrossingPartition n) :
    NonCrossingFamily (finiteChordRelation P) := nonCrossingFamily_finiteChordRelation P

example (P : Combinatorics.NonCrossingPartition 1) :
    IsGeodesicLamination (finiteCompacts P) := isGeodesicLamination_finiteCompacts P

example (P : Combinatorics.NonCrossingPartition 2) :
    IsGeodesicLamination (finiteCompacts P) := isGeodesicLamination_finiteCompacts P

example {n : ℕ} {B : Finset (Fin n)} (hB : B.Nonempty) (i : Fin n) :
    cyclicSuccessor B i ∈ B := cyclicSuccessor_mem hB i

example {n : ℕ} {B : Finset (Fin n)} {i : Fin n}
    (h : (B.filter fun j => i < j).Nonempty) :
    cyclicSuccessor B i = (B.filter fun j => i < j).min' h :=
  cyclicSuccessor_of_exists_gt h

example {n : ℕ} {B : Finset (Fin n)} (hB : B.Nonempty) {i : Fin n}
    (h : ¬(B.filter fun j => i < j).Nonempty) :
    cyclicSuccessor B i = B.min' hB := cyclicSuccessor_of_not_exists_gt hB h

example (f : C(unitInterval, ℝ)) (s : unitInterval) :
    (s, s) ∈ continuousChordRelation f := continuousChordRelation_refl f s

example (f : C(unitInterval, ℝ)) {s t : unitInterval} :
    (s, t) ∈ continuousChordRelation f ↔ (t, s) ∈ continuousChordRelation f :=
  continuousChordRelation_symm f

example (f : C(unitInterval, ℝ)) (t : unitInterval) :
    boundaryPoint t ∈ continuousCompacts f := boundaryPoint_mem_continuousCompacts f t

example (f : C(unitInterval, ℝ)) (hf : NonCrossingFamily (continuousChordRelation f)) :
    IsGeodesicLamination (continuousCompacts f) :=
  isGeodesicLamination_continuousCompacts f hf

example (f : C(unitInterval, ℝ)) :
    continuousCompacts (Real.sqrt 2 • f) = continuousCompacts f :=
  continuousCompacts_smul f (Real.sqrt_pos.mpr (by norm_num))

example : NonCrossingPair ((0 : unitInterval), 0) ((0 : unitInterval), 0) := Or.inl rfl

example : IsClosed {K : NonemptyCompacts ClosedDisk |
    IsGeodesicLamination K} := isClosed_isGeodesicLamination

example : CompactSpace Lamination := inferInstance

example {n : ℕ} (hn : 0 < n) :
    (labelTime (⟨0, hn⟩ : Fin n) : ℝ) = 1 / (n : ℝ) := by
  simp only [labelTime, Nat.zero_add, Nat.cast_one]

-- The three consecutive edges of a three-label partition share endpoints.
example (P : Combinatorics.NonCrossingPartition 3) (i : Fin 3) :
    NonCrossingPair
      (labelTime i, labelTime (cyclicSuccessor (P.1.part i) i))
      (labelTime (cyclicSuccessor (P.1.part i) i),
        labelTime (cyclicSuccessor (P.1.part (cyclicSuccessor (P.1.part i) i))
          (cyclicSuccessor (P.1.part i) i))) := by
  apply nonCrossingFamily_finiteChordRelation P
  · exact ⟨i, rfl⟩
  · exact ⟨cyclicSuccessor (P.1.part i) i, rfl⟩

-- A constant path still has the stated boundary inclusion.
example (c : ℝ) (t : unitInterval) :
    boundaryPoint t ∈ continuousCompacts (ContinuousMap.const unitInterval c) :=
  boundaryPoint_mem_continuousCompacts _ t

-- Concrete empty, one-label, and two-label one-block partitions.
private def oneBlock (n : ℕ) : Combinatorics.NonCrossingPartition n :=
  ⟨⊤, fun _ hB _ hC _ _ _ _ _ _ _ _ _ _ _ =>
    Finpartition.parts_top_subsingleton _ hB hC⟩

example : (finiteCompacts (oneBlock 0) : Set ClosedDisk) = {boundaryPoint 0} :=
  finiteCompacts_zero _

example : IsGeodesicLamination (finiteCompacts (oneBlock 1)) :=
  isGeodesicLamination_finiteCompacts _

example : IsGeodesicLamination (finiteCompacts (oneBlock 2)) :=
  isGeodesicLamination_finiteCompacts _

end BGW.Laminations
