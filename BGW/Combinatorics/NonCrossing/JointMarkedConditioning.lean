/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.MarkedConditioning.Joint
public import BGW.Combinatorics.NonCrossing.Weight

/-!
# Joint marked conditioning for noncrossing partitions

The tree equivalence for noncrossing partitions transports marked block counts to joint marked
tree cells. Positive block sizes are essential: leaves do not correspond to blocks.
-/

@[expose] public section

namespace BGW.Combinatorics.NonCrossingPartition

/-- Restate `blockCountIn_eq_countP` with `treeACount` on the tree
representative. This is [KortchemskiMarzouk2015NonCrossing] line 1356's block-count/statistic
    correspondence. -/
theorem blockCountIn_eq_treeACount {n : ℕ}
    (P : NonCrossingPartition n) (A : Set ℕ) [DecidablePred (· ∈ A)]
    (hA : ∀ k ∈ A, 1 ≤ k) :
    P.blockCountIn A = PlaneTree.treeACount A (equivPlaneTree n P).1 := by
  rw [blockCountIn_eq_countP P A hA]
  unfold PlaneTree.treeACount
  congr 1
  funext k
  simp only [decide_eq_decide]

/-- Pulling a joint marked cell back through the S3_R20 tree equivalence gives exactly the
vector of block counts for positive block-size sets. This is [KortchemskiMarzouk2015NonCrossing]
    line 1356 for several
mark sets; the sets may repeat or overlap. -/
theorem preimage_jointMarkedSizeEvent {n r : ℕ}
    (A : Fin r → Set ℕ) [Π j, DecidablePred (· ∈ A j)] (m : Fin r → ℕ)
    (hA : ∀ j k, k ∈ A j → 1 ≤ k) :
    (fun P : NonCrossingPartition n => (equivPlaneTree n P).1.toLocallyFinite) ⁻¹'
        LocallyFinite.jointMarkedSizeEvent (n + 1) r A m =
      {P | ∀ j, P.blockCountIn (A j) = m j} := by
  ext P
  rw [Set.mem_preimage, LocallyFinite.toLocallyFinite_mem_jointMarkedSizeEvent_iff]
  simp only [Set.mem_ofPred_eq]
  rw [(equivPlaneTree n P).2]
  simp only [true_and]
  constructor
  · intro h j
    rw [blockCountIn_eq_treeACount P (A j) (hA j)]
    exact h j
  · intro h j
    rw [← blockCountIn_eq_treeACount P (A j) (hA j)]
    exact h j

end BGW.Combinatorics.NonCrossingPartition
