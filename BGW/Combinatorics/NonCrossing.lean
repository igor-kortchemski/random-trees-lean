/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.NonCrossing.Basic
public import BGW.Combinatorics.NonCrossing.Word
public import BGW.Combinatorics.NonCrossing.Sibling
public import BGW.Combinatorics.NonCrossing.TreeEquiv
public import BGW.Combinatorics.NonCrossing.Weight
public import BGW.Combinatorics.NonCrossing.Law
public import BGW.Combinatorics.NonCrossing.Count
public import BGW.Combinatorics.NonCrossing.BlockCount

/-!
# Simply generated non-crossing partitions

An optional topic layer, not imported by `BGW`: the finite part of Kortchemski–Marzouk, *Simply
generated non-crossing partitions* (arXiv:1503.09174), §2 and a consequence of §3.2.

* `NonCrossingPartition.equivPlaneTree`: non-crossing partitions of `Fin n` correspond to plane
  trees with `n + 1` vertices through the sibling-block map `P∘` (blocks are sets of siblings);
  the outdegree sequence of the tree is the block-minimum word of the partition.
* `NonCrossingPartition.weight_eq_blockWeight`, `partitionFunction_eq_sum_weight`: block weights
  are degree-product weights, so the partition function is a total tree weight.
* `NonCrossingPartition.map_simplyGeneratedPMF_equivPlaneTree`: the simply generated partition is
  carried to the simply generated tree; `toMeasure_map_simplyGeneratedPMF`: under an exponential
  tilt, that tree is the Bienaymé tree conditioned to have `n + 1` vertices.
* `NonCrossingPartition.simplyGeneratedPMF_sizeCounts`: the exact joint law of block counts, and
  `card_sizeCounts`, a derived marked counting identity.

The geometric dual of the paper, the Janson–Stefánsson bijection and the asymptotic theorems are
not formalized here.
-/
