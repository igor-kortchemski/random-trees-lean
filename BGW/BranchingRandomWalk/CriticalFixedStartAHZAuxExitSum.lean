/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalFixedStartAHZAuxExitTail

/-!
# Exit-subtree progeny in the fixed-start AHZ assembly

Compatibility path. The original-position AHZ barrier `ahzBarrier`, the exit-subtree count
`exitSubtreeProgeny` and the fixed-start weight transfer now live in
`CriticalFixedStartAHZAuxExitBase`; the two exit-subtree limits `exitSubtreeTail_lower` and
`exitSubtreeTail_upper` ([AidekonHuZindy2013], (7.20)--(7.24) with all exits and Lemma 16(i)) are
proved in `CriticalFixedStartAHZAuxExitTail`. This module re-exports both, so
importers of the former home keep every declaration they used.
-/
