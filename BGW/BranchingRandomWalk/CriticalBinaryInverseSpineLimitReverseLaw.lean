/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitMarkedLaw
public import BGW.BranchingRandomWalk.CriticalBinaryReversePathLimit
public import BGW.BranchingRandomWalk.CriticalBinaryReverseExitWindowFunctionals

/-!
# Critical reverse-exit and retained-data laws

This module keeps the former import path of the reverse-exit limit law and the retained-data
conditional kernel. The law `exists_criticalBinaryReverseExitLimitLaw` is owned by
`CriticalBinaryReversePathLimit`; the conditional-kernel identity
`ae_criticalReverseWindowConditionalKernel_eq_product` and the two conditional averages are owned
by `CriticalBinaryReverseExitWindowFunctionals`. Both are re-exported here.
-/
