/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinarySpinalChange
public import BGW.BranchingRandomWalk.CriticalBinaryReverseExitLhutEstimates
public import BGW.BranchingRandomWalk.CriticalBinaryReverseExitWindowFunctionals
public import BGW.BranchingRandomWalk.CriticalBinaryReversePathLimit

/-!
# Critical binary reverse exits

This module describes the overshoot and reversed increments at the first strict upper exit of
the critical binary walk. It also describes their joint limit under the ordinary and positive
walks, the global-good comparison of killed and nonkilled exit addresses, and the explicit
sibling-averaged functionals of [AidekonHuZindy2013]. It also exposes the fixed-window
comparison of returning and killed sibling exits.
-/

