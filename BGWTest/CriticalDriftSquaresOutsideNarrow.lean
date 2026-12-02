/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.ContinuumTrees.BridgeConvergence.CriticalDriftSquares

/-!
# Ordinary-import consumer for critical-drift jump squares

A concrete composition of the public drift-invariance and large/small decomposition API.
-/

open scoped Topology
open BGW.Skorokhod

namespace BGW.Probability.BridgeConvergence

example (f : D 1 ℝ) (hf : Summable fun t : unitInterval => pathJump f t ^ 2) :
    largeJumpSquareSum 1 (driftPath 3 f) + smallJumpSquareSum 1 (driftPath 3 f) =
      jumpSquareSum f := by
  rw [largeJumpSquareSum_driftPath, smallJumpSquareSum_driftPath,
    largeJumpSquareSum_add_smallJumpSquareSum hf]

end BGW.Probability.BridgeConvergence
