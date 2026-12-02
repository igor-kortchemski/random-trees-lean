/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.BrownianPathRegularity
public import BGW.Laminations.BrownianOscillation

/-!
# Compatibility wrapper for `BridgeUpwardOscillation`

The path-regularity implementation now lives below the lamination layer. The former
qualified names and public import path are preserved here.
-/

@[expose] public section

namespace BGW.Laminations.BrownianAux

export BGW.ContinuumTrees.BrownianAux (
  measure_nonneg_le_half
  measure_immediate_nonneg
  measure_immediate_nonpos_brownian
  leftWindowSupEventD
  measurableSet_leftWindowSupEventD
  le_ciSup_window
  ae_bridge_exists_gt_left)

end BGW.Laminations.BrownianAux
