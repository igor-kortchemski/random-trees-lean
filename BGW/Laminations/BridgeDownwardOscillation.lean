/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.BrownianPathRegularity
public import BGW.Laminations.BrownianOscillation

/-!
# Compatibility wrapper for `BridgeDownwardOscillation`

The path-regularity implementation now lives below the lamination layer. The former
qualified names and public import path are preserved here.
-/

@[expose] public section

namespace BGW.Laminations.BrownianAux

export BGW.ContinuumTrees.BrownianAux (
  leftWindowEventD
  measurableSet_leftWindowEventD
  ciInf_window_le
  ae_bridge_intervalMin_ne_left)

end BGW.Laminations.BrownianAux
