/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.BrownianPathRegularity
public import BGW.Laminations.BrownianAux

/-!
# Compatibility wrapper for `VervaatRegularity`

The path-regularity implementation now lives below the lamination layer. The former
qualified names and public import path are preserved here.
-/

@[expose] public section

namespace BGW.Laminations.BrownianAux

export BGW.ContinuumTrees.BrownianAux (
  vervaatTotal
  measurable_vervaatTotal
  vervaatTotal_apply
  vervaatBridge_law_eq_map
  GoodBridgePath
  ae_goodBridgePath
  regular_vervaatTotal
  ae_regular_vervaatBridge)

end BGW.Laminations.BrownianAux
