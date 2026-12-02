/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.BrownianPathRegularity
public import BGW.Laminations.BrownianAux

/-!
# Compatibility wrapper for `RotationRegularity`

The path-regularity implementation now lives below the lamination layer. The former
qualified names and public import path are preserved here.
-/

@[expose] public section

namespace BGW.Laminations.BrownianAux

export BGW.ContinuumTrees.BrownianAux (
  exists_isLocalMin_of_intervalMin_lt
  denseLocalMinima_of_oscillation
  not_isLocalMin_zero
  regularLocalMinima_rotate)

end BGW.Laminations.BrownianAux
