/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.BrownianPathRegularity

/-!
# Compatibility wrapper for `BrownianAux`

The path-regularity implementation now lives below the lamination layer. The former
qualified names and public import path are preserved here.
-/

@[expose] public section

namespace BGW.Laminations.BrownianAux

export BGW.ContinuumTrees.BrownianAux (
  continuous_intervalMin
  strictAnti_regressionMinimumDifference
  measure_intervalMin_eq_intervalMin
  ae_vervaatBridge_loop_min
  ratTime
  coe_ratTime
  ae_rational_intervalMin_ne
  exists_rat_window_eq_min
  distinctLocalMinima_of_rational)

end BGW.Laminations.BrownianAux
