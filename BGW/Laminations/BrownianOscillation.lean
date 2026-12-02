/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.BrownianPathRegularity

/-!
# Compatibility wrapper for `BrownianOscillation`

The path-regularity implementation now lives below the lamination layer. The former
qualified names and public import path are preserved here.
-/

@[expose] public section

namespace BGW.Laminations.BrownianAux

export BGW.ContinuumTrees.BrownianAux (
  not_ae_nonneg_shifted_brownian
  measure_nonneg_shifted_brownian_le
  measurable_compactPath
  measure_immediate_nonneg_brownian)

end BGW.Laminations.BrownianAux
