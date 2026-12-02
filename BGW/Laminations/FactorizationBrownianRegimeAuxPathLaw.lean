/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Multitype.TwoType.BorelZeroDensity
import all BGW.Multitype.TwoType.ExceptionalRootTransferRerootLawAux

/-!
# [FerayKortchemski2018] Brownian regime: the shifted residual path law as a pushforward

The positive- and zero-density path convergence statements concern `shiftedResidualPathLaw`, whose
body (and that of
`finiteTreePathLaw`) is `@[no_expose]`. This helper identifies its measure with the pushforward of
the shifted-root conditional law by the black residual path. The proof-only `import all` of
`ExceptionalRootTransferRerootLawAux` uses no private name; it only unfolds the two
`@[no_expose]` definitions.
-/

public section

open MeasureTheory
open BGW BGW.Skorokhod

namespace BGW.Laminations.LongCycleFactorization.AuxPathLaw

open BGW.Multitype.TwoType

/-- The shifted residual path law of [FerayKortchemski2018] is the pushforward of the
shifted-root conditional law by the black residual path of the underlying plane tree. -/
theorem coe_shiftedResidualPathLaw (m K : ℕ) (hKm : K < m) (B : ℝ) :
    (BGW.Multitype.TwoType.LongCycleFactorization.shiftedResidualPathLaw m K hKm B : Measure (D 1 ℝ)) =
      ((BGW.Multitype.TwoType.LongCycleFactorization.shiftedRootCountLaw m K hKm).map
        fun s => blackResidualPath s.1.tree B).toMeasure := by
  let _ : MeasurableSpace (CountCell .even (m - K) (K + 1)) := ⊤
  unfold BGW.Multitype.TwoType.LongCycleFactorization.shiftedResidualPathLaw
    BGW.Multitype.TwoType.LongCycleFactorization.shiftedRootCountLaw
    BGW.Multitype.TwoType.shiftedResidualPathLaw finiteTreePathLaw
  exact PMF.toMeasure_map _ _ measurable_from_top

end BGW.Laminations.LongCycleFactorization.AuxPathLaw
