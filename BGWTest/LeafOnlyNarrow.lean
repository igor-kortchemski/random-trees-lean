/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.LocallyFinite.MarkedConditioning.LeafOnly

/-!
# Narrow fixed-leaf conditioning consumer

The two accepted lower-layer applications require no dissection module.
-/

namespace BGW.LocallyFinite

open MeasureTheory ProbabilityTheory
open scoped ENNReal

example (μ : PMF ℕ) (hμ1 : μ 1 = 0) (n : ℕ) :
    (bienaymeLaw μ.toMeasure).restrict (leafCountEvent n) =
      (bienaymeLaw μ.toMeasure).restrict (leafOnlyEvent n) :=
  restrict_leafCountEvent_eq_restrict_leafOnlyEvent μ hμ1 n

example (μ : PMF ℕ) (n : ℕ) (t : BGW.PlaneTree) :
    (bienaymeLaw μ.toMeasure)[|leafOnlyEvent n] {t.toLocallyFinite} =
      if t.degreeCount 0 = n ∧ t.degreeCount 1 = 0 then
        BGW.PlaneTree.weight μ t / leafOnlyNormalizer μ n else 0 :=
  cond_leafOnlyEvent_singleton μ n t

end BGW.LocallyFinite
