/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.StableTrees.StableProcessLaw

/-!
# Narrow consumer: generic stable-process law and exact self-attraction

At index two, this checks the empty, one-step, and two-step sum laws and derives the real step-path
functional limit from the exact stable self-attraction interface.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace BGW.StableTrees

open BGW.Probability.RealWalk

example : sumLaw (stableLaw 2) 0 = stableLawAt 2 0 :=
  sumLaw_stableLaw_zero 2

example : sumLaw (stableLaw 2) 1 = stableLawAt 2 1 := by
  simpa using sumLaw_stableLaw (θ := (2 : ℝ)) (by norm_num) 1

example : sumLaw (stableLaw 2) 2 = stableLawAt 2 2 := by
  simpa using sumLaw_stableLaw (θ := (2 : ℝ)) (by norm_num) 2

example :
    Tendsto
      (fun n => stepPathLaw (stableLaw 2) 1 (fun n : ℕ => (n : ℝ) ^ (1 / (2 : ℝ))) n)
      atTop (𝓝 (stableProcessLaw 2 1)) :=
  (isRealStableAttracted_stableLaw (θ := (2 : ℝ)) (by norm_num)).tendsto_stepPathLaw
    (by norm_num)

end BGW.StableTrees
