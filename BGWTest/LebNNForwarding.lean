/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.StableTrees.ExcursionMeasureWindow
import BGW.Probability.NNRealLebesgue

/-! Compatibility checks for the legacy nonnegative Lebesgue measure and its interval formula. -/

open scoped NNReal ENNReal

example : BGW.StableTrees.lebNN = BGW.Probability.lebNN := rfl

example (a b : ℝ≥0) :
    BGW.StableTrees.lebNN (Set.Ioc a b) = ((b - a : ℝ≥0) : ℝ≥0∞) :=
  BGW.StableTrees.lebNN_Ioc a b

example (a b : ℝ≥0) :
    BGW.Probability.lebNN (Set.Ioc a b) = ((b - a : ℝ≥0) : ℝ≥0∞) :=
  BGW.Probability.lebNN_Ioc a b
