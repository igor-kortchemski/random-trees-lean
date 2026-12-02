/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Exponential

/-!
# The next unit clock is independent of the holding-clock prefix
-/

open MeasureTheory ProbabilityTheory Set

namespace BGW.Probability.JumpHold

local instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos

private theorem map_expClockPrefix (n : ℕ) :
    let μ := Measure.infinitePi fun _ : ℕ => expMeasure 1
    μ.map (fun h => ((Iio n).domRestrict h, h n)) =
      (μ.map (Iio n).domRestrict).prod (expMeasure 1) := by
  dsimp only
  let μ := Measure.infinitePi fun _ : ℕ => expMeasure 1
  change μ.map (fun h => ((Iio n).domRestrict h, h n)) = _
  have hdisj : Disjoint (Iio n) ({n} : Set ℕ) := by simp
  have hind : iIndepFun (fun (i : ℕ) (h : ℕ → ℝ) => h i) μ :=
    iIndepFun_infinitePi (X := fun _ (x : ℝ) => x) (fun _ => measurable_id)
  have hind' : IndepFun (Iio n).domRestrict (fun h : ℕ → ℝ => h n) μ := by
    change IndepFun (fun h (i : Iio n) => h i) (fun h => h n) μ
    simpa only [Function.comp_def, id_eq] using
      (hind.indepFun_set _ _ hdisj measurable_pi_apply).comp measurable_id
        (measurable_pi_apply (⟨n, by simp⟩ : ({n} : Set ℕ)))
  rw [hind'.map_prod_eq_prod_map_map (Set.measurable_restrict _).aemeasurable
    (measurable_pi_apply n).aemeasurable]
  exact congrArg ((μ.map (Iio n).domRestrict).prod)
    (Measure.infinitePi_map_eval (fun _ : ℕ => expMeasure 1) n)

end BGW.Probability.JumpHold
