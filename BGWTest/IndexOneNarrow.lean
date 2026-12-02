/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.IndexOne.Limit

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Narrow consumer examples: the index-one stable limit

The only BGW import is `BGW.StableTrees.IndexOne.Limit`.  The first example applies the explicit
witness's tail-quantile and truncated-centering limit theorem.  The second distinguishes a
translation of `stableLawOne` from the original law by evaluating their Laplace transforms at `1`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal
open BGW.StableTrees BGW.StableTrees.Attraction BGW.StableTrees.IndexOne
open BGW.Probability.RandomWalk BGW.Analysis.AsymptoticInverse

/-- The explicit witness, normalized by its tail quantile and truncated centering, has the
index-one stable limit translated by `1 - γ_E`. -/
theorem indexOneWitness_tendsto_truncCentering (f : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n : ℕ => ∫ x, f x ∂((intWalk (stepLaw indexOneWitness) n).map
        (fun z : ℤ => ((z : ℝ) - truncCentering (stepLaw indexOneWitness)
          (tailQuantile (stepLaw indexOneWitness)) n) /
            tailQuantile (stepLaw indexOneWitness) n)))
      atTop (𝓝 (∫ y, f (y + (1 - Real.eulerMascheroniConstant))
        ∂(stableLawOne : Measure ℝ))) :=
  tendsto_truncCentering _ indexOneWitness_isIndexOneStepLaw
    (tendsto_mul_tail_tailQuantile _ indexOneWitness_isIndexOneStepLaw) f

/-- Translation by `1` changes `stableLawOne`: its Laplace transform at `1` is `1`, whereas the
translated law has Laplace transform `exp (-1)`. -/
theorem map_add_one_stableLawOne_ne :
    (stableLawOne : Measure ℝ).map (fun x : ℝ => x + 1) ≠ (stableLawOne : Measure ℝ) := by
  intro heq
  have hbase : ∫ x, Real.exp (-(1 * x)) ∂(stableLawOne : Measure ℝ) = 1 := by
    simpa using (isStableOneLaw_stableLawOne.2 1 zero_lt_one).2
  have htranslated :
      ∫ x, Real.exp (-(1 * x)) ∂((stableLawOne : Measure ℝ).map (fun x : ℝ => x + 1)) =
        Real.exp (-1) * ∫ x, Real.exp (-(1 * x)) ∂(stableLawOne : Measure ℝ) := by
    rw [integral_map_of_stronglyMeasurable (by fun_prop) (by fun_prop)]
    simp_rw [show ∀ x : ℝ, Real.exp (-(1 * (x + 1))) =
      Real.exp (-1) * Real.exp (-(1 * x)) by
        intro x
        rw [← Real.exp_add]
        congr 1
        ring]
    exact integral_const_mul _ _
  rw [heq, hbase, mul_one] at htranslated
  have hlt : Real.exp (-1) < Real.exp 0 :=
    Real.exp_lt_exp.mpr (show (-1 : ℝ) < 0 by norm_num)
  rw [Real.exp_zero] at hlt
  linarith
