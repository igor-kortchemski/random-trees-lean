/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.IndexOne.Existence

import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.Tactic.NormNum

/-!
# Narrow consumer examples: analytic existence of the index-one stable law

The only BGW import is `BGW.StableTrees.IndexOne.Existence`, whose closure is witness-free. The
examples apply the analytic existence theorem (compound Poisson approximants converge to
`stableLawOne`), the Laplace transform of a compound Poisson law with a unit jump and the
normalization of the first truncated approximant.
-/

@[expose] public section

open MeasureTheory Filter Topology
open BGW.Probability BGW.StableTrees BGW.StableTrees.IndexOne

/-- Analytic existence: the translated compound Poisson laws with the truncated index-one Lévy
measures converge weakly to `stableLawOne`. -/
example : Tendsto (fun n : ℕ => compoundPoissonShift (levyOneTrunc n) (truncShift n))
    atTop (𝓝 stableLawOne) :=
  tendsto_compoundPoissonShift_levyOne_stableLawOne

/-- Existence of a probability law with Laplace transform `exp (s log s)`, with no offspring law. -/
example : ∃ Q : ProbabilityMeasure ℝ,
    Tendsto (fun n : ℕ => compoundPoissonShift (levyOneTrunc n) (truncShift n)) atTop (𝓝 Q) :=
  let ⟨Q, hQ, _⟩ := exists_tendsto_compoundPoissonShift_levyOne
  ⟨Q, hQ⟩

/-- Laplace transform of a compound Poisson law with a single unit jump of intensity one. -/
example (s : ℝ) (hs : 0 ≤ s) :
    ∫ x, Real.exp (-(s * x))
        ∂(compoundPoissonShift (diracProba (1 : ℝ)).toFiniteMeasure 0
          : Measure ℝ) = Real.exp (Real.exp (-s) - 1) := by
  rw [integral_exp_neg_mul_compoundPoissonShift _ (by simp) 0 hs]
  have h : ((diracProba (1 : ℝ) : ProbabilityMeasure ℝ) : Measure ℝ) = Measure.dirac 1 := rfl
  simp [h]

/-- Normalization at `n = 0`: the first truncation level is `1` and the shift is `γ - 1`. -/
example : truncLevel 0 = 1 ∧ truncShift 0 = Real.eulerMascheroniConstant - 1 := by
  refine ⟨by simp [truncLevel], ?_⟩
  simp [truncShift, truncLevel]
