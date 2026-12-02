/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The index-one stable law

Defines the spectrally positive index-one stable law by its probability and Laplace-transform
properties, its characteristic function, and the chosen probability measure `stableLawOne`.

Adapted from the formalization of arXiv:2503.07530 (Kortchemski–Vetter), modules
`SubcriticalCauchy/CauchyOneLaw.lean` and `SubcriticalCauchy/CauchyOneUnique.lean`. The declarations
are renamed from `IsCauchyOneLaw`, `cauchyOneCF`,
and the Cauchy-law selector to `IsStableOneLaw`, `stableOneCF`, and `stableLawOne`; `stableLawOne`
is a new total choice wrapper. No step-law or attraction definitions are imported here.
-/

@[expose] public section

open MeasureTheory

namespace BGW.StableTrees.IndexOne

/-- `ρ` is the index-one spectrally positive stable law `𝒞₁`: a probability law with
`E[exp(-s X)] = exp(s log s)` for every `s > 0`. The body is the Cauchy project's
`IsCauchyOneLaw`. -/
def IsStableOneLaw (ρ : Measure ℝ) : Prop :=
  IsProbabilityMeasure ρ ∧ ∀ s : ℝ, 0 < s →
    Integrable (fun x => Real.exp (-(s * x))) ρ ∧
      ∫ x, Real.exp (-(s * x)) ∂ρ = Real.exp (s * Real.log s)

/-- The characteristic function of `𝒞₁`: `t ↦ exp(-(π/2)|t| - i t log|t|)`. -/
noncomputable def stableOneCF (t : ℝ) : ℂ :=
  Complex.exp (-((Real.pi / 2 * |t| : ℝ) : ℂ) - (t * Real.log |t| : ℝ) * Complex.I)

open Classical in
/-- The index-one stable law `𝒞₁`, chosen among the laws satisfying `IsStableOneLaw`. If
there were none,
it would be the Dirac mass at `0`; that junk case cannot occur, by
`isStableOneLaw_stableLawOne`. -/
noncomputable def stableLawOne : ProbabilityMeasure ℝ :=
  if h : ∃ ρ : Measure ℝ, IsStableOneLaw ρ then ⟨h.choose, h.choose_spec.1⟩
  else ⟨Measure.dirac 0, inferInstance⟩

end BGW.StableTrees.IndexOne
