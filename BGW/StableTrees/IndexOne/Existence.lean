/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.IndexOne.Analytic
public import BGW.StableTrees.IndexOne.CharFun

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Existence and uniqueness of the index-one stable law

Proves `isStableOneLaw_stableLawOne` and `isStableOneLaw_iff`. Existence is analytic and free of any
offspring law, attraction or tree argument: the translated compound-Poisson
laws with the truncated Lévy measures `1_{x > 1/(n+1)} x^{-2} dx` have Laplace transforms converging
to `exp(s log s)` (`IndexOne.Analytic`), so Laplace continuity gives a probability law with that
transform (`exists_tendsto_compoundPoissonShift_levyOne`). The approximants converge to the
selector `stableLawOne` (`tendsto_compoundPoissonShift_levyOne_stableLawOne`). The earlier proof,
adapted from `SubcriticalCauchy/LateProofs/C1Exists.lean` (arXiv:2503.07530, Kortchemski–Vetter),
went through the normalized walk of an explicit tail witness; that witness and its limit theorems
remain available in `IndexOne.Witness` and `IndexOne.Limit`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace BGW.StableTrees.IndexOne
open BGW.Probability (compoundPoissonShift)

private theorem exists_isStableOneLaw : ∃ ρ : Measure ℝ, IsStableOneLaw ρ := by
  obtain ⟨Q, -, hQ⟩ := exists_tendsto_compoundPoissonShift_levyOne
  refine ⟨(Q : Measure ℝ), inferInstance, fun s hs => ?_⟩
  simpa only [neg_mul] using hQ s hs

/-- **Existence** of `𝒞₁`: `stableLawOne` has the Laplace transform `e^{s log s}`. -/
theorem isStableOneLaw_stableLawOne : IsStableOneLaw (stableLawOne : Measure ℝ) := by
  classical
  simp only [stableLawOne, exists_isStableOneLaw, ↓reduceDIte]
  change IsStableOneLaw exists_isStableOneLaw.choose
  exact exists_isStableOneLaw.choose_spec

/-- `IsStableOneLaw` characterizes `stableLawOne`. -/
theorem isStableOneLaw_iff {ρ : Measure ℝ} :
    IsStableOneLaw ρ ↔ ρ = (stableLawOne : Measure ℝ) := by
  exact ⟨fun hρ => hρ.unique isStableOneLaw_stableLawOne,
    fun hρ => hρ ▸ isStableOneLaw_stableLawOne⟩

/-- The translated compound-Poisson approximants with the truncated index-one Lévy measures
converge weakly to the index-one stable law `stableLawOne`. -/
theorem tendsto_compoundPoissonShift_levyOne_stableLawOne :
    Tendsto (fun n : ℕ => compoundPoissonShift (levyOneTrunc n) (truncShift n))
      atTop (𝓝 stableLawOne) := by
  obtain ⟨Q, hQlim, hQ⟩ := exists_tendsto_compoundPoissonShift_levyOne
  have hlaw : IsStableOneLaw (Q : Measure ℝ) :=
    ⟨inferInstance, fun s hs => by simpa only [neg_mul] using hQ s hs⟩
  have hQeq : Q = stableLawOne := Subtype.ext (isStableOneLaw_iff.mp hlaw)
  simpa only [hQeq] using hQlim

end BGW.StableTrees.IndexOne
