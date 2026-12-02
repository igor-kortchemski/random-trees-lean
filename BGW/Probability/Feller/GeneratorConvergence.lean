/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.Feller.Basic
public import BGW.Probability.Feller.SemigroupConvergence
public import BGW.Probability.Feller.PathLawConvergence

/-!
# Generator convergence for Feller path laws

This module proves convergence of fixed-horizon Feller path laws from convergence of their
generators on a common graph core.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology ProbabilityTheory ZeroAtInfty

namespace BGW.Probability.Feller

open BGW.Skorokhod

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]

/-- Weak convergence of fixed-horizon Markov-compatible Feller path laws from a shared limit graph
core, derivative agreement for every approximant and convergent starts. This is the fixed-horizon
path-law consequence of Kallenberg, *Foundations of Modern Probability*, second edition (2002),
Theorem 19.25, as cited by `Kal02` in [BertoinKortchemski2016]. -/
theorem tendsto_pathLaw_of_generator_convergence [TopologicalSpace.SeparableSpace E]
    [LocallyCompactSpace E] {T : ℝ}
    (S : ℕ → C0FellerSemigroup E) (Slimit : C0FellerSemigroup E)
    (P : ∀ n, HasFellerPathLaw (S n) (T := T)) (Plimit : HasFellerPathLaw Slimit (T := T))
    (A : ℕ → C₀(E, ℝ) → C₀(E, ℝ)) (Alimit : C₀(E, ℝ) → C₀(E, ℝ))
    (C : Submodule ℝ C₀(E, ℝ)) (hC : ∀ n, IsGeneratorOn (S n) (A n) C)
    (hClimit : IsGeneratorCoreOn Slimit Alimit C) {x : ℕ → E} {xlimit : E}
    (hx : Tendsto x atTop (𝓝 xlimit))
    (hgen : ∀ f, f ∈ C → Tendsto (fun n => ‖A n f - Alimit f‖) atTop (𝓝 0)) :
    Tendsto (fun n => (P n).pathLaw (x n)) atTop (𝓝 (Plimit.pathLaw xlimit)) := by
  apply tendsto_pathLaw_of_strongC0ConvergenceOnCompactTime S Slimit P Plimit _ hx
  exact strongC0ConvergenceOnCompactTime_of_generator_convergence
    S Slimit A Alimit C hC hClimit hgen

end BGW.Probability.Feller


