/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.Feller.Basic
import all BGW.Probability.Feller.SemigroupConvergenceAuxFinal

/-!
# Strong convergence of Feller semigroups (Trotter--Kato)

The semigroup parameter lies in `ℝ≥0`. For each `f : C₀(E, ℝ)`, strong compact-time
convergence
means convergence in the norm of `C₀(E, ℝ)` uniformly on `Icc 0 u` for every
`u : ℝ≥0`. At `u = 0`, `op_zero` makes the semigroup value equal to `f`, so the error is zero.
If `E` is empty,
then `C₀(E, ℝ)` is the zero function space. No complete-space or proper-space assumption on `E`
is required: completeness of `C₀(E, ℝ)` comes from completeness of the real codomain.
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal ZeroAtInfty

namespace BGW.Probability.Feller

variable {E : Type*}

/-- Strong `C₀` convergence of semigroup values, uniformly on every compact time interval.
For each fixed function and horizon, values converge in the norm of `C₀(E, ℝ)` uniformly for
time in `Icc 0 u`. -/
def StrongC0ConvergenceOnCompactTime [TopologicalSpace E] (S : ℕ → C0FellerSemigroup E)
    (Slimit : C0FellerSemigroup E) : Prop :=
  ∀ (f : C₀(E, ℝ)) (u : ℝ≥0), TendstoUniformlyOn
    (fun n t => (S n).op t f) (fun t => Slimit.op t f) atTop (Icc 0 u)

/-- The Trotter--Kato step for strongly continuous contraction semigroups used in
[BertoinKortchemski2016] (Kallenberg's Theorem 19.25, as cited there): if each approximating
semigroup has derivative `A n` on a common subspace `C`, `C` is a core for the limit generator
`Alimit`, and `A n f → Alimit f` in norm for every `f ∈ C`, then every `C₀` value converges,
uniformly on compact time intervals. -/
theorem strongC0ConvergenceOnCompactTime_of_generator_convergence [MetricSpace E]
    (S : ℕ → C0FellerSemigroup E) (Slimit : C0FellerSemigroup E)
    (A : ℕ → C₀(E, ℝ) → C₀(E, ℝ)) (Alimit : C₀(E, ℝ) → C₀(E, ℝ))
    (C : Submodule ℝ C₀(E, ℝ)) (hC : ∀ n, IsGeneratorOn (S n) (A n) C)
    (hClimit : IsGeneratorCoreOn Slimit Alimit C)
    (hgen : ∀ f, f ∈ C → Tendsto (fun n => ‖A n f - Alimit f‖) atTop (𝓝 0)) :
    StrongC0ConvergenceOnCompactTime S Slimit := by
  let T : ℕ → TrotterKatoConvergence.ContractionSemigroup C₀(E, ℝ) := fun n => TrotterKatoConvergence.ofC0 (S n)
  let Tlimit : TrotterKatoConvergence.ContractionSemigroup C₀(E, ℝ) := TrotterKatoConvergence.ofC0 Slimit
  intro f u
  exact TrotterKatoConvergence.contractionSemigroup_tendstoUniformlyOn T Tlimit A Alimit C
    (fun n f hf => (hC n).semigroup_derivative f hf)
    (fun f hf => hClimit.semigroup_derivative f hf) hClimit.graph_dense hgen f u

end BGW.Probability.Feller
