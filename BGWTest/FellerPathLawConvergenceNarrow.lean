/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.Feller.PathLawConvergence

/-!
# Facade-only checks for fixed-horizon Feller path-law convergence

The checks cover the empty cylinder, zero-horizon convergence and an incomplete state space.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology ProbabilityTheory ZeroAtInfty

namespace BGW.Probability.Feller

open BGW.Skorokhod

private theorem empty_cylinder {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] {T : ℝ} (S : C0FellerSemigroup E) (P : HasFellerPathLaw S (T := T))
    (x : E) :
    (∫ p, ((List.nil.zip List.nil).map fun q : Set.Icc (0 : ℝ) T × C₀(E, ℝ) =>
      q.2 (p q.1)).prod ∂(P.pathLaw x : Measure (D T E))) = 1 := by
  exact (fellerMarkovCompatible_iff_cylinders S P.pathLaw).mp P.markov
    x [] [] rfl (by simp)

private theorem constant_convergence {E : Type*} [MetricSpace E] (S : C0FellerSemigroup E) :
    StrongC0ConvergenceOnCompactTime (fun _ => S) S := by
  intro f T
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  exact Filter.Eventually.of_forall (fun _ _ _ => by simpa using hε)

private theorem zero_horizon {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace.SeparableSpace E] [LocallyCompactSpace E]
    (S : C0FellerSemigroup E) (P : ℕ → HasFellerPathLaw S (T := 0))
    (Plimit : HasFellerPathLaw S (T := 0))
    {x : ℕ → E} {xlimit : E} (hx : Tendsto x atTop (𝓝 xlimit)) :
    Tendsto (fun n => (P n).pathLaw (x n)) atTop (𝓝 (Plimit.pathLaw xlimit)) := by
  exact tendsto_pathLaw_of_strongC0ConvergenceOnCompactTime
    (fun _ => S) S P Plimit (constant_convergence S) hx

private theorem incomplete_open_interval
    (S : ℕ → C0FellerSemigroup (Set.Ioo (0 : ℝ) 1))
    (Slimit : C0FellerSemigroup (Set.Ioo (0 : ℝ) 1))
    (P : ∀ n, HasFellerPathLaw (S n) (T := 1))
    (Plimit : HasFellerPathLaw Slimit (T := 1))
    (hS : StrongC0ConvergenceOnCompactTime S Slimit)
    {x : ℕ → Set.Ioo (0 : ℝ) 1} {xlimit : Set.Ioo (0 : ℝ) 1}
    (hx : Tendsto x atTop (𝓝 xlimit)) :
    Tendsto (fun n => (P n).pathLaw (x n)) atTop (𝓝 (Plimit.pathLaw xlimit)) := by
  let _ : LocallyCompactSpace (Set.Ioo (0 : ℝ) 1) := isOpen_Ioo.locallyCompactSpace
  exact tendsto_pathLaw_of_strongC0ConvergenceOnCompactTime S Slimit P Plimit hS hx

end BGW.Probability.Feller
