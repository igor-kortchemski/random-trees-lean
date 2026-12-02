/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Skorokhod.MeasurableLaws
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-!
# Basic Feller semigroup and path-law interfaces

This module defines strongly continuous contraction semigroups on continuous functions vanishing
at infinity, ordered-cylinder Markov compatibility, and the graph-core interface used to obtain
convergence of fixed-horizon Feller path laws.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology ProbabilityTheory ZeroAtInfty

namespace BGW.Probability.Feller

open BGW.Skorokhod

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]

/-- A strongly continuous contraction semigroup on `C₀`. The structure provides the semigroup law
(written additively on `ℝ≥0`), contractivity and strong continuity. Positivity is not a field: a
compatible path law (`HasFellerPathLaw`) gives it at the times of its horizon. -/
structure C0FellerSemigroup (E : Type*) [TopologicalSpace E] where
  /-- The semigroup operator at a nonnegative time. -/
  op : ℝ≥0 → C₀(E, ℝ) →L[ℝ] C₀(E, ℝ)
  op_zero : op 0 = ContinuousLinearMap.id ℝ _
  op_add : ∀ s t f, op (s + t) f = op t (op s f)
  contractive : ∀ t, ‖op t‖ ≤ 1
  stronglyContinuous : ∀ f, Continuous fun t => op t f

/-- The nested semigroup factor associated with a nonempty ordered cylinder. The empty-list value
is unused junk. -/
private def fellerFactors (S : C0FellerSemigroup E) :
    List (ℝ≥0 × C₀(E, ℝ)) → C₀(E, ℝ)
  | [] => 0
  | [(_, f)] => f
  | (t, f) :: (s, g) :: rest =>
      f * S.op (s - t) (fellerFactors S ((s, g) :: rest))

/-- Semigroup mean of a cylinder, with the empty cylinder normalized to one. -/
private def fellerCylinderMean (S : C0FellerSemigroup E) (x : E) :
    List (ℝ≥0 × C₀(E, ℝ)) → ℝ
  | [] => 1
  | (t, f) :: rest => S.op t (fellerFactors S ((t, f) :: rest)) x

/-- Path-space mean of the product of values at the listed times and test functions. -/
private noncomputable def fellerPathMean {T : ℝ} (μ : ProbabilityMeasure (D T E))
    (times : List (Set.Icc (0 : ℝ) T)) (functions : List C₀(E, ℝ)) : ℝ :=
  ∫ p, ((times.zip functions).map fun q => q.2 (p q.1)).prod ∂(μ : Measure (D T E))

/-- Semigroup mean of the cylinder obtained by zipping times and test functions. -/
private def fellerKernelMean {T : ℝ} (S : C0FellerSemigroup E) (x : E)
    (times : List (Set.Icc (0 : ℝ) T)) (functions : List C₀(E, ℝ)) : ℝ :=
  fellerCylinderMean S x ((times.zip functions).map fun q => (q.1.1.toNNReal, q.2))

/-- The nested fold computes the time and factor of a nonempty cylinder. -/
private def fellerFold (S : C0FellerSemigroup E) :
    List (ℝ≥0 × C₀(E, ℝ)) → Option (ℝ≥0 × C₀(E, ℝ)) :=
  List.foldr (fun q acc => some (q.1,
    match acc with
    | none => q.2
    | some r => q.2 * S.op (r.1 - q.1) r.2)) none

omit [MeasurableSpace E] [BorelSpace E] in
private theorem fellerFold_eq (S : C0FellerSemigroup E) (q : ℝ≥0 × C₀(E, ℝ))
    (l : List (ℝ≥0 × C₀(E, ℝ))) :
    fellerFold S (q :: l) = some (q.1, fellerFactors S (q :: l)) := by
  induction l generalizing q with
  | nil => rfl
  | cons r l ih =>
      change (match fellerFold S (r :: l) with
        | none => some (q.1, q.2)
        | some v => some (q.1, q.2 * S.op (v.1 - q.1) v.2)) = _
      rw [ih r]
      rfl

omit [MeasurableSpace E] [BorelSpace E] in
private theorem fellerCylinderMean_eq_fold (S : C0FellerSemigroup E) (x : E)
    (l : List (ℝ≥0 × C₀(E, ℝ))) :
    fellerCylinderMean S x l = match fellerFold S l with
      | none => 1
      | some q => S.op q.1 q.2 x := by
  cases l with
  | nil => rfl
  | cons q l =>
      rw [fellerFold_eq]
      rfl

/-- Feller--Markov compatibility: from every starting point, the path law's expectation of every
ordered `C₀` cylinder (nondecreasing times in the horizon) equals the nested semigroup expression.
This is equality of ordered `C₀` cylinder expectations, which identifies finite-dimensional
distributions only through a separation argument. The empty cylinder has expectation one, so for
`T < 0` (empty time set) the condition holds automatically; `HasFellerPathLaw` requires `0 ≤ T`. -/
@[no_expose]
def FellerMarkovCompatible {T : ℝ} (S : C0FellerSemigroup E)
    (μ : E → ProbabilityMeasure (D T E)) : Prop :=
  ∀ x times functions, times.length = functions.length →
    times.Pairwise (· ≤ ·) →
      fellerPathMean (μ x) times functions = fellerKernelMean S x times functions

omit [MeasurableSpace E] [BorelSpace E] in
/-- Client-usable ordered-cylinder characterization of Feller--Markov compatibility. The nested
semigroup expression is empty-cylinder one and uses only the public semigroup interface. -/
theorem fellerMarkovCompatible_iff_cylinders {T : ℝ} (S : C0FellerSemigroup E)
    (μ : E → ProbabilityMeasure (D T E)) :
    FellerMarkovCompatible S μ ↔
      ∀ (x : E) (times : List (Set.Icc (0 : ℝ) T))
        (functions : List C₀(E, ℝ)), times.length = functions.length →
        times.Pairwise (· ≤ ·) →
          (∫ p, ((times.zip functions).map fun q => q.2 (p q.1)).prod
            ∂(μ x : Measure (D T E))) =
            match List.foldr (fun q acc => some (q.1,
              match acc with
              | none => q.2
              | some r => q.2 * S.op (r.1 - q.1) r.2)) none
                ((times.zip functions).map fun q => (q.1.1.toNNReal, q.2)) with
            | none => 1
            | some q => S.op q.1 q.2 x := by
  change FellerMarkovCompatible S μ ↔ ∀ x times functions,
    times.length = functions.length → times.Pairwise (· ≤ ·) →
      fellerPathMean (μ x) times functions =
        match fellerFold S ((times.zip functions).map
          fun q => (q.1.1.toNNReal, q.2)) with
        | none => 1
        | some q => S.op q.1 q.2 x
  constructor
  · intro h x times functions hlength hordered
    rw [h x times functions hlength hordered]
    exact fellerCylinderMean_eq_fold S x _
  · intro h x times functions hlength hordered
    rw [h x times functions hlength hordered]
    exact (fellerCylinderMean_eq_fold S x _).symm

/-- Conservative Markov-compatible path laws for a fixed-horizon Feller semigroup. -/
structure HasFellerPathLaw {T : ℝ} (S : C0FellerSemigroup E) where
  horizon_nonneg : 0 ≤ T
  /-- The path law at each deterministic starting point. -/
  pathLaw : E → ProbabilityMeasure (D T E)
  measurable_pathLaw : Measurable pathLaw
  start_law : ∀ x, ((pathLaw x : Measure (D T E)).map
    (fun p => p ⟨0, le_rfl, horizon_nonneg⟩)) = Measure.dirac x
  markov : FellerMarkovCompatible S pathLaw

/-- Agreement of a supplied operator with the right semigroup derivative on `C`. -/
structure IsGeneratorOn (S : C0FellerSemigroup E) (A : C₀(E, ℝ) → C₀(E, ℝ))
    (C : Submodule ℝ C₀(E, ℝ)) : Prop where
  semigroup_derivative : ∀ f, f ∈ C →
    Tendsto (fun h : ℝ => h⁻¹ • (S.op h.toNNReal f - f)) (𝓝[>] 0) (𝓝 (A f))

/-- A graph core for the limit generator: derivative agreement on `C` and density of its graph in
the full right-derivative graph. -/
structure IsGeneratorCoreOn (S : C0FellerSemigroup E) (A : C₀(E, ℝ) → C₀(E, ℝ))
    (C : Submodule ℝ C₀(E, ℝ)) : Prop where
  semigroup_derivative : ∀ f, f ∈ C →
    Tendsto (fun h : ℝ => h⁻¹ • (S.op h.toNNReal f - f)) (𝓝[>] 0) (𝓝 (A f))
  graph_dense : ∀ f g,
    Tendsto (fun h : ℝ => h⁻¹ • (S.op h.toNNReal f - f)) (𝓝[>] 0) (𝓝 g) →
      ∃ u : ℕ → C₀(E, ℝ), (∀ k, u k ∈ C) ∧ Tendsto u atTop (𝓝 f) ∧
        Tendsto (fun k => A (u k)) atTop (𝓝 g)

