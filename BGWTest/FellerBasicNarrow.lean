/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.Feller.Basic

/-! Narrow outside-consumer tests for the lower Feller interface. -/

open Filter Set Topology
open scoped NNReal ZeroAtInfty

namespace BGW.Probability.Feller

/-- The identity semigroup on `C₀`. -/
private noncomputable def idSemigroup (E : Type*) [TopologicalSpace E] : C0FellerSemigroup E where
  op _ := ContinuousLinearMap.id ℝ C₀(E, ℝ)
  op_zero := rfl
  op_add _ _ _ := rfl
  contractive _ := ContinuousLinearMap.norm_id_le
  stronglyContinuous _ := continuous_const

example {E : Type*} [TopologicalSpace E] (f : C₀(E, ℝ)) (t : ℝ≥0) :
    (idSemigroup E).op t f = f := rfl

/-- The zero operator generates the identity semigroup on every submodule. -/
example {E : Type*} [MetricSpace E] (C : Submodule ℝ C₀(E, ℝ)) :
    IsGeneratorOn (idSemigroup E) 0 C where
  semigroup_derivative f _ := by
    have h : (fun h : ℝ => h⁻¹ • ((idSemigroup E).op h.toNNReal f - f)) = fun _ => 0 := by
      funext h
      change h⁻¹ • (f - f) = 0
      rw [sub_self, smul_zero]
    rw [h]
    exact tendsto_const_nhds

/-- A graph core gives derivative agreement on the core. -/
example {E : Type*} [MetricSpace E] (S : C0FellerSemigroup E) (A : C₀(E, ℝ) → C₀(E, ℝ))
    (C : Submodule ℝ C₀(E, ℝ)) (h : IsGeneratorCoreOn S A C) :
    IsGeneratorOn S A C :=
  ⟨h.semigroup_derivative⟩

/-- A Feller path law satisfies the client-usable cylinder characterization. -/
example {E : Type*} [MetricSpace E] [MeasurableSpace E] {T : ℝ}
    (S : C0FellerSemigroup E) (h : HasFellerPathLaw (T := T) S) :=
  (fellerMarkovCompatible_iff_cylinders S h.pathLaw).1 h.markov

end BGW.Probability.Feller
