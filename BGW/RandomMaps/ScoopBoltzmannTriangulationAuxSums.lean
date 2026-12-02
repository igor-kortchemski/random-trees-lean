/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import all BGW.RandomMaps.ScoopLawAuxSums

/-! # Infinite-product helpers for exposure-Boltzmann triangulations -/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal BigOperators Classical
namespace BGW.RandomMaps.ScoopBoltzmannTriangulationAux

/-- Sum over an option type, splitting off its distinguished point. -/
theorem tsum_option {α : Type*} (f : Option α → ℝ≥0∞) :
    (∑' M : Option α, f M) = f none + ∑' M : α, f (some M) :=
  BGW.RandomMaps.tsum_optionScoopLaw f

/-- Independent sums over a finite product commute with pointwise products. -/
theorem tsum_pi_prod {ι : Type*} [Fintype ι] (M : ι → Type*)
    (v : ∀ i, M i → ℝ≥0∞) :
    (∑' f : (∀ i, M i), ∏ i, v i (f i)) = ∏ i, ∑' x : M i, v i x :=
  BGW.RandomMaps.tsum_pi_prod M v

end BGW.RandomMaps.ScoopBoltzmannTriangulationAux

end
