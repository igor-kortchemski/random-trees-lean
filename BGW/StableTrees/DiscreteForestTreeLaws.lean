/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.SizeTailConditioning
public import BGW.StableTrees.DiscreteForestMass
public import BGW.StableTrees.DiscreteForestCylinder
import BGW.StableTrees.CriticalSupport

/-!
# Conditioned tree laws and degree-prefix observables

Tree laws use the existing locally finite carrier. Null conditioning events
are totalized by a leaf, and finite DFS prefixes use the finite-tree equivalence.
Complete finite trees show that every size tail has positive mass in the critical
nondegenerate case.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal Classical

namespace BGW.StableTrees.DiscreteForest

/-- The BGW law conditioned on size exactly `n`; the Dirac leaf if `n` is not admissible. -/
noncomputable def exactTreeLaw (μ : PMF ℕ) (n : ℕ) : ProbabilityMeasure BGW.LocallyFinite.Tree :=
  if h : Admissible μ n then
    ⟨(BGW.LocallyFinite.bienaymeLaw μ.toMeasure)[|BGW.LocallyFinite.sizeEvent n],
      BGW.LocallyFinite.isProbabilityMeasure_cond_sizeEvent μ.toMeasure h⟩
  else ⟨Measure.dirac BGW.LocallyFinite.leaf, inferInstance⟩

/-- Critical nondegenerate trees have arbitrarily large finite sizes: the tail mass is
positive for every `n`. -/
theorem bienaymeLaw_sizeGeEvent_ne_zero (μ : PMF ℕ) (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (n : ℕ) : BGW.LocallyFinite.bienaymeLaw μ.toMeasure (Attraction.sizeGeEvent n) ≠ 0 := by
  obtain ⟨j, hj, hμj⟩ := hc.exists_two_le_ne_zero hne
  exact BGW.LocallyFinite.bienaymeLaw_sizeGeEvent_ne_zero_of_exists_pos_degree μ
    (hc.apply_zero_ne_zero hne) ⟨j, by omega, hμj⟩ n

/-- The first `m` DFS degrees of a finite tree (empty list for infinite trees). -/
noncomputable def treePrefix (m : ℕ) (τ : BGW.LocallyFinite.Tree) : List ℕ :=
  if h : BGW.LocallyFinite.FiniteVertices τ then
    ((PlaneTree.equivFiniteVertices.symm ⟨τ, h⟩).degrees).take m
  else []

/-- Finite trees whose first `m` DFS degrees are `a`. -/
def prefixCylinder (m : ℕ) (a : List ℕ) : Set BGW.LocallyFinite.Tree :=
  {τ | BGW.LocallyFinite.FiniteVertices τ ∧ treePrefix m τ = a}

/-- The prefix density, as a function of the first `m` degrees; `0` off surviving prefixes. -/
noncomputable def prefixDensity (μ : PMF ℕ) (n m : ℕ) (a : List ℕ) : ℝ≥0∞ :=
  if a.length = m ∧ IsSurvivingPrefix a then
    ENNReal.ofReal (exactPrefixWeight μ n m (prefixStack a))
  else 0

end BGW.StableTrees.DiscreteForest
