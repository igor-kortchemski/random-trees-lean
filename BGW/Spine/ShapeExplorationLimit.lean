/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Spine.ExplorationAvoidance
public import BGW.Spine.ShapeExploration
import all BGW.Spine.ShapeExplorationLimitAuxSupport
import all BGW.Spine.ShapeExplorationLimitAuxRaw
import all BGW.Spine.ShapeExplorationLimitAuxMeasurable

/-!
# Weak convergence of explored shapes

Finite uniformly ranked Poisson shapes are explored with the half-and-half budgets and converge
to the infinite Find/OFind exploration of the independently marked Poisson(1) Kesten shape.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open BGW BGW.LocallyFinite
open scoped Topology unitInterval

namespace BGW.Spine

private theorem ae_pointedFiniteVertices_scaledUniformEdgeOrderPoissonShapeLaw (n : ℕ) :
    ∀ᵐ q ∂(scaledUniformEdgeOrderPoissonShapeLaw n).toMeasure,
      PointedFiniteVertices q := by
  exact (ae_stableBallSize_scaledUniformEdgeOrderPoissonShapeLaw n).mono fun _ h =>
    (stableBallSize_imp h).1

private theorem ae_pointedSize_scaledUniformEdgeOrderPoissonShapeLaw (n : ℕ) :
    ∀ᵐ q ∂(scaledUniformEdgeOrderPoissonShapeLaw n).toMeasure,
      pointedSize q = n + 1 := by
  exact (ae_stableBallSize_scaledUniformEdgeOrderPoissonShapeLaw n).mono fun _ h =>
    (stableBallSize_imp h).2

/-- Finite pointed exploration is Borel measurable. -/
theorem measurable_pointedFindOFind (k k' : ℕ) :
    Measurable (pointedFindOFind k k') := by
  exact measurable_pointedFindOFind_aux k k'

/-- Infinite pointed exploration is a.e. measurable under the Poisson(1) target law. -/
theorem aemeasurable_pointedFindOFindInfty_poissonOne :
    AEMeasurable pointedFindOFindInfty
      poissonOnePointedUnitIidEdgeMarkLaw.toMeasure := by
  exact measurable_pointedFindOFindInfty_aux.aemeasurable

/-- The finite scaled uniformly edge-ordered Poisson shapes, explored with the half-and-half
admissible budgets, converge in distribution to the infinite signed EV exploration of the
independently real-unit-marked Poisson(1) Kesten shape. This is the first whole-law
`localTrees` step in [FerayKortchemski2019], before identifying the finite
minimal-factorization laws. -/
theorem tendsto_findOfind_shapeLaw :
    Tendsto (fun n : ℕ => (scaledUniformEdgeOrderPoissonShapeLaw n).map
      (pointedFindOFind ((n + 1) / 2) (n / 2))) atTop
      (𝓝 (poissonOnePointedUnitIidEdgeMarkLaw.map pointedFindOFindInfty)) := by
  exact tendsto_findOfind_shapeLaw_aux
    ae_pointedFiniteVertices_scaledUniformEdgeOrderPoissonShapeLaw
    ae_pointedSize_scaledUniformEdgeOrderPoissonShapeLaw

end BGW.Spine

end
