/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.NNReal
public import BGW.Probability.Completion
public import BGW.Probability.Rounding
public import BGW.Probability.Stieltjes
public import BGW.Probability.SkorokhodRepresentationLift
public import BGW.Probability.IntegralLimits
public import BGW.Probability.ConvergenceInMeasure
public import BGW.Probability.TailBounds
public import BGW.Probability.MeasurableReconstruction
public import BGW.Probability.IndependentPartialSums
public import BGW.Probability.WeakConvergence
public import BGW.Probability.SkorokhodRepresentation
public import BGW.Probability.SkorokhodLift
public import BGW.Probability.RealWalk
public import BGW.Probability.RealWalkMaximal
public import BGW.Probability.RealWalkExitCount
public import BGW.Probability.SeparableRepresentation
public import BGW.Probability.PoissonCharacterization
public import BGW.Probability.DoobL2Resolvent
public import BGW.Probability.LaplaceUniqueness
public import BGW.Probability.LaplaceContinuity
public import BGW.Probability.ExpLogBounds
public import BGW.Probability.LayerCakePrimitive
public import BGW.Probability.RandomWalk
public import BGW.Probability.WeightedFinite
public import BGW.Probability.CompoundPoisson
public import BGW.Probability.Stable.Power
public import BGW.Probability.WeightedBridge.Basic
public import BGW.Probability.WeightedBridge.Positions
public import BGW.Probability.WeightedBridge.Conditioning
public import BGW.Probability.TotalVariation.Discrete
public import BGW.Probability.TotalVariation.Bounds
public import BGW.Probability.WordStatistics.Basic
public import BGW.Probability.WordStatistics.DeleteMaximum
public import BGW.Probability.WordStatistics.Insertion
public import BGW.Probability.WordStatistics.MaximumSwap
public import BGW.Probability.TailMoments
public import BGW.Probability.ForestMaximum
public import BGW.Probability.Subexponential
public import BGW.Probability.OneLargeJump.ArmendarizLoulakis
public import BGW.Probability.OneLargeJump.ArmendarizLoulakisCentered
public import BGW.Probability.OneLargeJump.FukNagaev
public import BGW.Probability.ExponentialRace
public import BGW.Probability.ExponentialWinner
public import BGW.Probability.ExponentialResidual
public import BGW.Probability.BridgeConvergence.Basic
public import BGW.Probability.BridgeConvergence.TiltedA2
public import BGW.Probability.BridgeConvergence.TriangularGaussianLLT
public import BGW.Probability.TimeChange.ExponentialClock
public import BGW.Probability.BridgeConvergence.SmallEndpointLLT
public import BGW.Probability.TimeChange.StoppedClockConvergence
public import BGW.Probability.TimeChange.AbsorptionTail
public import BGW.Probability.ExponentialSums
public import BGW.Probability.FosterMoments
public import BGW.Probability.TimeChange.FosterLifetime

/-!
# Generic probability tools

Weak convergence of laws on varying probability spaces: the extended continuous mapping
theorem for maps continuous almost everywhere under the limit law, the choice of cut-off
levels with null boundaries, Slutsky's theorem with a constant limit and the approximation
theorem (Billingsley 1999, Theorems 2.7, 3.9 and 3.2), and Skorokhod's representation theorem
on Polish spaces, realized on the unit interval with Lebesgue measure (Theorem 6.7), with a
quantile coupling on the real line. Walks with iid real steps are set up on the canonical
product space, with block independence, the fresh start after a fixed time and the laws and
characteristic functions of block sums, Ottaviani's maximal inequality, and bounds on the number of
restart exits of a walk and on close
pairs of exits. Laws on the real line are determined by their negative Laplace transforms on
`(0, ∞)`, and the Laplace continuity theorem holds for any limiting exponent `Λ` with
`Λ 0 = 0` and `exp ∘ Λ` right-continuous at `0`; `ExpLogBounds` gives the elementary bound
`exp x ≤ 1 + x + x² exp (max x 0)`, and `LayerCakePrimitive` the layer-cake formula for primitives
of nonnegative functions. Compound Poisson laws with a finite jump measure are defined with
their translations and Laplace transforms for nonnegative jumps; `Stable.Power` constructs the
spectrally positive stable laws with `E e^{-sX} = e^{s^θ}`, `1 < θ ≤ 2`, as limits of shifted
compound Poisson laws (Gaussian at `θ = 2`). These results do not depend on trees.
-/
