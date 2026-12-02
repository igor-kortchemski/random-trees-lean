/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Topology.ContinuousMap.Basic

/-!
# Scalar data for the [BertoinKortchemski2016] generator

This module contains the compactified ratio state, logarithmic jump laws, and validity data for
the [BertoinKortchemski2016] generator, independently of the smooth core and path-law interface.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace BGW.Probability.TimeChange

/-- The compactified ratio state used by A1, with the neutral ratio one removed. -/
abbrev VagueRatioState := {z : ℝ≥0∞ // z ≠ 1}

/-- A real logarithmic increment viewed as a positive compactified ratio. -/
noncomputable def vagueRatioExp (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp x)

/-- Extend a test on the punctured compactified line by zero at the removed point one. -/
noncomputable def vagueRatioExtend (f : C(VagueRatioState, ℝ)) (z : ℝ≥0∞) : ℝ :=
  if h : z = 1 then 0 else f ⟨z, h⟩

/-- The log-ratio jump law `Πⱼ*`; the index-zero convention is the zero measure. -/
noncomputable def logRatioJumpLaw (P : Kernel ℕ ℕ) (j : ℕ) : Measure ℝ :=
  if j = 0 then 0 else (P j).map (fun k : ℕ => Real.log k - Real.log j)

/-- The index-zero jump law is zero. -/
@[simp] theorem logRatioJumpLaw_zero (P : Kernel ℕ ℕ) : logRatioJumpLaw P 0 = 0 := by
  simp [logRatioJumpLaw]

/-- Package the discrete kernels/rates and the limiting Lévy triple. Validity is kept separate so
that the selected limiting law has a documented invalid-data branch. -/
structure LogJumpGeneratorData where
  /-- The discrete jump kernel at each approximation index. -/
  P : Kernel ℕ ℕ
  /-- The nonnegative intensity scaling each discrete jump law. -/
  a : ℕ → ℝ
  /-- The limiting Lévy measure in logarithmic jump coordinates. -/
  Pi : Measure ℝ
  /-- The limiting compensated drift on the unit interval. -/
  b : ℝ
  /-- The nonnegative limiting Gaussian scale. -/
  σ : ℝ≥0

/-- A1 in the source's compact-test formulation; it is not strengthened to weak convergence. -/
def scaledJumpRatioVagueConvergence (data : LogJumpGeneratorData) : Prop :=
  ∀ f : C(VagueRatioState, ℝ), HasCompactSupport f →
    Tendsto (fun n => data.a n * ∫ y, vagueRatioExtend f (vagueRatioExp y) ∂logRatioJumpLaw data.P n)
      atTop (𝓝 (∫ y, vagueRatioExtend f (vagueRatioExp y) ∂data.Pi))

/-- A2: both closed-interval truncated moments, including the Gaussian variance. -/
def scaledTruncatedLogJumpMomentsConverge (data : LogJumpGeneratorData) : Prop :=
  Tendsto (fun n => data.a n * ∫ y in Icc (-1) 1, y ∂logRatioJumpLaw data.P n) atTop
      (𝓝 data.b) ∧
    Tendsto (fun n => data.a n * ∫ y in Icc (-1) 1, y ^ 2 ∂logRatioJumpLaw data.P n) atTop
      (𝓝 ((data.σ : ℝ) ^ 2 + ∫ y in Icc (-1) 1, y ^ 2 ∂data.Pi))

/-- Finiteness and atom conventions for a Lévy measure in the normalization of
[BertoinKortchemski2016]. -/
def validLevyData (data : LogJumpGeneratorData) : Prop :=
  data.Pi {0} = 0 ∧ data.Pi {-1} = 0 ∧ data.Pi {1} = 0 ∧
    Integrable (fun y => min 1 (y ^ 2)) data.Pi

namespace LogJumpGeneratorData

/-- Valid discrete data and limiting Lévy measure. Eventual positivity includes stopped rates;
no separate zero-rate condition is imposed at index zero. -/
def Valid (data : LogJumpGeneratorData) : Prop :=
  IsMarkovKernel data.P ∧ (∀ j, 0 < j → data.P j {0} = 0) ∧
    (∀ j, 0 ≤ data.a j) ∧ (∀ᶠ j in atTop, 0 < data.a j) ∧ validLevyData data

end LogJumpGeneratorData

end BGW.Probability.TimeChange
