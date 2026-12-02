/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.TimeChange.LogJumpGeneratorAuxCore
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic

/-!
# The [BertoinKortchemski2016] Lévy characteristic specification

This module defines the Lévy exponent and the stationary-independent-increment path-law
specification, and derives fixed-time characteristic functions from that specification.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal NNReal Topology ProbabilityTheory ZeroAtInfty

namespace BGW.Probability.TimeChange

open BGW.Skorokhod BGW.Probability.Feller

/-- The Lévy--Khintchine characteristic exponent, including the Gaussian component. -/
noncomputable def logJumpLevyExponent (data : LogJumpGeneratorData) (u : ℝ) : ℂ :=
  -((1 / 2 : ℂ) * (data.σ : ℝ) ^ 2 * (u : ℂ) ^ 2) + Complex.I * data.b * u +
    ∫ y, (Complex.exp (Complex.I * u * y) - 1 -
      Set.indicator (Icc (-1 : ℝ) (1 : ℝ)) (fun z => Complex.I * u * z) y) ∂data.Pi

/-- The characteristic-function and stationary-independent-increment specification of the limiting
Lévy path law starting at `x`. -/
def IsLevyLocalLaw (data : LogJumpGeneratorData) (x : ℝ)
    (μ : ProbabilityMeasure DLoc) : Prop :=
  ((μ : Measure DLoc).map (DLoc.eval 0)) = Measure.dirac x ∧
    HasIndepIncrements (fun t (p : DLoc) => p.1 t) (μ : Measure DLoc) ∧
    ∀ s t, s ≤ t → ∀ u, charFun ((μ : Measure DLoc).map (fun p => p.1 t - p.1 s)) u =
      Complex.exp (((t - s : ℝ≥0) : ℝ) * logJumpLevyExponent data u)


namespace LogJumpApproximation

/-- Fixed-time characteristic functions are determined by any full Lévy specification of
[BertoinKortchemski2016]. -/
theorem charFun_of_levy_spec (data : LogJumpGeneratorData) (x : ℝ)
    (μ : ProbabilityMeasure DLoc) (hμ : IsLevyLocalLaw data x μ)
    (t : ℝ≥0) (u : ℝ) :
    charFun ((μ : Measure DLoc).map (DLoc.eval t)) u =
      Complex.exp (Complex.I * u * x + (t : ℝ) * logJumpLevyExponent data u) := by
  have heval_zero : Measurable (fun p : DLoc => p.1 0) := DLoc.measurable_eval 0
  have heval_t : Measurable (fun p : DLoc => p.1 t) := DLoc.measurable_eval t
  have hzero : ∀ᵐ p ∂(μ : Measure DLoc), p.1 0 = x := by
    have hmapped : ∀ᵐ y ∂((μ : Measure DLoc).map (fun p => p.1 0)), y = x := by
      change ∀ᵐ y ∂((μ : Measure DLoc).map (DLoc.eval 0)), y = x
      rw [hμ.1]
      exact MeasureTheory.ae_dirac_iff (measurableSet_singleton x) |>.2 rfl
    exact (MeasureTheory.ae_map_iff heval_zero.aemeasurable
      (p := fun y : ℝ => y = x) (measurableSet_singleton x)).1 hmapped
  have hmap : (μ : Measure DLoc).map (DLoc.eval t) =
      ((μ : Measure DLoc).map (fun p => p.1 t - p.1 0)).map (· + x) := by
    change (μ : Measure DLoc).map (fun p => p.1 t) = _
    rw [Measure.map_map (g := fun y : ℝ => y + x)
      (f := fun p : DLoc => p.1 t - p.1 0) (by fun_prop) (heval_t.sub heval_zero)]
    apply Measure.map_congr
    filter_upwards [hzero] with p hp
    dsimp [DLoc.eval]
    rw [hp]
    abel
  rw [hmap, charFun_map_add_const, hμ.2.2 0 t bot_le u]
  simp only [tsub_zero]
  rw [Real.inner_apply]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

end LogJumpApproximation

end BGW.Probability.TimeChange
