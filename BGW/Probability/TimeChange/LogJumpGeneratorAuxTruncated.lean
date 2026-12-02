/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.TimeChange.LogJumpGeneratorAuxCore
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# Conditional truncated-process convergence for [BertoinKortchemski2016]

This module isolates the generic generator-convergence premise from the estimates specific to
[BertoinKortchemski2016].
Its application helper takes the full real-valued generic implication as an explicit hypothesis.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal NNReal Topology ProbabilityTheory ZeroAtInfty

namespace BGW.Probability.TimeChange

open BGW.Skorokhod BGW.Probability.Feller

/-- A bounded-rate, nonexploding truncated Feller model. Its bounded full-domain generator agrees
with the right semigroup derivative on the shared smooth core. -/
structure TruncatedFellerModel (data : LogJumpGeneratorData) (n : ℕ) (T : ℝ≥0) where
  /-- The Feller semigroup of the truncated model. -/
  semigroup : C0FellerSemigroup ℝ
  /-- Its Feller path law on the horizon `T`. -/
  path : HasFellerPathLaw semigroup (T := (T : ℝ))
  /-- The bounded full-domain generator. -/
  generator : C₀(ℝ, ℝ) →L[ℝ] C₀(ℝ, ℝ)
  core : IsGeneratorOn semigroup generator smoothCompactSupportCore
  generator_eq : ∀ f, f ∈ smoothCompactSupportCore → ∀ x,
    generator f x = truncatedGenerator data n f x

namespace LogJumpApproximation

/-- Convert uniform convergence of the pointwise truncated generators to convergence in `C₀`. -/
theorem tendsto_norm_of_truncatedGenerator_tendsto (data : LogJumpGeneratorData)
    (G : ℕ → C₀(ℝ, ℝ) → C₀(ℝ, ℝ)) (Glimit : C₀(ℝ, ℝ) → C₀(ℝ, ℝ))
    (hG : ∀ n f, f ∈ smoothCompactSupportCore → ∀ x, G n f x = truncatedGenerator data n f x)
    (hGlimit : ∀ f, f ∈ smoothCompactSupportCore → ∀ x, Glimit f x = logJumpLevyGenerator data f x)
    (hconv : ∀ f : ℝ → ℝ, f ∈ smoothCompactSupportTestSet →
      TendstoUniformly (fun n x => truncatedGenerator data n f x)
        (logJumpLevyGenerator data f) atTop) :
    ∀ f, f ∈ smoothCompactSupportCore → Tendsto (fun n => ‖G n f - Glimit f‖) atTop (𝓝 0) := by
  intro f hf
  have hftest := mem_smoothCompactSupportTestSet_of_mem_smoothCompactSupportCore f hf
  have hu := hconv f hftest
  rw [Metric.tendstoUniformly_iff] at hu
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hu (ε / 2) (half_pos hε)] with n hn
  have hnorm : ‖G n f - Glimit f‖ ≤ ε / 2 := by
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    apply (BoundedContinuousFunction.norm_le (half_pos hε).le).2
    intro x
    rw [show (G n f - Glimit f).toBCF x = G n f x - Glimit f x from rfl,
      hG n f hf x, hGlimit f hf x]
    change |truncatedGenerator data n f x - logJumpLevyGenerator data f x| ≤ ε / 2
    rw [← Real.dist_eq, dist_comm]
    exact (hn x).le
  exact (show dist ‖G n f - Glimit f‖ 0 ≤ ε / 2 by simpa using hnorm).trans_lt
    (half_lt_self hε)

/-- Apply the full generic real-valued implication to truncated and limiting Feller data. -/
private theorem processLaw_tendsto_of_generic (data : LogJumpGeneratorData) (x : ℝ) (T : ℝ≥0)
    (M : ∀ n, TruncatedFellerModel data n T)
    (Slimit : C0FellerSemigroup ℝ) (Plimit : HasFellerPathLaw Slimit (T := (T : ℝ)))
    (Alimit : C₀(ℝ, ℝ) → C₀(ℝ, ℝ)) (hClimit : IsGeneratorCoreOn Slimit Alimit smoothCompactSupportCore)
    (hAlimit : ∀ f, f ∈ smoothCompactSupportCore → ∀ y, Alimit f y = logJumpLevyGenerator data f y)
    (μlimit : ProbabilityMeasure DLoc) (hlimit : Plimit.pathLaw x = μlimit.map (DLoc.restrict T))
    (hconv : ∀ f : ℝ → ℝ, f ∈ smoothCompactSupportTestSet →
      TendstoUniformly (fun n y => truncatedGenerator data n f y)
        (logJumpLevyGenerator data f) atTop)
    (hgeneric : ∀ (S : ℕ → C0FellerSemigroup ℝ) (S₀ : C0FellerSemigroup ℝ)
      (P : ∀ n, HasFellerPathLaw (S n) (T := (T : ℝ)))
      (P₀ : HasFellerPathLaw S₀ (T := (T : ℝ)))
      (A : ℕ → C₀(ℝ, ℝ) → C₀(ℝ, ℝ)) (A₀ : C₀(ℝ, ℝ) → C₀(ℝ, ℝ))
      (C : Submodule ℝ C₀(ℝ, ℝ)), (∀ n, IsGeneratorOn (S n) (A n) C) →
      IsGeneratorCoreOn S₀ A₀ C →
      ∀ {y : ℕ → ℝ} {y₀ : ℝ}, Tendsto y atTop (𝓝 y₀) →
      (∀ f, f ∈ C → Tendsto (fun n => ‖A n f - A₀ f‖) atTop (𝓝 0)) →
      Tendsto (fun n => (P n).pathLaw (y n)) atTop (𝓝 (P₀.pathLaw y₀))) :
    Tendsto (fun n => (M n).path.pathLaw x) atTop (𝓝 (μlimit.map (DLoc.restrict T))) := by
  rw [← hlimit]
  have hgen : ∀ f, f ∈ smoothCompactSupportCore → Tendsto
      (fun n => ‖(M n).generator f - Alimit f‖) atTop (𝓝 0) := by
    apply tendsto_norm_of_truncatedGenerator_tendsto data
    · intro n f hf y
      exact (M n).generator_eq f hf y
    · exact hAlimit
    · exact hconv
  exact hgeneric (fun n => (M n).semigroup) Slimit (fun n => (M n).path) Plimit
    (fun n => (M n).generator) Alimit smoothCompactSupportCore (fun n => (M n).core) hClimit
    tendsto_const_nhds hgen

end LogJumpApproximation
end BGW.Probability.TimeChange
