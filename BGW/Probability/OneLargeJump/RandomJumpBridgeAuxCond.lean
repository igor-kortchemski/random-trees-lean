/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.OneLargeJump.ArmendarizLoulakis
public import BGW.Probability.OneLargeJump.RandomJumpBridgeAuxOneJump
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.DiracProba

/-!
# Packaging conditioned finite walks

The residual total-variation hypothesis excludes null conditioning eventually.  A Dirac fallback
on that finite initial segment packages the conditioned finite walk as a probability measure.
-/

@[expose] public section

namespace BGW.Probability.OneLargeJump.RandomJumpBridge

open MeasureTheory Filter
open scoped Topology BigOperators
open BGW.Probability.OneLargeJump.ArmendarizLoulakis (alSwapDrop)
open BGW.Skorokhod

noncomputable section

/-- The conditioned finite-product law, with the zero vector as a fallback on a null window. -/
private def conditionedPiLaw (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (x : ℕ → ℝ) (n : ℕ) :
    ProbabilityMeasure (Fin n → ℝ) :=
  let P : Measure (Fin n → ℝ) := Measure.pi fun _ => ρ
  let E : Set (Fin n → ℝ) := {y | ∑ i, y i ∈ Set.Ioc (x n) (x n + 1)}
  if h : P E = 0 then diracProba 0 else
    ⟨ProbabilityTheory.cond P E, ProbabilityTheory.cond_isProbabilityMeasure h⟩

/-- On a non-null window, the packaged law has the ordinary conditioned measure underneath. -/
private theorem conditionedPiLaw_toMeasure (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (x : ℕ → ℝ)
    (n : ℕ) (h : (Measure.pi fun _ : Fin n => ρ)
      {y | ∑ i, y i ∈ Set.Ioc (x n) (x n + 1)} ≠ 0) :
    (conditionedPiLaw ρ x n : Measure (Fin n → ℝ)) =
      ProbabilityTheory.cond (Measure.pi fun _ : Fin n => ρ)
        {y | ∑ i, y i ∈ Set.Ioc (x n) (x n + 1)} := by
  simp only [conditionedPiLaw, h, ↓reduceDIte]
  rfl

/-- Residual TV convergence to a probability law forces the conditioning windows to be non-null
eventually: a null window would leave TV distance one. -/
private theorem eventually_window_ne_zero (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {x : ℕ → ℝ}
    (htv : Tendsto (fun n : ℕ => tvDist ((ProbabilityTheory.cond
        (Measure.pi fun _ : Fin n => ρ) {y | ∑ i, y i ∈ Set.Ioc (x n) (x n + 1)}).map
          (alSwapDrop n)) (Measure.pi fun _ : Fin (n - 1) => ρ)) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, (Measure.pi fun _ : Fin n => ρ)
      {y | ∑ i, y i ∈ Set.Ioc (x n) (x n + 1)} ≠ 0 := by
  have hlt := (tendsto_order.1 htv).2 1 zero_lt_one
  filter_upwards [hlt] with n hn hzero
  have hc : ProbabilityTheory.cond (Measure.pi fun _ : Fin n => ρ)
      {y | ∑ i, y i ∈ Set.Ioc (x n) (x n + 1)} = 0 := by
    rw [ProbabilityTheory.cond_eq_zero]
    exact Or.inr hzero
  rw [hc, Measure.map_zero, tvDist_zero_left, probReal_univ] at hn
  exact (lt_irrefl 1 hn)

/-- Eventually the packaged conditioned law has the ordinary conditioned measure underneath. -/
private theorem eventually_conditionedPiLaw_toMeasure (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {x : ℕ → ℝ}
    (htv : Tendsto (fun n : ℕ => tvDist ((ProbabilityTheory.cond
        (Measure.pi fun _ : Fin n => ρ) {y | ∑ i, y i ∈ Set.Ioc (x n) (x n + 1)}).map
          (alSwapDrop n)) (Measure.pi fun _ : Fin (n - 1) => ρ)) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, (conditionedPiLaw ρ x n : Measure (Fin n → ℝ)) =
      ProbabilityTheory.cond (Measure.pi fun _ : Fin n => ρ)
        {y | ∑ i, y i ∈ Set.Ioc (x n) (x n + 1)} := by
  filter_upwards [eventually_window_ne_zero ρ htv] with n hn
  exact conditionedPiLaw_toMeasure ρ x n hn


/-- The home theorem's integral formulation is equivalent to weak convergence of the packaged
conditioned laws, provided the residual TV hypothesis holds. -/
private theorem tendsto_conditionedPiLaw_map_iff (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {x b : ℕ → ℝ} {κ : ℝ}
    (htv : Tendsto (fun n : ℕ => tvDist ((ProbabilityTheory.cond
        (Measure.pi fun _ : Fin n => ρ) {y | ∑ i, y i ∈ Set.Ioc (x n) (x n + 1)}).map
          (alSwapDrop n)) (Measure.pi fun _ : Fin (n - 1) => ρ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (conditionedPiLaw ρ x n).map (finStepPath n (b n))) atTop
        (𝓝 (oneJumpBridgeLaw κ)) ↔
      ∀ f : BoundedContinuousFunction (D 1 ℝ) ℝ, Tendsto (fun n : ℕ =>
        ∫ ω, f ω ∂((ProbabilityTheory.cond (Measure.pi fun _ : Fin n => ρ)
          {y | ∑ i, y i ∈ Set.Ioc (x n) (x n + 1)}).map (finStepPath n (b n))))
        atTop (𝓝 (∫ ω, f ω ∂(oneJumpBridgeLaw κ : Measure (D 1 ℝ)))) := by
  have hp := eventually_conditionedPiLaw_toMeasure ρ htv
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  constructor <;> intro H f <;> apply (H f).congr' <;>
    filter_upwards [hp] with n hn <;>
    rw [ProbabilityMeasure.toMeasure_map, hn]

end

end BGW.Probability.OneLargeJump.RandomJumpBridge
