/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.OneLargeJump.ArmendarizLoulakis
public import BGW.Skorokhod.ExitPartition
public import BGW.Skorokhod.Measurable
import BGW.Skorokhod.MeasurableCylinders
import BGW.Skorokhod.Scaling
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

public import BGW.Probability.OneLargeJump.RandomJumpBridgeAuxOneJump
import all BGW.Probability.OneLargeJump.RandomJumpBridgeAuxCond
import all BGW.Probability.OneLargeJump.RandomJumpBridgeAuxLimit

/-!
# Random-jump bridges

A càdlàg path with one jump at a uniform random time, together with the finite step-path
interface and the conditioned-walk convergence theorem used for non-generic bridges.
-/

@[expose] public section

namespace BGW.Probability.OneLargeJump

open MeasureTheory Filter
open scoped Topology BigOperators
open BGW.Skorokhod
open BGW.Probability.OneLargeJump.ArmendarizLoulakis (alSwapDrop)

noncomputable section

/-- **Random-jump bridge.** Let `ρ` be a real step law, `b → ∞`, and `x n / b n → κ > 0`.
Assume that, conditionally on `S_n ∈ (x n, x n + 1]`, the first-maximum swap-and-drop residual
is asymptotically iid in total variation (`htv`, AL's conclusion at `x n`), and that the iid
partial sums of `n - 1` steps are uniformly `o(b n)` in probability (`hres`, the functional
law of large numbers at scale `b`). Then the conditioned step path rescaled by `b n` converges
in distribution in `D[0,1]` to `oneJumpBridgeLaw κ`. Exchangeability of the conditioned iid
vector supplies the uniform jump time. The hypothesis `htv` forces non-null conditioning
eventually, permitting eventual `ProbabilityMeasure` packaging and use of
`ProbabilityMeasure.tendsto_iff_forall_integral_tendsto`. The proof must establish residual
maximal control and uniqueness of the macroscopic jump. -/
theorem tendsto_cond_finStepPath (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {x b : ℕ → ℝ}
    {κ : ℝ} (hκ : 0 < κ) (hb : Tendsto b atTop atTop)
    (hx : Tendsto (fun n : ℕ => x n / b n) atTop (𝓝 κ))
    (htv : Tendsto (fun n : ℕ => tvDist ((ProbabilityTheory.cond
        (Measure.pi fun _ : Fin n => ρ) {y | ∑ i, y i ∈ Set.Ioc (x n) (x n + 1)}).map
          (alSwapDrop n)) (Measure.pi fun _ : Fin (n - 1) => ρ)) atTop (𝓝 0))
    (hres : ∀ η > 0, Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin (n - 1) => ρ).real
        {y | ∃ k : ℕ, k ≤ n - 1 ∧ η * b n <
          |∑ i ∈ Finset.univ.filter (fun i : Fin (n - 1) => (i : ℕ) < k), y i|})
        atTop (𝓝 0)) :
    ∀ f : BoundedContinuousFunction (D 1 ℝ) ℝ, Tendsto (fun n : ℕ =>
      ∫ ω, f ω ∂((ProbabilityTheory.cond (Measure.pi fun _ : Fin n => ρ)
        {y | ∑ i, y i ∈ Set.Ioc (x n) (x n + 1)}).map (finStepPath n (b n))))
      atTop (𝓝 (∫ ω, f ω ∂(oneJumpBridgeLaw κ : Measure (D 1 ℝ)))) := by
  apply (RandomJumpBridge.tendsto_conditionedPiLaw_map_iff ρ htv).mp
  exact RandomJumpBridge.tendsto_conditioned_finStepPath ρ hκ hb hx htv hres

end

end BGW.Probability.OneLargeJump
