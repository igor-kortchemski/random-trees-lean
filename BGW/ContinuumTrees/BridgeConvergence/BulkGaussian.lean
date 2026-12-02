/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.BridgeConvergence.BulkGaussianAuxTerminal
public import BGW.ContinuumTrees.BridgeConvergence.BulkGaussianAuxScaling

/-!
# Bulk Gaussian moving-endpoint bridges

Path convergence of exponentially tilted moving-endpoint bridges in the bulk Gaussian regime
([KortchemskiMarzouk2021], source line 953): the conditioned walks, centered at the moving endpoint
    and normalized by
`σ√n`, converge to the standard Brownian bridge.

## Main statements

* `movingBridge_terminalWindow`: eventual terminal-window control of the moving bridges.
* `movingPrefixDensity_tendsto`, `movingPrefixDensity_bounded`: convergence and eventual uniform
  bound of the endpoint-density ratios on each strict prefix.
* `bulkMovingBridge_tendsto`: convergence to the standard Brownian bridge with norming `σ√n`.
* `bulkMovingBridge_tendsto_movingVariance`: the same with the row-wise norming
  `√(n Var(ν_n))`.

The triangular Gaussian LLT and the moving FCLT enter only through their proved theorems
`triangularGaussianLLT` and `movingWalkLaw_tendsto`; no analytic hypothesis remains.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace BGW.Probability.BridgeConvergence

open BGW.Skorokhod
open BGW.Probability.WeightedBridge

/-- **moving Brownian-bridge terminal-window control.** Reversal, the residual
endpoint identity and the uniform LLT reduce terminal control to an ordinary prefix. The bound is
eventual in `n`. The theorem is independent of the drifted-Wiener prefix identity. -/
theorem movingBridge_terminalWindow (μ : PMF ℕ) (θ : ℕ → ℝ) (m : ℕ → ℕ)
    (hμ0 : μ 0 ≠ 0) (hμ1 : μ 1 ≠ 0)
    (hμexp : ∃ η : ℝ, HasExponentialMomentNeighborhood μ η)
    (hθ : Tendsto θ atTop (𝓝 0))
    (hθsum : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal))
    {σ lambda : ℝ} (hσ : 0 < σ) (hvar : stepVariance μ = σ ^ 2)
    (hend : Tendsto
      (fun n => ((m n : ℝ) - (n : ℝ) * stepMean (movingStepLaw μ θ hθsum n)) /
        Real.sqrt (n : ℝ)) atTop (𝓝 lambda))
    (hpos : ∀ n, 0 < WeightedBridge.normalizer (stepWeights μ) n (m n))
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ᶠ n in atTop,
      (movingBridgeLaw μ m (bulkNorm σ) n (hpos n) : Measure (D 1 ℝ))
        (windowExceed (1 - δ) ε) < ENNReal.ofReal η := by
  have hLLT : UniformTriangularGaussianLLT (movingStepLaw μ θ hθsum) σ :=
    triangularGaussianLLT μ θ hμ0 hμ1 hμexp hθ hθsum hσ hvar
  have ha : (1 / 2 : ℝ≥0) ∈ Ioo (0 : ℝ≥0) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨C, hC⟩ := exists_movingPrefixDensity_bound_of_LLT hσ hLLT hend ha
  exact movingBridge_terminalWindow_of_bound μ θ m hμexp hθ hθsum hσ hvar hend hpos ha
    ⟨C, hC.mono fun _ hn x => (hn x).2⟩ hε hη

/-- **Endpoint-density-ratio convergence in the actual tilted regime.** The window-uniform LLT and
the residual endpoint identify every ratio along a convergent Skorokhod path sequence.
The standard normal density and `lambda/σ` reflect division of the original path by `σ√n`. -/
theorem movingPrefixDensity_tendsto (μ : PMF ℕ) (θ : ℕ → ℝ) (m : ℕ → ℕ)
    (hμ0 : μ 0 ≠ 0) (hμ1 : μ 1 ≠ 0)
    (hμexp : ∃ η : ℝ, HasExponentialMomentNeighborhood μ η)
    (hθ : Tendsto θ atTop (𝓝 0))
    (hθsum : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal))
    {σ lambda : ℝ} (hσ : 0 < σ) (hvar : stepVariance μ = σ ^ 2)
    (hend : Tendsto
      (fun n => ((m n : ℝ) - (n : ℝ) * stepMean (movingStepLaw μ θ hθsum n)) /
        Real.sqrt (n : ℝ)) atTop (𝓝 lambda))
    {a : ℝ≥0} (ha : a ∈ Ioo (0 : ℝ≥0) 1)
    {x : ℕ → D (a : ℝ) ℝ} {y : D (a : ℝ) ℝ} (hx : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun n => movingPrefixDensity (movingStepLaw μ θ hθsum) m (bulkNorm σ) n a (x n))
      atTop (𝓝 (gaussianPrefixDensity 1 (lambda / σ) a y)) := by
  exact tendsto_movingPrefixDensity_of_LLT hσ
    (triangularGaussianLLT μ θ hμ0 hμ1 hμexp hθ hθsum hσ hvar)
    (tendsto_stepMean_movingStepLaw μ θ hμexp hθ hθsum) hend ha hx

/-- The residual/full endpoint ratios are eventually nonnegative and uniformly bounded on
each fixed strict prefix. Only an eventual bound in `n` is asserted. -/
theorem movingPrefixDensity_bounded (μ : PMF ℕ) (θ : ℕ → ℝ) (m : ℕ → ℕ)
    (hμ0 : μ 0 ≠ 0) (hμ1 : μ 1 ≠ 0)
    (hμexp : ∃ η : ℝ, HasExponentialMomentNeighborhood μ η)
    (hθ : Tendsto θ atTop (𝓝 0))
    (hθsum : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal))
    {σ lambda : ℝ} (hσ : 0 < σ) (hvar : stepVariance μ = σ ^ 2)
    (hend : Tendsto
      (fun n => ((m n : ℝ) - (n : ℝ) * stepMean (movingStepLaw μ θ hθsum n)) /
        Real.sqrt (n : ℝ)) atTop (𝓝 lambda))
    {a : ℝ≥0} (ha : a ∈ Ioo (0 : ℝ≥0) 1) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ x : D (a : ℝ) ℝ,
      0 ≤ movingPrefixDensity (movingStepLaw μ θ hθsum) m (bulkNorm σ) n a x ∧
        movingPrefixDensity (movingStepLaw μ θ hθsum) m (bulkNorm σ) n a x ≤ C := by
  exact exists_movingPrefixDensity_bound_of_LLT hσ
    (triangularGaussianLLT μ θ hμ0 hμ1 hμexp hθ hθsum hσ hvar) hend ha

/-- **[KortchemskiMarzouk2021] bulk Gaussian moving-endpoint bridge path convergence.** The generic
    endpoint-density and
terminal-window hypotheses are proved by the preceding theorem chain. With norming `σ√n`, the target
is the standard Brownian bridge, not `bridgeD σ` ([KortchemskiMarzouk2021] source line 953). -/
theorem bulkMovingBridge_tendsto (μ : PMF ℕ) (θ : ℕ → ℝ) (m : ℕ → ℕ)
    (hμ0 : μ 0 ≠ 0) (hμ1 : μ 1 ≠ 0)
    (hμexp : ∃ η : ℝ, HasExponentialMomentNeighborhood μ η)
    (hθ : Tendsto θ atTop (𝓝 0))
    (hθsum : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal))
    {σ lambda : ℝ} (hσ : 0 < σ) (hvar : stepVariance μ = σ ^ 2)
    (hend : Tendsto
      (fun n => ((m n : ℝ) - (n : ℝ) * stepMean (movingStepLaw μ θ hθsum n)) /
        Real.sqrt (n : ℝ)) atTop (𝓝 lambda))
    (hpos : ∀ n, 0 < WeightedBridge.normalizer (stepWeights μ) n (m n)) :
    Tendsto (fun n => movingBridgeLaw μ m (bulkNorm σ) n (hpos n)) atTop
      (𝓝 (BGW.ContinuumTrees.BrownianD.bridgeD 1)) := by
  have hB (n : ℕ) (hn : 1 ≤ n) : bulkNorm σ n ≠ 0 := by
    rw [bulkNorm_eq_mul_sqrt hσ]
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  apply tendsto_of_prefixLaw_tendsto
  · intro a ha
    exact tendsto_prefixLaw_of_withDensity
      (fun n => movingWalkLaw (movingStepLaw μ θ hθsum) m (bulkNorm σ) n)
      (fun n => movingBridgeLaw μ m (bulkNorm σ) n (hpos n))
      ((BGW.ContinuumTrees.BrownianD.wienerD 1 1).map (driftPath (lambda / σ)))
      (BGW.ContinuumTrees.BrownianD.bridgeD 1) ha
      (fun n => movingPrefixDensity (movingStepLaw μ θ hθsum) m (bulkNorm σ) n a)
      (gaussianPrefixDensity 1 (lambda / σ) a)
      (movingWalkLaw_tendsto μ θ m hμexp hθ hθsum hσ hvar hend)
      (driftWiener_ae_continuousAt (lambda / σ) a ha.2.le)
      (by
        filter_upwards [eventually_ge_atTop 1] with n hn
        exact movingBridgeLaw_prefix_withDensity μ θ m hθsum hσ ha n (hpos n) (hB n hn))
      (driftWiener_prefix_withDensity (σ := σ) (lambda := lambda) ha)
      (fun n => measurable_movingPrefixDensity _ m _ n a)
      (measurable_gaussianPrefixDensity 1 (lambda / σ) a)
      (fun hx => movingPrefixDensity_tendsto μ θ m hμ0 hμ1 hμexp hθ hθsum hσ hvar hend
        ha hx)
      (movingPrefixDensity_bounded μ θ m hμ0 hμ1 hμexp hθ hθsum hσ hvar hend ha)
  · intro ε η hε hη
    exact movingBridge_terminalWindow μ θ m hμ0 hμ1 hμexp hθ hθsum hσ hvar hend hpos hε hη
  · intro ε η hε hη
    exact brownianBridge_terminalWindow hε hη

/-- The same **path-convergence** statement with [KortchemskiMarzouk2021] row-wise norming
`B_n=√(n Var(ν_n))`. It covers the first-slice path part only, not the squared-increment conclusion,
and again has standard bridge target. -/
theorem bulkMovingBridge_tendsto_movingVariance (μ : PMF ℕ) (θ : ℕ → ℝ) (m : ℕ → ℕ)
    (hμ0 : μ 0 ≠ 0) (hμ1 : μ 1 ≠ 0)
    (hμexp : ∃ η : ℝ, HasExponentialMomentNeighborhood μ η)
    (hθ : Tendsto θ atTop (𝓝 0))
    (hθsum : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal))
    {σ lambda : ℝ} (hσ : 0 < σ) (hvar : stepVariance μ = σ ^ 2)
    (hend : Tendsto
      (fun n => ((m n : ℝ) - (n : ℝ) * stepMean (movingStepLaw μ θ hθsum n)) /
        Real.sqrt (n : ℝ)) atTop (𝓝 lambda))
    (hpos : ∀ n, 0 < WeightedBridge.normalizer (stepWeights μ) n (m n)) :
    Tendsto (fun n => movingBridgeLaw μ m
      (fun k => bulkNorm (Real.sqrt (stepVariance (movingStepLaw μ θ hθsum k))) k) n (hpos n))
      atTop (𝓝 (BGW.ContinuumTrees.BrownianD.bridgeD 1)) := by
  have hbase := bulkMovingBridge_tendsto μ θ m hμ0 hμ1 hμexp hθ hθsum hσ hvar hend hpos
  refine (tendsto_map_mulPath hbase
    (tendsto_bulkNorm_div_movingVariance μ θ hμexp hθ hθsum hσ hvar)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hB : bulkNorm σ n ≠ 0 := by
    rw [bulkNorm_eq_mul_sqrt hσ]
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  exact movingBridgeLaw_map_mulPath μ m (bulkNorm σ)
    (fun k => bulkNorm (Real.sqrt (stepVariance (movingStepLaw μ θ hθsum k))) k) (hpos n) hB

end BGW.Probability.BridgeConvergence
