/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.BridgeConvergence.TriangularAssembly

/-!
# Standalone triangular functional central limit theorem

Triangular moving walks and the Gaussian path-law inputs used to condition them at their
terminal endpoint.

## Main statements

* `movingWalkLaw_tendsto`: the moving endpoint-centered paths of exponentially tilted rows,
  normalized by `σ√n`, converge to standard Brownian motion with drift `-(lambda/σ) t`.
* `driftWiener_prefix_withDensity`: the Brownian bridge prefix law is the drifted Brownian prefix
  law reweighted by the explicit Gaussian density of its endpoint.
* `driftWiener_ae_continuousAt`, `brownianBridge_terminalWindow`: the restriction-continuity and
  terminal-window inputs of the generic bridge convergence theorems.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace BGW.Probability.BridgeConvergence

open BGW.Skorokhod
open BGW.Probability.WeightedBridge

/-- **Moving Gaussian unconditioned FCLT.** Under the bulk moving-law regime, division by `σ√n`
produces standard Brownian motion with drift `-(lambda/σ)t`. This is an independent analytic node;
the LLT is not an assumption. -/
theorem movingWalkLaw_tendsto (μ : PMF ℕ) (θ : ℕ → ℝ) (m : ℕ → ℕ)
    (hμexp : ∃ η : ℝ, HasExponentialMomentNeighborhood μ η)
    (hθ : Tendsto θ atTop (𝓝 0))
    (hθsum : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal))
    {σ lambda : ℝ} (hσ : 0 < σ) (hvar : stepVariance μ = σ ^ 2)
    (hend : Tendsto
      (fun n => ((m n : ℝ) - (n : ℝ) * stepMean (movingStepLaw μ θ hθsum n)) /
        Real.sqrt (n : ℝ)) atTop (𝓝 lambda)) :
    Tendsto (fun n => movingWalkLaw (movingStepLaw μ θ hθsum) m (bulkNorm σ) n) atTop
      (𝓝 ((BGW.ContinuumTrees.BrownianD.wienerD 1 1).map (driftPath (lambda / σ)))) := by
  obtain ⟨ρ, M, C, -, hC, h3, h2, hvar', hρ⟩ :=
    exists_centered_tilted_rows μ θ hμexp hθ hθsum hvar
  have hD := tendsto_triangularStepPathLaw hC hσ h3 h2 hvar'
  have hconv := tendsto_map_shiftScale hD
    (BGW.ContinuumTrees.BrownianD.ae_mem_range_ofContinuous_wienerD _ 1) (Real.sqrt 2)⁻¹
    (g := fun n => movingDrift (m n) (bulkNorm σ n) n (stepMean (movingStepLaw μ θ hθsum n)))
    (movingDrift_uniform hσ (fun n => stepMean_nonneg _)
      (tendsto_stepMean_movingStepLaw μ θ hμexp hθ hθsum) hend)
  rw [← map_shiftScale_wienerD_sqrt_two]
  refine hconv.congr' ?_
  filter_upwards [hρ, eventually_ge_atTop 1] with n hρn hn
  rw [hρn, movingWalkLaw_eq_map_shiftScale _ m hσ hn]

/-- Prefix law of standard Brownian motion with drift `−lambda/σ`, conditioned at zero, expressed
by the exact standard Gaussian `withDensity` identity. Its unconditioned normalization matches
division of the discrete paths by `σ√n`; the conditioned limit is the standard Brownian bridge. -/
theorem driftWiener_prefix_withDensity {σ lambda : ℝ}
    {a : ℝ≥0} (ha : a ∈ Ioo (0 : ℝ≥0) 1) :
    ((prefixLaw (BGW.ContinuumTrees.BrownianD.bridgeD 1) a ha.2.le :
      ProbabilityMeasure (D (a : ℝ) ℝ)) : Measure (D (a : ℝ) ℝ)) =
      ((prefixLaw ((BGW.ContinuumTrees.BrownianD.wienerD 1 1).map
        (driftPath (lambda / σ))) a ha.2.le :
        ProbabilityMeasure (D (a : ℝ) ℝ)) : Measure (D (a : ℝ) ℝ)).withDensity
        (fun x => ENNReal.ofReal (gaussianPrefixDensity 1 (lambda / σ) a x)) := by
  exact prefixLaw_bridgeD_eq_withDensity_drift (lambda / σ) ha

/-- Drifted standard Wiener paths are almost surely continuous at every fixed time in `[0,1]`.
This supplies the restriction-continuity hypothesis of the generic prefix theorem. -/
theorem driftWiener_ae_continuousAt (c : ℝ) (a : ℝ≥0) (ha : a ≤ 1) :
    ∀ᵐ x : D 1 ℝ ∂(((BGW.ContinuumTrees.BrownianD.wienerD 1 1).map
      (driftPath c) : ProbabilityMeasure (D 1 ℝ)) : Measure (D 1 ℝ)),
      ContinuousAt x ⟨(a : ℝ), a.coe_nonneg, by exact_mod_cast ha⟩ := by
  let t : Set.Icc (0 : ℝ) 1 := ⟨(a : ℝ), a.coe_nonneg, by exact_mod_cast ha⟩
  have hbase : ∀ᵐ x : D 1 ℝ ∂(BGW.ContinuumTrees.BrownianD.wienerD 1 1 :
      Measure (D 1 ℝ)), ContinuousAt (driftPath c x) t := by
    filter_upwards [BGW.ContinuumTrees.BrownianD.ae_mem_range_ofContinuous_wienerD 1 1]
      with x hx
    obtain ⟨g, rfl⟩ := hx
    apply continuousAt_driftPath_apply
    exact g.continuous.continuousAt
  have htmeas : MeasurableSet {x : D 1 ℝ | ContinuousAt x t} := by
    rw [show {x : D 1 ℝ | ContinuousAt x t} =
      {x : D 1 ℝ | Function.leftLim x t = x t} by
        ext x
        exact continuousAt_iff_leftLim_eq x t]
    exact measurableSet_eq_fun (measurable_leftLim_eval t) (measurable_eval t)
  exact (ae_map_iff (measurable_driftPath c).aemeasurable htmeas).2 hbase

/-- The standard Brownian bridge has arbitrarily small terminal oscillation within a sufficiently
short terminal window. -/
theorem brownianBridge_terminalWindow {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ ∈ Ioo (0 : ℝ) 1,
      (BGW.ContinuumTrees.BrownianD.bridgeD 1 : Measure (D 1 ℝ))
        (windowExceed (1 - δ) ε) < ENNReal.ofReal η := by
  exact exists_bridge_terminalWindow hε hη

end BGW.Probability.BridgeConvergence
