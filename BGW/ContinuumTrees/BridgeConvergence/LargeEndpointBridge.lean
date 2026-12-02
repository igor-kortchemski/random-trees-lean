/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.BridgeConvergence.LargeEndpointLLT
public import BGW.ContinuumTrees.BridgeConvergence.BulkGaussianAuxTerminal

import all BGW.ContinuumTrees.BridgeConvergence.LargeEndpointBridgeAuxFourier
import all BGW.ContinuumTrees.BridgeConvergence.LargeEndpointBridgeAuxWalk
import all BGW.ContinuumTrees.BridgeConvergence.LargeEndpointBridgeAuxSquares
import all BGW.ContinuumTrees.BridgeConvergence.BulkGaussianAuxDensity

/-!
# Large-endpoint Brownian bridge and squared increments

For a natural-valued step law `μ : PMF ℕ` whose complex PGF has an algebraic singularity at
its finite positive radius, tilted rows `ν n` with means `x n / n` and `x n / n → ∞` share the
Gaussian scale `B n = largeEndpointNorm α x n = x n / √(α n)`. The base weights are normalized
as a PMF, and the theorems take the tilt sequence `b`, with eventual exact mean matching, as a
supplied hypothesis rather than constructing it; the tilt does not enter the bridge law.

The supporting estimates are a residual local limit theorem, uniform over absolute integer
endpoints, for `k n` steps of the original row tilt when `k n / n → d > 0`, with center
`k n * stepMean (ν n)`, scale `B n` and Gaussian variance parameter `d`; convergence of the
endpoint-centered row walks `(S_{⌊nt⌋} - x n t) / B n` to standard Brownian motion;
convergence and eventual uniform bounds of the strict-prefix density ratios; and
terminal-window control.

The two conclusions are the large-endpoint clauses of Theorem 3.2(iii) of
[KortchemskiMarzouk2021]: the original weighted bridges, endpoint-centered and scaled by `B n`,
converge to the standard Brownian bridge, and the raw sum of squared increments divided by
`B n ^ 2` converges in probability to `α + 1` (Proposition A.3 of arXiv v3). The residual local
limit supplies the local-limit input of Proposition 3.4's bridge transfer: the row tilt is not
replaced by a fixed law, and the residual count
`k n` need not be the row length `n`. The squared-increment statement uses the finite
weighted-bridge carrier `WeightedBridge.Bridge n (x n)`, whose points are the increment
vectors themselves; the path space `D 1 ℝ` does not canonically recover the natural
increments.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace BGW.Probability.BridgeConvergence

open BGW.Analysis.Complex BGW.Probability.RandomWalk BGW.Skorokhod
open BGW.ContinuumTrees.BrownianD

/-- Signed residual Gaussian local-limit error at the absolute integer endpoint `z`, using the
large-endpoint scale `largeEndpointNorm α x n` and the center `k n * stepMean (ν n)` of the
original row tilt.

At zero scale the value is `-normalDensity d 0`; at zero count the walk atom is the Dirac atom
at zero. The density is totalized to zero for `d ≤ 0`, and `stepMean` is totalized to zero when
the first-moment series is nonsummable. -/
noncomputable def largeEndpointResidualLLTError (ν : ℕ → PMF ℕ) (α : ℝ)
    (x k : ℕ → ℕ) (d : ℝ) (n : ℕ) (z : ℤ) : ℝ :=
  largeEndpointNorm α x n * (sumMeasureZ (ν n) (k n) {z}).toReal -
    normalDensity d (((z : ℝ) - (k n : ℝ) * stepMean (ν n)) /
      largeEndpointNorm α x n)

/-- Eventual residual Gaussian local-limit control at the large-endpoint scale, with one
threshold for each tolerance and uniformity over every integer endpoint. The predicate asserts
no positivity or integrability by itself; it holds trivially when the scale is eventually zero
and `d ≤ 0`. `largeEndpointResidualGaussianLLT` supplies the nondegenerate case. -/
def UniformLargeEndpointResidualGaussianLLT (ν : ℕ → PMF ℕ) (α : ℝ)
    (x k : ℕ → ℕ) (d : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z : ℤ,
    |largeEndpointResidualLLTError ν α x k d n z| < ε

/-- The original large-endpoint row tilt satisfies residual-count Gaussian local limits whenever
`k n / n` tends to a positive real. -/
theorem largeEndpointResidualGaussianLLT (μ : PMF ℕ) (G : ℂ → ℂ) (ρ c α : ℝ)
    (b : ℕ → ℝ) (hc : 0 < c) (hα : 0 < α)
    (hθ : ∀ n, Summable (fun k : ℕ =>
      Real.exp (Real.log (b n) * (k : ℝ)) * (μ k).toReal)) (x : ℕ → ℕ)
    (hΔ : DeltaAnalyticAtRadius G ρ) (hG : AlgebraicSingularityAtRadius G ρ c α)
    (hPGF : ∀ w : ℂ, ‖w‖ < ρ → G w = complexStepPGF μ w)
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < ρ)
    (hmatch : ∀ᶠ n in atTop,
      stepMean (movingStepLaw μ (fun n => Real.log (b n)) hθ n) = (x n : ℝ) / (n : ℝ))
    (hx : Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop atTop)
    (k : ℕ → ℕ) {d : ℝ} (hd : 0 < d)
    (hk : Tendsto (fun n => (k n : ℝ) / (n : ℝ)) atTop (𝓝 d)) :
    UniformLargeEndpointResidualGaussianLLT
      (movingStepLaw μ (fun n => Real.log (b n)) hθ) α x k d := by
  exact largeEndpoint_residual μ G ρ c α b hc hα hθ x hΔ hG hPGF hb hmatch hx k hd hk

/-- Large-endpoint row walks under the original row tilt, centered by the endpoint drift
`x n * t` and scaled by `B n`, converge to standard Brownian motion. The theorem uses only the
analytic hypotheses, summable tilts, eventual exact mean matching and
`x n / n → ∞`; span one is not needed. -/
theorem largeEndpointWalkLaw_tendsto (μ : PMF ℕ) (G : ℂ → ℂ) (ρ c α : ℝ)
    (b : ℕ → ℝ) (hc : 0 < c) (hα : 0 < α)
    (hθ : ∀ n, Summable (fun k : ℕ =>
      Real.exp (Real.log (b n) * (k : ℝ)) * (μ k).toReal)) (x : ℕ → ℕ)
    (hΔ : DeltaAnalyticAtRadius G ρ) (hG : AlgebraicSingularityAtRadius G ρ c α)
    (hPGF : ∀ w : ℂ, ‖w‖ < ρ → G w = complexStepPGF μ w)
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < ρ)
    (hmatch : ∀ᶠ n in atTop,
      stepMean (movingStepLaw μ (fun n => Real.log (b n)) hθ n) = (x n : ℝ) / (n : ℝ))
    (hx : Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop atTop) :
    Tendsto
      (fun n => movingWalkLaw (movingStepLaw μ (fun n => Real.log (b n)) hθ) x
        (largeEndpointNorm α x) n)
      atTop (𝓝 (BGW.ContinuumTrees.BrownianD.wienerD 1 1)) := by
  obtain ⟨P, _, h3, h2, hvar, hP⟩ :=
    exists_large_tilted_rows μ G ρ c α b hc hα hθ x hΔ hG hPGF hb hmatch hx
  exact large_walk_tendsto_of_rows hα ((largeScale_top hα hx).eventually_gt_atTop 0)
    hmatch h3 h2 hvar hP


/-- On every strict prefix `[0, a]` with `0 < a < 1`, the actual large-endpoint moving-bridge
density ratio converges to the standard Brownian-bridge prefix density
`gaussianPrefixDensity 1 0 a z` along every path sequence converging to `z`. `hspan` is the
source standing assumption, consumed by `largeEndpointGaussianLLT` for the full-row
denominator. -/
theorem largeEndpointMovingPrefixDensity_tendsto (μ : PMF ℕ) (G : ℂ → ℂ)
    (ρ c α : ℝ) (b : ℕ → ℝ) (hc : 0 < c) (hα : 0 < α)
    (hθ : ∀ n, Summable (fun k : ℕ =>
      Real.exp (Real.log (b n) * (k : ℝ)) * (μ k).toReal)) (x : ℕ → ℕ)
    (hΔ : DeltaAnalyticAtRadius G ρ) (hG : AlgebraicSingularityAtRadius G ρ c α)
    (hPGF : ∀ w : ℂ, ‖w‖ < ρ → G w = complexStepPGF μ w)
    (hspan : HasSpan (stepIntegerMeasure μ) 1)
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < ρ)
    (hmatch : ∀ᶠ n in atTop,
      stepMean (movingStepLaw μ (fun n => Real.log (b n)) hθ n) = (x n : ℝ) / (n : ℝ))
    (hx : Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop atTop)
    {a : ℝ≥0} (ha : a ∈ Ioo (0 : ℝ≥0) 1)
    {y : ℕ → D (a : ℝ) ℝ} {z : D (a : ℝ) ℝ} (hy : Tendsto y atTop (𝓝 z)) :
    Tendsto
      (fun n => movingPrefixDensity (movingStepLaw μ (fun n => Real.log (b n)) hθ) x
        (largeEndpointNorm α x) n a (y n))
      atTop (𝓝 (gaussianPrefixDensity 1 0 a z)) := by
  have hden := large_full_atom
    (largeEndpointGaussianLLT μ G ρ c α b hc hα hθ x hΔ hG hPGF hspan hb hmatch hx)
  have ht := tendsto_movingPrefixDensity_of_scaledLLT (σ := 1) (lambda := 0) one_pos
    (largeEndpointNorm α x) (largeScale_top hα hx) (largeScale_mean hα hmatch)
    (large_endpoint_center hmatch) hden (normalDensity_pos one_pos 0).ne'
    (fun {k zs d w} hd hk hz => by
      simpa only [one_pow, one_mul] using large_residual_atom_tendsto hd
        (largeEndpointResidualGaussianLLT μ G ρ c α b hc hα hθ x hΔ hG hPGF hb hmatch hx
          k hd hk) (z := zs) hz)
    ha hy
  simpa only [gaussianPrefixDensity, one_pow, one_mul, zero_div, zero_mul] using ht

/-- Every strict-prefix large-endpoint moving-bridge density ratio is nonnegative, and eventually
bounded by a constant that may depend on `a` but not on the path or the row. `hspan` is the
source standing assumption, consumed by `largeEndpointGaussianLLT`. -/
theorem largeEndpointMovingPrefixDensity_bounded (μ : PMF ℕ) (G : ℂ → ℂ)
    (ρ c α : ℝ) (b : ℕ → ℝ) (hc : 0 < c) (hα : 0 < α)
    (hθ : ∀ n, Summable (fun k : ℕ =>
      Real.exp (Real.log (b n) * (k : ℝ)) * (μ k).toReal)) (x : ℕ → ℕ)
    (hΔ : DeltaAnalyticAtRadius G ρ) (hG : AlgebraicSingularityAtRadius G ρ c α)
    (hPGF : ∀ w : ℂ, ‖w‖ < ρ → G w = complexStepPGF μ w)
    (hspan : HasSpan (stepIntegerMeasure μ) 1)
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < ρ)
    (hmatch : ∀ᶠ n in atTop,
      stepMean (movingStepLaw μ (fun n => Real.log (b n)) hθ n) = (x n : ℝ) / (n : ℝ))
    (hx : Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop atTop)
    {a : ℝ≥0} (ha : a ∈ Ioo (0 : ℝ≥0) 1) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ y : D (a : ℝ) ℝ,
      0 ≤ movingPrefixDensity (movingStepLaw μ (fun n => Real.log (b n)) hθ) x
          (largeEndpointNorm α x) n a y ∧
        movingPrefixDensity (movingStepLaw μ (fun n => Real.log (b n)) hθ) x
          (largeEndpointNorm α x) n a y ≤ C := by
  have hd : 0 < 1 - (a : ℝ) := sub_pos.mpr (by exact_mod_cast ha.2)
  let k : ℕ → ℕ := fun n => n - ⌊(a : ℝ) * n⌋₊
  have hres := largeEndpointResidualGaussianLLT μ G ρ c α b hc hα hθ x hΔ hG hPGF hb hmatch hx
    k hd (tendsto_remaining_div ha)
  refine exists_movingPrefixDensity_bound_of_scaledLLT (largeEndpointNorm α x)
    (largeEndpointNorm α x) ((largeScale_top hα hx).eventually_gt_atTop 0)
    (normalDensity_pos one_pos 0)
    (large_full_atom (largeEndpointGaussianLLT μ G ρ c α b hc hα hθ x hΔ hG hPGF hspan
      hb hmatch hx))
    ⟨1 / Real.sqrt (2 * Real.pi * (1 - (a : ℝ))) + 1, ?_⟩
  filter_upwards [hres 1 one_pos] with n hn z
  have he := (abs_lt.mp (hn z)).2
  unfold largeEndpointResidualLLTError at he
  change largeEndpointNorm α x n *
    (sumMeasureZ (movingStepLaw μ (fun n => Real.log (b n)) hθ n) (k n) {z}).toReal ≤ _
  linarith [normalDensity_le hd.le
    (((z : ℝ) - (k n : ℝ) * stepMean (movingStepLaw μ (fun n => Real.log (b n)) hθ n)) /
      largeEndpointNorm α x n)]

/-- Large-endpoint weighted moving bridges have arbitrarily small terminal windows at the common
large-endpoint scale. `hpos` constructs the bridge law at every index; at `n = 0` it forces
`x 0 = 0`, since only the empty bridge has length zero, so a source sequence given for `n ≥ 1`
is used by setting its zero row to `0`. `hspan` is the source standing assumption, consumed by
`largeEndpointGaussianLLT`. -/
theorem largeEndpointMovingBridge_terminalWindow (μ : PMF ℕ) (G : ℂ → ℂ)
    (ρ c α : ℝ) (b : ℕ → ℝ) (hc : 0 < c) (hα : 0 < α)
    (hθ : ∀ n, Summable (fun k : ℕ =>
      Real.exp (Real.log (b n) * (k : ℝ)) * (μ k).toReal)) (x : ℕ → ℕ)
    (hΔ : DeltaAnalyticAtRadius G ρ) (hG : AlgebraicSingularityAtRadius G ρ c α)
    (hPGF : ∀ w : ℂ, ‖w‖ < ρ → G w = complexStepPGF μ w)
    (hspan : HasSpan (stepIntegerMeasure μ) 1)
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < ρ)
    (hmatch : ∀ᶠ n in atTop,
      stepMean (movingStepLaw μ (fun n => Real.log (b n)) hθ n) = (x n : ℝ) / (n : ℝ))
    (hx : Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop atTop)
    (hpos : ∀ n, 0 < WeightedBridge.normalizer (stepWeights μ) n (x n))
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ᶠ n in atTop,
      (movingBridgeLaw μ x (largeEndpointNorm α x) n (hpos n) :
        Measure (D 1 ℝ)) (windowExceed (1 - δ) ε) < ENNReal.ofReal η := by
  have ha : (1 / 2 : ℝ≥0) ∈ Ioo (0 : ℝ≥0) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨C, hC⟩ := largeEndpointMovingPrefixDensity_bounded μ G ρ c α b hc hα hθ x
    hΔ hG hPGF hspan hb hmatch hx ha
  obtain ⟨P, _, _, h2, _, hP⟩ :=
    exists_large_tilted_rows μ G ρ c α b hc hα hθ x hΔ hG hPGF hb hmatch hx
  have hs := (largeScale_top hα hx).eventually_gt_atTop 0
  exact movingBridge_terminalWindow_of_initial_bound μ (fun n => Real.log (b n)) x hθ
    (largeEndpointNorm α x) hs (largeScale_drift hα)
    (fun hr hq => large_initial_window_of_rows hα hs hmatch h2 hP hr hq) hpos ha
    ⟨C, hC.mono fun _ hn y => (hn y).2⟩ hε hη

/-- **Large-endpoint Brownian bridge**, the path clause of Theorem 3.2(iii) of
[KortchemskiMarzouk2021] in its PMF formulation with a supplied tilt: the original weighted
bridges of `μ : PMF ℕ` ending at `x n`, endpoint-centered and scaled by
`B n = x n / √(α n)`, converge to the standard Brownian bridge. The tilt sequence `b`, with
eventual exact mean matching, is a hypothesis and does not enter the bridge law. Arbitrary
nonnegative source weights reduce to a PMF by a normalized tilt (`WeightedBridge.law_tilt`);
that reduction and the existence of the matching tilt are not proved here. `hpos` at `n = 0`
forces `x 0 = 0`. `hspan` is the source standing assumption, consumed by
`largeEndpointGaussianLLT`. -/
theorem largeEndpointMovingBridge_tendsto (μ : PMF ℕ) (G : ℂ → ℂ)
    (ρ c α : ℝ) (b : ℕ → ℝ) (hc : 0 < c) (hα : 0 < α)
    (hθ : ∀ n, Summable (fun k : ℕ =>
      Real.exp (Real.log (b n) * (k : ℝ)) * (μ k).toReal)) (x : ℕ → ℕ)
    (hΔ : DeltaAnalyticAtRadius G ρ) (hG : AlgebraicSingularityAtRadius G ρ c α)
    (hPGF : ∀ w : ℂ, ‖w‖ < ρ → G w = complexStepPGF μ w)
    (hspan : HasSpan (stepIntegerMeasure μ) 1)
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < ρ)
    (hmatch : ∀ᶠ n in atTop,
      stepMean (movingStepLaw μ (fun n => Real.log (b n)) hθ n) = (x n : ℝ) / (n : ℝ))
    (hx : Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop atTop)
    (hpos : ∀ n, 0 < WeightedBridge.normalizer (stepWeights μ) n (x n)) :
    Tendsto (fun n => movingBridgeLaw μ x (largeEndpointNorm α x) n (hpos n)) atTop
      (𝓝 (BGW.ContinuumTrees.BrownianD.bridgeD 1)) := by
  let θ : ℕ → ℝ := fun n => Real.log (b n)
  let B := largeEndpointNorm α x
  have hs := (largeScale_top hα hx).eventually_gt_atTop 0
  have hid : (wienerD 1 1).map (driftPath 0) = wienerD 1 1 := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [large_driftPath_zero_eq, ProbabilityMeasure.toMeasure_map, Measure.map_id]
  apply tendsto_of_prefixLaw_tendsto
  · intro a ha
    have hac := driftWiener_ae_continuousAt 0 a ha.2.le
    rw [hid] at hac
    have hden := driftWiener_prefix_withDensity (σ := 1) (lambda := 0) ha
    rw [zero_div, hid] at hden
    exact tendsto_prefixLaw_of_withDensity
      (fun n => movingWalkLaw (movingStepLaw μ θ hθ) x B n)
      (fun n => movingBridgeLaw μ x B n (hpos n))
      (wienerD 1 1) (bridgeD 1) ha
      (fun n => movingPrefixDensity (movingStepLaw μ θ hθ) x B n a)
      (gaussianPrefixDensity 1 0 a)
      (largeEndpointWalkLaw_tendsto μ G ρ c α b hc hα hθ x hΔ hG hPGF hb hmatch hx) hac
      (hs.mono fun n hn =>
        movingBridgeLaw_prefix_withDensity_of_ne_zero μ θ x hθ B ha n (hpos n) hn.ne')
      hden (fun n => measurable_movingPrefixDensity _ x _ n a)
      (measurable_gaussianPrefixDensity 1 0 a)
      (fun hy => largeEndpointMovingPrefixDensity_tendsto μ G ρ c α b hc hα hθ x
        hΔ hG hPGF hspan hb hmatch hx ha hy)
      (largeEndpointMovingPrefixDensity_bounded μ G ρ c α b hc hα hθ x
        hΔ hG hPGF hspan hb hmatch hx ha)
  · intro ε η hε hη
    exact largeEndpointMovingBridge_terminalWindow μ G ρ c α b hc hα hθ x hΔ hG hPGF
      hspan hb hmatch hx hpos hε hη
  · intro ε η hε hη
    exact brownianBridge_terminalWindow hε hη

/-- **Squared increments at large endpoints**, the squared-increment clause of
Theorem 3.2(iii) and Proposition A.3 (arXiv v3) of [KortchemskiMarzouk2021], in the same PMF
formulation with a supplied tilt: under the original finite weighted-bridge laws, the raw sum
of the squared increments divided by `B n ^ 2` converges in probability to `α + 1`. If `B n = 0`,
totalized division makes the statistic zero, including for the empty bridge at `n = 0`. Since
`0 < α` and `x n / n → ∞`, the scale is positive eventually. For every `ε > 0` the real
measure of the strict tail `{p | ε < dist (…) (α + 1)}` tends to zero. The measure is taken for
the discrete σ-algebra `⊤` on `WeightedBridge.Bridge n (x n)`, the same one `movingBridgeLaw`
uses, so every set is measurable and the value is the bridge probability of the tail. `hpos`
at `n = 0` forces `x 0 = 0`. `hspan` is the source standing assumption, consumed by
`largeEndpointGaussianLLT`. -/
theorem largeEndpointSquaredIncrementSum_tendsto (μ : PMF ℕ) (G : ℂ → ℂ)
    (ρ c α : ℝ) (b : ℕ → ℝ) (hc : 0 < c) (hα : 0 < α)
    (hθ : ∀ n, Summable (fun k : ℕ =>
      Real.exp (Real.log (b n) * (k : ℝ)) * (μ k).toReal)) (x : ℕ → ℕ)
    (hΔ : DeltaAnalyticAtRadius G ρ) (hG : AlgebraicSingularityAtRadius G ρ c α)
    (hPGF : ∀ w : ℂ, ‖w‖ < ρ → G w = complexStepPGF μ w)
    (hspan : HasSpan (stepIntegerMeasure μ) 1)
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < ρ)
    (hmatch : ∀ᶠ n in atTop,
      stepMean (movingStepLaw μ (fun n => Real.log (b n)) hθ n) = (x n : ℝ) / (n : ℝ))
    (hx : Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop atTop)
    (hpos : ∀ n, 0 < WeightedBridge.normalizer (stepWeights μ) n (x n)) :
    ∀ ε : ℝ, 0 < ε → Tendsto
      (fun n =>
        let _ : MeasurableSpace (WeightedBridge.Bridge n (x n)) := ⊤
        (WeightedBridge.law (stepWeights μ) n (x n) (hpos n)).toMeasure.real
          {p | ε < dist ((∑ i, (p.val i : ℝ) ^ 2) / (largeEndpointNorm α x n) ^ 2)
            (α + 1)})
      atTop (𝓝 0) := by
  intro ε hε
  let ν := movingStepLaw μ (fun n => Real.log (b n)) hθ
  let B := largeEndpointNorm α x
  let k : ℕ → ℕ := fun n => ⌊(1 / 2 : ℝ) * n⌋₊
  let r : ℕ → ℕ := fun n => n - k n
  have ha : (1 / 2 : ℝ≥0) ∈ Ioo (0 : ℝ≥0) 1 := ⟨by norm_num, by norm_num⟩
  have hk_le (n : ℕ) : k n ≤ n := by
    apply Nat.floor_le_of_le
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hkr (n : ℕ) : k n + r n = n := Nat.add_sub_of_le (hk_le n)
  have hr : Tendsto (fun n => (r n : ℝ) / n) atTop (𝓝 (1 / 2 : ℝ)) := by
    have h := tendsto_remaining_div ha
    rw [show 1 - ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num [NNReal.coe_div]] at h
    exact h
  have hk : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 (1 / 2 : ℝ)) := by
    have hl := (tendsto_const_nhds (x := (1 : ℝ))).sub hr
    norm_num at hl
    refine hl.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have he : (k n : ℝ) + (r n : ℝ) = n := by exact_mod_cast hkr n
    field_simp
    linarith
  have hden := large_full_atom
    (largeEndpointGaussianLLT μ G ρ c α b hc hα hθ x hΔ hG hPGF hspan hb hmatch hx)
  let D := normalDensity 1 0 / 2
  have hD : 0 < D := half_pos (normalDensity_pos one_pos 0)
  have hδ : ∀ᶠ n in atTop, D < B n * (sumMeasureZ (ν n) n {(x n : ℤ)}).toReal :=
    hden.eventually_const_lt (half_lt_self (normalDensity_pos one_pos 0))
  let A := 1 / Real.sqrt (2 * Real.pi * (1 / 2)) + 1
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let C := A / D
  have hres (l : ℕ → ℕ) (hl : Tendsto (fun n => (l n : ℝ) / n) atTop (𝓝 (1 / 2 : ℝ))) :
      ∀ᶠ n in atTop, ∀ z : ℤ, B n * (sumMeasureZ (ν n) (l n) {z}).toReal ≤ A := by
    have h := largeEndpointResidualGaussianLLT μ G ρ c α b hc hα hθ x hΔ hG hPGF hb hmatch hx
      l (by norm_num) hl 1 one_pos
    filter_upwards [h] with n hn z
    have he := (abs_lt.mp (hn z)).2
    change B n * (sumMeasureZ (ν n) (l n) {z}).toReal -
      normalDensity (1 / 2) (((z : ℝ) - l n * stepMean (ν n)) / B n) < 1 at he
    dsimp [A]
    linarith [normalDensity_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (((z : ℝ) - l n * stepMean (ν n)) / B n)]
  have hB := (largeScale_top hα hx).eventually_gt_atTop 0
  let f := fun (n j : ℕ) => (j : ℝ) ^ 2 / (B n) ^ 2
  obtain ⟨hf, hmean, hfourth⟩ :=
    large_scaled_squares_moments μ G ρ c α b hc hα hθ x hΔ hG hPGF hb hmatch hx hB
  change Tendsto (fun n : ℕ => n * (∫ j, f n j ∂(ν n).toMeasure)) atTop (𝓝 (α + 1))
    at hmean
  change Tendsto (fun n : ℕ => n * (∫ j, (f n j) ^ 2 ∂(ν n).toMeasure)) atTop (𝓝 0)
    at hfourth
  let q := ε / 3
  have hq : 0 < q := by dsimp [q]; positivity
  have hlim : Tendsto (fun n : ℕ => 2 * C *
      ((n : ℝ) * (∫ j, (f n j) ^ 2 ∂(ν n).toMeasure) / q ^ 2)) atTop (𝓝 0) := by
    simpa only [zero_div, mul_zero] using (hfourth.div_const (q ^ 2)).const_mul (2 * C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_
  filter_upwards [hB, hδ, hres k hk, hres r hr, hf,
    (Metric.tendsto_nhds.mp hmean q hq)] with n hBn hdn hkN hrN hfn hmn
  have hne : sumMeasureZ (ν n) n {(x n : ℤ)} ≠ 0 := by
    intro h
    simp [h] at hdn
    exact (not_lt_of_ge hD.le) hdn
  have hnorm (l : ℕ) (hl : ∀ z : ℤ, B n * (sumMeasureZ (ν n) l {z}).toReal ≤ A) :
      ∀ z : ℤ, (sumMeasureZ (ν n) l {z}).toReal /
        (sumMeasureZ (ν n) n {(x n : ℤ)}).toReal ≤ C := by
    intro z
    rw [← mul_div_mul_left _ _ hBn.ne']
    exact div_le_div₀ hA (hl z) hD hdn.le
  have h := large_bridge_sq_tail_le μ (Real.log (b n)) (hθ n) (hkr n) (x n)
    (hpos n) (f n) (ν n) rfl hfn hne (hnorm _ hkN) (hnorm _ hrN) hq
  let _ : MeasurableSpace (WeightedBridge.Bridge n (x n)) := ⊤
  let W := (WeightedBridge.law (stepWeights μ) n (x n) (hpos n)).toMeasure
  have hsub : {p : WeightedBridge.Bridge n (x n) |
      ε < dist ((∑ i, (p.val i : ℝ) ^ 2) / (B n) ^ 2) (α + 1)} ⊆
      {p | 2 * q < |largeBlockSum (f n) p.val - n * (∫ j, f n j ∂(ν n).toMeasure)|} := by
    intro p hp
    let u : Fin n → ℕ := p.val
    change ε < dist ((∑ i, (u i : ℝ) ^ 2) / (B n) ^ 2) (α + 1) at hp
    rw [Finset.sum_div, Real.dist_eq] at hp
    change ε < |largeBlockSum (f n) u - (α + 1)| at hp
    change 2 * q < |largeBlockSum (f n) u - n * (∫ j, f n j ∂(ν n).toMeasure)|
    rw [Real.dist_eq] at hmn
    have ht := abs_add_le (largeBlockSum (f n) u - n * (∫ j, f n j ∂(ν n).toMeasure))
      (n * (∫ j, f n j ∂(ν n).toMeasure) - (α + 1))
    rw [sub_add_sub_cancel] at ht
    linarith [show ε = 3 * q by dsimp [q]; ring]
  have hle := (measure_mono (μ := W) hsub).trans h
  have hfin : 2 * ENNReal.ofReal C * ENNReal.ofReal
      ((n : ℝ) * (∫ j, (f n j) ^ 2 ∂(ν n).toMeasure) / q ^ 2) ≠ ∞ := by
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top
  have hvarnonneg : 0 ≤ (n : ℝ) * (∫ j, (f n j) ^ 2 ∂(ν n).toMeasure) / q ^ 2 :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun _ => sq_nonneg _))
      (sq_nonneg _)
  have hC : 0 ≤ C := div_nonneg hA hD.le
  have hreal := ENNReal.toReal_mono hfin hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal hC, ENNReal.toReal_ofReal hvarnonneg] at hreal
  exact hreal

end BGW.Probability.BridgeConvergence
