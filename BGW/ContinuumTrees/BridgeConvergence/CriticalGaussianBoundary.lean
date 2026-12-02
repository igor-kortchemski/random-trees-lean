/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.BridgeConvergence.Basic
public import BGW.Probability.BridgeConvergence.ArbitraryWeights
public import BGW.StableTrees.Attraction.GeneratingFunctionSource
public import BGW.ContinuumTrees.BridgeConvergence.TriangularFCLT
public import BGW.ContinuumTrees.BridgeConvergence.CriticalDriftSourceNorming
public import BGW.StableTrees.Attraction.BoundaryGaussianLLT

import all BGW.StableTrees.Attraction.BoundaryGaussianLLTAuxSeries
import all BGW.StableTrees.Attraction.BoundaryGaussianLLTAuxDensity
import all BGW.StableTrees.Attraction.BoundaryGaussianLLTAuxRegime
import all BGW.StableTrees.Attraction.BoundaryGaussianLLTAuxLLT
import all BGW.ContinuumTrees.BridgeConvergence.CriticalGaussianBoundaryAuxWalk
import all BGW.ContinuumTrees.BridgeConvergence.CriticalGaussianBoundaryAuxResidual
import all BGW.ContinuumTrees.BridgeConvergence.CriticalGaussianBoundaryAuxSquares
import all BGW.ContinuumTrees.BridgeConvergence.CriticalGaussianBoundaryAuxSquareMoments

/-!
# Critical Gaussian-boundary bridges

At the left Gaussian boundary of the stable regime, the moving endpoint-centered walk normalized
by the Gaussian scale of [KortchemskiMarzouk2021] converges to the standard Brownian bridge. The raw
sum of squared
increments, normalized by the ratio of the boundary-tilt displacement to the endpoint displacement,
converges in probability to its Gaussian contribution with the finite-variance correction.
-/

/-
The proof uses the generic prefix/terminal bridge interface, tightness, stable process
identification, `wienerD` and `bridgeD`. The path proof uses the private
`bd_tendsto_triangularStepPathLaw`: `tendsto_triangularStepPathLaw` requires a uniform
third-moment bound, whereas the boundary's normalized third moment is asymptotic to
`C₃ * (n * V / B²) * √n / (ε * B)`, which is unbounded as `ε → 0`. The variant assumes
`M n / √n → 0`, here asymptotic to `C₃ * (n * V / B²) / (ε * B)`. The source
generating-function and norming API and the raw-square conventions are used throughout.
The raw-square proof uses one fourth-moment bound `E X⁴ ≤ C₄ * V / ε²` in both branches,
rather than the split with truncation in [KortchemskiMarzouk2021]. Bridge transfer uses
Chebyshev on two half-blocks and residual-LLT density ratios, corresponding to "absolute
continuity and time-reversal" in [KortchemskiMarzouk2021].

Encodings and conventions.
* `lam n = x n - n mean μ`, `b n` is the mean-matched tilt and `1 - b n` is source `ε n`.
* Path normalization is exactly `boundaryScale α lam (fun n => 1 - b n)`.
* Raw-square normalization is exactly `(1 - b n) / |lam n|`; convergence is in probability.
  The statistic is `squaredIncrementSum p.val`, publicly in scope through `CriticalDriftSourceNorming` and
  definitionally equal to `∑ i, (p.val i : ℝ) ^ 2` by `CriticalDriftSquares.lean:328`.
* The test `Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepIntegerMeasure μ)` encodes finite
  variance; the correction is `mean μ ^ 2 / variance μ` on `stepIntegerMeasure μ`.
* Positive original bridge normalizers express that conditioning is supported. Zero
  denominators and impossible early rows are totalized; the boundary hypotheses make the
  source normalizations nondegenerate eventually.

Hand checks and tests for `BGWTest/CriticalGaussianBoundaryNarrow.lean`.
1. In finite variance, `α = 2` makes the main Gaussian contribution one and the limit is
   `1 + m²/σ²`. With infinite variance the conditional correction is zero and the limit is
   `α - 1`.
2. The square of `boundaryScale` is `(α - 1) * |lam| / (1 - b)`. Consequently division by
   `(α - 1)⁻¹ * boundaryScale²` is the source factor `(1 - b) / |lam|`; no factor two
   is inserted.
3. The geometric finite-variance fixture gives one path convergence test and the finite
   correction test. Its full support proves all-row `hpos` by the empty bridge at zero and, at
   positive length, one increment equal to the endpoint and all others zero. The finite-branch
   lemma gives square limit `4/3`.
4. The raw infinite-variance endpoint fails at `n = 24`, where `xs n = 1` but the mixture has
   no atom at one. Use `x' n := if xs n = 1 then 0 else xs n` and
   `lam' n := (x' n : ℝ) - n * mean (stepIntegerMeasure μ)`, retaining the tilt. The endpoints
   agree eventually, so the eventual hypotheses transfer. Prove `hpos` by the same construction,
   using the mixture's support away from one. Both theorems apply to this repaired witness.
   The nonintegrable-branch lemma gives square limit `1/2`.
5. The tests check both final statements from ordinary named hypotheses and the six common
   explicit parameters `μ`, `α`, `L`, `b`, `lam`, `x`, with the shared scale and raw factor.

Source correspondence: [KortchemskiMarzouk2021], Theorem 3.3(ii), source lines 868–871, using
the norming and LLT setup at line 620. The path statement parallels
`bulkMovingBridge_tendsto_movingVariance` in `BulkGaussian.lean`; the raw-square statement
parallels the two Gaussian raw-square theorems in `CriticalDriftSquares.lean`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace BGW.Probability.BridgeConvergence

open BGW.Skorokhod BGW.Probability.RandomWalk BGW.StableTrees.Attraction
open CriticalGaussianBoundary
open BGW.ContinuumTrees.BrownianD

/-! ## Critical Gaussian boundary -/

open scoped Classical in
/-- The deterministic limit of the raw squares in the critical Gaussian boundary regime. Finite
variance adds `m²/σ²` to `α - 1`; otherwise only `α - 1` remains. The integrability test
encodes [KortchemskiMarzouk2021] `G^{(2)}(ρ) < ∞`. The `variance` call is totalized when the second
    moment is not
integrable, fenced by the `if`. A point mass has variance zero, so totalized division again gives
`α - 1` there. The probabilistic interpretation uses the theorems' regime, where span one
(`hspan`) excludes point masses and the finite-variance denominator is positive. -/
noncomputable def criticalGaussianRawSquareLimit (μ : PMF ℕ) (α : ℝ) : ℝ :=
  α - 1 + if Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepIntegerMeasure μ) then
    mean (stepIntegerMeasure μ) ^ 2 / variance (stepIntegerMeasure μ) else 0

/-- The finite-variance branch of `criticalGaussianRawSquareLimit`, by a plain `if_pos` rewrite. -/
@[simp]
theorem criticalGaussianRawSquareLimit_of_integrable (μ : PMF ℕ) (α : ℝ)
    (h : Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepIntegerMeasure μ)) :
    criticalGaussianRawSquareLimit μ α =
      α - 1 + mean (stepIntegerMeasure μ) ^ 2 / variance (stepIntegerMeasure μ) := by
  simp [criticalGaussianRawSquareLimit, h]

/-- The infinite-variance branch of `criticalGaussianRawSquareLimit`, by `if_neg` and `add_zero`. -/
@[simp]
theorem criticalGaussianRawSquareLimit_of_not_integrable (μ : PMF ℕ) (α : ℝ)
    (h : ¬ Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepIntegerMeasure μ)) :
    criticalGaussianRawSquareLimit μ α = α - 1 := by
  simp [criticalGaussianRawSquareLimit, h]

/-- **Critical Gaussian boundary moving bridge.** Under [KortchemskiMarzouk2021] mean-matched
    boundary tilt and left
Gaussian displacement regime, the moving endpoint-centered bridges at the source Gaussian scale
converge to the standard Brownian bridge, in both variance cases. This is Theorem 3.3(ii), path
statement, of [KortchemskiMarzouk2021], with no added drift, compact-support or finite-variance
hypothesis. The all-row `hpos` excludes impossible rows and forces `x 0 = 0` by the sibling
empty-bridge convention. On supported rows, totalized division handles zero denominators: a zero
scale gives the zero path. The boundary hypotheses make the scale eventually positive. -/
theorem criticalGaussianBridge_tendsto (μ : PMF ℕ) (α : ℝ) (L : ℝ → ℝ)
    (b lam : ℕ → ℝ) (x : ℕ → ℕ)
    (hθ : ∀ n, Summable (fun k : ℕ =>
      Real.exp (Real.log (b n) * (k : ℝ)) * (μ k).toReal))
    (hgf : IsGeneratingFunctionStable (stepIntegerMeasure μ) α L) (hα : 1 < α)
    (hspan : HasSpan (stepIntegerMeasure μ) 1)
    (hlr : Tendsto (fun n => lam n / norming (stepIntegerMeasure μ) α n) atTop atBot)
    (hln : Tendsto (fun n => lam n / (n : ℝ)) atTop (𝓝 0))
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < 1)
    (hmatch : ∀ᶠ n in atTop,
      stepMean (movingStepLaw μ (fun n => Real.log (b n)) hθ n) = (x n : ℝ) / (n : ℝ))
    (hx : ∀ᶠ n in atTop,
      (x n : ℝ) = (n : ℝ) * mean (stepIntegerMeasure μ) + lam n)
    (hpos : ∀ n, 0 < WeightedBridge.normalizer (stepWeights μ) n (x n)) :
    Tendsto (fun n => movingBridgeLaw μ x (boundaryScale α lam (fun n => 1 - b n)) n (hpos n))
      atTop (𝓝 (BGW.ContinuumTrees.BrownianD.bridgeD 1)) := by
  let ν := movingStepLaw μ (fun n => Real.log (b n)) hθ
  let B := boundaryScale α lam (fun n => 1 - b n)
  obtain ⟨hB, hBtop, hwalk, hm, hinitial⟩ :=
    bd_boundary_walk_and_initial μ α L b lam x hθ hgf hα hspan hlr hln hb hmatch hx
  have hcenter : Tendsto (fun n => ((x n : ℝ) - (n : ℝ) * stepMean (ν n)) / B n)
      atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hmatch, eventually_ge_atTop 1] with n hn hn1
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    rw [hn, mul_div_cancel₀ _ hn0, sub_self, zero_div]
  have hden : Tendsto (fun n => B n * (sumMeasureZ (ν n) n {(x n : ℤ)}).toReal)
      atTop (𝓝 (normalDensity 1 0)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [boundaryGaussianLLT μ α L b lam x hθ hgf hα hspan hlr hln hb hmatch hx ε hε]
      with n hn
    simpa only [endpointLLTError, Int.cast_zero, add_zero, zero_div, Real.dist_eq] using hn 0
  have hprefix {a : ℝ≥0} (ha : a ∈ Ioo (0 : ℝ≥0) 1)
      {y : ℕ → D (a : ℝ) ℝ} {z : D (a : ℝ) ℝ} (hy : Tendsto y atTop (𝓝 z)) :
      Tendsto (fun n => movingPrefixDensity ν x B n a (y n)) atTop
        (𝓝 (gaussianPrefixDensity 1 0 a z)) := by
    have ht := tendsto_movingPrefixDensity_of_scaledLLT (ν := ν) (m := x)
      (σ := 1) (lambda := 0) one_pos B hBtop hm hcenter hden
      (normalDensity_pos one_pos 0).ne'
      (fun {k zs d w} hd hk hz =>
        (by simpa only [B, ν, boundaryScale, one_pow, one_mul] using
          (bd_residual_tendsto_and_bound μ α L b lam x hθ hgf hα hspan hlr hln hb hmatch hx
            hd hk hz).1)) ha hy
    simpa only [gaussianPrefixDensity, one_pow, one_mul, zero_div, zero_mul] using ht
  have hbounded {a : ℝ≥0} (ha : a ∈ Ioo (0 : ℝ≥0) 1) :
      ∃ C : ℝ, ∀ᶠ n in atTop, ∀ y : D (a : ℝ) ℝ,
        0 ≤ movingPrefixDensity ν x B n a y ∧ movingPrefixDensity ν x B n a y ≤ C := by
    have hac : 0 < 1 - (a : ℝ) := sub_pos.mpr (by exact_mod_cast ha.2)
    let k : ℕ → ℕ := fun n => n - ⌊(a : ℝ) * n⌋₊
    have hk := bd_tendsto_remaining_div ha
    have hz : Tendsto (fun n =>
        ((round ((k n : ℝ) * stepMean (ν n)) : ℝ) - (k n : ℝ) * stepMean (ν n)) / B n)
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      apply squeeze_zero' (g := fun n => (1 / 2 : ℝ) / B n)
        (Eventually.of_forall fun n => abs_nonneg _)
      · filter_upwards [hBtop.eventually_gt_atTop 0] with n hBn
        have hBn' : 0 < B n := hBn
        rw [abs_div, abs_of_pos hBn']
        have hrnd := abs_sub_round ((k n : ℝ) * stepMean (ν n))
        rw [abs_sub_comm] at hrnd
        exact div_le_div_of_nonneg_right hrnd hBn.le
      · exact hBtop.const_div_atTop (1 / 2 : ℝ)
    refine exists_movingPrefixDensity_bound_of_scaledLLT B B hB
      (normalDensity_pos one_pos 0) hden ?_
    have hr := bd_residual_tendsto_and_bound (k := k)
      (z := fun n => round ((k n : ℝ) * stepMean (ν n))) (w := 0)
      μ α L b lam x hθ hgf hα hspan hlr hln hb hmatch hx hac hk
      (by simpa only [B, ν, boundaryScale] using hz)
    obtain ⟨M, hM⟩ := hr.2
    refine ⟨M, ?_⟩
    filter_upwards [hM] with n hn z
    exact hn z
  have hterminal {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
      ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ᶠ n in atTop,
        (movingBridgeLaw μ x B n (hpos n) : Measure (D 1 ℝ))
          (windowExceed (1 - δ) ε) < ENNReal.ofReal η := by
    have ha : (1 / 2 : ℝ≥0) ∈ Ioo (0 : ℝ≥0) 1 := ⟨by norm_num, by norm_num⟩
    obtain ⟨C, hC⟩ := hbounded ha
    have hdrift : Tendsto (fun n : ℕ => (x n : ℝ) / (n * B n)) atTop (𝓝 0) := by
      have hm' := hm.congr' (hmatch.mono fun n hn => by rw [hn])
      simpa only [B, boundaryScale, div_div] using hm'
    exact movingBridge_terminalWindow_of_initial_bound μ (fun n => Real.log (b n)) x hθ B hB
      hdrift hinitial hpos ha ⟨C, hC.mono fun _ hn y => (hn y).2⟩ hε hη
  have hid : (wienerD 1 1).map (driftPath 0) = wienerD 1 1 := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [bd_driftPath_zero_eq, ProbabilityMeasure.toMeasure_map, Measure.map_id]
  apply tendsto_of_prefixLaw_tendsto
  · intro a ha
    have hac := driftWiener_ae_continuousAt 0 a ha.2.le
    rw [hid] at hac
    have hpd := driftWiener_prefix_withDensity (σ := 1) (lambda := 0) ha
    rw [zero_div, hid] at hpd
    exact tendsto_prefixLaw_of_withDensity
      (fun n => movingWalkLaw ν x B n) (fun n => movingBridgeLaw μ x B n (hpos n))
      (wienerD 1 1) (bridgeD 1) ha (fun n => movingPrefixDensity ν x B n a)
      (gaussianPrefixDensity 1 0 a) hwalk hac
      (hB.mono fun n hn =>
        movingBridgeLaw_prefix_withDensity_of_ne_zero μ (fun n => Real.log (b n)) x hθ B ha n
          (hpos n) hn.ne')
      hpd (fun n => measurable_movingPrefixDensity _ x _ n a)
      (measurable_gaussianPrefixDensity 1 0 a) (fun hy => hprefix ha hy) (hbounded ha)
  · intro ε η hε hη
    exact hterminal hε hη
  · intro ε η hε hη
    exact brownianBridge_terminalWindow hε hη

/-- **Raw squares at the critical Gaussian boundary.** The original bridge increments, not their
centered moving-tilt counterparts, have sum of squares normalized by `ε_n / |λ_n|` converging in
probability to `α - 1 + m²/σ²` in finite variance and to `α - 1` otherwise. This is
Theorem 3.3(ii), square statement, of [KortchemskiMarzouk2021], including its finite-variance
correction. Here `hb` and `hmatch` define `ε_n = 1 - b n` as the mean-matched tilt; `hspan` and
`boundaryGaussianLLT` are used by the proof. The all-row `hpos` excludes impossible rows and
forces `x 0 = 0`. On supported rows, totalized division handles zero denominators: the empty
`squaredIncrementSum` and the factor at `lam n = 0` are zero, while `lam n ≠ 0` eventually. -/
theorem criticalGaussianSquaredIncrementSum_tendsto (μ : PMF ℕ) (α : ℝ) (L : ℝ → ℝ)
    (b lam : ℕ → ℝ) (x : ℕ → ℕ)
    (hθ : ∀ n, Summable (fun k : ℕ =>
      Real.exp (Real.log (b n) * (k : ℝ)) * (μ k).toReal))
    (hgf : IsGeneratingFunctionStable (stepIntegerMeasure μ) α L) (hα : 1 < α)
    (hspan : HasSpan (stepIntegerMeasure μ) 1)
    (hlr : Tendsto (fun n => lam n / norming (stepIntegerMeasure μ) α n) atTop atBot)
    (hln : Tendsto (fun n => lam n / (n : ℝ)) atTop (𝓝 0))
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < 1)
    (hmatch : ∀ᶠ n in atTop,
      stepMean (movingStepLaw μ (fun n => Real.log (b n)) hθ n) = (x n : ℝ) / (n : ℝ))
    (hx : ∀ᶠ n in atTop,
      (x n : ℝ) = (n : ℝ) * mean (stepIntegerMeasure μ) + lam n)
    (hpos : ∀ n, 0 < WeightedBridge.normalizer (stepWeights μ) n (x n)) :
    ∀ ε : ℝ, 0 < ε → Tendsto
      (fun n =>
        let _ : MeasurableSpace (WeightedBridge.Bridge n (x n)) := ⊤
        (WeightedBridge.law (stepWeights μ) n (x n) (hpos n)).toMeasure.real
          {p | ε < dist (((1 - b n) / |lam n|) * squaredIncrementSum p.val)
            (criticalGaussianRawSquareLimit μ α)})
      atTop (𝓝 0) := by
  let ν := movingStepLaw μ (fun n => Real.log (b n)) hθ
  let B := boundaryScale α lam (fun n => 1 - b n)
  obtain ⟨hB, hBtop, -, -, -⟩ :=
    bd_boundary_walk_and_initial μ α L b lam x hθ hgf hα hspan hlr hln hb hmatch hx
  have hden : Tendsto (fun n => B n * (sumMeasureZ (ν n) n {(x n : ℤ)}).toReal)
      atTop (𝓝 (normalDensity 1 0)) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    filter_upwards [boundaryGaussianLLT μ α L b lam x hθ hgf hα hspan hlr hln hb hmatch hx δ hδ]
      with n hn
    simpa only [endpointLLTError, Int.cast_zero, add_zero, zero_div, Real.dist_eq] using hn 0
  obtain ⟨hf, hmean, hfourth⟩ := bdSM_moments μ α L b lam x hθ hgf hα hspan hlr hln hb hmatch hx
  have hout := bd_bridge_square_concentration μ α L b lam x hθ hgf hα hspan hlr hln hb hmatch hx
    hpos hB hBtop hden hf hmean hfourth
  intro ε hε
  simpa only [criticalGaussianRawSquareLimit, bdSquareBlockSum, squaredIncrementSum,
    Finset.mul_sum] using hout ε hε

end BGW.Probability.BridgeConvergence
