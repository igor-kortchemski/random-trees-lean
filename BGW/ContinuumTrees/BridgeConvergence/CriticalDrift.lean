/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.StableBridgeAt
public import BGW.ContinuumTrees.BridgeConvergence.LargeEndpointWeights
public import BGW.StableTrees.Attraction.Defs
public import Mathlib.Analysis.Analytic.OfScalars

import BGW.StableTrees.BrownianIdentification
import BGW.StableTrees.Attraction.Norming
import all BGW.StableTrees.KendallAdapter
import all BGW.ContinuumTrees.BridgeConvergence.CriticalDriftAuxLLT
import all BGW.ContinuumTrees.BridgeConvergence.CriticalDriftAuxPath
import all BGW.ContinuumTrees.BridgeConvergence.CriticalDriftAuxLimit

/-!
# Weighted bridges with a critical drift

Let `ν` be the normalized tilt of nonnegative weights at the boundary base `q = ρ`, where `ρ` is
the radius of convergence, with mean `m`, attracted with an arbitrary centering `n m` and
a monotone norming `r` to the spectrally positive `α`-stable law, `1 < α ≤ 2`.
The endpoint-centered weighted bridge converges to the corresponding centered stable bridge.
The module also records proportional-time local limit theorems and Gaussian specializations.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal

namespace BGW.Probability.BridgeConvergence

open BGW.Skorokhod BGW.Probability.RandomWalk
open BGW.StableTrees (stableBridgeAtLaw stableBridgeLaw stableProcessLaw stableDensityAt)
open BGW.ContinuumTrees.BrownianD (bridgeD)

/-! ### §A. The centered limit bridge -/

/-- The source's `X^{θ,λ,br}`: the `θ`-stable bridge ending at `λ` with the drift `λ t`
subtracted, so that it ends at `0`. Junk for `θ ∉ (1, 2]`: the Dirac mass at the zero path,
shifted by `-λ t`. -/
noncomputable def centeredStableBridgeLaw (θ lam : ℝ) : ProbabilityMeasure (D 1 ℝ) :=
  (stableBridgeAtLaw θ lam).map (driftPath lam)

/-- At `λ = 0` no drift is subtracted and the centered bridge is the existing stable bridge, for
every `θ`. -/
@[simp]
theorem centeredStableBridgeLaw_zero (θ : ℝ) :
    centeredStableBridgeLaw θ 0 = stableBridgeLaw θ := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [centeredStableBridgeLaw, BGW.StableTrees.stableBridgeAtLaw_zero,
    ProbabilityMeasure.toMeasure_map]
  have hzero : driftPath 0 = id := by
    funext f
    ext t
    simp [driftPath_apply]
  rw [hzero, Measure.map_id]

/-- Almost surely the centered bridge starts at `0`, ends at `0`, and has terminal left limit
    `0`. -/
theorem ae_endpoints_centeredStableBridgeLaw {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) (lam : ℝ) :
    ∀ᵐ f : D 1 ℝ ∂(centeredStableBridgeLaw θ lam : Measure (D 1 ℝ)),
      f ⟨0, le_rfl, zero_le_one⟩ = 0 ∧ f ⟨1, zero_le_one, le_rfl⟩ = 0 ∧
        Function.leftLim f ⟨1, zero_le_one, le_rfl⟩ = 0 := by
  let e : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  let z : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  have hm : MeasurableSet {f : D 1 ℝ | f z = 0 ∧ f e = 0 ∧
      Function.leftLim f e = 0} := by
    exact ((measurable_eval z) (measurableSet_singleton 0)).inter
      (((measurable_eval e) (measurableSet_singleton 0)).inter
        ((measurable_leftLim_eval e) (measurableSet_singleton 0)))
  change ∀ᵐ f ∂((stableBridgeAtLaw θ lam : Measure (D 1 ℝ)).map (driftPath lam)), _
  rw [ae_map_iff (measurable_driftPath lam).aemeasurable hm]
  filter_upwards [BGW.StableTrees.stableBridgeAtLaw_endpoints hθ lam] with f hf
  have hlim : Tendsto (fun t : Set.Icc (0 : ℝ) 1 => driftPath lam f t)
      (𝓝[<] e) (𝓝 0) := by
    have hleft := (BGW.Skorokhod.isCadlag f).tendsto_nhdsLT_leftLim e
    rw [hf.2.2] at hleft
    have hlin : Tendsto (fun t : Set.Icc (0 : ℝ) 1 => lam * (t : ℝ))
        (𝓝[<] e) (𝓝 (lam * (1 : ℝ))) := by
      exact (continuous_const.mul continuous_subtype_val).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    convert hleft.sub hlin using 1 <;> simp [driftPath_apply]
  refine ⟨?_, ?_, ?_⟩
  · simp [driftPath_apply, hf.1, z]
  · simp [driftPath_apply, hf.2.1, e]
  · let _ : (𝓝[<] e).NeBot := nhdsLT_neBot_of_exists_lt
      ⟨⟨0, le_rfl, zero_le_one⟩, by exact zero_lt_one⟩
    exact leftLim_eq_of_tendsto hlim

/-- **Terminal window.** The centered bridge is uniformly small near time `1` with high
probability, in the form consumed by `tendsto_of_prefixLaw_tendsto`. -/
theorem centeredStableBridgeLaw_terminalWindow {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) (lam : ℝ)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ ∈ Ioo (0 : ℝ) 1,
      (centeredStableBridgeLaw θ lam : Measure (D 1 ℝ)) (windowExceed (1 - δ) ε) <
        ENNReal.ofReal η := by
  let δ : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 2)
  have hδ (m : ℕ) : δ m ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  let A : ℕ → Set (D 1 ℝ) := fun m => windowExceed (1 - δ m) ε
  have hA (m : ℕ) : MeasurableSet (A m) :=
    measurableSet_windowExceed (by linarith [(hδ m).2]) (by linarith [(hδ m).1])
  have hanti : Antitone A := by
    intro m m' hmm' x hx
    obtain ⟨t, ht, hxt⟩ := hx
    have hm : (m : ℝ) ≤ m' := by exact_mod_cast hmm'
    have hle : δ m' ≤ δ m := one_div_le_one_div_of_le (by positivity) (by linarith)
    exact ⟨t, by linarith, hxt⟩
  have hnull : (centeredStableBridgeLaw θ lam : Measure (D 1 ℝ)) (⋂ m, A m) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [ae_endpoints_centeredStableBridgeLaw hθ lam] with x hx hmem
    have hc : ContinuousAt x ⟨1, zero_le_one, le_rfl⟩ :=
      (continuousAt_iff_leftLim_eq x _).2 (by rw [hx.2.2, hx.2.1])
    rw [Metric.continuousAt_iff] at hc
    obtain ⟨r, hr, hball⟩ := hc ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr
    obtain ⟨t, ht, hxt⟩ := mem_iInter.mp hmem m
    have hδr : δ m < r := by
      have hle : δ m ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    have hdist : dist t ⟨1, zero_le_one, le_rfl⟩ < r := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith [t.2.2]
    have hlt := hball hdist
    rw [Real.dist_eq, hx.2.1, sub_zero] at hlt
    linarith
  have hlim := tendsto_measure_iInter_atTop (fun m => (hA m).nullMeasurableSet) hanti
    ⟨0, measure_ne_top (centeredStableBridgeLaw θ lam : Measure (D 1 ℝ)) _⟩
  rw [hnull] at hlim
  obtain ⟨m, hm⟩ := (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη))).exists
  exact ⟨δ m, hδ m, hm⟩

/-- The prefix density `p_{1-a}(λ(1-a) - x_a) / p_1(λ)` of the centered bridge with respect to
the drifted stable process `X_t - λ t` on `[0, a]`
(eq. (lawbridgestable) of [KortchemskiMarzouk2021]). Defined for all
parameters; meaningful for `1 < θ ≤ 2` and `0 < a < 1`. For valid `θ`, the ratio is one on the
zero prefix at `a = 0`, and the residual-time-zero numerator makes the formula zero at `a = 1`.
At `a > 1`, and for invalid `θ`, it has no asserted probabilistic meaning. -/
noncomputable def stablePrefixDensityAt (θ lam : ℝ) (a : ℝ≥0) (x : D (a : ℝ) ℝ) : ℝ :=
  stableDensityAt θ (1 - (a : ℝ)) (lam * (1 - (a : ℝ)) - endValue a x) /
    BGW.StableTrees.Scalar.stableDensity θ lam

/-- The centered prefix density is measurable. -/
theorem measurable_stablePrefixDensityAt {θ : ℝ} (lam : ℝ) (a : ℝ≥0) :
    Measurable (stablePrefixDensityAt θ lam a) := by
  unfold stablePrefixDensityAt endValue
  apply Measurable.div
  · have hpair : Measurable (fun x : D (a : ℝ) ℝ =>
        (1 - (a : ℝ), lam * (1 - (a : ℝ)) - x ⟨(a : ℝ), a.coe_nonneg, le_rfl⟩)) :=
      measurable_const.prodMk
        ((measurable_const.mul measurable_const).sub (measurable_eval _))
    simpa only [Function.comp_def] using
      (BGW.StableTrees.measurable_stableDensityAt_aux θ).comp hpair
  · exact measurable_const

/-- **Prefix identity** ([KortchemskiMarzouk2021], eq. (lawbridgestable)). On every strict
prefix `[0, a]` the centered
bridge is the drifted stable process `X_t - λ t` weighted by `stablePrefixDensityAt θ λ a`. -/
theorem prefixLaw_centeredStableBridgeLaw_eq_withDensity {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    (lam : ℝ) {a : ℝ≥0} (ha : a ∈ Ioo (0 : ℝ≥0) 1) :
    ((prefixLaw (centeredStableBridgeLaw θ lam) a ha.2.le :
        ProbabilityMeasure (D (a : ℝ) ℝ)) : Measure (D (a : ℝ) ℝ)) =
      ((prefixLaw ((stableProcessLaw θ 1).map (driftPath lam)) a ha.2.le :
        ProbabilityMeasure (D (a : ℝ) ℝ)) : Measure (D (a : ℝ) ℝ)).withDensity
        (fun x => ENNReal.ofReal (stablePrefixDensityAt θ lam a x)) := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha.1
  have ha1 : (a : ℝ) < 1 := by exact_mod_cast ha.2
  let hle : (a : ℝ) ≤ 1 := ha1.le
  have hcomp :
      (restrict hle : D 1 ℝ → D (a : ℝ) ℝ) ∘ (driftPath lam : D 1 ℝ → D 1 ℝ) =
      (driftPathOn lam : D (a : ℝ) ℝ → D (a : ℝ) ℝ) ∘
        (restrict hle : D 1 ℝ → D (a : ℝ) ℝ) := by
    funext f
    ext t
    rfl
  have hproc : (stableProcessLaw θ 1 : Measure (D 1 ℝ)).map (restrict hle) =
      (stableProcessLaw θ (a : ℝ) : Measure (D (a : ℝ) ℝ)) := by
    simpa only [ProbabilityMeasure.toMeasure_map] using congrArg ProbabilityMeasure.toMeasure
      (BGW.StableTrees.map_restrict_stableProcessLaw hθ ha0 hle)
  change ((stableBridgeAtLaw θ lam : Measure (D 1 ℝ)).map (driftPath lam)).map
      (restrict hle) =
    (((stableProcessLaw θ 1 : Measure (D 1 ℝ)).map (driftPath lam)).map
      (restrict hle)).withDensity
      (fun x => ENNReal.ofReal (stablePrefixDensityAt θ lam a x))
  rw [Measure.map_map (BGW.Skorokhod.measurable_restrict hle) (measurable_driftPath lam),
    Measure.map_map (BGW.Skorokhod.measurable_restrict hle) (measurable_driftPath lam),
    hcomp, ← Measure.map_map (measurable_driftPathOn a.coe_nonneg lam)
      (BGW.Skorokhod.measurable_restrict hle),
    BGW.StableTrees.map_restrict_stableBridgeAtLaw hθ lam ha0 ha1,
    ← Measure.map_map (measurable_driftPathOn a.coe_nonneg lam)
      (BGW.Skorokhod.measurable_restrict hle),
    hproc]
  rw [BGW.StableTrees.bridgePrefixLawAt]
  rw [withDensity_map_eq_private (stableProcessLaw θ (a : ℝ) : Measure (D (a : ℝ) ℝ))
    (measurable_driftPathOn a.coe_nonneg lam)
    (fun x => ENNReal.ofReal (stablePrefixDensityAt θ lam a x))
    ((measurable_stablePrefixDensityAt lam a).ennreal_ofReal)]
  apply congrArg (Measure.map (driftPathOn lam))
  apply withDensity_congr_ae
  filter_upwards [] with f
  congr 1
  unfold BGW.StableTrees.bridgePrefixWeightAt stablePrefixDensityAt endValue
  rw [driftPathOn_apply]
  congr 2
  ring

private theorem gaussianPDFReal_sqrt_two (v : ℝ) (hv : 0 ≤ v) (x : ℝ) :
    gaussianPDFReal 0 (BGW.ContinuumTrees.BrownianD.variance (NNReal.sqrt 2) v) x =
      normalDensity (Real.sqrt 2 ^ 2 * v) x := by
  have hvar : (BGW.ContinuumTrees.BrownianD.variance (NNReal.sqrt 2) v : ℝ) =
      Real.sqrt 2 ^ 2 * v := by
    simp [BGW.ContinuumTrees.BrownianD.variance, Real.coe_toNNReal _ hv,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [gaussianPDFReal_def, normalDensity, div_eq_mul_inv]
  change (Real.sqrt (2 * Real.pi *
      ↑(BGW.ContinuumTrees.BrownianD.variance (NNReal.sqrt 2) v)))⁻¹ *
    Real.exp (-(x - 0) ^ 2 / (2 *
      ↑(BGW.ContinuumTrees.BrownianD.variance (NNReal.sqrt 2) v))) = _
  rw [hvar, sub_zero, mul_comm]

/-- At `θ = 2` the centered prefix density is the Gaussian prefix density with `σ = √2`. -/
theorem stablePrefixDensityAt_two (lam : ℝ) {a : ℝ≥0} (ha : a < 1) :
    stablePrefixDensityAt 2 lam a = gaussianPrefixDensity (Real.sqrt 2) lam a := by
  funext x
  have ht : 0 < 1 - (a : ℝ) := sub_pos.mpr ha
  simp only [stablePrefixDensityAt, gaussianPrefixDensity]
  rw [BGW.StableTrees.BrownianIdentification.stableDensityAt_two ht,
    BGW.StableTrees.BrownianIdentification.stableDensity_two]
  rw [gaussianPDFReal_sqrt_two _ ht.le]
  have hden := gaussianPDFReal_sqrt_two 1 zero_le_one lam
  have hv : BGW.ContinuumTrees.BrownianD.variance (NNReal.sqrt 2) (1 : ℝ) = 2 := by
    apply NNReal.coe_injective
    simp [BGW.ContinuumTrees.BrownianD.variance]
  simp only [hv, mul_one] at hden
  rw [hden]

/-- **Gaussian identification** ([KortchemskiMarzouk2021], after eq. (lawbridgestable)). For
every `λ`, the centered
`2`-stable bridge is `√2` times the standard Brownian bridge. -/
theorem centeredStableBridgeLaw_two (lam : ℝ) :
    centeredStableBridgeLaw 2 lam = bridgeD (NNReal.sqrt 2) := by
  rw [← BGW.StableTrees.BrownianIdentification.stableBridgeLaw_two]
  apply BGW.StableTrees.stableBridgeLaw_unique_of_endpoints (by norm_num)
  · intro a ha ha1
    let aa : ℝ≥0 := ⟨a, ha.le⟩
    have haa : aa ∈ Ioo (0 : ℝ≥0) 1 := by
      constructor
      · change 0 < a
        exact ha
      · change a < 1
        exact ha1
    have hp := prefixLaw_centeredStableBridgeLaw_eq_withDensity
      (θ := 2) (a := aa) (by norm_num) lam haa
    rw [stablePrefixDensityAt_two lam haa.2,
      BGW.StableTrees.stableProcessLaw_two zero_lt_one,
      ← prefixLaw_bridgeD_sqrt_two_eq_withDensity_drift lam haa] at hp
    have h_centered :
        (centeredStableBridgeLaw 2 lam : Measure (D 1 ℝ)).map (restrict ha1.le) =
          (bridgeD (NNReal.sqrt 2) : Measure (D 1 ℝ)).map (restrict ha1.le) := by
      change ((prefixLaw (centeredStableBridgeLaw 2 lam) aa haa.2.le :
        ProbabilityMeasure (D (aa : ℝ) ℝ)) : Measure (D (aa : ℝ) ℝ)) =
        ((prefixLaw (bridgeD (NNReal.sqrt 2)) aa haa.2.le :
        ProbabilityMeasure (D (aa : ℝ) ℝ)) : Measure (D (aa : ℝ) ℝ))
      exact hp
    rw [h_centered, BGW.ContinuumTrees.BrownianD.map_restrict_bridgeD_eq_withDensity
      (by positivity : NNReal.sqrt 2 ≠ 0) ha.le ha1,
      ← BGW.StableTrees.coe_stableProcessLaw_two ha]
    rw [BGW.StableTrees.bridgePrefixLaw]
    apply withDensity_congr_ae
    filter_upwards [] with f
    exact congrArg ENNReal.ofReal
      (BGW.StableTrees.BrownianIdentification.bridgePrefixWeight_two ha.le ha1 f).symm
  · filter_upwards [ae_endpoints_centeredStableBridgeLaw (by norm_num) lam] with f hf
    exact hf.2


/-! ### §B. Local limit theorem along an attracted tilt -/

/-- **Local limit theorem at proportional times** (a sequential proportional-time consequence of
the uniform estimate assumed by [KortchemskiMarzouk2021], Proposition 3.5). The proposition takes
a supremum-error estimate. For an integrable, span-one natural step law
attracted with arbitrary mean and monotone norming `r`, if `k n / n → c` with `c > 0` and
`(z n - k n m)/r n → w`, then `r n P(S_{k n} = z n) → p_c(w)`. Definitionally,
`(sumMeasureZ ν k {z}).toReal = intWalkProb (stepIntegerMeasure ν) k z` (`rfl`), so `llt_abstract`
applies directly. -/
theorem tendsto_mul_sumMeasureZ_of_isStableAttracted {ν : PMF ℕ} {α : ℝ} {r : ℕ → ℝ}
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure ν))
    (hspan : HasSpan (stepIntegerMeasure ν) 1) (hmono : Monotone r)
    (hatt : BGW.StableTrees.Attraction.IsStableAttracted (stepIntegerMeasure ν) α (stepMean ν) r)
    {k : ℕ → ℕ} {z : ℕ → ℤ} {c w : ℝ} (hc : 0 < c)
    (hk : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 c))
    (hz : Tendsto (fun n => ((z n : ℝ) - k n * stepMean ν) / r n) atTop (𝓝 w)) :
    Tendsto (fun n => r n * (sumMeasureZ ν (k n) {z n}).toReal) atTop
      (𝓝 (stableDensityAt α c w)) := by
  exact llt_proportional hint hspan hmono hatt hc hk hz

/-- **Uniform local bound at proportional times.** Under the same hypotheses, for `c > 0`,
`r n P(S_k = z)` is eventually bounded uniformly over `k ≥ c n` and `z ∈ ℤ`. Definitionally,
`(sumMeasureZ ν k {z}).toReal = intWalkProb (stepIntegerMeasure ν) k z` (`rfl`), so `llt_abstract`
applies directly. -/
theorem exists_mul_sumMeasureZ_le_of_isStableAttracted {ν : PMF ℕ} {α : ℝ} {r : ℕ → ℝ}
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure ν))
    (hspan : HasSpan (stepIntegerMeasure ν) 1) (hmono : Monotone r)
    (hatt : BGW.StableTrees.Attraction.IsStableAttracted (stepIntegerMeasure ν) α (stepMean ν) r)
    {c : ℝ} (hc : 0 < c) :
    ∃ M : ℝ, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, c * (n : ℝ) ≤ k → ∀ z : ℤ,
      r n * (sumMeasureZ ν k {z}).toReal ≤ M := by
  exact proportional_uniform_bound hint hspan hmono hatt hc

/-! ### §C. The weighted path limit -/

private theorem criticalDriftWeightedBridge_tendsto_pos (w : ℕ → ℝ≥0) (q : ℝ≥0)
    (hq : 0 < q) (hq0 : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ 0)
    (hqtop : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ ∞)
    {α lam : ℝ} {r : ℕ → ℝ}
    (hint : Integrable (fun z : ℤ => (z : ℝ))
      (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop)))
    (hspan : HasSpan (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop)) 1)
    (hmono : Monotone r)
    (hatt : BGW.StableTrees.Attraction.IsStableAttracted
      (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop)) α
      (stepMean (normalizedTiltAt w q hq0 hqtop)) r)
    (x : ℕ → ℕ)
    (hx : Tendsto (fun n => ((x n : ℝ) - n * stepMean (normalizedTiltAt w q hq0 hqtop)) / r n)
      atTop (𝓝 lam))
    (hpos : ∀ n, 0 < WeightedBridge.normalizer w n (x n)) :
    Tendsto (fun n => weightedMovingBridgeLaw w x r n (hpos n)) atTop
      (𝓝 (centeredStableBridgeLaw α lam)) := by
  let ν := normalizedTiltAt w q hq0 hqtop
  have hpos' : ∀ n, 0 < WeightedBridge.normalizer (stepWeights ν) n (x n) := by
    intro n
    exact (normalizer_stepWeights_normalizedTiltStepLaw_pos_iff
      w zero_lt_one hq hq0 hqtop n (x n)).2 (hpos n)
  have hlim := movingBridge_tendsto_attracted hint hspan hmono hatt x hx hpos'
    ((stableProcessLaw α 1).map (driftPath lam)) (centeredStableBridgeLaw α lam)
    (fun a => stablePrefixDensityAt α lam a)
    (movingWalkLaw_tendsto_attracted hatt hx)
    (fun a ha => driftStable_ae_continuousAt hatt.alpha_mem a ha.2.le)
    (fun a ha => prefixLaw_centeredStableBridgeLaw_eq_withDensity hatt.alpha_mem lam ha)
    (fun hε hη => centeredStableBridgeLaw_terminalWindow hatt.alpha_mem lam hε hη)
    (measurable_stablePrefixDensityAt (θ := α) lam)
    (fun a ha _ _ hxy => by
      simpa only [stablePrefixDensityAt] using
        movingPrefixDensity_tendsto_stable hint hspan hmono hatt hx ha hxy)
  refine hlim.congr' ?_
  filter_upwards [] with n
  exact movingBridgeLaw_normalizedTiltAt w q hq hq0 hqtop x r n (hpos n)

/-- **Critical-drift weighted bridge** ([KortchemskiMarzouk2021], Theorem 3.3(i), path statement,
conditional on the generating-function and norming adapters). Let `ν` be the normalized tilt of `w`
at `q`, integrable, of span one, attracted with mean `stepMean ν` and monotone norming `r` to the
`α`-stable law. If `(x n - n m)/r n → λ` and every row is admissible, then
`(S_⌊nt⌋ - x_n t)/r_n` under the original weighted bridge converges to the `α`-stable bridge
ending
at `λ` before drift subtraction and at zero after it. The base is restricted
to the boundary by `_hqRadius`; the implementation keeps the positive-tilt argument private. The
all-row premise `hpos` includes `n = 0` and forces `x 0 = 0`; this is the empty-bridge convention.
Although `hspan` already implies `q ≠ 0` (the zero-base tilt is a point mass), `hq` is retained
for
the tilt-transport theorem. -/
@[nolint unusedArguments]
theorem criticalDriftWeightedBridge_tendsto (w : ℕ → ℝ≥0) (q : ℝ≥0) (hq : 0 < q)
    (hq0 : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ 0)
    (hqtop : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ ∞)
    (_hqRadius : (q : ℝ≥0∞) =
      (FormalMultilinearSeries.ofScalars ℂ (fun k => (w k : ℂ))).radius)
    {α lam : ℝ} {r : ℕ → ℝ}
    (hint : Integrable (fun z : ℤ => (z : ℝ))
      (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop)))
    (hspan : HasSpan (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop)) 1)
    (hmono : Monotone r)
    (hatt : BGW.StableTrees.Attraction.IsStableAttracted
      (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop)) α
      (stepMean (normalizedTiltAt w q hq0 hqtop)) r)
    (x : ℕ → ℕ)
    (hx : Tendsto (fun n => ((x n : ℝ) - n * stepMean (normalizedTiltAt w q hq0 hqtop)) / r n)
      atTop (𝓝 lam))
    (hpos : ∀ n, 0 < WeightedBridge.normalizer w n (x n)) :
    Tendsto (fun n => weightedMovingBridgeLaw w x r n (hpos n)) atTop
      (𝓝 (centeredStableBridgeLaw α lam)) := by
  exact criticalDriftWeightedBridge_tendsto_pos w q hq hq0 hqtop hint hspan hmono hatt x hx hpos


/-- **Finite-variance specialization** (`G''(ρ) < ∞`) at the boundary base `q = ρ`. With the
canonical norming `r_n = σ √(n/2)`, attraction follows from
`CanonicalAttraction.isStableAttracted_of_finiteVariance` and monotonicity from
`(Norming.locallimit_ii …).1`; the limit is the centered `2`-stable bridge, i.e.
`bridgeD (√2)` by
`centeredStableBridgeLaw_two`. -/
@[nolint unusedArguments]
theorem criticalDriftWeightedBridge_tendsto_of_integrable_sq (w : ℕ → ℝ≥0) (q : ℝ≥0)
    (hq : 0 < q) (hq0 : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ 0)
    (hqtop : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ ∞)
    (_hqRadius : (q : ℝ≥0∞) =
      (FormalMultilinearSeries.ofScalars ℂ (fun k => (w k : ℂ))).radius) {lam : ℝ}
    (hsq : Integrable (fun z : ℤ => (z : ℝ) ^ 2)
      (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop)))
    (hspan : HasSpan (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop)) 1)
    (x : ℕ → ℕ)
    (hx : Tendsto (fun n => ((x n : ℝ) - n * stepMean (normalizedTiltAt w q hq0 hqtop)) /
        BGW.StableTrees.Attraction.norming
          (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop)) 2 n)
      atTop (𝓝 lam))
    (hpos : ∀ n, 0 < WeightedBridge.normalizer w n (x n)) :
    Tendsto (fun n => weightedMovingBridgeLaw w x
        (BGW.StableTrees.Attraction.norming
          (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop)) 2) n (hpos n)) atTop
      (𝓝 (centeredStableBridgeLaw 2 lam)) := by
  let ν := normalizedTiltAt w q hq0 hqtop
  let _ : IsProbabilityMeasure (stepIntegerMeasure ν) := by
    unfold stepIntegerMeasure
    infer_instance
  let ρ := stepIntegerMeasure ν
  have hint : Integrable (fun z : ℤ => (z : ℝ)) ρ :=
    integrable_of_integrable_sq_probability hsq
  have hm : stepMean ν = RandomWalk.mean ρ := stepMean_eq_mean_of_integrable hint
  have hvar : 0 < RandomWalk.variance ρ := variance_pos_of_span_one hsq hspan
  have hatt' := BGW.StableTrees.Attraction.CanonicalAttraction.isStableAttracted_of_finiteVariance
    hint hsq hvar
  have hatt : BGW.StableTrees.Attraction.IsStableAttracted ρ 2 (stepMean ν)
      (BGW.StableTrees.Attraction.norming ρ 2) := by
    rw [hm]
    exact hatt'
  have hmono : Monotone (BGW.StableTrees.Attraction.norming ρ 2) :=
    (BGW.StableTrees.Attraction.Norming.locallimit_ii ρ (stepIntegerMeasure_neg_one ν) hint
      ⟨BGW.StableTrees.Attraction.norming ρ 2, hatt'⟩).1
  exact criticalDriftWeightedBridge_tendsto w q hq hq0 hqtop _hqRadius hint hspan hmono hatt
    x hx hpos


/-- **Infinite-variance Gaussian specialization** at the boundary base `q = ρ`; these hypotheses
already entail that equality, made explicit for interface uniformity. If the truncated second
moment of the tilt is slowly varying and unbounded, then with the canonical norming
`r_n = √(n K(z_n)/2)`, attraction follows from
`CanonicalAttraction.isStableAttracted_of_slowlyVarying_moment` and monotonicity from
`(Norming.locallimit_ii …).1`; the limit is the centered `2`-stable bridge. -/
@[nolint unusedArguments]
theorem criticalDriftWeightedBridge_tendsto_of_slowlyVarying (w : ℕ → ℝ≥0) (q : ℝ≥0)
    (hq : 0 < q) (hq0 : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ 0)
    (hqtop : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ ∞)
    (_hqRadius : (q : ℝ≥0∞) =
      (FormalMultilinearSeries.ofScalars ℂ (fun k => (w k : ℂ))).radius) {lam : ℝ}
    (hint : Integrable (fun z : ℤ => (z : ℝ))
      (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop)))
    (hK : BGW.Analysis.RegularVariation.SlowlyVarying
      (BGW.StableTrees.Attraction.truncSecondMoment
        (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop))))
    (hKinf : Tendsto (BGW.StableTrees.Attraction.truncSecondMoment
      (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop))) atTop atTop)
    (hspan : HasSpan (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop)) 1)
    (x : ℕ → ℕ)
    (hx : Tendsto (fun n => ((x n : ℝ) - n * stepMean (normalizedTiltAt w q hq0 hqtop)) /
        BGW.StableTrees.Attraction.norming
          (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop)) 2 n)
      atTop (𝓝 lam))
    (hpos : ∀ n, 0 < WeightedBridge.normalizer w n (x n)) :
    Tendsto (fun n => weightedMovingBridgeLaw w x
        (BGW.StableTrees.Attraction.norming
          (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop)) 2) n (hpos n)) atTop
      (𝓝 (centeredStableBridgeLaw 2 lam)) := by
  let ν := normalizedTiltAt w q hq0 hqtop
  let _ : IsProbabilityMeasure (stepIntegerMeasure ν) := by
    unfold stepIntegerMeasure
    infer_instance
  let ρ := stepIntegerMeasure ν
  have hm : stepMean ν = RandomWalk.mean ρ := stepMean_eq_mean_of_integrable hint
  have hatt' :=
    BGW.StableTrees.Attraction.CanonicalAttraction.isStableAttracted_of_slowlyVarying_moment
      (stepIntegerMeasure_neg_one ν) hint hK hKinf
  have hatt : BGW.StableTrees.Attraction.IsStableAttracted ρ 2 (stepMean ν)
      (BGW.StableTrees.Attraction.norming ρ 2) := by
    rw [hm]
    exact hatt'
  have hmono : Monotone (BGW.StableTrees.Attraction.norming ρ 2) :=
    (BGW.StableTrees.Attraction.Norming.locallimit_ii ρ (stepIntegerMeasure_neg_one ν) hint
      ⟨BGW.StableTrees.Attraction.norming ρ 2, hatt'⟩).1
  exact criticalDriftWeightedBridge_tendsto w q hq hq0 hqtop _hqRadius hint hspan hmono hatt
    x hx hpos


end BGW.Probability.BridgeConvergence
