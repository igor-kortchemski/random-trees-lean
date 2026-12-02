/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.BridgeConvergence.LargeEndpointLLT
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Narrow checks for the large-endpoint local limit theorem

The shifted geometric law with masses `2⁻ᵏ` at `k ≥ 1` has PGF `z / (2 - z)`, actual radius two
and an algebraic singularity with `c = 2` and `α = 1`. With `x n = n²` and `b n = 2(1 - 1/n)`
eventually, the tilted mean is `n`, the tilted variance is `n(n - 1)`, `δ n = 1/n` and
`B n² = n³`. Both local limit theorems are applied at the offsets zero and `⌊B n⌋`, giving the
standard Gaussian density at zero and one, and the tilted theorem is applied at the impossible
endpoint `-x n - 1`.

The row `(1 - w/ρ)^(-1/2)` (`c = √ρ`, `α = 1/2`) checks orders one and two in real and sector
forms, with positive coefficients `√ρ/2`, `3√ρ/4`; for `(1 - z)^(-α)` the Pochhammer coefficient
is `α(α + 1)⋯(α + p - 1)`. The negative-binomial law with masses `(k - 1)2⁻ᵏ` at `k ≥ 2`
(`c = 4`, `α = 2`, `b n = 2(1 - 2/n)`) has mean `n`, `δ n = 2/n`, variance `n²(1 - 2/n)/2`,
`B n² = n³/2` and moment ratios `3`, `12/√2`; both theorems apply at zero and `⌊B n⌋`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Asymptotics Topology ENNReal NNReal BigOperators

namespace BGW.Probability.BridgeConvergence

open BGW.Analysis.Complex BGW.Probability.RandomWalk

private noncomputable def geomMass (k : ℕ) : ℝ≥0∞ := if k = 0 then 0 else 2⁻¹ ^ k

private theorem geomMass_hasSum : HasSum geomMass 1 := by
  have h0 : geomMass 0 = 0 := by simp [geomMass]
  have hs : ∀ k : ℕ, geomMass (k + 1) = 2⁻¹ ^ (k + 1) := fun k => by simp [geomMass]
  rw [ENNReal.summable.hasSum_iff, tsum_eq_zero_add' ENNReal.summable, h0, zero_add,
    tsum_congr hs, ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

/-- The shifted geometric law with mass `2⁻ᵏ` at every `k ≥ 1`. -/
private noncomputable def geomPMF : PMF ℕ := ⟨geomMass, geomMass_hasSum⟩

private theorem geomPMF_toReal (k : ℕ) :
    (geomPMF k).toReal = if k = 0 then 0 else (1 / 2 : ℝ) ^ k := by
  change (geomMass k).toReal = _
  unfold geomMass
  split_ifs <;> simp [ENNReal.toReal_pow, ENNReal.toReal_inv]

/-- Adjacent positive atoms at one and two. -/
example : geomPMF 1 ≠ 0 ∧ geomPMF 2 ≠ 0 := by
  change geomMass 1 ≠ 0 ∧ geomMass 2 ≠ 0
  simp [geomMass]

private noncomputable def geomG (w : ℂ) : ℂ := w / (2 - w)

private theorem two_sub_ne_zero {w : ℂ} (hw : ‖w‖ < 2) : (2 : ℂ) - w ≠ 0 := by
  intro h
  have hw2 : w = 2 := by linear_combination -h
  rw [hw2] at hw
  norm_num at hw

private theorem hasSum_geomPGF {w : ℂ} (hw : ‖w‖ < 2) :
    HasSum (fun j : ℕ => ((geomPMF j).toReal : ℂ) * w ^ j) (geomG w) := by
  have hr : ‖w / 2‖ < 1 := by
    rw [norm_div, Complex.norm_two]
    linarith
  have h := (hasSum_geometric_of_norm_lt_one hr).sub (hasSum_ite_eq (0 : ℕ) (1 : ℂ))
  have hne := two_sub_ne_zero hw
  have heq : (1 - w / 2)⁻¹ - 1 = geomG w := by
    unfold geomG
    have h2 : (1 : ℂ) - w / 2 = (2 - w) / 2 := by ring
    rw [h2, inv_div]
    field_simp
    ring
  rw [heq] at h
  convert h using 1
  funext j
  rw [geomPMF_toReal]
  split_ifs with hj
  · subst hj
    simp
  · push_cast
    rw [sub_zero, ← mul_pow]
    congr 1
    ring

private theorem geomPGF {w : ℂ} (hw : ‖w‖ < 2) : geomG w = complexStepPGF geomPMF w :=
  (hasSum_geomPGF hw).tsum_eq.symm

private theorem deltaAnalytic_geom : DeltaAnalyticAtRadius geomG 2 := by
  refine ⟨by norm_num, 3, Real.pi / 4, by norm_num, by positivity,
    by linarith [Real.pi_pos], ?_⟩
  intro w hw
  have hne : (2 : ℂ) - w ≠ 0 := by
    intro h
    apply hw.2.1
    push_cast
    linear_combination -h
  exact analyticAt_id.div (analyticAt_const.sub analyticAt_id) hne

private theorem algebraicSingularity_geom : AlgebraicSingularityAtRadius geomG 2 2 1 := by
  have hv : (fun z : ℂ => ((2 : ℝ) : ℂ) * z ^ (-((1 : ℝ) : ℂ))) = fun z => 2 * z⁻¹ := by
    funext z
    push_cast
    rw [Complex.cpow_neg_one]
  unfold AlgebraicSingularityAtRadius Asymptotics.IsEquivalent
  rw [hv]
  have hne : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.re}] (0 : ℂ), z ≠ 0 :=
    eventually_nhdsWithin_of_forall fun z hz h => by
      rw [h] at hz
      simp at hz
  have hnorm : Tendsto (fun z : ℂ => ‖z‖) (𝓝[{z : ℂ | 0 < z.re}] (0 : ℂ)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h := (continuous_norm (E := ℂ)).tendsto (0 : ℂ)
      simpa using h.mono_left nhdsWithin_le_nhds
    · filter_upwards [hne] with z hz
      exact norm_pos_iff.mpr hz
  have htop : Tendsto (norm ∘ fun z : ℂ => 2 * z⁻¹) (𝓝[{z : ℂ | 0 < z.re}] (0 : ℂ)) atTop := by
    have h := (tendsto_inv_nhdsGT_zero.comp hnorm).const_mul_atTop (by norm_num : (0 : ℝ) < 2)
    apply h.congr
    intro z
    simp [norm_inv]
  apply ((Asymptotics.isLittleO_const_left (c := (-1 : ℂ))).mpr (Or.inr htop)).congr' _
    EventuallyEq.rfl
  filter_upwards [hne] with z hz
  simp only [Pi.sub_apply, geomG]
  push_cast
  rw [sub_sub_cancel, div_eq_mul_inv, sub_mul, mul_inv_cancel₀ hz]
  ring

/-- The tilts `b n = 2(1 - 1/n)` from row two on, with the harmless value one earlier. -/
private noncomputable def tiltB (n : ℕ) : ℝ := if n < 2 then 1 else 2 * (1 - 1 / n)

private theorem tiltB_of_two_le {n : ℕ} (hn : 2 ≤ n) : tiltB n = 2 * (1 - 1 / n) := by
  simp [tiltB, not_lt.mpr hn]

private theorem tiltB_mem (n : ℕ) : 0 < tiltB n ∧ tiltB n < 2 := by
  by_cases hn : n < 2
  · simp [tiltB, hn]
  · rw [tiltB_of_two_le (not_lt.mp hn)]
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast not_lt.mp hn
    have h1 : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn2
    have h2 : 0 < 1 / (n : ℝ) := by positivity
    constructor <;> linarith

private theorem exp_log_mul_nat {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Real.exp (Real.log b * (k : ℝ)) = b ^ k := by
  rw [mul_comm, Real.exp_nat_mul, Real.exp_log hb]

private theorem hasSum_geom_tilt {b : ℝ} (hb : 0 < b) (hb2 : b < 2) :
    HasSum (fun k : ℕ => Real.exp (Real.log b * (k : ℝ)) * (geomPMF k).toReal)
      (b / (2 - b)) := by
  have h := (hasSum_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ b / 2)
    (by linarith : b / 2 < 1)).sub (hasSum_ite_eq (0 : ℕ) (1 : ℝ))
  have heq : (1 - b / 2)⁻¹ - 1 = b / (2 - b) := by
    have hne : (2 : ℝ) - b ≠ 0 := by linarith
    field_simp
    ring
  rw [heq] at h
  convert h using 1
  funext k
  rw [exp_log_mul_nat hb, geomPMF_toReal]
  split_ifs with hk
  · subst hk
    simp
  · rw [sub_zero, ← mul_pow]
    congr 1
    ring

private theorem tiltSummable (n : ℕ) :
    Summable (fun k : ℕ => Real.exp (Real.log (tiltB n) * (k : ℝ)) * (geomPMF k).toReal) :=
  (hasSum_geom_tilt (tiltB_mem n).1 (tiltB_mem n).2).summable

private theorem tilt_rawMoment {b : ℝ} (hb : 0 < b) (hb2 : b < 2)
    (h : Summable (fun k : ℕ => Real.exp (Real.log b * (k : ℝ)) * (geomPMF k).toReal))
    {p : ℕ} (hp : p ≠ 0) :
    stepRawMoment (tiltedStepLaw geomPMF (Real.log b) h) p =
      (∑' k : ℕ, (k : ℝ) ^ p * (b / 2) ^ k) * ((2 - b) / b) := by
  have hZ : tiltMass geomPMF (Real.log b) = b / (2 - b) := (hasSum_geom_tilt hb hb2).tsum_eq
  rw [stepRawMoment, ← tsum_mul_right]
  apply tsum_congr
  intro k
  rw [tiltedStepLaw_apply_toReal, exp_log_mul_nat hb, geomPMF_toReal, hZ]
  have hne : (2 : ℝ) - b ≠ 0 := by linarith
  split_ifs with hk
  · subst hk
    simp [zero_pow hp]
  · field_simp
    simp only [one_pow, div_pow]
    field_simp

private theorem tilt_mean {b : ℝ} (hb : 0 < b) (hb2 : b < 2)
    (h : Summable (fun k : ℕ => Real.exp (Real.log b * (k : ℝ)) * (geomPMF k).toReal)) :
    stepMean (tiltedStepLaw geomPMF (Real.log b) h) = 2 / (2 - b) := by
  have hr : ‖b / 2‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  rw [← stepRawMoment_one, tilt_rawMoment hb hb2 h one_ne_zero]
  simp only [pow_one]
  rw [tsum_coe_mul_geometric_of_norm_lt_one hr]
  have hne : (2 : ℝ) - b ≠ 0 := by linarith
  field_simp

private theorem tilt_variance {b : ℝ} (hb : 0 < b) (hb2 : b < 2)
    (h : Summable (fun k : ℕ => Real.exp (Real.log b * (k : ℝ)) * (geomPMF k).toReal)) :
    stepVariance (tiltedStepLaw geomPMF (Real.log b) h) = 2 * b / (2 - b) ^ 2 := by
  have hr : ‖b / 2‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  unfold stepVariance
  rw [← stepRawMoment_two, tilt_rawMoment hb hb2 h two_ne_zero, tilt_mean hb hb2 h,
    tsum_sq_mul_geometric_of_norm_lt_one hr]
  have hne : (2 : ℝ) - b ≠ 0 := by linarith
  field_simp
  ring

private noncomputable abbrev geomRow : ℕ → PMF ℕ :=
  movingStepLaw geomPMF (fun n => Real.log (tiltB n)) tiltSummable

private theorem geomRow_mean {n : ℕ} (hn : 2 ≤ n) : stepMean (geomRow n) = n := by
  change stepMean (tiltedStepLaw geomPMF (Real.log (tiltB n)) (tiltSummable n)) = n
  rw [tilt_mean (tiltB_mem n).1 (tiltB_mem n).2, tiltB_of_two_le hn]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  field_simp
  ring

private theorem geomRow_variance {n : ℕ} (hn : 2 ≤ n) :
    stepVariance (geomRow n) = n * (n - 1) := by
  change stepVariance (tiltedStepLaw geomPMF (Real.log (tiltB n)) (tiltSummable n)) = _
  rw [tilt_variance (tiltB_mem n).1 (tiltB_mem n).2, tiltB_of_two_le hn]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- Exact mean `n`, relative distance `1/n`, variance `n(n - 1)` and `nσ² = n²(n - 1)`. -/
example {n : ℕ} (hn : 2 ≤ n) :
    stepMean (geomRow n) = n ∧ largeEndpointDelta 2 tiltB n = 1 / n ∧
      stepVariance (geomRow n) = n * (n - 1) ∧
        n * Real.sqrt (stepVariance (geomRow n)) ^ 2 = n ^ 2 * (n - 1) := by
  have hv := geomRow_variance hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  refine ⟨geomRow_mean hn, ?_, hv, ?_⟩
  · rw [largeEndpointDelta, tiltB_of_two_le hn]
    ring
  · rw [Real.sq_sqrt (by rw [hv]; nlinarith), hv]
    ring

private theorem geomSpan : HasSpan (stepIntegerMeasure geomPMF) 1 := by
  refine ⟨one_pos, ⟨0, Eventually.of_forall fun z => by simp⟩, ?_⟩
  rintro d ⟨b, hb⟩
  have hatom (k : ℕ) (hk : k ≠ 0) : (d : ℤ) ∣ (k : ℤ) - b := by
    by_contra hnot
    have hnull : stepIntegerMeasure geomPMF {z : ℤ | ¬ (d : ℤ) ∣ z - b} = 0 := ae_iff.mp hb
    have hsub : ({(k : ℤ)} : Set ℤ) ⊆ {z : ℤ | ¬ (d : ℤ) ∣ z - b} := by
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      rw [hz]
      exact hnot
    have h0 := measure_mono_null hsub hnull
    rw [stepIntegerMeasure, Measure.map_apply (measurable_of_countable _)
      (measurableSet_singleton _)] at h0
    have hpre : (fun j : ℕ => (j : ℤ)) ⁻¹' {(k : ℤ)} = {k} := by
      ext j
      simp
    rw [hpre, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at h0
    revert h0
    change geomMass k ≠ 0
    simp [geomMass, hk]
  have h1 := hatom 1 one_ne_zero
  have h2 := hatom 2 two_ne_zero
  have h12 : (d : ℤ) ∣ 1 := by
    have := dvd_sub h2 h1
    simpa using this
  exact_mod_cast h12

private theorem geomMatch : ∀ᶠ n in atTop,
    stepMean (geomRow n) = ((fun n : ℕ => n ^ 2) n : ℝ) / (n : ℝ) := by
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [geomRow_mean hn]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  push_cast
  rw [eq_div_iff hn0]
  ring

private theorem geomHx :
    Tendsto (fun n => ((fun n : ℕ => n ^ 2) n : ℝ) / (n : ℝ)) atTop atTop := by
  apply tendsto_natCast_atTop_atTop.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  push_cast
  rw [eq_div_iff hn0]
  ring

/-- The large-endpoint Gaussian LLT for the shifted geometric row. -/
private theorem geomLLT :
    UniformLargeEndpointGaussianLLT geomRow 1 (fun n : ℕ => n ^ 2) :=
  largeEndpointGaussianLLT geomPMF geomG 2 2 1 tiltB (by norm_num) one_pos tiltSummable
    (fun n : ℕ => n ^ 2) deltaAnalytic_geom algebraicSingularity_geom (fun _ hw => geomPGF hw)
    geomSpan (Eventually.of_forall tiltB_mem) geomMatch geomHx

/-- The candidate radius two is the actual radius. -/
example : ∀ r : ℝ, 2 < r → ¬ Summable (fun j : ℕ => (geomPMF j).toReal * r ^ j) :=
  (complexStepPGF_radius geomPMF geomG 2 2 1 (by norm_num) one_pos deltaAnalytic_geom
    algebraicSingularity_geom (fun _ hw => geomPGF hw)).2

private theorem geomNorm_sq (n : ℕ) :
    largeEndpointNorm 1 (fun n : ℕ => n ^ 2) n ^ 2 = (n : ℝ) ^ 3 := by
  rw [largeEndpointNorm, div_pow, one_mul, Real.sq_sqrt (Nat.cast_nonneg n)]
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp
  · have hn0 : (n : ℝ) ≠ 0 := by positivity
    push_cast
    rw [div_eq_iff hn0]
    ring

/-- The Gaussian scale satisfies `B n² = n³`. -/
example (n : ℕ) : largeEndpointNorm 1 (fun n : ℕ => n ^ 2) n ^ 2 = (n : ℝ) ^ 3 :=
  geomNorm_sq n

private noncomputable abbrev geomNorm : ℕ → ℝ := largeEndpointNorm 1 (fun n : ℕ => n ^ 2)

private theorem geomNorm_atTop : Tendsto geomNorm atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hsn : Real.sqrt n ≤ n := Real.sqrt_le_self_iff.mpr (Or.inr hn1)
  rw [geomNorm, largeEndpointNorm, one_mul, le_div_iff₀ hs]
  push_cast
  nlinarith

private theorem normalDensity_one_continuous : Continuous (normalDensity 1) := by
  unfold normalDensity
  fun_prop

private theorem impossible_atom (ν : ℕ → PMF ℕ) (x : ℕ → ℕ) (n : ℕ) :
    sumMeasureZ (ν n) n {(x n : ℤ) + (-(x n : ℤ) - 1)} = 0 := by
  rw [show (x n : ℤ) + (-(x n : ℤ) - 1) = -1 by omega]
  rw [sumMeasureZ, ← BGW.Probability.RandomWalk.map_sum_pi_eq_intWalk,
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have hp (i : Fin n) :
      (Measure.map (fun j : ℕ => (j : ℤ)) (ν n).toMeasure) (Set.Iio 0) = 0 := by
    rw [Measure.map_apply (measurable_of_countable _) measurableSet_Iio]
    have he : (fun j : ℕ => (j : ℤ)) ⁻¹' Set.Iio 0 = ∅ := by
      ext j
      simp
    rw [he, measure_empty]
  have hs : (fun a : Fin n → ℤ => ∑ i, a i) ⁻¹' {(-1 : ℤ)} ⊆
      ⋃ i : Fin n, (fun a : Fin n → ℤ => a i) ⁻¹' Set.Iio 0 := by
    intro a ha
    by_contra hb
    have hnonneg (i : Fin n) : 0 ≤ a i := by
      by_contra hi
      exact hb (Set.mem_iUnion.2 ⟨i, not_le.mp hi⟩)
    have hsum : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ => hnonneg i
    have he : (∑ i, a i) = -1 := ha
    omega
  refine measure_mono_null hs (measure_iUnion_null fun i => ?_)
  exact ((measurePreserving_eval (μ := fun _ : Fin n =>
    Measure.map (fun j : ℕ => (j : ℤ)) (ν n).toMeasure) i).measure_preimage
      measurableSet_Iio.nullMeasurableSet).trans (hp i)

/-- The tilted theorem at offset zero gives the standard Gaussian density at zero. -/
example : Tendsto (fun n => geomNorm n * (sumMeasureZ (geomRow n) n {((n ^ 2 : ℕ) : ℤ)}).toReal)
    atTop (𝓝 (normalDensity 1 0)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [geomLLT ε hε] with n hn
  have h := hn 0
  simp only [endpointLLTError, Int.cast_zero, zero_div, add_zero] at h
  rwa [Real.dist_eq]

/-- The tilted theorem at offset `⌊B n⌋` gives the standard Gaussian density at one. -/
example : Tendsto (fun n => geomNorm n *
    (sumMeasureZ (geomRow n) n {((n ^ 2 : ℕ) : ℤ) + ((⌊geomNorm n⌋₊ : ℕ) : ℤ)}).toReal)
    atTop (𝓝 (normalDensity 1 1)) := by
  have hratio : Tendsto (fun n => (⌊geomNorm n⌋₊ : ℝ) / geomNorm n) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp geomNorm_atTop
  have hgauss : Tendsto (fun n => normalDensity 1 ((⌊geomNorm n⌋₊ : ℝ) / geomNorm n)) atTop
      (𝓝 (normalDensity 1 1)) :=
    (normalDensity_one_continuous.tendsto 1).comp hratio
  have herr : Tendsto (fun n => geomNorm n *
      (sumMeasureZ (geomRow n) n {((n ^ 2 : ℕ) : ℤ) + ((⌊geomNorm n⌋₊ : ℕ) : ℤ)}).toReal -
        normalDensity 1 ((⌊geomNorm n⌋₊ : ℝ) / geomNorm n)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [geomLLT ε hε] with n hn
    have h := hn ((⌊geomNorm n⌋₊ : ℕ) : ℤ)
    simp only [endpointLLTError, Int.cast_natCast] at h
    rwa [Real.dist_eq, sub_zero]
  simpa using herr.add hgauss

/-- At the impossible endpoint `-x n - 1` the atom vanishes and the all-integer tilted theorem
reduces to a vanishing Gaussian tail. -/
example : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    sumMeasureZ (geomRow n) n {((n ^ 2 : ℕ) : ℤ) + (-((n ^ 2 : ℕ) : ℤ) - 1)} = 0 ∧
      normalDensity 1 (((-((n ^ 2 : ℕ) : ℤ) - 1 : ℤ) : ℝ) / geomNorm n) < ε := by
  intro ε hε
  filter_upwards [geomLLT ε hε] with n hn
  have h0 : sumMeasureZ (geomRow n) n {((n ^ 2 : ℕ) : ℤ) + (-((n ^ 2 : ℕ) : ℤ) - 1)} = 0 :=
    impossible_atom geomRow (fun n : ℕ => n ^ 2) n
  refine ⟨h0, ?_⟩
  have h := hn (-((n ^ 2 : ℕ) : ℤ) - 1)
  simp only [endpointLLTError] at h
  rw [h0, ENNReal.toReal_zero, mul_zero, zero_sub, abs_neg] at h
  exact lt_of_le_of_lt (le_abs_self _) h

/-- Untilting at offset zero gives the standard Gaussian density at zero. -/
example : Tendsto (fun n => geomNorm n *
    (Real.exp (Real.log (tiltB n) * ((n ^ 2 : ℕ) : ℝ)) /
      tiltMass geomPMF (Real.log (tiltB n)) ^ n) *
    (sumMeasureZ geomPMF n {((n ^ 2 : ℕ) : ℤ)}).toReal) atTop (𝓝 (normalDensity 1 0)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [largeEndpointLLT geomPMF tiltB tiltSummable 1 (fun n : ℕ => n ^ 2) geomLLT
    ε hε] with n hn
  have h := hn 0 (neg_nonpos.mpr (Int.natCast_nonneg _))
  simp only [Int.cast_zero, add_zero, zero_div] at h
  rwa [Real.dist_eq]

/-- Untilting at offset `⌊B n⌋` gives the standard Gaussian density at one. -/
example : Tendsto (fun n => geomNorm n *
    (Real.exp (Real.log (tiltB n) * (((n ^ 2 : ℕ) : ℝ) + (⌊geomNorm n⌋₊ : ℝ))) /
      tiltMass geomPMF (Real.log (tiltB n)) ^ n) *
    (sumMeasureZ geomPMF n {((n ^ 2 : ℕ) : ℤ) + ((⌊geomNorm n⌋₊ : ℕ) : ℤ)}).toReal) atTop
    (𝓝 (normalDensity 1 1)) := by
  have hratio : Tendsto (fun n => (⌊geomNorm n⌋₊ : ℝ) / geomNorm n) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp geomNorm_atTop
  have hgauss : Tendsto (fun n => normalDensity 1 ((⌊geomNorm n⌋₊ : ℝ) / geomNorm n)) atTop
      (𝓝 (normalDensity 1 1)) :=
    (normalDensity_one_continuous.tendsto 1).comp hratio
  have herr : Tendsto (fun n => geomNorm n *
      (Real.exp (Real.log (tiltB n) * (((n ^ 2 : ℕ) : ℝ) + (⌊geomNorm n⌋₊ : ℝ))) /
        tiltMass geomPMF (Real.log (tiltB n)) ^ n) *
      (sumMeasureZ geomPMF n {((n ^ 2 : ℕ) : ℤ) + ((⌊geomNorm n⌋₊ : ℕ) : ℤ)}).toReal -
        normalDensity 1 ((⌊geomNorm n⌋₊ : ℝ) / geomNorm n)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [largeEndpointLLT geomPMF tiltB tiltSummable 1 (fun n : ℕ => n ^ 2)
      geomLLT ε hε] with n hn
    have h := hn ((⌊geomNorm n⌋₊ : ℕ) : ℤ)
      ((neg_nonpos.mpr (Int.natCast_nonneg _)).trans (Int.natCast_nonneg _))
    simp only [Int.cast_natCast] at h
    rwa [Real.dist_eq, sub_zero]
  simpa using herr.add hgauss

/-! ### Test item 3: the analytic row `(1 - w/ρ)^(-α)` -/

/-- The principal power `(1 - w/ρ)^(-α)`. -/
private noncomputable def powRowG (ρ α : ℝ) (w : ℂ) : ℂ := (1 - w / ρ) ^ (-(α : ℂ))

private theorem deltaAnalytic_powRow {ρ : ℝ} (hρ : 0 < ρ) (α : ℝ) :
    DeltaAnalyticAtRadius (powRowG ρ α) ρ := by
  refine ⟨hρ, 2 * ρ, Real.pi / 4, by linarith, by positivity, by linarith [Real.pi_pos], ?_⟩
  rintro w ⟨-, -, harg⟩
  have hρ0 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hslit : 1 - w / (ρ : ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_contra h
    simp only [not_or, not_lt, ne_eq, not_not] at h
    simp only [Complex.sub_re, Complex.one_re, Complex.div_ofReal_re, Complex.sub_im,
      Complex.one_im, Complex.div_ofReal_im, zero_sub, neg_eq_zero, div_eq_zero_iff,
      hρ.ne', or_false] at h
    have hre : ρ ≤ w.re := by
      have := h.1
      rw [sub_nonpos, one_le_div hρ] at this
      exact this
    have h0 : Complex.arg (w - (ρ : ℂ)) = 0 :=
      Complex.arg_eq_zero_iff.mpr ⟨by simp [hre], by simp [h.2]⟩
    rw [h0, abs_zero] at harg
    linarith [Real.pi_pos]
  exact (analyticAt_const.sub (analyticAt_id.div analyticAt_const hρ0)).cpow analyticAt_const
    hslit

/-- Positive real scaling commutes with principal powers. -/
private theorem ofReal_mul_cpow {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) (s : ℂ) :
    ((r : ℂ) * z) ^ s = (r : ℂ) ^ s * z ^ s := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hr0 hz), Complex.cpow_def_of_ne_zero hr0,
    Complex.cpow_def_of_ne_zero hz, Complex.log_ofReal_mul hr hz, ← Complex.exp_add,
    Complex.ofReal_log hr.le]
  ring_nf

private theorem algebraicSingularity_powRow {ρ : ℝ} (hρ : 0 < ρ) (α : ℝ) :
    AlgebraicSingularityAtRadius (powRowG ρ α) ρ (ρ ^ α) α := by
  have hρ0 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have heq : (fun z : ℂ => ((ρ ^ α : ℝ) : ℂ) * z ^ (-(α : ℂ))) =ᶠ[𝓝[{z : ℂ | 0 < z.re}] 0]
      fun z => powRowG ρ α ((ρ : ℂ) - z) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 : z ≠ 0 := fun h => by simp [h] at hz
    have hsub : 1 - ((ρ : ℂ) - z) / ρ = ((ρ⁻¹ : ℝ) : ℂ) * z := by
      push_cast
      field_simp
      ring
    rw [powRowG, hsub, ofReal_mul_cpow (inv_pos.mpr hρ) hz0,
      show -(α : ℂ) = ((-α : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow (by positivity),
      Real.inv_rpow hρ.le, Real.rpow_neg hρ.le, inv_inv]
  exact Asymptotics.IsEquivalent.refl.congr_left heq

/-- Ascending Pochhammer values are the rising products `α(α + 1)⋯(α + p - 1)`. -/
private theorem ascPochhammer_eval_eq_prod (α : ℝ) (p : ℕ) :
    (ascPochhammer ℝ p).eval α = ∏ i ∈ Finset.range p, (α + i) := by
  induction p with
  | zero => simp
  | succ p ih => rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]

/-- The pure power `(1 - z)^(-α)`: the `p`th derivative coefficient is `α(α + 1)⋯(α + p - 1)`. -/
example {α : ℝ} (hα : 0 < α) (p : ℕ) :
    (ascPochhammer ℝ p).eval α = ∏ i ∈ Finset.range p, (α + i) ∧
    (fun z : ℝ => iteratedDeriv p (fun w : ℂ => (1 - w) ^ (-(α : ℂ))) (1 - (z : ℂ)))
      ~[𝓝[Set.Ioi (0 : ℝ)] 0]
      (fun z : ℝ => ((∏ i ∈ Finset.range p, (α + i) : ℝ) : ℂ) *
        (z : ℂ) ^ (-(α : ℂ) - (p : ℂ))) := by
  have hG : (fun w : ℂ => (1 - w) ^ (-(α : ℂ))) = powRowG 1 α := by
    funext w
    simp [powRowG]
  refine ⟨ascPochhammer_eval_eq_prod α p, ?_⟩
  have h := algebraicSingularity_iteratedDeriv_real (powRowG 1 α) 1 (1 ^ α) α
    (deltaAnalytic_powRow one_pos α) (algebraicSingularity_powRow one_pos α) hα p
  rw [hG]
  simpa [Real.one_rpow, ascPochhammer_eval_eq_prod] using h

/-- The analytic row of item 3: `G(w) = (1 - w/ρ)^(-1/2)`. -/
private noncomputable def halfG (ρ : ℝ) (w : ℂ) : ℂ := (1 - w / ρ) ^ (-(1 / 2 : ℂ))

private theorem halfG_eq (ρ : ℝ) : halfG ρ = powRowG ρ (1 / 2) := by
  funext w
  simp [halfG, powRowG]

private theorem deltaAnalytic_half {ρ : ℝ} (hρ : 0 < ρ) : DeltaAnalyticAtRadius (halfG ρ) ρ := by
  rw [halfG_eq]
  exact deltaAnalytic_powRow hρ _

/-- The constant is `c = √ρ`. -/
private theorem algebraicSingularity_half {ρ : ℝ} (hρ : 0 < ρ) :
    AlgebraicSingularityAtRadius (halfG ρ) ρ (Real.sqrt ρ) (1 / 2) := by
  rw [halfG_eq, Real.sqrt_eq_rpow]
  exact algebraicSingularity_powRow hρ _

private theorem pochhammer_half_one : (ascPochhammer ℝ 1).eval (1 / 2 : ℝ) = 1 / 2 := by
  simp

private theorem pochhammer_half_two : (ascPochhammer ℝ 2).eval (1 / 2 : ℝ) = 3 / 4 := by
  simp [ascPochhammer_eval_eq_prod, Finset.prod_range_succ]
  norm_num

/-- A complex function equivalent to an eventually positive real function has eventually
positive real part. -/
private theorem eventually_re_pos_of_isEquivalent {l : Filter ℝ} {f : ℝ → ℂ} {g : ℝ → ℝ}
    (h : f ~[l] fun z => (g z : ℂ)) (hg : ∀ᶠ z in l, 0 < g z) : ∀ᶠ z in l, 0 < (f z).re := by
  filter_upwards [h.isLittleO.def (by norm_num : (0 : ℝ) < 1 / 2), hg] with z hz hgz
  rw [Complex.norm_real, Real.norm_of_nonneg hgz.le] at hz
  have hre := Complex.abs_re_le_norm (f z - (g z : ℂ))
  rw [Complex.sub_re, Complex.ofReal_re] at hre
  linarith [(abs_le.mp (hre.trans hz)).1]

/-- Real-radius model `κ z^(-e)` on `z > 0`, rewritten with a real power. -/
private theorem real_model_eq (κ e : ℝ) :
    (fun z : ℝ => (κ : ℂ) * (z : ℂ) ^ (-(e : ℂ))) =ᶠ[𝓝[Set.Ioi (0 : ℝ)] 0]
      fun z : ℝ => ((κ * z ^ (-e) : ℝ) : ℂ) := by
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [Complex.ofReal_mul, Complex.ofReal_cpow (le_of_lt hz), Complex.ofReal_neg]

/-- Real-radius check at order `p`: the library model, rewritten with a real power, has
coefficient `κ = √ρ (1/2)_p` and exponent `-(1/2 + p)`; for `κ > 0` the real part of the
derivative is eventually positive. -/
private theorem half_real_check {ρ : ℝ} (hρ : 0 < ρ) (p : ℕ) {κ e : ℝ}
    (hκ : Real.sqrt ρ * (ascPochhammer ℝ p).eval (1 / 2 : ℝ) = κ) (he : 1 / 2 + (p : ℝ) = e)
    (hκpos : 0 < κ) :
    (fun z : ℝ => iteratedDeriv p (halfG ρ) ((ρ : ℂ) - (z : ℂ))) ~[𝓝[Set.Ioi (0 : ℝ)] 0]
      (fun z : ℝ => ((κ * z ^ (-e) : ℝ) : ℂ)) ∧
    ∀ᶠ z : ℝ in 𝓝[Set.Ioi 0] 0, 0 < (iteratedDeriv p (halfG ρ) ((ρ : ℂ) - (z : ℂ))).re := by
  have h := algebraicSingularity_iteratedDeriv_real (halfG ρ) ρ (Real.sqrt ρ) (1 / 2)
    (deltaAnalytic_half hρ) (algebraicSingularity_half hρ) (by norm_num) p
  have hm : (fun z : ℝ => (Real.sqrt ρ : ℂ) * (((ascPochhammer ℝ p).eval (1 / 2 : ℝ) : ℝ) : ℂ) *
      (z : ℂ) ^ (-((1 / 2 : ℝ) : ℂ) - (p : ℂ))) = fun z : ℝ => (κ : ℂ) * (z : ℂ) ^ (-(e : ℂ)) := by
    funext z
    rw [← hκ, ← he]
    push_cast
    ring_nf
  rw [hm] at h
  have h' := h.congr_right (real_model_eq κ e)
  refine ⟨h', eventually_re_pos_of_isEquivalent h' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact mul_pos hκpos (Real.rpow_pos_of_pos hz _)

/-- Orders one and two on the positive radius: `G'(ρ - z) ~ (√ρ/2) z^(-3/2)` and
`G''(ρ - z) ~ (3√ρ/4) z^(-5/2)`; the coefficients and the real parts are positive. -/
example {ρ : ℝ} (hρ : 0 < ρ) : 0 < Real.sqrt ρ / 2 ∧ 0 < 3 * Real.sqrt ρ / 4 ∧
    ((fun z : ℝ => iteratedDeriv 1 (halfG ρ) ((ρ : ℂ) - (z : ℂ))) ~[𝓝[Set.Ioi (0 : ℝ)] 0]
      (fun z : ℝ => ((Real.sqrt ρ / 2 * z ^ (-(3 / 2) : ℝ) : ℝ) : ℂ)) ∧
      ∀ᶠ z : ℝ in 𝓝[Set.Ioi 0] 0, 0 < (iteratedDeriv 1 (halfG ρ) ((ρ : ℂ) - (z : ℂ))).re) ∧
    ((fun z : ℝ => iteratedDeriv 2 (halfG ρ) ((ρ : ℂ) - (z : ℂ))) ~[𝓝[Set.Ioi (0 : ℝ)] 0]
      (fun z : ℝ => ((3 * Real.sqrt ρ / 4 * z ^ (-(5 / 2) : ℝ) : ℝ) : ℂ)) ∧
      ∀ᶠ z : ℝ in 𝓝[Set.Ioi 0] 0, 0 < (iteratedDeriv 2 (halfG ρ) ((ρ : ℂ) - (z : ℂ))).re) := by
  have h1 : 0 < Real.sqrt ρ / 2 := by positivity
  have h2 : 0 < 3 * Real.sqrt ρ / 4 := by positivity
  exact ⟨h1, h2, half_real_check hρ 1 (by rw [pochhammer_half_one]; ring) (by norm_num) h1,
    half_real_check hρ 2 (by rw [pochhammer_half_two]; ring) (by norm_num) h2⟩

/-- Sector check at order `p` with coefficient `κ = √ρ (1/2)_p` and exponent `-(1/2 + p)`. -/
private theorem half_sector_check {ρ ψ : ℝ} (hρ : 0 < ρ) (hψ : ψ < Real.pi / 2) (p : ℕ)
    {κ e : ℝ} (hκ : Real.sqrt ρ * (ascPochhammer ℝ p).eval (1 / 2 : ℝ) = κ)
    (he : 1 / 2 + (p : ℝ) = e) :
    (fun z : ℂ => iteratedDeriv p (halfG ρ) ((ρ : ℂ) - z)) ~[
      𝓝[{z : ℂ | 0 < z.re ∧ |Complex.arg z| ≤ ψ}] 0] (fun z : ℂ => (κ : ℂ) * z ^ (-(e : ℂ))) := by
  convert algebraicSingularity_iteratedDeriv_sector (halfG ρ) ρ (Real.sqrt ρ) (1 / 2)
    (deltaAnalytic_half hρ) (algebraicSingularity_half hρ) (by norm_num) p ψ hψ using 2 with z
  rw [← hκ, ← he]
  push_cast
  ring_nf

/-- Orders one and two on each closed proper subsector, with the same coefficients. -/
example {ρ ψ : ℝ} (hρ : 0 < ρ) (hψ : ψ < Real.pi / 2) :
    (fun z : ℂ => iteratedDeriv 1 (halfG ρ) ((ρ : ℂ) - z)) ~[
      𝓝[{z : ℂ | 0 < z.re ∧ |Complex.arg z| ≤ ψ}] 0]
      (fun z : ℂ => ((Real.sqrt ρ / 2 : ℝ) : ℂ) * z ^ (-((3 / 2 : ℝ) : ℂ))) ∧
    (fun z : ℂ => iteratedDeriv 2 (halfG ρ) ((ρ : ℂ) - z)) ~[
      𝓝[{z : ℂ | 0 < z.re ∧ |Complex.arg z| ≤ ψ}] 0]
      (fun z : ℂ => ((3 * Real.sqrt ρ / 4 : ℝ) : ℂ) * z ^ (-((5 / 2 : ℝ) : ℂ))) :=
  ⟨half_sector_check hρ hψ 1 (by rw [pochhammer_half_one]; ring) (by norm_num),
    half_sector_check hρ hψ 2 (by rw [pochhammer_half_two]; ring) (by norm_num)⟩

/-! ### Test item 2: the shifted negative-binomial row -/

/-- `∑ (k - 1) qᵏ = q²/(1 - q)²`; truncated subtraction removes the terms `k = 0, 1`. -/
private theorem hasSum_nb_series {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ => ((k - 1 : ℕ) : 𝕜) * q ^ k) (q ^ 2 / (1 - q) ^ 2) := by
  rw [← hasSum_nat_add_iff' 1]
  convert (hasSum_coe_mul_geometric_of_norm_lt_one hq).mul_left q using 1
  · funext j
    simp only [Nat.add_sub_cancel, pow_succ]
    ring
  · simp only [Finset.sum_range_one, Nat.zero_sub, Nat.cast_zero, zero_mul, sub_zero]
    ring

private noncomputable def nbMass (k : ℕ) : ℝ := ((k - 1 : ℕ) : ℝ) * (1 / 2) ^ k

private theorem nbMass_nonneg (k : ℕ) : 0 ≤ nbMass k := by
  unfold nbMass
  positivity

private theorem nbMass_hasSum : HasSum nbMass 1 := by
  have h := hasSum_nb_series (q := (1 / 2 : ℝ)) (by norm_num)
  rwa [show (1 / 2 : ℝ) ^ 2 / (1 - 1 / 2) ^ 2 = 1 by norm_num] at h

/-- The shifted negative-binomial law with mass `(k - 1) 2⁻ᵏ` at every `k ≥ 2`. -/
private noncomputable def nbPMF : PMF ℕ := ⟨fun k => ENNReal.ofReal (nbMass k), by
  rw [ENNReal.summable.hasSum_iff, ← ENNReal.ofReal_tsum_of_nonneg nbMass_nonneg
    nbMass_hasSum.summable, nbMass_hasSum.tsum_eq, ENNReal.ofReal_one]⟩

private theorem nbPMF_toReal (k : ℕ) : (nbPMF k).toReal = nbMass k :=
  ENNReal.toReal_ofReal (nbMass_nonneg k)

private theorem nbPMF_pos {k : ℕ} (hk : 2 ≤ k) : nbPMF k ≠ 0 := by
  have h : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
  exact (ENNReal.ofReal_pos.mpr (by unfold nbMass; positivity)).ne'

/-- Adjacent positive atoms at two and three. -/
example : nbPMF 2 ≠ 0 ∧ nbPMF 3 ≠ 0 := ⟨nbPMF_pos le_rfl, nbPMF_pos (by norm_num)⟩

private noncomputable def nbG (w : ℂ) : ℂ := (w / (2 - w)) ^ 2

private theorem hasSum_nbPGF {w : ℂ} (hw : ‖w‖ < 2) :
    HasSum (fun j : ℕ => ((nbPMF j).toReal : ℂ) * w ^ j) (nbG w) := by
  have hr : ‖w / 2‖ < 1 := by
    rw [norm_div, Complex.norm_two]
    linarith
  have hne := two_sub_ne_zero hw
  convert hasSum_nb_series hr using 1
  · funext j
    rw [nbPMF_toReal, nbMass, div_pow w]
    push_cast
    simp only [one_div, inv_pow]
    ring
  · unfold nbG
    field_simp

private theorem nbPGF {w : ℂ} (hw : ‖w‖ < 2) : nbG w = complexStepPGF nbPMF w :=
  (hasSum_nbPGF hw).tsum_eq.symm

private theorem deltaAnalytic_nb : DeltaAnalyticAtRadius nbG 2 := by
  refine ⟨by norm_num, 3, Real.pi / 4, by norm_num, by positivity,
    by linarith [Real.pi_pos], ?_⟩
  intro w hw
  have hne : (2 : ℂ) - w ≠ 0 := by
    intro h
    apply hw.2.1
    push_cast
    linear_combination -h
  exact (analyticAt_id.div (analyticAt_const.sub analyticAt_id) hne).pow 2

private theorem algebraicSingularity_nb : AlgebraicSingularityAtRadius nbG 2 4 2 := by
  have hv : (fun z : ℂ => ((4 : ℝ) : ℂ) * z ^ (-((2 : ℝ) : ℂ))) = fun z => 4 * (z ^ 2)⁻¹ := by
    funext z
    rw [Complex.cpow_neg, show ((2 : ℝ) : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    norm_num
  unfold AlgebraicSingularityAtRadius
  rw [hv]
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hcont : Tendsto (fun z : ℂ => (2 - z) ^ 2 / 4) (𝓝[{z : ℂ | 0 < z.re}] 0) (𝓝 1) := by
    have h := ((by fun_prop : Continuous fun z : ℂ => (2 - z) ^ 2 / 4).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := {z : ℂ | 0 < z.re}))
    convert h using 2
    norm_num
  apply hcont.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  simp only [Pi.div_apply, nbG]
  push_cast
  rw [sub_sub_cancel]
  field_simp

/-- The tilts `b n = 2(1 - 2/n)` from row three on, with the harmless value one earlier. -/
private noncomputable def nbTiltB (n : ℕ) : ℝ := if n < 3 then 1 else 2 * (1 - 2 / n)

private theorem nbTiltB_of_three_le {n : ℕ} (hn : 3 ≤ n) : nbTiltB n = 2 * (1 - 2 / n) := by
  simp [nbTiltB, not_lt.mpr hn]

private theorem nbTiltB_mem (n : ℕ) : 0 < nbTiltB n ∧ nbTiltB n < 2 := by
  by_cases hn : n < 3
  · simp [nbTiltB, hn]
  · rw [nbTiltB_of_three_le (not_lt.mp hn)]
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast not_lt.mp hn
    have h1 : 2 / (n : ℝ) ≤ 2 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn3
    have h2 : 0 < 2 / (n : ℝ) := by positivity
    constructor <;> linarith

private theorem nb_q {b : ℝ} (hb : 0 < b) (hb2 : b < 2) : ‖b / 2‖ < 1 := by
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  linarith

private theorem nb_tilt_term {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Real.exp (Real.log b * (k : ℝ)) * (nbPMF k).toReal = ((k - 1 : ℕ) : ℝ) * (b / 2) ^ k := by
  rw [exp_log_mul_nat hb, nbPMF_toReal, nbMass, div_eq_mul_one_div b 2, mul_pow]
  ring

private theorem hasSum_nb_tilt {b : ℝ} (hb : 0 < b) (hb2 : b < 2) :
    HasSum (fun k : ℕ => Real.exp (Real.log b * (k : ℝ)) * (nbPMF k).toReal)
      ((b / 2) ^ 2 / (1 - b / 2) ^ 2) := by
  convert hasSum_nb_series (nb_q hb hb2) using 1
  funext k
  exact nb_tilt_term hb k

private theorem nbTiltSummable (n : ℕ) : Summable (fun k : ℕ =>
    Real.exp (Real.log (nbTiltB n) * (k : ℝ)) * (nbPMF k).toReal) :=
  (hasSum_nb_tilt (nbTiltB_mem n).1 (nbTiltB_mem n).2).summable

private theorem nb_tilt_apply {b : ℝ} (hb : 0 < b) (hb2 : b < 2)
    (h : Summable (fun k : ℕ => Real.exp (Real.log b * (k : ℝ)) * (nbPMF k).toReal)) (k : ℕ) :
    (tiltedStepLaw nbPMF (Real.log b) h k).toReal =
      ((k - 1 : ℕ) : ℝ) * (b / 2) ^ k / ((b / 2) ^ 2 / (1 - b / 2) ^ 2) := by
  have hZ : tiltMass nbPMF (Real.log b) = (b / 2) ^ 2 / (1 - b / 2) ^ 2 :=
    (hasSum_nb_tilt hb hb2).tsum_eq
  rw [tiltedStepLaw_apply_toReal, nb_tilt_term hb, hZ]

private theorem descFactorial_two_cast (k : ℕ) :
    (k : ℝ) * ((k - 1 : ℕ) : ℝ) = (k.descFactorial 2 : ℝ) := by
  rcases k with _ | k
  · simp
  · simp [Nat.descFactorial_succ]
    ring

private theorem descFactorial_three_cast (k : ℕ) :
    (k : ℝ) ^ 2 * ((k - 1 : ℕ) : ℝ) = (k.descFactorial 3 : ℝ) + 2 * (k.descFactorial 2 : ℝ) := by
  rcases k with _ | _ | k
  · simp
  · simp [Nat.descFactorial_succ]
  · simp [Nat.descFactorial_succ]
    ring

private theorem nb_mean {b : ℝ} (hb : 0 < b) (hb2 : b < 2)
    (h : Summable (fun k : ℕ => Real.exp (Real.log b * (k : ℝ)) * (nbPMF k).toReal)) :
    stepMean (tiltedStepLaw nbPMF (Real.log b) h) = 2 / (1 - b / 2) := by
  have hs := (hasSum_descFactorial_mul_geometric_of_norm_lt_one 2 (nb_q hb hb2)).div_const
    ((b / 2) ^ 2 / (1 - b / 2) ^ 2)
  have hfun : (fun k : ℕ => (k : ℝ) * (tiltedStepLaw nbPMF (Real.log b) h k).toReal) =
      fun k : ℕ => (k.descFactorial 2 : ℝ) * (b / 2) ^ k / ((b / 2) ^ 2 / (1 - b / 2) ^ 2) := by
    funext k
    rw [nb_tilt_apply hb hb2 h, ← descFactorial_two_cast]
    ring
  have hq : 1 - b / 2 ≠ 0 := by linarith
  have hb0 : b ≠ 0 := hb.ne'
  rw [stepMean, hfun, hs.tsum_eq]
  simp only [Nat.factorial]
  field_simp
  ring

private theorem nb_rawMoment_two {b : ℝ} (hb : 0 < b) (hb2 : b < 2)
    (h : Summable (fun k : ℕ => Real.exp (Real.log b * (k : ℝ)) * (nbPMF k).toReal)) :
    stepRawMoment (tiltedStepLaw nbPMF (Real.log b) h) 2 =
      6 * (b / 2) / (1 - b / 2) ^ 2 + 4 / (1 - b / 2) := by
  have hq := nb_q hb hb2
  have hs := ((hasSum_descFactorial_mul_geometric_of_norm_lt_one 3 hq).add
    ((hasSum_descFactorial_mul_geometric_of_norm_lt_one 2 hq).mul_left 2)).div_const
    ((b / 2) ^ 2 / (1 - b / 2) ^ 2)
  have hfun : (fun k : ℕ => (k : ℝ) ^ 2 * (tiltedStepLaw nbPMF (Real.log b) h k).toReal) =
      fun k : ℕ => ((k.descFactorial 3 : ℝ) * (b / 2) ^ k +
        2 * ((k.descFactorial 2 : ℝ) * (b / 2) ^ k)) / ((b / 2) ^ 2 / (1 - b / 2) ^ 2) := by
    funext k
    rw [nb_tilt_apply hb hb2 h, ← mul_div_assoc, ← mul_assoc, descFactorial_three_cast]
    ring
  have hq0 : 1 - b / 2 ≠ 0 := by linarith
  have hb0 : b ≠ 0 := hb.ne'
  rw [stepRawMoment, hfun, hs.tsum_eq]
  simp only [Nat.factorial]
  field_simp
  ring

private theorem nb_variance {b : ℝ} (hb : 0 < b) (hb2 : b < 2)
    (h : Summable (fun k : ℕ => Real.exp (Real.log b * (k : ℝ)) * (nbPMF k).toReal)) :
    stepVariance (tiltedStepLaw nbPMF (Real.log b) h) = 2 * (b / 2) / (1 - b / 2) ^ 2 := by
  have hq0 : 1 - b / 2 ≠ 0 := by linarith
  unfold stepVariance
  rw [← stepRawMoment_two, nb_rawMoment_two hb hb2 h, nb_mean hb hb2 h]
  field_simp
  ring

private noncomputable abbrev nbRow : ℕ → PMF ℕ :=
  movingStepLaw nbPMF (fun n => Real.log (nbTiltB n)) nbTiltSummable

private theorem nbRow_q {n : ℕ} (hn : 3 ≤ n) : nbTiltB n / 2 = 1 - 2 / n := by
  rw [nbTiltB_of_three_le hn]
  ring

private theorem nbRow_mean {n : ℕ} (hn : 3 ≤ n) : stepMean (nbRow n) = n := by
  change stepMean (tiltedStepLaw nbPMF (Real.log (nbTiltB n)) (nbTiltSummable n)) = n
  rw [nb_mean (nbTiltB_mem n).1 (nbTiltB_mem n).2, nbRow_q hn]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  field_simp
  ring

private theorem nbRow_rawMoment_two {n : ℕ} (hn : 3 ≤ n) :
    stepRawMoment (nbRow n) 2 = n * (3 * n - 2) / 2 := by
  change stepRawMoment (tiltedStepLaw nbPMF (Real.log (nbTiltB n)) (nbTiltSummable n)) 2 = _
  rw [nb_rawMoment_two (nbTiltB_mem n).1 (nbTiltB_mem n).2, nbRow_q hn]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  field_simp
  ring

private theorem nbRow_variance {n : ℕ} (hn : 3 ≤ n) :
    stepVariance (nbRow n) = n ^ 2 * (1 - 2 / n) / 2 := by
  change stepVariance (tiltedStepLaw nbPMF (Real.log (nbTiltB n)) (nbTiltSummable n)) = _
  rw [nb_variance (nbTiltB_mem n).1 (nbTiltB_mem n).2, nbRow_q hn]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- Exact mean `n`, relative distance `2/n`, variance `n²(1 - 2/n)/2`, `α/δ_n² = n²/2`, and the
exact second-moment ratio `(3n - 2)/(n - 2)`. -/
example {n : ℕ} (hn : 3 ≤ n) :
    stepMean (nbRow n) = n ∧ largeEndpointDelta 2 nbTiltB n = 2 / n ∧
      stepVariance (nbRow n) = n ^ 2 * (1 - 2 / n) / 2 ∧
      2 * largeEndpointDelta 2 nbTiltB n ^ (-2 : ℤ) = (n : ℝ) ^ 2 / 2 ∧
      stepRawMoment (nbRow n) 2 / stepVariance (nbRow n) = (3 * n - 2) / (n - 2) := by
  have hδ : largeEndpointDelta 2 nbTiltB n = 2 / n := by
    rw [largeEndpointDelta, nbRow_q hn]
    ring
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn2 : (n : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  refine ⟨nbRow_mean hn, hδ, nbRow_variance hn, ?_, ?_⟩
  · rw [hδ, zpow_neg, zpow_two]
    field_simp
  · rw [nbRow_rawMoment_two hn, nbRow_variance hn]
    field_simp

private theorem nbSpan : HasSpan (stepIntegerMeasure nbPMF) 1 := by
  refine ⟨one_pos, ⟨0, Eventually.of_forall fun z => by simp⟩, ?_⟩
  rintro d ⟨b, hb⟩
  have hatom (k : ℕ) (hk : 2 ≤ k) : (d : ℤ) ∣ (k : ℤ) - b := by
    by_contra hnot
    have h0 := measure_mono_null (Set.singleton_subset_iff.mpr hnot) (ae_iff.mp hb)
    rw [stepIntegerMeasure, Measure.map_apply (measurable_of_countable _)
      (measurableSet_singleton _), show (fun j : ℕ => (j : ℤ)) ⁻¹' {(k : ℤ)} = {k} by ext; simp,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at h0
    exact nbPMF_pos hk h0
  have h23 : (d : ℤ) ∣ 1 := by
    have := dvd_sub (hatom 3 (by norm_num)) (hatom 2 le_rfl)
    simpa using this
  exact_mod_cast h23

private theorem nbMatch : ∀ᶠ n in atTop,
    stepMean (nbRow n) = ((fun n : ℕ => n ^ 2) n : ℝ) / (n : ℝ) := by
  filter_upwards [eventually_ge_atTop 3] with n hn
  rw [nbRow_mean hn]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  push_cast
  rw [eq_div_iff hn0]
  ring

/-- The large-endpoint Gaussian LLT for the shifted negative-binomial row. -/
private theorem nbLLT : UniformLargeEndpointGaussianLLT nbRow 2 (fun n : ℕ => n ^ 2) :=
  largeEndpointGaussianLLT nbPMF nbG 2 4 2 nbTiltB (by norm_num) two_pos nbTiltSummable
    (fun n : ℕ => n ^ 2) deltaAnalytic_nb algebraicSingularity_nb (fun _ hw => nbPGF hw)
    nbSpan (Eventually.of_forall nbTiltB_mem) nbMatch geomHx

/-- The variance is asymptotic to `α/δ_n²`; the normalized second and third raw moments tend to
`α + 1 = 3` and `(α + 1)(α + 2)/√α = 12/√2`. -/
example : (fun n => stepVariance (nbRow n)) ~[atTop]
      (fun n => 2 * largeEndpointDelta 2 nbTiltB n ^ (-2 : ℤ)) ∧
    Tendsto (fun n => stepRawMoment (nbRow n) 2 / stepVariance (nbRow n)) atTop (𝓝 3) ∧
    Tendsto (fun n => stepRawMoment (nbRow n) 3 / Real.sqrt (stepVariance (nbRow n)) ^ 3)
      atTop (𝓝 (12 / Real.sqrt 2)) := by
  refine ⟨largeEndpointVariance_asymptotic nbPMF nbG 2 4 2 nbTiltB (by norm_num) two_pos
    nbTiltSummable (fun n : ℕ => n ^ 2) deltaAnalytic_nb algebraicSingularity_nb
    (fun _ hw => nbPGF hw) (Eventually.of_forall nbTiltB_mem) nbMatch geomHx, ?_, ?_⟩
  · convert largeEndpointRawMoment_two_div_variance nbPMF nbG 2 4 2 nbTiltB (by norm_num)
      two_pos nbTiltSummable (fun n : ℕ => n ^ 2) deltaAnalytic_nb algebraicSingularity_nb
      (fun _ hw => nbPGF hw) (Eventually.of_forall nbTiltB_mem) nbMatch geomHx using 2
    norm_num
  · convert largeEndpointRawMoment_three_div_sigma nbPMF nbG 2 4 2 nbTiltB (by norm_num)
      two_pos nbTiltSummable (fun n : ℕ => n ^ 2) deltaAnalytic_nb algebraicSingularity_nb
      (fun _ hw => nbPGF hw) (Eventually.of_forall nbTiltB_mem) nbMatch geomHx using 2
    norm_num

/-- The Gaussian scale satisfies `B n² = n³/2`. -/
example (n : ℕ) : largeEndpointNorm 2 (fun n : ℕ => n ^ 2) n ^ 2 = (n : ℝ) ^ 3 / 2 := by
  rw [largeEndpointNorm, div_pow, Real.sq_sqrt (by positivity)]
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp
  · have hn0 : (n : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp

private noncomputable abbrev nbNorm : ℕ → ℝ := largeEndpointNorm 2 (fun n : ℕ => n ^ 2)

private theorem nbNorm_atTop : Tendsto nbNorm atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_natCast_atTop_atTop.atTop_div_const two_pos)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_pos.mpr (by linarith)
  have hsn : Real.sqrt (2 * n) ≤ 2 * n := Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))
  rw [nbNorm, largeEndpointNorm, le_div_iff₀ hs]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hsn (by linarith : (0 : ℝ) ≤ n / 2)]

/-- Offsets zero and `⌊B n⌋` from an eventual approximation `F n z ≈ φ(z / B n)` on `z ≥ -x n`;
it serves both the tilted and the untilted theorems. -/
private theorem offset_limits {B : ℕ → ℝ} {x : ℕ → ℕ} {F : ℕ → ℤ → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z : ℤ, -(x n : ℤ) ≤ z →
      |F n z - normalDensity 1 ((z : ℝ) / B n)| < ε) (hB : Tendsto B atTop atTop) :
    Tendsto (fun n => F n 0) atTop (𝓝 (normalDensity 1 0)) ∧
      Tendsto (fun n => F n (⌊B n⌋₊ : ℤ)) atTop (𝓝 (normalDensity 1 1)) := by
  have hz (n k : ℕ) : -(x n : ℤ) ≤ (k : ℤ) := by omega
  refine ⟨Metric.tendsto_nhds.mpr fun ε hε => ?_, ?_⟩
  · filter_upwards [h ε hε] with n hn
    simpa [Real.dist_eq] using hn 0 (hz n 0)
  have hgauss : Tendsto (fun n => normalDensity 1 ((⌊B n⌋₊ : ℝ) / B n)) atTop
      (𝓝 (normalDensity 1 1)) :=
    (normalDensity_one_continuous.tendsto 1).comp (tendsto_nat_floor_div_atTop.comp hB)
  have herr : Tendsto (fun n => F n (⌊B n⌋₊ : ℤ) - normalDensity 1 ((⌊B n⌋₊ : ℝ) / B n)) atTop
      (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [h ε hε] with n hn
    simpa [Real.dist_eq] using hn _ (hz n ⌊B n⌋₊)
  simpa using herr.add hgauss

/-- The tilted theorem at offsets zero and `⌊B n⌋` gives the standard Gaussian density at zero
and one. -/
example : Tendsto (fun n => nbNorm n * (sumMeasureZ (nbRow n) n {((n ^ 2 : ℕ) : ℤ)}).toReal)
      atTop (𝓝 (normalDensity 1 0)) ∧
    Tendsto (fun n => nbNorm n *
      (sumMeasureZ (nbRow n) n {((n ^ 2 : ℕ) : ℤ) + ((⌊nbNorm n⌋₊ : ℕ) : ℤ)}).toReal)
      atTop (𝓝 (normalDensity 1 1)) := by
  simpa using offset_limits (x := fun n : ℕ => n ^ 2)
    (F := fun n z => nbNorm n * (sumMeasureZ (nbRow n) n {((n ^ 2 : ℕ) : ℤ) + z}).toReal)
    (fun ε hε => (nbLLT ε hε).mono fun n hn z _ => hn z) nbNorm_atTop

/-- Untilting at offsets zero and `⌊B n⌋` gives the standard Gaussian density at zero and one. -/
example : Tendsto (fun n => nbNorm n *
      (Real.exp (Real.log (nbTiltB n) * ((n ^ 2 : ℕ) : ℝ)) /
        tiltMass nbPMF (Real.log (nbTiltB n)) ^ n) *
      (sumMeasureZ nbPMF n {((n ^ 2 : ℕ) : ℤ)}).toReal) atTop (𝓝 (normalDensity 1 0)) ∧
    Tendsto (fun n => nbNorm n *
      (Real.exp (Real.log (nbTiltB n) * (((n ^ 2 : ℕ) : ℝ) + (⌊nbNorm n⌋₊ : ℝ))) /
        tiltMass nbPMF (Real.log (nbTiltB n)) ^ n) *
      (sumMeasureZ nbPMF n {((n ^ 2 : ℕ) : ℤ) + ((⌊nbNorm n⌋₊ : ℕ) : ℤ)}).toReal) atTop
      (𝓝 (normalDensity 1 1)) := by
  simpa using offset_limits
    (largeEndpointLLT nbPMF nbTiltB nbTiltSummable 2 (fun n : ℕ => n ^ 2) nbLLT) nbNorm_atTop

end BGW.Probability.BridgeConvergence
