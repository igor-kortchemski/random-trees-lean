/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.ContinuumTrees.BridgeConvergence.LargeEndpointBridge
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Narrow checks for the large-endpoint bridge

The shifted geometric fixture tests both residual lengths, the half-prefix density and the
Brownian limits. Its all-`n` bridge gives strictly positive squared-increment tail mass in every
positive row, while the tail probabilities converge to zero.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Asymptotics Topology ENNReal NNReal BigOperators

namespace BGW.Probability.BridgeConvergence

open BGW.Analysis.Complex BGW.Probability.RandomWalk BGW.Skorokhod
open BGW.ContinuumTrees.BrownianD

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
  have hv : (fun z : ℂ => ((2 : ℝ) : ℂ) * z ^ (-((1 : ℝ) : ℂ))) =
      fun z => 2 * z⁻¹ := by
    funext z
    push_cast
    rw [Complex.cpow_neg_one]
  unfold AlgebraicSingularityAtRadius Asymptotics.IsEquivalent
  rw [hv]
  have hne : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.re}] (0 : ℂ), z ≠ 0 :=
    eventually_nhdsWithin_of_forall fun z hz h => by
      rw [h] at hz
      simp at hz
  have hnorm : Tendsto (fun z : ℂ => ‖z‖) (𝓝[{z : ℂ | 0 < z.re}] (0 : ℂ))
      (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h := (continuous_norm (E := ℂ)).tendsto (0 : ℂ)
      simpa using h.mono_left nhdsWithin_le_nhds
    · filter_upwards [hne] with z hz
      exact norm_pos_iff.mpr hz
  have htop : Tendsto (norm ∘ fun z : ℂ => 2 * z⁻¹)
      (𝓝[{z : ℂ | 0 < z.re}] (0 : ℂ)) atTop := by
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

private noncomputable abbrev geomRow : ℕ → PMF ℕ :=
  movingStepLaw geomPMF (fun n => Real.log (tiltB n)) tiltSummable

private theorem geomRow_mean {n : ℕ} (hn : 2 ≤ n) : stepMean (geomRow n) = n := by
  change stepMean (tiltedStepLaw geomPMF (Real.log (tiltB n)) (tiltSummable n)) = n
  rw [tilt_mean (tiltB_mem n).1 (tiltB_mem n).2, tiltB_of_two_le hn]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  field_simp
  ring

example {n : ℕ} (hn : 2 ≤ n) : stepMean (geomRow n) = n := geomRow_mean hn

example {n : ℕ} (hn : n < 2) : stepMean (geomRow n) = 2 := by
  change stepMean (tiltedStepLaw geomPMF (Real.log (tiltB n)) (tiltSummable n)) = _
  rw [tilt_mean (tiltB_mem n).1 (tiltB_mem n).2]
  norm_num [tiltB, hn]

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

private def endpoint (n : ℕ) : ℕ := n ^ 2

private theorem geomNorm_sq (n : ℕ) :
    largeEndpointNorm 1 endpoint n ^ 2 = (n : ℝ) ^ 3 := by
  rw [largeEndpointNorm, endpoint, div_pow, one_mul, Real.sq_sqrt (Nat.cast_nonneg n)]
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

private noncomputable abbrev geomNorm : ℕ → ℝ := largeEndpointNorm 1 endpoint

private theorem geomNorm_atTop : Tendsto geomNorm atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hsn : Real.sqrt n ≤ n := Real.sqrt_le_self_iff.mpr (Or.inr hn1)
  rw [geomNorm, largeEndpointNorm, endpoint, one_mul, le_div_iff₀ hs]
  push_cast
  nlinarith

private theorem negative_atom (ν : PMF ℕ) (k : ℕ) : sumMeasureZ ν k {(-1 : ℤ)} = 0 := by
  rw [sumMeasureZ, ← BGW.Probability.RandomWalk.map_sum_pi_eq_intWalk,
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have hp (i : Fin k) :
      (Measure.map (fun j : ℕ => (j : ℤ)) ν.toMeasure) (Iio 0) = 0 := by
    rw [Measure.map_apply (measurable_of_countable _) measurableSet_Iio]
    have he : (fun j : ℕ => (j : ℤ)) ⁻¹' Iio 0 = ∅ := by ext j; simp
    rw [he, measure_empty]
  have hs : (fun a : Fin k → ℤ => ∑ i, a i) ⁻¹' {(-1 : ℤ)} ⊆
      ⋃ i : Fin k, (fun a : Fin k → ℤ => a i) ⁻¹' Iio 0 := by
    intro a ha
    by_contra hb
    have hnonneg (i : Fin k) : 0 ≤ a i := by
      by_contra! hi
      exact hb (mem_iUnion.2 ⟨i, hi⟩)
    have hsum : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ => hnonneg i
    have he : (∑ i, a i) = -1 := ha
    omega
  refine measure_mono_null hs (measure_iUnion_null fun i => ?_)
  exact ((measurePreserving_eval (μ := fun _ : Fin k =>
    Measure.map (fun j : ℕ => (j : ℤ)) ν.toMeasure) i).measure_preimage
      measurableSet_Iio.nullMeasurableSet).trans (hp i)

private noncomputable def half : ℝ≥0 := 1 / 2

private theorem half_strict : half ∈ Ioo (0 : ℝ≥0) 1 :=
  ⟨by norm_num [half], by norm_num [half]⟩

private noncomputable def residualCount (n : ℕ) : ℕ := n - ⌊(half : ℝ) * n⌋₊

private theorem half_le (n : ℕ) : ⌊(half : ℝ) * n⌋₊ ≤ n := by
  apply Nat.floor_le_of_le
  norm_num [half, NNReal.coe_div]
  linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem residual_fraction :
    Tendsto (fun n => (residualCount n : ℝ) / n) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hd := (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((tendsto_nat_floor_div_atTop.comp hd).mul_const (1 / 2 : ℝ))
  norm_num at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  dsimp only [Function.comp_apply, residualCount]
  rw [Nat.cast_sub (half_le n)]
  norm_num [half, NNReal.coe_div]
  field_simp

private theorem full_fraction :
    Tendsto (fun n : ℕ => (id n : ℝ) / n) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (div_self (by positivity : (n : ℝ) ≠ 0)).symm

private theorem geomResidual (k : ℕ → ℕ) {d : ℝ} (hd : 0 < d)
    (hk : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 d)) :
    UniformLargeEndpointResidualGaussianLLT geomRow 1 endpoint k d :=
  largeEndpointResidualGaussianLLT geomPMF geomG 2 2 1 tiltB (by norm_num) one_pos tiltSummable
    endpoint deltaAnalytic_geom algebraicSingularity_geom (fun _ hw => geomPGF hw)
    (Eventually.of_forall tiltB_mem) geomMatch geomHx k hd hk

example (ν : ℕ → PMF ℕ) (k : ℕ → ℕ) (d : ℝ) (n : ℕ) (z : ℤ) :
    largeEndpointResidualLLTError ν 1 (fun _ => 0) k d n z = -normalDensity d 0 := by
  simp [largeEndpointResidualLLTError, largeEndpointNorm]

example (n : ℕ) (z : ℤ) :
    largeEndpointResidualLLTError geomRow 1 endpoint (fun _ => 0) 1 n z =
      geomNorm n * (if z = 0 then 1 else 0) -
        normalDensity 1 ((z : ℝ) / geomNorm n) := by
  have hzero : sumMeasureZ (geomRow n) 0 = Measure.dirac (0 : ℤ) := rfl
  classical
  by_cases hz : z = 0 <;>
    simp [largeEndpointResidualLLTError, hzero, hz, geomNorm, eq_comm]

example :
    largeEndpointResidualLLTError geomRow 1 endpoint (fun _ => 1) 1 4 4 =
      geomNorm 4 * (sumMeasureZ (geomRow 4) 1 {4}).toReal - normalDensity 1 0 := by
  unfold largeEndpointResidualLLTError
  rw [geomRow_mean (by norm_num : 2 ≤ 4)]
  norm_num

example (ν : ℕ → PMF ℕ) (α : ℝ) (x k : ℕ → ℕ) (d : ℝ) :
    UniformLargeEndpointResidualGaussianLLT ν α x k d =
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z : ℤ,
        |largeEndpointResidualLLTError ν α x k d n z| < ε) := rfl

example : UniformLargeEndpointResidualGaussianLLT geomRow 1 (fun _ => 0)
    (fun _ => 0) 0 := by
  intro ε hε
  exact Eventually.of_forall fun n z => by
    simpa [largeEndpointResidualLLTError, largeEndpointNorm, normalDensity] using hε

private noncomputable def rounded (k : ℕ → ℕ) (w : ℝ) (n : ℕ) : ℤ :=
  round ((k n : ℝ) * stepMean (geomRow n) + w * geomNorm n)

private theorem rounded_center (k : ℕ → ℕ) (w : ℝ) :
    Tendsto (fun n => ((rounded k w n : ℝ) - k n * stepMean (geomRow n)) / geomNorm n)
      atTop (𝓝 w) := by
  let u := fun n => (k n : ℝ) * stepMean (geomRow n) + w * geomNorm n
  have hlim : Tendsto (fun n => ((round (u n) : ℝ) - u n) / geomNorm n) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun n => (1 / 2 : ℝ) * (geomNorm n)⁻¹)
    · filter_upwards [geomNorm_atTop.eventually_gt_atTop 0] with n hn
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hn, div_eq_mul_inv, abs_sub_comm]
      exact mul_le_mul_of_nonneg_right (abs_sub_round _) (inv_nonneg.mpr hn.le)
    · simpa only [Function.comp_apply, mul_zero] using
        (tendsto_inv_atTop_zero.comp geomNorm_atTop).const_mul (1 / 2 : ℝ)
  have ht := hlim.add (tendsto_const_nhds (x := w))
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [geomNorm_atTop.eventually_gt_atTop 0] with n hn
  change ((round (u n) : ℝ) - u n) / geomNorm n + w =
    ((round (u n) : ℝ) - k n * stepMean (geomRow n)) / geomNorm n
  dsimp [u]
  field_simp [hn.ne']
  ring

private theorem rounded_atom_limit (k : ℕ → ℕ) {d : ℝ} (hd : 0 < d)
    (hk : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 d)) (w : ℝ) :
    Tendsto (fun n => geomNorm n * (sumMeasureZ (geomRow n) (k n) {rounded k w n}).toReal)
      atTop (𝓝 (normalDensity d w)) := by
  have he : Tendsto (fun n => largeEndpointResidualLLTError geomRow 1 endpoint k d n
      (rounded k w n)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    exact (geomResidual k hd hk ε hε).mono fun _ hn => by
      simpa only [Real.dist_eq, sub_zero] using hn _
  simpa only [largeEndpointResidualLLTError, geomNorm, sub_add_cancel, zero_add] using
    he.add (tendsto_normalDensity hd tendsto_const_nhds (rounded_center k w))

-- These limits include the rounded endpoints for w = -1, 0 and 1.
example (w : ℝ) :
    Tendsto (fun n => geomNorm n * (sumMeasureZ (geomRow n) n {rounded id w n}).toReal)
      atTop (𝓝 (normalDensity 1 w)) :=
  rounded_atom_limit id one_pos full_fraction w

example (w : ℝ) :
    Tendsto (fun n => geomNorm n *
        (sumMeasureZ (geomRow n) (residualCount n) {rounded residualCount w n}).toReal)
      atTop (𝓝 (normalDensity (1 / 2) w)) :=
  rounded_atom_limit residualCount (by norm_num) residual_fraction w

example (n : ℕ) : sumMeasureZ (geomRow n) (residualCount n) {(-1 : ℤ)} = 0 :=
  negative_atom _ _

example (n : ℕ) : sumMeasureZ (geomRow n) n {(-1 : ℤ)} = 0 :=
  negative_atom _ _

example : Tendsto (fun n => largeEndpointResidualLLTError geomRow 1 endpoint residualCount
    (1 / 2) n (-1)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  exact (geomResidual residualCount (by norm_num) residual_fraction ε hε).mono fun n hn => by
    simpa only [Real.dist_eq, sub_zero] using hn (-1)

example : UniformLargeEndpointGaussianLLT geomRow 1 endpoint := by
  intro ε hε
  filter_upwards [geomResidual id one_pos full_fraction ε hε, geomMatch,
    eventually_ge_atTop 1] with n hn hm h1 z
  have h := hn ((endpoint n : ℤ) + z)
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hcenter : (n : ℝ) * stepMean (geomRow n) = (endpoint n : ℝ) := by
    rw [show stepMean (geomRow n) = (endpoint n : ℝ) / n from hm, mul_div_cancel₀ _ hn0]
  unfold largeEndpointResidualLLTError at h
  simpa only [id_eq, Int.cast_add, Int.cast_natCast, hcenter, add_sub_cancel_left,
    endpointLLTError] using h

private def allN (n : ℕ) : WeightedBridge.Bridge n (endpoint n) :=
  ⟨fun _ => n, by simp [endpoint, pow_two]⟩

private theorem allN_weight_pos (n : ℕ) :
    0 < WeightedBridge.weight (stepWeights geomPMF) (allN n) := by
  rw [WeightedBridge.weight]
  apply Finset.prod_pos
  intro i _
  have hn : n ≠ 0 := Nat.ne_zero_of_lt i.isLt
  apply ENNReal.toNNReal_pos
  · change geomMass n ≠ 0
    simp [geomMass, hn]
  · exact PMF.apply_ne_top _ _

private theorem geomPos (n : ℕ) :
    0 < WeightedBridge.normalizer (stepWeights geomPMF) n (endpoint n) := by
  rw [WeightedBridge.normalizer]
  exact Finset.sum_pos' (fun _ _ => zero_le) ⟨allN n, Finset.mem_univ _, allN_weight_pos n⟩

example : endpoint 0 = 0 := rfl

example : geomNorm 0 = 0 := by simp [geomNorm, largeEndpointNorm]

example : Tendsto (fun n => movingWalkLaw geomRow endpoint geomNorm n) atTop (𝓝 (wienerD 1 1)) :=
  largeEndpointWalkLaw_tendsto geomPMF geomG 2 2 1 tiltB (by norm_num) one_pos tiltSummable
    endpoint deltaAnalytic_geom algebraicSingularity_geom (fun _ hw => geomPGF hw)
    (Eventually.of_forall tiltB_mem) geomMatch geomHx

private theorem geomPrefix {y : ℕ → D (half : ℝ) ℝ} {z : D (half : ℝ) ℝ}
    (hy : Tendsto y atTop (𝓝 z)) :
    Tendsto (fun n => movingPrefixDensity geomRow endpoint geomNorm n half (y n))
      atTop (𝓝 (gaussianPrefixDensity 1 0 half z)) :=
  largeEndpointMovingPrefixDensity_tendsto geomPMF geomG 2 2 1 tiltB (by norm_num) one_pos
    tiltSummable endpoint deltaAnalytic_geom algebraicSingularity_geom (fun _ hw => geomPGF hw)
    geomSpan (Eventually.of_forall tiltB_mem) geomMatch geomHx half_strict hy

private noncomputable def halfPath : C(Set.Icc (0 : ℝ) (half : ℝ), ℝ) :=
  ⟨Subtype.val, continuous_subtype_val⟩

private noncomputable def ramp (n : ℕ) : D (half : ℝ) ℝ :=
  ofContinuous ((1 + 1 / ((n : ℝ) + 1)) • halfPath)

example :
    Tendsto (fun n => movingPrefixDensity geomRow endpoint geomNorm n half (ramp n))
      atTop (𝓝 (gaussianPrefixDensity 1 0 half (ofContinuous halfPath))) := by
  apply geomPrefix
  have h := (tendsto_const_nhds (x := (1 : ℝ))).add
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [add_zero] at h
  have hpath : Tendsto (fun n : ℕ => (1 + 1 / ((n : ℝ) + 1)) • halfPath) atTop (𝓝 halfPath) := by
    simpa only [one_smul] using h.smul (tendsto_const_nhds (x := halfPath))
  exact (lipschitzWith_one_ofContinuous (T := (half : ℝ)) (E := ℝ)).continuous.continuousAt.tendsto
    |>.comp hpath

private noncomputable def zeroHalf : D (half : ℝ) ℝ :=
  ofContinuous ⟨fun _ => 0, continuous_const⟩

example (n : ℕ) (f : D (half : ℝ) ℝ) :
    movingPrefixDensity geomRow endpoint geomNorm n half f =
      (sumMeasureZ (geomRow n) (residualCount n)
        {(endpoint n : ℤ) - round
          (endValue half f * geomNorm n + endpoint n * (half : ℝ))}).toReal /
      (sumMeasureZ (geomRow n) n {(endpoint n : ℤ)}).toReal := rfl

example (f : D (half : ℝ) ℝ) : movingPrefixDensity geomRow endpoint geomNorm 0 half f = 1 := by
  have hzero : sumMeasureZ (geomRow 0) 0 = Measure.dirac (0 : ℤ) := rfl
  simp [movingPrefixDensity, endpoint, geomNorm, largeEndpointNorm, hzero]

private theorem zeroHalf_density : gaussianPrefixDensity 1 0 half zeroHalf = Real.sqrt 2 := by
  have he : endValue half zeroHalf = 0 := rfl
  have hh : 1 - (half : ℝ) = 1 / 2 := by norm_num [half, NNReal.coe_div]
  rw [gaussianPrefixDensity, one_pow, one_mul, zero_mul, he, sub_self, hh]
  simp only [normalDensity, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div,
    neg_zero, Real.exp_zero, mul_one]
  rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp [show Real.sqrt Real.pi ≠ 0 by positivity]

example :
    Tendsto (fun n => movingPrefixDensity geomRow endpoint geomNorm n half zeroHalf)
      atTop (𝓝 (Real.sqrt 2)) := by
  rw [← zeroHalf_density]
  exact geomPrefix tendsto_const_nhds

example : ∃ C : ℝ, ∀ᶠ n in atTop, ∀ y : D (half : ℝ) ℝ,
    0 ≤ movingPrefixDensity geomRow endpoint geomNorm n half y ∧
      movingPrefixDensity geomRow endpoint geomNorm n half y ≤ C :=
  largeEndpointMovingPrefixDensity_bounded geomPMF geomG 2 2 1 tiltB (by norm_num) one_pos
    tiltSummable endpoint deltaAnalytic_geom algebraicSingularity_geom (fun _ hw => geomPGF hw)
    geomSpan (Eventually.of_forall tiltB_mem) geomMatch geomHx half_strict

example {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ᶠ n in atTop,
      (movingBridgeLaw geomPMF endpoint geomNorm n (geomPos n) : Measure (D 1 ℝ))
        (windowExceed (1 - δ) ε) < ENNReal.ofReal η :=
  largeEndpointMovingBridge_terminalWindow geomPMF geomG 2 2 1 tiltB (by norm_num) one_pos
    tiltSummable endpoint deltaAnalytic_geom algebraicSingularity_geom (fun _ hw => geomPGF hw)
    geomSpan (Eventually.of_forall tiltB_mem) geomMatch geomHx geomPos hε hη

example :
    Tendsto (fun n => movingBridgeLaw geomPMF endpoint geomNorm n (geomPos n))
      atTop (𝓝 (bridgeD 1)) :=
  largeEndpointMovingBridge_tendsto geomPMF geomG 2 2 1 tiltB (by norm_num) one_pos
    tiltSummable endpoint deltaAnalytic_geom algebraicSingularity_geom (fun _ hw => geomPGF hw)
    geomSpan (Eventually.of_forall tiltB_mem) geomMatch geomHx geomPos

private def geomTail (n : ℕ) : Set (WeightedBridge.Bridge n (endpoint n)) :=
  {p | (1 / 2 : ℝ) < dist ((∑ i, (p.val i : ℝ) ^ 2) / (n : ℝ) ^ 3) 2}

example :
    Tendsto (fun n =>
      let _ : MeasurableSpace (WeightedBridge.Bridge n (endpoint n)) := ⊤
      (WeightedBridge.law (stepWeights geomPMF) n (endpoint n) (geomPos n)).toMeasure.real
        (geomTail n)) atTop (𝓝 0) := by
  have h := largeEndpointSquaredIncrementSum_tendsto geomPMF geomG 2 2 1 tiltB (by norm_num)
    one_pos tiltSummable endpoint deltaAnalytic_geom algebraicSingularity_geom
    (fun _ hw => geomPGF hw) geomSpan (Eventually.of_forall tiltB_mem) geomMatch geomHx geomPos
    (1 / 2) (by norm_num)
  refine h.congr fun n => ?_
  simp only [geomTail, geomNorm_sq]
  norm_num

example {n : ℕ} (hn : 1 ≤ n) :
    let _ : MeasurableSpace (WeightedBridge.Bridge n (endpoint n)) := ⊤
    0 < (WeightedBridge.law (stepWeights geomPMF) n (endpoint n) (geomPos n)).toMeasure.real
      (geomTail n) := by
  let _ : MeasurableSpace (WeightedBridge.Bridge n (endpoint n)) := ⊤
  let P := WeightedBridge.law (stepWeights geomPMF) n (endpoint n) (geomPos n)
  have hsq : (∑ i : Fin n, ((allN n).val i : ℝ) ^ 2) / (n : ℝ) ^ 3 = 1 := by
    simp only [allN, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    rw [div_eq_iff (pow_ne_zero _ hn0)]
    ring
  have ht : allN n ∈ geomTail n := by
    change (1 / 2 : ℝ) < dist ((∑ i, ((allN n).val i : ℝ) ^ 2) / n ^ 3) 2
    rw [hsq, Real.dist_eq]
    norm_num
  have hmon : P.toMeasure {allN n} ≤ P.toMeasure (geomTail n) :=
    measure_mono (Set.singleton_subset_iff.mpr ht)
  have hpos : 0 < P.toMeasure.real {allN n} := by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    dsimp only [P]
    rw [WeightedBridge.law_apply, ENNReal.coe_toReal]
    exact_mod_cast div_pos (allN_weight_pos n) (geomPos n)
  exact hpos.trans_le (ENNReal.toReal_mono (measure_ne_top _ _) hmon)

end BGW.Probability.BridgeConvergence
