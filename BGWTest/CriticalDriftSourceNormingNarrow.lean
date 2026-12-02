/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.Attraction.GeneratingFunctionSource
public import BGW.ContinuumTrees.BridgeConvergence.CriticalDriftSourceNorming

import BGWTest.CriticalDriftSourceNormingFiniteVariance
import BGWTest.CriticalDriftSourceNormingFixtures
import BGWTest.CriticalDriftSourceNormingTilt

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.AbelLimit

/-!
# Narrow checks for the source generating-function adapter
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace BGWTest.CriticalDriftSourceNormingNarrow

open BGW.StableTrees.Attraction
open BGW.Probability.RandomWalk (mean variance)
open BGW.Analysis.RegularVariation (SlowlyVarying)
open LaplaceExpansion (centeredLaplace)
open BGW.Probability.BridgeConvergence
open BGWTest.CriticalDriftSourceNormingNarrow.FiniteVariance

private noncomputable def twoPoint : Measure ℤ :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac (0 : ℤ) +
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac (2 : ℤ)

private instance : IsProbabilityMeasure twoPoint := by
  constructor
  norm_num [twoPoint, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_two_add_inv_two

private theorem twoPoint_natural : twoPoint {z : ℤ | z < 0} = 0 := by
  simp [twoPoint]

private theorem twoPoint_gf (s : ℝ) : generatingFunction twoPoint s = (1 + s ^ 2) / 2 := by
  unfold twoPoint generatingFunction
  rw [integral_add_measure
    (μ := (2 : ℝ≥0∞)⁻¹ • Measure.dirac (0 : ℤ))
    (ν := (2 : ℝ≥0∞)⁻¹ • Measure.dirac (2 : ℤ))
    ((integrable_dirac (by simp)).smul_measure (by finiteness))
    ((integrable_dirac (by simp)).smul_measure (by finiteness))]
  simp [integral_smul_measure]
  ring

private theorem twoPoint_mean : mean twoPoint = 1 := by
  unfold twoPoint mean
  rw [integral_add_measure
    (μ := (2 : ℝ≥0∞)⁻¹ • Measure.dirac (0 : ℤ))
    (ν := (2 : ℝ≥0∞)⁻¹ • Measure.dirac (2 : ℤ))
    ((integrable_dirac (by simp)).smul_measure (by finiteness))
    ((integrable_dirac (by simp)).smul_measure (by finiteness))]
  simp [integral_smul_measure]

private theorem twoPoint_variance : variance twoPoint = 1 := by
  unfold variance
  rw [twoPoint_mean]
  unfold twoPoint
  rw [integral_add_measure
    (μ := (2 : ℝ≥0∞)⁻¹ • Measure.dirac (0 : ℤ))
    (ν := (2 : ℝ≥0∞)⁻¹ • Measure.dirac (2 : ℤ))
    ((integrable_dirac (by simp)).smul_measure (by finiteness))
    ((integrable_dirac (by simp)).smul_measure (by finiteness))]
  simp [integral_smul_measure]
  norm_num

private theorem twoPoint_integrable_sq : Integrable (fun z : ℤ => (z : ℝ) ^ 2) twoPoint := by
  constructor
  · exact (measurable_of_countable _).aestronglyMeasurable
  · simp [HasFiniteIntegral, twoPoint, lintegral_add_measure, lintegral_smul_measure,
      lintegral_dirac]
    rw [Real.enorm_eq_ofReal (by norm_num : (0 : ℝ) ≤ 2)]
    finiteness

example (k : ℕ) (s : ℝ) : generatingFunction (Measure.dirac (k : ℤ)) s = s ^ k := by
  simp [generatingFunction]

example : generatingFunction twoPoint 1 = 1 := by
  exact generatingFunction_one twoPoint

example (k : ℕ) (s : ℝ) :
    Real.exp (s * k) * (Real.exp (-s)) ^ k = 1 ∧
      centeredLaplace (Measure.dirac (k : ℤ)) s = 1 := by
  have hexp : Real.exp (s * k) * (Real.exp (-s)) ^ k = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    convert Real.exp_zero using 2
    ring
  rw [centeredLaplace_eq_generatingFunction]
  simp only [mean, integral_dirac, Int.cast_natCast, generatingFunction, integral_dirac,
    zpow_natCast]
  exact ⟨hexp, hexp⟩

private theorem twoPoint_stable : IsGeneratingFunctionStable twoPoint 2 (fun _ => 1 / 2) := by
  constructor
  · intro a ha
    simp
  · intro s hs
    rw [twoPoint_gf, twoPoint_mean, Real.rpow_two]
    ring

example : (2 : ℝ) = 2 := by
  exact twoPoint_stable.eq_two_of_integrable_sq twoPoint_natural twoPoint_integrable_sq

example : Tendsto (fun _ : ℝ => (1 / 2 : ℝ)) atTop (𝓝 ((1 + 1 ^ 2 - 1) / 2)) := by
  have h := twoPoint_stable.tendsto_of_integrable_sq twoPoint_natural twoPoint_integrable_sq
  rw [twoPoint_variance, twoPoint_mean] at h
  norm_num at h ⊢

example (n : ℕ) : norming twoPoint 2 n = Real.sqrt (n / 2) := by
  rw [norming_eq_sqrt_variance twoPoint_integrable_sq, twoPoint_variance]
  ring_nf

private noncomputable def bernoulli : Measure ℤ :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac (0 : ℤ) +
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac (1 : ℤ)

private instance : IsProbabilityMeasure bernoulli := by
  constructor
  norm_num [bernoulli, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_two_add_inv_two

private theorem bernoulli_gf (s : ℝ) : generatingFunction bernoulli s = (1 + s) / 2 := by
  unfold bernoulli generatingFunction
  rw [integral_add_measure
    (μ := (2 : ℝ≥0∞)⁻¹ • Measure.dirac (0 : ℤ))
    (ν := (2 : ℝ≥0∞)⁻¹ • Measure.dirac (1 : ℤ))
    ((integrable_dirac (by simp)).smul_measure (by finiteness))
    ((integrable_dirac (by simp)).smul_measure (by finiteness))]
  simp [integral_smul_measure]
  ring

private theorem bernoulli_mean : mean bernoulli = 1 / 2 := by
  unfold bernoulli mean
  rw [integral_add_measure
    (μ := (2 : ℝ≥0∞)⁻¹ • Measure.dirac (0 : ℤ))
    (ν := (2 : ℝ≥0∞)⁻¹ • Measure.dirac (1 : ℤ))
    ((integrable_dirac (by simp)).smul_measure (by finiteness))
    ((integrable_dirac (by simp)).smul_measure (by finiteness))]
  simp [integral_smul_measure]

example (α : ℝ) (L : ℝ → ℝ) : ¬ IsGeneratingFunctionStable bernoulli α L := by
  intro hgf
  have hr := hgf.slowlyVarying 1 one_pos
  have hp := hr.eventually (Ioi_mem_nhds zero_lt_one)
  obtain ⟨x, hx, hx1⟩ := (hp.and (eventually_gt_atTop (1 : ℝ))).exists
  have hL : L x = 0 := by
    rw [hgf.slowFactor_eq hx1, bernoulli_gf, bernoulli_mean]
    convert mul_zero (x ^ α : ℝ) using 1
    ring
  simp [hL] at hx


private noncomputable def intLaw (μ : PMF ℕ) : Measure ℤ :=
  μ.toMeasure.map fun k : ℕ => (k : ℤ)

private instance (μ : PMF ℕ) : IsProbabilityMeasure (intLaw μ) := by
  unfold intLaw
  infer_instance

private theorem intLaw_natural (μ : PMF ℕ) : intLaw μ {z : ℤ | z < 0} = 0 := by
  rw [intLaw, Measure.map_apply (measurable_of_countable _) (MeasurableSet.of_discrete)]
  rw [show (fun k : ℕ => (k : ℤ)) ⁻¹' {z : ℤ | z < 0} = ∅ by ext k; simp]
  exact measure_empty

private theorem intLaw_gf (μ : PMF ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    generatingFunction (intLaw μ) s = ∑' k : ℕ, (μ k).toReal * s ^ k := by
  have hi : Integrable (fun k : ℕ => s ^ k) μ.toMeasure := by
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards with k
    rw [Real.norm_of_nonneg (pow_nonneg hs.1 k)]
    exact pow_le_one₀ hs.1 hs.2
  rw [generatingFunction, intLaw, integral_map (by fun_prop) (by fun_prop)]
  simp only [zpow_natCast]
  rw [PMF.integral_eq_tsum μ _ hi]
  apply tsum_congr
  intro k
  simp only [smul_eq_mul]

private theorem intLaw_mean_of_integrable (μ : PMF ℕ)
    (hi : Integrable (fun k : ℕ => (k : ℝ)) μ.toMeasure) :
    mean (intLaw μ) = ∑' k : ℕ, (k : ℝ) * (μ k).toReal := by
  rw [mean, intLaw, integral_map (by fun_prop) (by fun_prop)]
  simp only [Int.cast_natCast]
  rw [PMF.integral_eq_tsum μ _ hi]
  apply tsum_congr
  intro k
  simp only [smul_eq_mul]
  ring

private theorem intLaw_second_of_integrable (μ : PMF ℕ)
    (hi : Integrable (fun k : ℕ => (k : ℝ) ^ 2) μ.toMeasure) :
    (∫ z : ℤ, (z : ℝ) ^ 2 ∂(intLaw μ)) = ∑' k : ℕ, (k : ℝ) ^ 2 * (μ k).toReal := by
  rw [intLaw, integral_map (by fun_prop) (by fun_prop)]
  simp only [Int.cast_natCast]
  rw [PMF.integral_eq_tsum μ _ hi]
  apply tsum_congr
  intro k
  simp only [smul_eq_mul]
  ring

private theorem integrable_pmf_iff_local (μ : PMF ℕ) (f : ℕ → ℝ) :
    Integrable f μ.toMeasure ↔ Summable (fun j => (μ j).toReal * ‖f j‖) := by
  rw [← Measure.sum_smul_dirac μ.toMeasure]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact integrable_sum_dirac_iff (x := fun j : ℕ => j) (c := fun j => μ j) (f := f)
    (fun j => PMF.apply_ne_top μ j)

private noncomputable def geoThird : PMF ℕ :=
  ⟨fun k => ENNReal.ofReal ((2 / 3 : ℝ) * (1 / 3 : ℝ) ^ k),
    ENNReal.summable.hasSum_iff.2 (by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
        ((summable_geometric_of_norm_lt_one
          (by norm_num : ‖(1 / 3 : ℝ)‖ < 1)).mul_left (2 / 3 : ℝ))]
      have h := tsum_geometric_of_norm_lt_one (by norm_num : ‖(1 / 3 : ℝ)‖ < 1)
      have hr : (∑' k : ℕ, (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ k) = 1 := by
        rw [tsum_mul_left, h]
        norm_num
      rw [hr, ENNReal.ofReal_one])⟩

private noncomputable def geoInt : Measure ℤ := intLaw geoThird

private instance : IsProbabilityMeasure geoInt := by
  unfold geoInt
  infer_instance

private theorem geoThird_toReal (k : ℕ) :
    (geoThird k).toReal = (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ k := by
  change (ENNReal.ofReal ((2 / 3 : ℝ) * (1 / 3 : ℝ) ^ k)).toReal = _
  exact ENNReal.toReal_ofReal (by positivity)

private theorem geoThird_integrable : Integrable (fun k : ℕ => (k : ℝ)) geoThird.toMeasure := by
  rw [integrable_pmf_iff_local]
  have h := summable_pow_mul_geometric_of_norm_lt_one 1
    (by norm_num : ‖(1 / 3 : ℝ)‖ < 1)
  simpa only [geoThird_toReal, Real.norm_of_nonneg (Nat.cast_nonneg _), Nat.cast_one,
    pow_one, mul_comm, mul_left_comm, mul_assoc] using h.mul_left (2 / 3 : ℝ)

private theorem geoThird_integrable_sq :
    Integrable (fun k : ℕ => (k : ℝ) ^ 2) geoThird.toMeasure := by
  rw [integrable_pmf_iff_local]
  have h := summable_pow_mul_geometric_of_norm_lt_one 2
    (by norm_num : ‖(1 / 3 : ℝ)‖ < 1)
  simpa only [geoThird_toReal, Real.norm_of_nonneg (sq_nonneg _), mul_comm, mul_left_comm,
    mul_assoc] using
    h.mul_left (2 / 3 : ℝ)

private theorem geoInt_integrable_sq : Integrable (fun z : ℤ => (z : ℝ) ^ 2) geoInt := by
  rw [geoInt, intLaw, integrable_map_measure (by fun_prop) (by fun_prop)]
  exact geoThird_integrable_sq

private theorem geoInt_mean : mean geoInt = 1 / 2 := by
  rw [geoInt, intLaw_mean_of_integrable]
  · have h : (∑' k : ℕ, (k : ℝ) * (geoThird k).toReal) =
        (2 / 3 : ℝ) * ∑' k : ℕ, (k : ℝ) * (1 / 3 : ℝ) ^ k := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro k
      rw [geoThird_toReal]
      ring
    rw [h, tsum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1 / 3 : ℝ)‖ < 1)]
    norm_num
  · exact geoThird_integrable
private theorem geoInt_second : (∫ z : ℤ, (z : ℝ) ^ 2 ∂geoInt) = 1 := by
  rw [geoInt, intLaw_second_of_integrable _ geoThird_integrable_sq]
  have h : (∑' k : ℕ, (k : ℝ) ^ 2 * (geoThird k).toReal) =
      (2 / 3 : ℝ) * ∑' k : ℕ, (k : ℝ) ^ 2 * (1 / 3 : ℝ) ^ k := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    rw [geoThird_toReal]
    ring
  rw [h, tsum_sq_mul_geometric_of_norm_lt_one (by norm_num : ‖(1 / 3 : ℝ)‖ < 1)]
  norm_num

private theorem geoInt_variance : variance geoInt = 3 / 4 := by
  have hint : Integrable (fun z : ℤ => (z : ℝ)) geoInt := by
    rw [geoInt, intLaw, integrable_map_measure (by fun_prop) (by fun_prop)]
    exact geoThird_integrable
  have hvar : variance geoInt = (∫ z : ℤ, (z : ℝ) ^ 2 ∂geoInt) - mean geoInt ^ 2 := by
    unfold variance
    have heq : (fun z : ℤ => ((z : ℝ) - mean geoInt) ^ 2) =
        fun z : ℤ => (z : ℝ) ^ 2 - 2 * mean geoInt * (z : ℝ) + mean geoInt ^ 2 := by
      funext z
      ring
    rw [heq, integral_add (f := fun z : ℤ => (z : ℝ) ^ 2 - 2 * mean geoInt * (z : ℝ))
      (geoInt_integrable_sq.sub (hint.const_mul _)) (integrable_const _),
      integral_sub geoInt_integrable_sq (hint.const_mul _), integral_const_mul]
    simp [mean]
    ring
  rw [hvar, geoInt_second, geoInt_mean]
  norm_num

private noncomputable def geoL : ℝ → ℝ := fun x =>
  (1 / 9 : ℝ) / ((2 / 3 : ℝ) * (2 / 3 + 1 / (3 * x)))

private theorem geoL_eq {x : ℝ} (hx : x ≠ 0) : geoL x = (4 + 2 / x)⁻¹ := by
  by_cases hx' : 1 + 2 * x = 0
  · have hxv : x = -1 / 2 := by linarith
    subst x
    norm_num [geoL]
  · have hx'' : 2 + 4 * x ≠ 0 := by
      intro h
      apply hx'
      linarith
    dsimp [geoL]
    field_simp [hx, hx', hx'']
    rw [show x * 4 + 2 = 2 * (2 * x + 1) by ring]
    field_simp [show 2 * x + 1 ≠ 0 by intro h; apply hx'; linarith]
    ring

private theorem geoL_slowlyVarying : SlowlyVarying geoL := by
  intro c hc
  have hxc : Tendsto (fun x : ℝ => (c * x)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop hc)
  have hA : Tendsto (fun x : ℝ => 4 + 2 / (c * x)) atTop (𝓝 4) := by
    have h := (tendsto_const_nhds (x := (2 : ℝ))).mul hxc
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (4 : ℝ))).add h
  have hB : Tendsto (fun x : ℝ => 4 + 2 / x) atTop (𝓝 4) := by
    have h := (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_inv_atTop_zero
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (4 : ℝ))).add h
  have h := hB.div hA (by norm_num : (4 : ℝ) ≠ 0)
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with x hx
  rw [geoL_eq (mul_ne_zero hc.ne' hx), geoL_eq hx]
  simp only [Pi.div_apply, div_eq_mul_inv, inv_inv]
  ring

private theorem geoInt_gf {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    generatingFunction geoInt s = 2 / (3 - s) := by
  rw [geoInt, intLaw_gf _ ⟨hs.1.le, hs.2.le⟩]
  have hnorm : ‖s / 3‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hs.1.le (by norm_num))]
    linarith [hs.2]
  calc
    (∑' k : ℕ, (geoThird k).toReal * s ^ k) =
        (2 / 3 : ℝ) * ∑' k : ℕ, (s / 3) ^ k := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro k
      rw [geoThird_toReal]
      ring
    _ = (2 / 3 : ℝ) * (1 - s / 3)⁻¹ := by rw [tsum_geometric_of_norm_lt_one hnorm]
    _ = 2 / (3 - s) := by field_simp

private theorem geoInt_stable : IsGeneratingFunctionStable geoInt 2 geoL := by
  constructor
  · exact geoL_slowlyVarying
  · intro s hs
    rw [geoInt_gf hs, geoInt_mean, Real.rpow_two]
    have hs1 : 1 - s ≠ 0 := ne_of_gt (sub_pos.2 hs.2)
    have hL := geoL_eq (one_div_ne_zero hs1)
    rw [hL]
    have hs3 : 3 - s ≠ 0 := ne_of_gt (by linarith [hs.2] : 0 < 3 - s)
    have hs6 : 6 - 2 * s ≠ 0 := ne_of_gt (by linarith [hs.2] : 0 < 6 - 2 * s)
    field_simp [hs1, hs3, hs6]
    rw [show 4 + 2 * (1 - s) = 2 * (3 - s) by ring]
    field_simp [hs3]
    ring

example : Tendsto geoL atTop (𝓝 (1 / 4)) := by
  have h := geoInt_stable.tendsto_of_integrable_sq (intLaw_natural geoThird) geoInt_integrable_sq
  rw [geoInt_variance, geoInt_mean] at h
  norm_num at h ⊢
  exact h

example (n : ℕ) : norming geoInt 2 n = Real.sqrt (3 * n / 8) := by
  rw [norming_eq_sqrt_variance geoInt_integrable_sq, geoInt_variance]
  congr 1
  ring



/-! ### An explicit infinite-variance mixture -/

private noncomputable def stableAtom (α : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then α⁻¹ else if k = 1 then 0 else (-1 : ℝ) ^ k * Ring.choose α k / α

private theorem stableAtom_add_two (α : ℝ) (k : ℕ) :
    stableAtom α (k + 2) = (-1 : ℝ) ^ (k + 2) * Ring.choose α (k + 2) / α := by
  simp [stableAtom]

private theorem alternating_choose_nonneg {α : ℝ} (hα : 1 < α) (hα2 : α < 2)
    {k : ℕ} (hk : 2 ≤ k) : 0 ≤ (-1 : ℝ) ^ k * Ring.choose α k := by
  have hp : 0 ≤ (ascPochhammer ℕ k).smeval (-α) := by
    rw [Polynomial.ascPochhammer_smeval_eq_eval]
    induction k, hk using Nat.le_induction with
    | base =>
      norm_num [ascPochhammer_succ_eval]
      nlinarith
    | succ k hk ih =>
      rw [ascPochhammer_succ_eval]
      have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
      exact mul_nonneg ih (by linarith)
  rw [Ring.choose_eq_smul, smul_eq_mul]
  have h := Polynomial.ascPochhammer_smeval_neg_eq_descPochhammer α k
  have h' : (ascPochhammer ℕ k).smeval (-α) =
      (-1 : ℝ) ^ k * (descPochhammer ℤ k).smeval α := by
    simpa [Int.negOnePow, Units.smul_def] using h
  calc
    0 ≤ ((k.factorial : ℝ)⁻¹ * (ascPochhammer ℕ k).smeval (-α)) :=
      mul_nonneg (by positivity) hp
    _ = (-1 : ℝ) ^ k * ((k.factorial : ℝ)⁻¹ * (descPochhammer ℤ k).smeval α) := by
      rw [h']
      ring

private theorem stableAtom_nonneg {α : ℝ} (hα : 1 < α) (hα2 : α < 2) (k : ℕ) :
    0 ≤ stableAtom α k := by
  rcases k with _ | _ | k
  · simp [stableAtom, inv_nonneg, (show 0 ≤ α by linarith)]
  · simp [stableAtom]
  · rw [stableAtom_add_two]
    exact div_nonneg (alternating_choose_nonneg hα hα2 (Nat.le_add_left 2 k))
      (by linarith)

private theorem stableAtom_hasSum {α : ℝ} (hα : α ≠ 0) {x : ℝ} (hx : ‖x‖ < 1) :
    HasSum (fun k => stableAtom α k * x ^ k) (x + (1 - x) ^ α / α) := by
  have hx' : ‖-x‖ < 1 := by simpa
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := α)).hasSum
    (y := -x) (by
      simpa [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm] using! hx')
  simp only [binomialSeries, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] at h
  have h' := h.mul_left α⁻¹
  convert h'.add (hasSum_ite_eq 1 x) using 1
  · ext (_ | _ | k)
    · simp [stableAtom]
    · simp [stableAtom, hα]
    · rw [stableAtom_add_two]
      rw [neg_pow]
      simp only [show k + 2 ≠ 1 by omega, ↓reduceIte, add_zero]
      ring
  · simp only [sub_eq_add_neg]
    field_simp
    ring

private theorem hasSum_one_of_power_series_nonneg {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k)
    {A : ℝ → ℝ} (hA : ∀ x ∈ Ioo (0 : ℝ) 1, HasSum (fun k => p k * x ^ k) (A x))
    (hbound : ∀ x ∈ Ioo (0 : ℝ) 1, A x ≤ 1) (hlim : Tendsto A (𝓝[<] 1) (𝓝 1)) :
    HasSum p 1 := by
  have hs : Summable p := by
    apply summable_of_sum_range_le hp
    intro N
    have ht : Tendsto (fun x : ℝ => ∑ k ∈ Finset.range N, p k * x ^ k)
        (𝓝[<] 1) (𝓝 (∑ k ∈ Finset.range N, p k)) := by
      have hc : Continuous (fun x : ℝ => ∑ k ∈ Finset.range N, p k * x ^ k) := by
        apply continuous_finsetSum
        intro k hk
        exact continuous_const.mul (continuous_id.pow k)
      have ht' : Tendsto (fun x : ℝ => ∑ k ∈ Finset.range N, p k * x ^ k)
          (𝓝 1) (𝓝 (∑ k ∈ Finset.range N, p k)) := by
        simpa only [one_pow, mul_one] using hc.tendsto 1
      exact ht'.mono_left nhdsWithin_le_nhds
    apply le_of_tendsto ht
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
    calc
      (∑ k ∈ Finset.range N, p k * x ^ k) ≤ ∑' k, p k * x ^ k :=
        (hA x hx).summable.sum_le_tsum _ fun k _ => mul_nonneg (hp k) (pow_nonneg hx.1.le k)
      _ = A x := (hA x hx).tsum_eq
      _ ≤ 1 := hbound x hx
  have hab := Real.tendsto_tsum_powerSeries_nhdsWithin_lt hs.hasSum.tendsto_sum_nat
  have heq : Tendsto (fun x : ℝ => ∑' k, p k * x ^ k) (𝓝[<] 1) (𝓝 1) := by
    apply hlim.congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
    exact (hA x hx).tsum_eq.symm
  have ht : ∑' k, p k = 1 := tendsto_nhds_unique hab heq
  exact ht ▸ hs.hasSum

private theorem stableAtom_hasSum_one {α : ℝ} (hα : 1 < α) (hα2 : α < 2) :
    HasSum (stableAtom α) 1 := by
  apply hasSum_one_of_power_series_nonneg (stableAtom_nonneg hα hα2)
    (fun x hx => stableAtom_hasSum (by linarith) (by
      rw [Real.norm_eq_abs, abs_of_pos hx.1]
      exact hx.2))
  · intro x hx
    have hp : (1 - x) ^ α ≤ 1 - x := by
      calc
        (1 - x) ^ α ≤ (1 - x) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge
          (sub_pos.2 hx.2) (sub_le_self 1 hx.1.le) (by linarith)
        _ = 1 - x := Real.rpow_one _
    have hdiv : (1 - x) ^ α / α ≤ 1 - x := by
      apply (div_le_iff₀ (by linarith)).2
      calc
        (1 - x) ^ α ≤ 1 - x := hp
        _ ≤ (1 - x) * α := by nlinarith [sub_pos.2 hx.2]
    linarith
  · have hp : ContinuousAt (fun x : ℝ => (1 - x) ^ α) 1 :=
      (continuousAt_const.sub continuousAt_id).rpow_const (Or.inr (by linarith))
    convert (continuousAt_id.add (hp.div_const α)).tendsto.mono_left
      nhdsWithin_le_nhds using 1
    · ext x
      rfl
    · norm_num [Real.zero_rpow (by linarith : α ≠ 0), (by linarith : α ≠ 0)]

private theorem choose_mul_succ (α : ℝ) (n : ℕ) :
    (n + 1 : ℝ) * Ring.choose α (n + 1) = α * Ring.choose (α - 1) n := by
  have hp : (descPochhammer ℤ (n + 1)).smeval α =
      α * (descPochhammer ℤ n).smeval (α - 1) := by
    simp only [Polynomial.descPochhammer_smeval_eq_ascPochhammer, Nat.cast_add, Nat.cast_one]
    rw [show α - (n + 1 : ℝ) + 1 = α - n by ring,
      show α - 1 - (n : ℝ) + 1 = α - n by ring]
    rw [Polynomial.ascPochhammer_smeval_eq_eval, ascPochhammer_succ_eval,
      ← Polynomial.ascPochhammer_smeval_eq_eval]
    ring
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, smul_eq_mul, hp, Nat.factorial_succ]
  push_cast
  have hfact : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp [hfact]
  symm
  simp only [smul_eq_mul, one_div]
  field_simp [hfact]

private theorem stableAtom_moment_hasSum {α : ℝ} (hα : α ≠ 0) {x : ℝ} (hx : ‖x‖ < 1) :
    HasSum (fun k : ℕ => (k : ℝ) * stableAtom α k * x ^ k)
      (x * (1 - (1 - x) ^ (α - 1))) := by
  have hx' : ‖-x‖ < 1 := by simpa
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := α - 1)).hasSum
    (y := -x) (by
      simpa [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm] using! hx')
  simp only [binomialSeries, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] at h
  have htail := (h.mul_right (-x)).add (hasSum_ite_eq 0 x)
  simp only [zero_add, sub_eq_add_neg] at htail
  let q : ℕ → ℝ := fun k => (k : ℝ) * stableAtom α k * x ^ k
  change HasSum q (x * (1 - (1 - x) ^ (α - 1)))
  have htail' : HasSum (fun k : ℕ => q (k + 1)) ((1 - x) ^ (α - 1) * (-x) + x) := by
    dsimp only [q]
    refine htail.congr_fun (fun k => ?_)
    rcases k with _ | k
    · simp [stableAtom]
    · rw [stableAtom_add_two]
      simp only [Nat.cast_add, Nat.cast_one]
      have hc := choose_mul_succ α (k + 1)
      simp only [Nat.cast_add, Nat.cast_one] at hc
      rw [neg_pow]
      simp only [show k + 1 ≠ 0 by omega, ↓reduceIte, add_zero]
      simp only [sub_eq_add_neg] at hc ⊢
      calc
        _ = ((-1 : ℝ) ^ (k + 2) * x ^ (k + 2)) *
            (((k : ℝ) + 1 + 1) * Ring.choose α (k + 2) / α) := by ring
        _ = ((-1 : ℝ) ^ (k + 2) * x ^ (k + 2)) * Ring.choose (α + -1) (k + 1) := by
          rw [hc]
          field_simp [hα]
        _ = _ := by ring
  rw [show x * (1 - (1 - x) ^ (α - 1)) = (1 - x) ^ (α - 1) * (-x) + x by ring]
  simp only [sub_eq_add_neg]
  have hfinal := htail'.zero_add
  simp only [sub_eq_add_neg] at hfinal ⊢
  simpa only [q, Nat.cast_zero, zero_mul, zero_add] using hfinal

private theorem stableAtom_moment_hasSum_one {α : ℝ} (hα : 1 < α) (hα2 : α < 2) :
    HasSum (fun k : ℕ => (k : ℝ) * stableAtom α k) 1 := by
  have hq : ∀ k : ℕ, 0 ≤ (k : ℝ) * stableAtom α k := fun k =>
    mul_nonneg (Nat.cast_nonneg _) (stableAtom_nonneg hα hα2 k)
  apply hasSum_one_of_power_series_nonneg hq
    (fun x hx => stableAtom_moment_hasSum (x := x) (by linarith) (by
      rw [Real.norm_eq_abs, abs_of_pos hx.1]
      exact hx.2))
  · intro x hx
    have hp : (1 - x) ^ (α - 1) ≤ 1 := Real.rpow_le_one
      (sub_nonneg.2 hx.2.le) (sub_le_self 1 hx.1.le) (by linarith)
    calc
      x * (1 - (1 - x) ^ (α - 1)) ≤ x * 1 :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (Real.rpow_nonneg
          (sub_nonneg.2 hx.2.le) _)) hx.1.le
      _ = x := mul_one x
      _ ≤ 1 := hx.2.le
  · have hp : ContinuousAt (fun x : ℝ => (1 - x) ^ (α - 1)) 1 :=
      (continuousAt_const.sub continuousAt_id).rpow_const (Or.inr (by linarith))
    convert (continuousAt_id.mul (continuousAt_const.sub hp)).tendsto.mono_left
      nhdsWithin_le_nhds using 1
    · ext x
      rfl
    · norm_num [Real.zero_rpow (by linarith : α - 1 ≠ 0)]

private noncomputable def mixtureAtom (k : ℕ) : ℝ :=
  (if k = 0 then 1 / 2 else 0) + (1 / 2 : ℝ) * stableAtom (3 / 2 : ℝ) k

private theorem mixtureAtom_nonneg (k : ℕ) : 0 ≤ mixtureAtom k := by
  unfold mixtureAtom
  positivity [stableAtom_nonneg (by norm_num : (1 : ℝ) < 3 / 2)
    (by norm_num : (3 / 2 : ℝ) < 2) k]

private theorem mixture_hasSum : HasSum mixtureAtom 1 := by
  have hs := (stableAtom_hasSum_one (by norm_num : (1 : ℝ) < 3 / 2)
    (by norm_num : (3 / 2 : ℝ) < 2)).mul_left (1 / 2 : ℝ)
  convert (hasSum_ite_eq 0 (1 / 2 : ℝ)).add hs using 1
  · ext k
    rfl
  · norm_num

private theorem mixture_moment_hasSum :
    HasSum (fun k : ℕ => (k : ℝ) * mixtureAtom k) (1 / 2) := by
  have hs := (stableAtom_moment_hasSum_one (by norm_num : (1 : ℝ) < 3 / 2)
    (by norm_num : (3 / 2 : ℝ) < 2)).mul_left (1 / 2 : ℝ)
  convert hs using 1
  · ext (_ | k)
    · simp [mixtureAtom]
    · simp [mixtureAtom]
      ring
  · norm_num

private theorem mixture_gf_hasSum {x : ℝ} (hx : ‖x‖ < 1) :
    HasSum (fun k => mixtureAtom k * x ^ k)
      ((1 + x) / 2 + (1 - x) ^ (3 / 2 : ℝ) / 3) := by
  have hs := (stableAtom_hasSum (α := (3 / 2 : ℝ)) (by norm_num) hx).mul_left (1 / 2 : ℝ)
  have hd : HasSum (fun k : ℕ => (if k = 0 then 1 / 2 else 0) * x ^ k) (1 / 2 : ℝ) := by
    convert hasSum_ite_eq 0 (1 / 2 : ℝ) using 1
    ext (_ | k) <;> simp
  convert hd.add hs using 1
  · ext k
    simp only [mixtureAtom, add_mul, mul_assoc]
  · ring

private noncomputable def mixturePMF : PMF ℕ :=
  ⟨fun k => ENNReal.ofReal (mixtureAtom k), ENNReal.summable.hasSum_iff.2 (by
    rw [← ENNReal.ofReal_tsum_of_nonneg mixtureAtom_nonneg mixture_hasSum.summable,
      mixture_hasSum.tsum_eq, ENNReal.ofReal_one])⟩

private theorem mixturePMF_toReal (k : ℕ) : (mixturePMF k).toReal = mixtureAtom k :=
  ENNReal.toReal_ofReal (mixtureAtom_nonneg k)

private noncomputable def mixtureInt : Measure ℤ := intLaw mixturePMF

private instance : IsProbabilityMeasure mixtureInt := by
  unfold mixtureInt
  infer_instance

private theorem mixture_integrable :
    Integrable (fun k : ℕ => (k : ℝ)) mixturePMF.toMeasure := by
  rw [integrable_pmf_iff_local]
  apply mixture_moment_hasSum.summable.congr
  intro k
  simp only [mixturePMF_toReal, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  ring

private theorem mixture_mean : mean mixtureInt = 1 / 2 := by
  rw [mixtureInt, intLaw_mean_of_integrable _ mixture_integrable]
  calc
    (∑' k : ℕ, (k : ℝ) * (mixturePMF k).toReal) =
      ∑' k : ℕ, (k : ℝ) * mixtureAtom k := by
      apply tsum_congr
      intro k
      rw [mixturePMF_toReal]
    _ = 1 / 2 := mixture_moment_hasSum.tsum_eq

private theorem mixture_gf {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    generatingFunction mixtureInt s = (1 + s) / 2 + (1 - s) ^ (3 / 2 : ℝ) / 3 := by
  rw [mixtureInt, intLaw_gf _ ⟨hs.1.le, hs.2.le⟩]
  calc
    (∑' k : ℕ, (mixturePMF k).toReal * s ^ k) = ∑' k : ℕ, mixtureAtom k * s ^ k := by
      apply tsum_congr
      intro k
      rw [mixturePMF_toReal]
    _ = (1 + s) / 2 + (1 - s) ^ (3 / 2 : ℝ) / 3 := by
      apply HasSum.tsum_eq
      apply mixture_gf_hasSum
      rw [Real.norm_eq_abs, abs_of_pos hs.1]
      exact hs.2

private theorem mixture_stable : IsGeneratingFunctionStable mixtureInt (3 / 2 : ℝ)
    (fun _ => 1 / 3) := by
  constructor
  · intro c hc
    simp
  · intro s hs
    rw [mixture_gf hs, mixture_mean]
    ring

private theorem mixture_not_integrable_sq :
    ¬ Integrable (fun z : ℤ => (z : ℝ) ^ 2) mixtureInt := by
  intro hs
  have h := mixture_stable.eq_two_of_integrable_sq (intLaw_natural mixturePMF) hs
  norm_num at h

example : mean mixtureInt = 1 / 2 ∧
    ∀ s ∈ Ioo (0 : ℝ) 1, generatingFunction mixtureInt s =
      1 - 1 / 2 + (1 / 2) * s + (1 - s) ^ (3 / 2 : ℝ) * (1 / 3 : ℝ) := by
  refine ⟨mixture_mean, fun s hs => ?_⟩
  rw [mixture_gf hs]
  ring


private noncomputable def thirdScale : ℕ → ℝ := fun n => (n / 3 : ℝ) ^ (2 / 3 : ℝ)

private theorem thirdScale_exact (n : ℕ) :
    thirdScale n ^ (3 / 2 : ℝ) = (n : ℝ) * (1 / 3 : ℝ) := by
  unfold thirdScale
  rw [← Real.rpow_mul (by positivity : 0 ≤ (n : ℝ) / 3)]
  norm_num
  ring

private theorem thirdScale_tendsto : Tendsto thirdScale atTop atTop := by
  apply tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3) |>.comp
  exact tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)

private theorem thirdScale_isEquivalent :
    Asymptotics.IsEquivalent atTop (fun n => thirdScale n ^ (3 / 2 : ℝ))
      (fun n => (n : ℝ) * (1 / 3 : ℝ)) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
  change 1 = thirdScale n ^ (3 / 2 : ℝ) / ((n : ℝ) * (1 / 3 : ℝ))
  rw [thirdScale_exact]
  simp [hn]

private theorem thirdScale_not_integrable_sq (ν : Measure ℤ) :
    (3 / 2 : ℝ) = 2 → ¬ Integrable (fun z : ℤ => (z : ℝ) ^ 2) ν := by
  norm_num

private theorem thirdScale_iff (ν : Measure ℤ) (hgf : IsGeneratingFunctionStable ν
    (3 / 2 : ℝ) (fun _ => 1 / 3)) :
    (Tendsto (fun n : ℕ => (n : ℝ) *
        (generatingFunction ν (1 - (thirdScale n)⁻¹) - 1 + mean ν * (thirdScale n)⁻¹))
        atTop (𝓝 1)) ↔
      Asymptotics.IsEquivalent atTop (fun n => thirdScale n ^ (3 / 2 : ℝ))
        (fun n => (n : ℝ) * (1 / 3 : ℝ)) := by
  exact (hgf.rpow_isEquivalent_iff thirdScale_tendsto).symm

example (ν : Measure ℤ) (hgf : IsGeneratingFunctionStable ν (3 / 2 : ℝ) (fun _ => 1 / 3)) :
    Tendsto (fun n : ℕ => (n : ℝ) *
      (generatingFunction ν (1 - (thirdScale n)⁻¹) - 1 + mean ν * (thirdScale n)⁻¹))
      atTop (𝓝 1) := by
  exact (thirdScale_iff ν hgf).2 thirdScale_isEquivalent

example (ν : Measure ℤ) (hgf : IsGeneratingFunctionStable ν (3 / 2 : ℝ) (fun _ => 1 / 3))
    (hD : Tendsto (fun n : ℕ => (n : ℝ) *
      (generatingFunction ν (1 - (thirdScale n)⁻¹) - 1 + mean ν * (thirdScale n)⁻¹))
      atTop (𝓝 1)) :
    Asymptotics.IsEquivalent atTop (fun n => thirdScale n ^ (3 / 2 : ℝ))
      (fun n => (n : ℝ) * (1 / 3 : ℝ)) := by
  exact (thirdScale_iff ν hgf).1 hD

example (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hgf : IsGeneratingFunctionStable ν (3 / 2 : ℝ) (fun _ => 1 / 3))
    (hnat : ν {z : ℤ | z < 0} = 0) :
    Tendsto (fun n : ℕ => (n : ℝ) * (centeredLaplace ν (1 / thirdScale n) - 1)) atTop
      (𝓝 ((1 : ℝ) ^ (3 / 2 : ℝ))) := by
  exact hgf.tendsto_centeredLaplace hnat (by norm_num) (thirdScale_not_integrable_sq ν)
    thirdScale_tendsto thirdScale_isEquivalent one_pos

example (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hgf : IsGeneratingFunctionStable ν (3 / 2 : ℝ) (fun _ => 1 / 3))
    (hnat : ν {z : ℤ | z < 0} = 0) :
    IsStableAttracted ν (3 / 2 : ℝ) (mean ν) thirdScale := by
  exact hgf.isStableAttracted hnat (by norm_num) (thirdScale_not_integrable_sq ν)
    thirdScale_tendsto thirdScale_isEquivalent

example (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hgf : IsGeneratingFunctionStable ν (3 / 2 : ℝ) (fun _ => 1 / 3))
    (hnat : ν {z : ℤ | z < 0} = 0) :
    Tendsto (fun n => norming ν (3 / 2 : ℝ) n / thirdScale n) atTop (𝓝 1) := by
  exact hgf.tendsto_norming_div hnat (by norm_num) (thirdScale_not_integrable_sq ν)
    thirdScale_tendsto thirdScale_isEquivalent

example (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hgf : IsGeneratingFunctionStable ν (3 / 2 : ℝ) (fun _ => 1 / 3))
    (hnat : ν {z : ℤ | z < 0} = 0) :
    Tendsto (norming ν (3 / 2 : ℝ)) atTop atTop ∧
      Asymptotics.IsEquivalent atTop (fun n => norming ν (3 / 2 : ℝ) n ^ (3 / 2 : ℝ))
        (fun n => (n : ℝ) * (1 / 3 : ℝ)) := by
  simpa using hgf.norming_rpow_isEquivalent hnat (by norm_num)
    (thirdScale_not_integrable_sq ν)


example :
    Tendsto (fun n : ℕ => (n : ℝ) *
      (generatingFunction mixtureInt (1 - (thirdScale n)⁻¹) - 1 +
        mean mixtureInt * (thirdScale n)⁻¹)) atTop (𝓝 1) ∧
      (Tendsto (fun n : ℕ => (n : ℝ) *
        (generatingFunction mixtureInt (1 - (thirdScale n)⁻¹) - 1 +
          mean mixtureInt * (thirdScale n)⁻¹)) atTop (𝓝 1) →
        Asymptotics.IsEquivalent atTop (fun n => thirdScale n ^ (3 / 2 : ℝ))
          (fun n => (n : ℝ) * (1 / 3 : ℝ))) := by
  exact ⟨(thirdScale_iff mixtureInt mixture_stable).2 thirdScale_isEquivalent,
    (thirdScale_iff mixtureInt mixture_stable).1⟩

example : Tendsto (fun n : ℕ => (n : ℝ) *
    (centeredLaplace mixtureInt (1 / thirdScale n) - 1)) atTop
    (𝓝 ((1 : ℝ) ^ (3 / 2 : ℝ))) := by
  exact mixture_stable.tendsto_centeredLaplace (intLaw_natural mixturePMF) (by norm_num)
    (thirdScale_not_integrable_sq mixtureInt) thirdScale_tendsto thirdScale_isEquivalent one_pos

example : IsStableAttracted mixtureInt (3 / 2 : ℝ) (mean mixtureInt) thirdScale := by
  exact mixture_stable.isStableAttracted (intLaw_natural mixturePMF) (by norm_num)
    (thirdScale_not_integrable_sq mixtureInt) thirdScale_tendsto thirdScale_isEquivalent

example : Tendsto (fun n => norming mixtureInt (3 / 2 : ℝ) n / thirdScale n) atTop (𝓝 1) := by
  exact mixture_stable.tendsto_norming_div (intLaw_natural mixturePMF) (by norm_num)
    (thirdScale_not_integrable_sq mixtureInt) thirdScale_tendsto thirdScale_isEquivalent

example : Tendsto (norming mixtureInt (3 / 2 : ℝ)) atTop atTop ∧
    Asymptotics.IsEquivalent atTop (fun n => norming mixtureInt (3 / 2 : ℝ) n ^ (3 / 2 : ℝ))
      (fun n => (n : ℝ) * (1 / 3 : ℝ)) := by
  simpa using mixture_stable.norming_rpow_isEquivalent (intLaw_natural mixturePMF)
    (by norm_num) (thirdScale_not_integrable_sq mixtureInt)


open BGW.Probability
open BGW.Probability.RandomWalk (HasSpan)
open BGWTest.CriticalDriftSourceNormingNarrow.Fixtures
open BGWTest.CriticalDriftSourceNormingNarrow.TiltFixtures
private theorem choose_successor (α : ℝ) (k : ℕ) :
    (k + 1 : ℝ) * Ring.choose α (k + 1) = (α - k) * Ring.choose α k := by
  simp only [Ring.choose_eq_smul, Nat.factorial_succ, descPochhammer_succ_right,
    Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
    Polynomial.smeval_natCast, smul_eq_mul]
  push_cast
  field_simp
  ring
private theorem stableAtom_pos (α : ℝ) (hα : 1 < α) (hα2 : α < 2)
    (k : ℕ) (hk : 2 ≤ k) : 0 < stableAtom α k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  rw [stableAtom_add_two]
  exact div_pos (alternating_choose_pos hα hα2 (by omega)) (by linarith)
private theorem stableAtom_step (α : ℝ) (hα : 1 < α) (hα2 : α < 2) (k : ℕ) :
    stableAtom α (k + 3) = -((α - (k + 2 : ℕ)) / (k + 3 : ℕ)) * stableAtom α (k + 2) := by
  have hc := choose_successor α (k + 2)
  rw [stableAtom_add_two α (k + 1), stableAtom_add_two α k]
  push_cast at hc ⊢
  have hα0 : α ≠ 0 := by linarith
  field_simp [hα0]
  ring_nf at hc ⊢
  linear_combination (-1 : ℝ) * (-1 : ℝ) ^ k * hc
private theorem stableAtom_ratio (α : ℝ) (hα : 1 < α) (hα2 : α < 2) (k : ℕ) :
    stableAtom α (k + 3) / stableAtom α (k + 2) =
      ((k : ℝ) + 2 - α) / ((k : ℝ) + 3) := by
  have hd := (stableAtom_pos α hα hα2 (k + 2) (by omega)).ne'
  rw [stableAtom_step α hα hα2 k]
  push_cast
  field_simp [hd]
  ring
private theorem mixtureAtom_pos (k : ℕ) (hk : k ≠ 1) : 0 < mixtureAtom k := by
  by_cases hk0 : k = 0
  · norm_num [mixtureAtom, stableAtom, hk0]
  have hk2 : 2 ≤ k := by omega
  have hpos := stableAtom_pos (3 / 2 : ℝ) (by norm_num) (by norm_num) k hk2
  simp only [mixtureAtom, hk0, ↓reduceIte, zero_add]
  positivity
private theorem mixtureAtom_two_le {k : ℕ} (hk : 2 ≤ k) :
    mixtureAtom k = (1 / 2 : ℝ) * stableAtom (3 / 2 : ℝ) k := by
  simp only [mixtureAtom, show k ≠ 0 by omega, ↓reduceIte, zero_add]
private theorem mixture_weight_pos (k : ℕ) (hk : k ≠ 1) : 0 < stepWeights mixturePMF k :=
  weight_pos_of_toReal_pos (by simpa only [mixturePMF_toReal] using mixtureAtom_pos k hk)
private theorem mixture_span : HasSpan (stepIntegerMeasure mixturePMF) 1 := by
  have ha (k : ℕ) (hk : k ≠ 1) : stepIntegerMeasure mixturePMF {(k : ℤ)} ≠ 0 := by
    rw [stepIntegerMeasure, Measure.map_apply (measurable_of_countable _)
      (measurableSet_singleton _)]
    have he : (fun j : ℕ => (j : ℤ)) ⁻¹' {(k : ℤ)} = {k} := by ext j; simp
    rw [he, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    intro h
    have hz : (mixturePMF k).toReal = 0 := by rw [h]; rfl
    exact (mixtureAtom_pos k hk).ne' (by simpa only [mixturePMF_toReal] using hz)
  refine ⟨by norm_num, ⟨0, ae_of_all _ (fun z => by simp)⟩, ?_⟩
  rintro d ⟨b, hb⟩
  have h0 := (ae_iff_of_countable.mp hb) 0 (ha 0 (by omega))
  have h2 := (ae_iff_of_countable.mp hb) 2 (ha 2 (by omega))
  have h3 := (ae_iff_of_countable.mp hb) 3 (ha 3 (by omega))
  have h := dvd_sub h3 h2
  norm_num at h
  exact_mod_cast h
private theorem mixture_tilt_stable : IsGeneratingFunctionStable
    (stepIntegerMeasure (normalizedTiltAt (stepWeights mixturePMF) 1
      (unitMass_ne_zero mixturePMF) (unitMass_ne_top mixturePMF))) (3 / 2 : ℝ)
    (fun _ => 1 / 3) := by
  rw [normalized_unitTilt]
  exact mixture_stable
private theorem mixture_tilt_span : HasSpan (stepIntegerMeasure
    (normalizedTiltAt (stepWeights mixturePMF) 1
      (unitMass_ne_zero mixturePMF) (unitMass_ne_top mixturePMF))) 1 := by
  rw [normalized_unitTilt]
  exact mixture_span
private theorem mixture_stepMean : stepMean mixturePMF = 1 / 2 := by
  unfold stepMean
  calc
    (∑' k : ℕ, (k : ℝ) * (mixturePMF k).toReal) =
        ∑' k : ℕ, (k : ℝ) * mixtureAtom k := by
      apply tsum_congr
      intro k
      rw [mixturePMF_toReal]
    _ = 1 / 2 := mixture_moment_hasSum.tsum_eq
private theorem mixture_radius : ((1 : ℝ≥0) : ℝ≥0∞) =
    (FormalMultilinearSeries.ofScalars ℂ (fun k => (stepWeights mixturePMF k : ℂ))).radius := by
  symm
  apply FormalMultilinearSeries.ofScalars_radius_eq_of_tendsto (E := ℂ)
    (c := fun k => (stepWeights mixturePMF k : ℂ)) (r := 1) one_ne_zero
  have hnorm (k : ℕ) : ‖(stepWeights mixturePMF k : ℂ)‖ = mixtureAtom k := by
    calc
      ‖(stepWeights mixturePMF k : ℂ)‖ = (stepWeights mixturePMF k : ℝ) :=
        Complex.norm_of_nonneg (NNReal.coe_nonneg _)
      _ = mixtureAtom k := mixturePMF_toReal k
  have hshift : Tendsto (fun k : ℕ => ‖(stepWeights mixturePMF (k + 3) : ℂ)‖ /
      ‖(stepWeights mixturePMF (k + 4) : ℂ)‖) atTop (𝓝 1) := by
    have hexact (k : ℕ) : ‖(stepWeights mixturePMF (k + 3) : ℂ)‖ /
        ‖(stepWeights mixturePMF (k + 4) : ℂ)‖ =
          ((k : ℝ) + 4) / ((k : ℝ) + 3 - 3 / 2) := by
      rw [hnorm, hnorm, mixtureAtom_two_le (by omega : 2 ≤ k + 3),
        mixtureAtom_two_le (by omega : 2 ≤ k + 4)]
      have hi := congrArg (fun y : ℝ => y⁻¹)
        (stableAtom_ratio (3 / 2 : ℝ) (by norm_num) (by norm_num) (k + 1))
      rw [inv_div] at hi
      rw [mul_div_mul_left _ _ (by norm_num : (1 / 2 : ℝ) ≠ 0)]
      convert hi using 1
      field_simp
      ring_nf
      field_simp [show (3 : ℝ) + (k : ℝ) * 2 ≠ 0 by positivity]
      push_cast
      ring
    have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hnum : Tendsto (fun n : ℕ => 1 + (3 - 3 / 2 : ℝ) / n) atTop (𝓝 1) := by
      simpa only [div_eq_mul_inv, add_zero, mul_zero] using tendsto_const_nhds.add
        ((tendsto_const_nhds (x := (3 - 3 / 2 : ℝ))).mul hinv)
    have hden : Tendsto (fun n : ℕ => 1 + (4 : ℝ) / n) atTop (𝓝 1) := by
      simpa only [div_eq_mul_inv, add_zero, mul_zero] using tendsto_const_nhds.add
        ((tendsto_const_nhds (x := (4 : ℝ))).mul hinv)
    have hdiv := hden.div hnum (by norm_num)
    norm_num at hdiv
    apply hdiv.congr'
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
    rw [hexact]
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    dsimp only [Pi.div_apply]
    have hn2 : (3 : ℝ) + (n : ℝ) * 2 ≠ 0 := by positivity
    have hn3 : 2 * ((n : ℝ) + 3) - 3 ≠ 0 := by
      have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      nlinarith
    field_simp [hn0, hn2, hn3]
    ring
  exact (tendsto_add_atTop_iff_nat 3).mp (by
    exact_mod_cast hshift)
private theorem thirdScale_strictMono : StrictMono thirdScale := by
  intro a b hab
  apply Real.rpow_lt_rpow (by positivity) _ (by norm_num)
  gcongr
private noncomputable def swappedScale : ℕ → ℝ := swapScale thirdScale
private theorem swappedScale_top : Tendsto swappedScale atTop atTop :=
  swapScale_tendsto thirdScale_tendsto
private theorem swappedScale_not_monotone : ¬ Monotone swappedScale :=
  swapScale_not_monotone thirdScale_strictMono
private theorem swappedScale_relation :
    Asymptotics.IsEquivalent atTop (fun n => swappedScale n ^ (3 / 2 : ℝ))
      (fun n => (n : ℝ) * (1 / 3 : ℝ)) := swapScale_isEquivalent thirdScale_isEquivalent
private noncomputable def swappedEndpoint : ℕ → ℕ := cleanedEndpoint swappedScale
private theorem swappedEndpoint_pos (n : ℕ) :
    0 < WeightedBridge.normalizer (stepWeights mixturePMF) n (swappedEndpoint n) := by
  apply normalizer_pos_of_ne_one _ (fun k hk => mixture_weight_pos k hk)
  · intro hn
    simp [swappedEndpoint, cleanedEndpoint, hn]
  · exact cleanedEndpoint_ne_one _ _
private theorem swappedEndpoint_hx : Tendsto (fun n => ((swappedEndpoint n : ℝ) -
    n * stepMean mixturePMF) / swappedScale n) atTop (𝓝 1) := by
  rw [mixture_stepMean]
  exact cleanedEndpoint_limit swappedScale_top
example : ¬ Monotone swappedScale := swappedScale_not_monotone
example : Tendsto (fun n => weightedMovingBridgeLaw (stepWeights mixturePMF) swappedEndpoint
    swappedScale n (swappedEndpoint_pos n)) atTop
    (𝓝 (centeredStableBridgeLaw (3 / 2 : ℝ) 1)) := by
  exact criticalDriftWeightedBridge_tendsto_of_isGeneratingFunctionStable (stepWeights mixturePMF)
    1 zero_lt_one (unitMass_ne_zero mixturePMF) (unitMass_ne_top mixturePMF) mixture_radius
    (by norm_num) mixture_tilt_stable (thirdScale_not_integrable_sq _) mixture_tilt_span
    swappedScale_top swappedScale_relation swappedEndpoint
    (by simpa only [normalized_unitTilt] using swappedEndpoint_hx) swappedEndpoint_pos
example : Tendsto (fun n => weightedSquaredIncrementSumLaw (stepWeights mixturePMF)
    swappedEndpoint swappedScale n (swappedEndpoint_pos n)) atTop
    (𝓝 ((centeredStableBridgeLaw (3 / 2 : ℝ) 1).map jumpSquareSum)) := by
  exact criticalDriftWeightedSquaredIncrementSum_tendsto_of_isGeneratingFunctionStable
    (stepWeights mixturePMF) 1 zero_lt_one (unitMass_ne_zero mixturePMF)
    (unitMass_ne_top mixturePMF) mixture_radius ⟨by norm_num, by norm_num⟩ mixture_tilt_stable
    mixture_tilt_span swappedScale_top swappedScale_relation swappedEndpoint
    (by simpa only [normalized_unitTilt] using swappedEndpoint_hx) swappedEndpoint_pos
example (w : ℕ → ℝ≥0) (q : ℝ≥0) (hq0 hqtop) :
    generatingFunction (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop)) 1 = 1 :=
  tilt_identity_one w q hq0 hqtop
example : generatingFunction (stepIntegerMeasure
    (normalizedTiltAt bernoulliWeight 2 bernoulli_hq0 bernoulli_hqtop)) (1 / 2 : ℝ) = 3 / 4 :=
  tilt_identity_bernoulli
example : generatingFunction (stepIntegerMeasure
    (normalizedTiltAt zeroWeight 0 zero_hq0 zero_hqtop)) (1 / 2 : ℝ) = 1 :=
  tilt_identity_zero
example : Tendsto (fun n => weightedMovingBridgeLaw w₄ x₄ r₄ n (hpos₄ n)) atTop
    (𝓝 (centeredStableBridgeLaw 2 1)) := limit₄
end BGWTest.CriticalDriftSourceNormingNarrow
