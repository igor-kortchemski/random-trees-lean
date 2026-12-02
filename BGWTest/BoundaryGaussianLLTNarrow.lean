/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.StableTrees.Attraction.BoundaryGaussianLLT
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Narrow consumer for the boundary Gaussian local limit theorem

This consumer checks the public scale-first interface, without importing any implementation
helpers, and applies both theorems to the finite-variance test fixture: the
span-one geometric law with parameter `1/3`, the endpoints `⌊n/2 - n^(2/3)⌋₊` and the explicit
geometric tilts `3 x n / (n + x n)`.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Asymptotics Topology ENNReal NNReal BigOperators

namespace BGW.Probability.BridgeConvergence

open BGW.Analysis.RegularVariation BGW.Probability.RandomWalk BGW.StableTrees.Attraction

example : boundaryScale = fun α lam eps n => Real.sqrt ((α - 1) * |lam n| / eps n) := rfl

example := @boundaryScale_asymp

example (μ : PMF ℕ) (α : ℝ) (L : ℝ → ℝ) (b lam : ℕ → ℝ) (x : ℕ → ℕ)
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
      (x n : ℝ) = (n : ℝ) * mean (stepIntegerMeasure μ) + lam n) :
    Asymptotics.IsEquivalent atTop
      (fun n => boundaryScale α lam (fun n => 1 - b n) n ^ 2)
      (fun n => (n : ℝ) * stepVariance (movingStepLaw μ (fun n => Real.log (b n)) hθ n)) ∧
    UniformGaussianLLT (movingStepLaw μ (fun n => Real.log (b n)) hθ)
      (boundaryScale α lam (fun n => 1 - b n)) x :=
  ⟨boundaryScale_asymp μ α L b lam x hθ hgf hα hspan hlr hln hb hmatch hx,
    boundaryGaussianLLT μ α L b lam x hθ hgf hα hspan hlr hln hb hmatch hx⟩

/-- Closed-form scale hand check: `α = 2`, `ε n = 1 / n`, `λ n = -n^(2/3)` give
`boundaryScale ^ 2 = n^(5/3)`. -/
example (n : ℕ) (hn : 0 < n) :
    boundaryScale 2 (fun n => -(n : ℝ) ^ ((2 : ℝ) / 3)) (fun n => 1 / (n : ℝ)) n ^ 2 =
      (n : ℝ) ^ ((5 : ℝ) / 3) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hy : 0 ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg hn0.le _
  unfold boundaryScale
  rw [Real.sq_sqrt (by rw [abs_neg, abs_of_nonneg hy]; positivity), abs_neg, abs_of_nonneg hy,
    show (5 : ℝ) / 3 = 2 / 3 + 1 by norm_num, Real.rpow_add hn0, Real.rpow_one]
  field_simp
  ring

namespace BoundaryNarrow

namespace BoundaryExcluded


example (α c : ℝ) (n : ℕ) : boundaryScale α (fun _ => c) (fun _ => 0) n = 0 := by
  simp [boundaryScale]
private noncomputable def bernoulliHalfMeasure : Measure ℤ :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac (0 : ℤ) +
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac (1 : ℤ)
private instance : IsProbabilityMeasure bernoulliHalfMeasure := by
  constructor
  norm_num [bernoulliHalfMeasure, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_two_add_inv_two
private theorem bernoulliHalf_gf (q : ℝ) :
    generatingFunction bernoulliHalfMeasure q = (1 + q) / 2 := by
  unfold bernoulliHalfMeasure generatingFunction
  rw [integral_add_measure
    (μ := (2 : ℝ≥0∞)⁻¹ • Measure.dirac (0 : ℤ))
    (ν := (2 : ℝ≥0∞)⁻¹ • Measure.dirac (1 : ℤ))
    ((integrable_dirac (by simp)).smul_measure (by finiteness))
    ((integrable_dirac (by simp)).smul_measure (by finiteness))]
  simp [integral_smul_measure]
  ring
private theorem bernoulliHalf_mean : mean bernoulliHalfMeasure = 1 / 2 := by
  unfold bernoulliHalfMeasure mean
  rw [integral_add_measure
    (μ := (2 : ℝ≥0∞)⁻¹ • Measure.dirac (0 : ℤ))
    (ν := (2 : ℝ≥0∞)⁻¹ • Measure.dirac (1 : ℤ))
    ((integrable_dirac (by simp)).smul_measure (by finiteness))
    ((integrable_dirac (by simp)).smul_measure (by finiteness))]
  simp [integral_smul_measure]
example (α : ℝ) (L : ℝ → ℝ) : ¬ IsGeneratingFunctionStable bernoulliHalfMeasure α L := by
  intro hgf
  have hr := hgf.slowlyVarying 1 one_pos
  have hp := hr.eventually (Ioi_mem_nhds zero_lt_one)
  obtain ⟨x, hx, hx1⟩ := (hp.and (eventually_gt_atTop (1 : ℝ))).exists
  have hL : L x = 0 := by
    rw [hgf.slowFactor_eq hx1, bernoulliHalf_gf, bernoulliHalf_mean]
    convert mul_zero (x ^ α : ℝ) using 1
    ring
  simp [hL] at hx
private theorem point_norming (k : ℤ) (n : ℕ) : norming (Measure.dirac k) 2 n = 0 := by
  have hi : Integrable (fun z : ℤ => (z : ℝ) ^ 2) (Measure.dirac k) := integrable_dirac (by simp)
  rw [norming_eq_sqrt_variance hi]
  simp [BGW.Probability.RandomWalk.variance, BGW.Probability.RandomWalk.mean]
example (k : ℤ) (lam : ℕ → ℝ) :
    ¬ Tendsto (fun n => lam n / norming (Measure.dirac k) 2 n) atTop atBot := by
  intro h
  obtain ⟨n, hn⟩ := (h.eventually (eventually_lt_atBot (-1 : ℝ))).exists
  rw [point_norming, div_zero] at hn
  norm_num at hn
example (k : ℤ) : ¬ HasSpan (Measure.dirac k) 1 := by
  intro h
  have hd := h.2.2 2 ⟨k, by simp⟩
  norm_num at hd

end BoundaryExcluded


/-! ### The span-one geometric law with parameter `1/3` -/

/-- The geometric law `k ↦ (2/3) (1/3)^k`, with mean `1/2` and variance `3/4`. -/
noncomputable def geoThird : PMF ℕ :=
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

instance : IsProbabilityMeasure (stepIntegerMeasure geoThird) := by
  unfold stepIntegerMeasure
  infer_instance

theorem geoThird_toReal (k : ℕ) :
    (geoThird k).toReal = (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ k := by
  change (ENNReal.ofReal ((2 / 3 : ℝ) * (1 / 3 : ℝ) ^ k)).toReal = _
  exact ENNReal.toReal_ofReal (by positivity)

theorem geoThird_ne_zero (k : ℕ) : geoThird k ≠ 0 := by
  change ENNReal.ofReal _ ≠ 0
  rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
  positivity

theorem geo_natural : stepIntegerMeasure geoThird {z : ℤ | z < 0} = 0 := by
  rw [stepIntegerMeasure, Measure.map_apply (measurable_of_countable _) (MeasurableSet.of_discrete)]
  rw [show (fun k : ℕ => (k : ℤ)) ⁻¹' {z : ℤ | z < 0} = ∅ by ext k; simp]
  exact measure_empty

theorem step_singleton (μ : PMF ℕ) (k : ℕ) : stepIntegerMeasure μ {(k : ℤ)} = μ k := by
  rw [stepIntegerMeasure, Measure.map_apply (measurable_of_countable _) (MeasurableSet.of_discrete)]
  rw [show (fun j : ℕ => (j : ℤ)) ⁻¹' {(k : ℤ)} = {k} by ext j; simp]
  exact PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k)

theorem geo_gf {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    generatingFunction (stepIntegerMeasure geoThird) s = 2 / (3 - s) := by
  have hi : Integrable (fun k : ℕ => s ^ k) geoThird.toMeasure := by
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards with k
    rw [Real.norm_of_nonneg (pow_nonneg hs.1.le k)]
    exact pow_le_one₀ hs.1.le hs.2.le
  rw [generatingFunction, stepIntegerMeasure, integral_map (by fun_prop) (by fun_prop)]
  simp only [zpow_natCast]
  rw [PMF.integral_eq_tsum geoThird _ hi]
  have hnorm : ‖s / 3‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hs.1.le (by norm_num))]
    linarith [hs.2]
  calc
    (∑' k : ℕ, (geoThird k).toReal • s ^ k) = (2 / 3 : ℝ) * ∑' k : ℕ, (s / 3) ^ k := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro k
      rw [smul_eq_mul, geoThird_toReal]
      ring
    _ = (2 / 3 : ℝ) * (1 - s / 3)⁻¹ := by rw [tsum_geometric_of_norm_lt_one hnorm]
    _ = 2 / (3 - s) := by field_simp

theorem geoThird_integrable : Integrable (fun k : ℕ => (k : ℝ)) geoThird.toMeasure := by
  rw [integrable_pmf_iff]
  have h := summable_pow_mul_geometric_of_norm_lt_one 1
    (by norm_num : ‖(1 / 3 : ℝ)‖ < 1)
  simpa only [geoThird_toReal, Real.norm_of_nonneg (Nat.cast_nonneg _), Nat.cast_one,
    pow_one, mul_comm, mul_left_comm, mul_assoc] using h.mul_left (2 / 3 : ℝ)

theorem geoThird_integrable_sq :
    Integrable (fun k : ℕ => (k : ℝ) ^ 2) geoThird.toMeasure := by
  rw [integrable_pmf_iff]
  have h := summable_pow_mul_geometric_of_norm_lt_one 2
    (by norm_num : ‖(1 / 3 : ℝ)‖ < 1)
  simpa only [geoThird_toReal, Real.norm_of_nonneg (sq_nonneg _), mul_comm, mul_left_comm,
    mul_assoc] using h.mul_left (2 / 3 : ℝ)

theorem geo_integrable_sq :
    Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepIntegerMeasure geoThird) := by
  rw [stepIntegerMeasure, integrable_map_measure (by fun_prop) (by fun_prop)]
  exact geoThird_integrable_sq

theorem geo_mean : mean (stepIntegerMeasure geoThird) = 1 / 2 := by
  rw [mean, stepIntegerMeasure, integral_map (by fun_prop) (by fun_prop)]
  simp only [Int.cast_natCast]
  rw [PMF.integral_eq_tsum geoThird _ geoThird_integrable]
  have h : (∑' k : ℕ, (geoThird k).toReal • (k : ℝ)) =
      (2 / 3 : ℝ) * ∑' k : ℕ, (k : ℝ) * (1 / 3 : ℝ) ^ k := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    rw [smul_eq_mul, geoThird_toReal]
    ring
  rw [h, tsum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1 / 3 : ℝ)‖ < 1)]
  norm_num

theorem geo_second : (∫ z : ℤ, (z : ℝ) ^ 2 ∂(stepIntegerMeasure geoThird)) = 1 := by
  rw [stepIntegerMeasure, integral_map (by fun_prop) (by fun_prop)]
  simp only [Int.cast_natCast]
  rw [PMF.integral_eq_tsum geoThird _ geoThird_integrable_sq]
  have h : (∑' k : ℕ, (geoThird k).toReal • (k : ℝ) ^ 2) =
      (2 / 3 : ℝ) * ∑' k : ℕ, (k : ℝ) ^ 2 * (1 / 3 : ℝ) ^ k := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    rw [smul_eq_mul, geoThird_toReal]
    ring
  rw [h, tsum_sq_mul_geometric_of_norm_lt_one (by norm_num : ‖(1 / 3 : ℝ)‖ < 1)]
  norm_num

theorem geo_variance :
    BGW.Probability.RandomWalk.variance (stepIntegerMeasure geoThird) = 3 / 4 := by
  have hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure geoThird) := by
    rw [stepIntegerMeasure, integrable_map_measure (by fun_prop) (by fun_prop)]
    exact geoThird_integrable
  have hvar : BGW.Probability.RandomWalk.variance (stepIntegerMeasure geoThird) =
      (∫ z : ℤ, (z : ℝ) ^ 2 ∂(stepIntegerMeasure geoThird)) -
        mean (stepIntegerMeasure geoThird) ^ 2 := by
    unfold BGW.Probability.RandomWalk.variance
    have heq : (fun z : ℤ => ((z : ℝ) - mean (stepIntegerMeasure geoThird)) ^ 2) =
        fun z : ℤ => (z : ℝ) ^ 2 - 2 * mean (stepIntegerMeasure geoThird) * (z : ℝ) +
          mean (stepIntegerMeasure geoThird) ^ 2 := by
      funext z
      ring
    rw [heq, integral_add (f := fun z : ℤ => (z : ℝ) ^ 2 -
        2 * mean (stepIntegerMeasure geoThird) * (z : ℝ))
      (geo_integrable_sq.sub (hint.const_mul _)) (integrable_const _),
      integral_sub geo_integrable_sq (hint.const_mul _), integral_const_mul]
    simp [mean]
    ring
  rw [hvar, geo_second, geo_mean]
  norm_num

/-- The slow factor of the geometric fixture. -/
noncomputable def geoL : ℝ → ℝ := fun x =>
  (1 / 9 : ℝ) / ((2 / 3 : ℝ) * (2 / 3 + 1 / (3 * x)))

theorem geoL_eq {x : ℝ} (hx : x ≠ 0) : geoL x = (4 + 2 / x)⁻¹ := by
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

theorem geoL_slowlyVarying : SlowlyVarying geoL := by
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

theorem geo_stable : IsGeneratingFunctionStable (stepIntegerMeasure geoThird) 2 geoL := by
  constructor
  · exact geoL_slowlyVarying
  · intro s hs
    rw [geo_gf hs, geo_mean, Real.rpow_two]
    have hs1 : 1 - s ≠ 0 := ne_of_gt (sub_pos.2 hs.2)
    have hL := geoL_eq (one_div_ne_zero hs1)
    rw [hL]
    have hs3 : 3 - s ≠ 0 := ne_of_gt (by linarith [hs.2] : 0 < 3 - s)
    have hs6 : 6 - 2 * s ≠ 0 := ne_of_gt (by linarith [hs.2] : 0 < 6 - 2 * s)
    field_simp [hs1, hs3, hs6]
    rw [show 4 + 2 * (1 - s) = 2 * (3 - s) by ring]
    field_simp [hs3]
    ring

theorem geo_span : HasSpan (stepIntegerMeasure geoThird) 1 := by
  refine ⟨one_pos, ⟨0, Filter.Eventually.of_forall fun z => by simp⟩, ?_⟩
  rintro d ⟨b, hb⟩
  rw [ae_iff_of_countable] at hb
  have h0 := hb ((0 : ℕ) : ℤ) (by rw [step_singleton]; exact geoThird_ne_zero 0)
  have h1 := hb ((1 : ℕ) : ℤ) (by rw [step_singleton]; exact geoThird_ne_zero 1)
  have hd : (d : ℤ) ∣ ((1 : ℕ) : ℤ) := by
    have h := dvd_sub h1 h0
    simpa using h
  exact Int.natCast_dvd_natCast.mp hd

theorem geo_norming (n : ℕ) :
    norming (stepIntegerMeasure geoThird) 2 n = Real.sqrt (3 * n / 8) := by
  rw [norming_eq_sqrt_variance geo_integrable_sq, geo_variance]
  congr 1
  ring

/-- The mean of the geometric tilt at `b` is `b / (3 - b)`. -/
theorem geo_tilt_mean {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (h : Summable (fun k : ℕ => Real.exp (Real.log b * (k : ℝ)) * (geoThird k).toReal)) :
    stepMean (tiltedStepLaw geoThird (Real.log b) h) = b / (3 - b) := by
  have hr : ‖b / 3‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    linarith
  have hterm : ∀ k : ℕ, Real.exp (Real.log b * (k : ℝ)) * (geoThird k).toReal =
      2 / 3 * (b / 3) ^ k := by
    intro k
    rw [mul_comm (Real.log b), Real.exp_nat_mul, Real.exp_log hb0, geoThird_toReal, div_pow,
      div_pow, one_pow]
    ring
  have h3 : (3 : ℝ) - b ≠ 0 := by linarith
  have hT : tiltMass geoThird (Real.log b) = 2 / (3 - b) := by
    unfold tiltMass
    rw [tsum_congr hterm, tsum_mul_left, tsum_geometric_of_norm_lt_one hr]
    field_simp
  unfold stepMean
  simp_rw [tiltedStepLaw_apply_toReal, hterm, hT]
  have hk : ∀ k : ℕ, (k : ℝ) * (2 / 3 * (b / 3) ^ k / (2 / (3 - b))) =
      (3 - b) / 3 * ((k : ℝ) * (b / 3) ^ k) := by
    intro k
    field_simp
  rw [tsum_congr hk, tsum_mul_left, tsum_coe_mul_geometric_of_norm_lt_one hr]
  have h3' : (3 : ℝ) - b ≠ 0 := h3
  field_simp

/-! ### Endpoints, displacements and tilts -/

/-- The endpoints `⌊n/2 - n^(2/3)⌋₊`. -/
noncomputable def xg (n : ℕ) : ℕ := ⌊(n : ℝ) / 2 - (n : ℝ) ^ ((2 : ℝ) / 3)⌋₊

/-- The signed displacement `x n - n m`. -/
noncomputable def lamg (n : ℕ) : ℝ := (xg n : ℝ) - n * mean (stepIntegerMeasure geoThird)

/-- The geometric tilts matching `x n / n`, set to one on the unused initial rows. -/
noncomputable def bg (n : ℕ) : ℝ :=
  if 0 < xg n ∧ 2 * xg n < n then 3 * xg n / (n + xg n) else 1

theorem bg_mem (n : ℕ) : 0 < bg n ∧ bg n ≤ 1 := by
  unfold bg
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h
    have h1' : (0 : ℝ) < xg n := by exact_mod_cast h1
    have h2' : (2 : ℝ) * xg n < n := by exact_mod_cast h2
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]
    linarith
  · exact ⟨one_pos, le_rfl⟩

theorem hθg (n : ℕ) :
    Summable (fun k : ℕ => Real.exp (Real.log (bg n) * (k : ℝ)) * (geoThird k).toReal) := by
  obtain ⟨h0, h1⟩ := bg_mem n
  have hs : Summable (fun k : ℕ => (geoThird k).toReal) :=
    ENNReal.summable_toReal (by rw [geoThird.tsum_coe]; exact ENNReal.one_ne_top)
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hs
  rw [mul_comm (Real.log (bg n)), Real.exp_nat_mul, Real.exp_log h0]
  exact mul_le_of_le_one_left ENNReal.toReal_nonneg (pow_le_one₀ h0.le h1)

theorem rpow_div_tendsto :
    Tendsto (fun n : ℕ => (n : ℝ) ^ ((2 : ℝ) / 3) / n) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
    tendsto_natCast_atTop_atTop
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp_apply]
  rw [← Real.rpow_sub_one hn0.ne', show (2 : ℝ) / 3 - 1 = -(1 / 3) by norm_num]

/-- Eventually `n^(2/3) ≤ n / 4` and `x n` lies within one of `n/2 - n^(2/3)`. -/
theorem xg_facts : ∀ᶠ n : ℕ in atTop, 8 ≤ n ∧ (n : ℝ) ^ ((2 : ℝ) / 3) ≤ n / 4 ∧
    (n : ℝ) / 2 - (n : ℝ) ^ ((2 : ℝ) / 3) - 1 < xg n ∧
    (xg n : ℝ) ≤ n / 2 - (n : ℝ) ^ ((2 : ℝ) / 3) := by
  filter_upwards [eventually_ge_atTop 8, rpow_div_tendsto.eventually (gt_mem_nhds
    (by norm_num : (0 : ℝ) < 1 / 4))] with n hn hy
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hy' : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ n / 4 := by
    rw [div_lt_iff₀ hn0] at hy
    linarith
  have hnn : 0 ≤ (n : ℝ) / 2 - (n : ℝ) ^ ((2 : ℝ) / 3) := by linarith
  refine ⟨hn, hy', ?_, Nat.floor_le hnn⟩
  have := Nat.lt_floor_add_one ((n : ℝ) / 2 - (n : ℝ) ^ ((2 : ℝ) / 3))
  unfold xg
  linarith

theorem bg_cond : ∀ᶠ n : ℕ in atTop, 0 < xg n ∧ 2 * xg n < n := by
  filter_upwards [xg_facts] with n ⟨hn, hy, hlo, hhi⟩
  have hn0 : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hy0 : 0 < (n : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos (by linarith) _
  constructor
  · have : (0 : ℝ) < xg n := by linarith
    exact_mod_cast this
  · have : (2 : ℝ) * xg n < n := by linarith
    exact_mod_cast this

theorem geo_hb : ∀ᶠ n : ℕ in atTop, 0 < bg n ∧ bg n < 1 := by
  filter_upwards [bg_cond] with n hc
  have h1' : (0 : ℝ) < xg n := by exact_mod_cast hc.1
  have h2' : (2 : ℝ) * xg n < n := by exact_mod_cast hc.2
  unfold bg
  simp only [hc.1, hc.2, and_self, ↓reduceIte]
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by positivity)]
  linarith

theorem geo_hx : ∀ᶠ n : ℕ in atTop,
    (xg n : ℝ) = (n : ℝ) * mean (stepIntegerMeasure geoThird) + lamg n :=
  Filter.Eventually.of_forall fun n => by unfold lamg; ring

theorem geo_hmatch : ∀ᶠ n : ℕ in atTop,
    stepMean (movingStepLaw geoThird (fun n => Real.log (bg n)) hθg n) =
      (xg n : ℝ) / (n : ℝ) := by
  filter_upwards [bg_cond, geo_hb] with n hc hbn
  have h1' : (0 : ℝ) < xg n := by exact_mod_cast hc.1
  have h2' : (2 : ℝ) * xg n < n := by exact_mod_cast hc.2
  have hn0 : (0 : ℝ) < n := by linarith
  change stepMean (tiltedStepLaw geoThird (Real.log (bg n)) (hθg n)) = _
  rw [geo_tilt_mean hbn.1 hbn.2]
  have hb : bg n = 3 * xg n / (n + xg n) := by
    unfold bg
    simp only [hc.1, hc.2, and_self, ↓reduceIte]
  rw [hb]
  have hnx : (n : ℝ) + xg n ≠ 0 := by positivity
  have h3 : (3 : ℝ) - 3 * xg n / (n + xg n) = 3 * n / (n + xg n) := by
    field_simp
    ring
  rw [h3]
  field_simp

theorem geo_hln : Tendsto (fun n => lamg n / (n : ℝ)) atTop (𝓝 0) := by
  have hup : Tendsto (fun n : ℕ => -((n : ℝ) ^ ((2 : ℝ) / 3) / n + 1 / n)) atTop (𝓝 0) := by
    have h := (rpow_div_tendsto.add tendsto_one_div_atTop_nhds_zero_nat).neg
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hup tendsto_const_nhds ?_ ?_
  · filter_upwards [xg_facts] with n ⟨hn, hy, hlo, hhi⟩
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h : -((n : ℝ) ^ ((2 : ℝ) / 3) + 1) ≤ lamg n := by
      unfold lamg
      rw [geo_mean]
      linarith
    calc -((n : ℝ) ^ ((2 : ℝ) / 3) / n + 1 / n) = -((n : ℝ) ^ ((2 : ℝ) / 3) + 1) / n := by
          ring
      _ ≤ lamg n / n := div_le_div_of_nonneg_right h hn0.le
  · filter_upwards [xg_facts] with n ⟨hn, hy, hlo, hhi⟩
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hy0 : 0 ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg hn0.le _
    unfold lamg
    rw [geo_mean, div_nonpos_iff]
    right
    exact ⟨by linarith, hn0.le⟩

theorem geo_hlr :
    Tendsto (fun n => lamg n / norming (stepIntegerMeasure geoThird) 2 n) atTop atBot := by
  have h6 : Tendsto (fun n : ℕ => -(n : ℝ) ^ ((1 : ℝ) / 6)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp ((tendsto_rpow_atTop (by norm_num)).comp
      tendsto_natCast_atTop_atTop)
  refine tendsto_atBot_mono' _ ?_ h6
  filter_upwards [xg_facts] with n ⟨hn, hy, hlo, hhi⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hy0 : 0 ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg hn0.le _
  have hlam : lamg n ≤ -(n : ℝ) ^ ((2 : ℝ) / 3) := by
    unfold lamg
    rw [geo_mean]
    linarith
  have hr0 : 0 < Real.sqrt (3 * n / 8) := Real.sqrt_pos.mpr (by positivity)
  have hrle : Real.sqrt (3 * n / 8) ≤ Real.sqrt n := Real.sqrt_le_sqrt (by linarith)
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
  have hid : (n : ℝ) ^ ((2 : ℝ) / 3) / Real.sqrt n = (n : ℝ) ^ ((1 : ℝ) / 6) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hn0]
    norm_num
  rw [geo_norming]
  calc lamg n / Real.sqrt (3 * n / 8) ≤ -(n : ℝ) ^ ((2 : ℝ) / 3) / Real.sqrt (3 * n / 8) :=
        div_le_div_of_nonneg_right hlam hr0.le
    _ ≤ -(n : ℝ) ^ ((2 : ℝ) / 3) / Real.sqrt n := by
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left hy0 hr0 hrle
    _ = -(n : ℝ) ^ ((1 : ℝ) / 6) := by rw [neg_div, hid]

/-! ### Finite-variance test: both theorems on the same rows -/

theorem geo_scale :
    Asymptotics.IsEquivalent atTop (fun n => boundaryScale 2 lamg (fun n => 1 - bg n) n ^ 2)
      (fun n => (n : ℝ) * stepVariance (movingStepLaw geoThird (fun n => Real.log (bg n)) hθg n)) :=
  boundaryScale_asymp geoThird 2 geoL bg lamg xg hθg geo_stable (by norm_num) geo_span geo_hlr
    geo_hln geo_hb geo_hmatch geo_hx

theorem geo_llt : UniformGaussianLLT (movingStepLaw geoThird (fun n => Real.log (bg n)) hθg)
    (boundaryScale 2 lamg (fun n => 1 - bg n)) xg :=
  boundaryGaussianLLT geoThird 2 geoL bg lamg xg hθg geo_stable (by norm_num) geo_span geo_hlr
    geo_hln geo_hb geo_hmatch geo_hx


/-- Hand check 4: untilting on exactly the attainable offsets `z ≥ -x n`. -/
example (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ z : ℤ, -(xg n : ℤ) ≤ z →
    |boundaryScale 2 lamg (fun n => 1 - bg n) n *
        (Real.exp (Real.log (bg n) * ((xg n : ℝ) + (z : ℝ))) /
          tiltMass geoThird (Real.log (bg n)) ^ n) *
        (sumMeasureZ geoThird n {(xg n : ℤ) + z}).toReal -
      normalDensity 1 ((z : ℝ) / boundaryScale 2 lamg (fun n => 1 - bg n) n)| < ε :=
  uniformGaussianLLT_untilt geoThird (fun n => Real.log (bg n)) hθg _ xg geo_llt ε hε

/-! ### Hand check 4: explicit tilt, scale, and endpoint tails -/

/-- The exact identity supplied by the explicit geometric tilt. -/
private theorem geo_n_eps_identity : ∀ᶠ n : ℕ in atTop,
    (n : ℝ) * (1 - bg n) = -2 * lamg n / (1 + (xg n : ℝ) / n) := by
  filter_upwards [bg_cond] with n hc
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hx : (0 : ℝ) < xg n := by exact_mod_cast hc.1
  have hb : bg n = 3 * xg n / (n + xg n) := by
    unfold bg
    simp only [hc.1, hc.2, and_self, ↓reduceIte]
  have hl : lamg n = (xg n : ℝ) - n / 2 := by
    unfold lamg
    rw [geo_mean]
    ring
  rw [hb, hl]
  field_simp [hn0.ne', (by positivity : (n : ℝ) + xg n ≠ 0)]
  ring

private theorem geo_n_eps_top : Tendsto (fun n : ℕ => (n : ℝ) * (1 - bg n)) atTop atTop := by
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ ((2 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono' _ ?_ hpow
  filter_upwards [xg_facts, bg_cond] with n hf hc
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hx : (0 : ℝ) ≤ xg n := by positivity
  have hb : bg n = 3 * xg n / (n + xg n) := by
    unfold bg
    simp only [hc.1, hc.2, and_self, ↓reduceIte]
  have he : 1 - bg n = ((n : ℝ) - 2 * xg n) / (n + xg n) := by
    rw [hb]
    field_simp
    ring
  rw [he, ← mul_div_assoc]
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < n + xg n)).2
  calc
    (n : ℝ) ^ ((2 : ℝ) / 3) * (n + xg n) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) * (2 * n) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hn0.le _)
      have h2 : (2 : ℝ) * xg n < n := by exact_mod_cast hc.2
      linarith
    _ = (n : ℝ) * (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) := by ring
    _ ≤ (n : ℝ) * (n - 2 * xg n) := by
      exact mul_le_mul_of_nonneg_left (by linarith [hf.2.2.2]) hn0.le

private noncomputable def BG (n : ℕ) : ℝ := boundaryScale 2 lamg (fun n => 1 - bg n) n

private theorem BG_pos : ∀ᶠ n : ℕ in atTop, 0 < BG n := by
  filter_upwards [xg_facts, geo_hb] with n hf hb
  have hy : 0 < (n : ℝ) ^ ((2 : ℝ) / 3) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < n by omega)) _
  have hl : lamg n < 0 := by
    unfold lamg
    rw [geo_mean]
    linarith [hf.2.2.2]
  unfold BG boundaryScale
  apply Real.sqrt_pos.2
  exact div_pos (mul_pos (by norm_num) (abs_pos.2 hl.ne)) (by linarith [hb.2])

private theorem xg_div_limit : Tendsto (fun n => (xg n : ℝ) / (n : ℝ)) atTop (𝓝 (1 / 2)) := by
  have h := (tendsto_const_nhds (x := (1 / 2 : ℝ))).add geo_hln
  simp only [add_zero] at h
  apply h.congr'
  filter_upwards [geo_hx, eventually_ge_atTop 1] with n hx hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [geo_mean] at hx
  change 1 / 2 + lamg n / (n : ℝ) = (xg n : ℝ) / n
  rw [hx]
  field_simp [hn0.ne']

private theorem BG_sq_div_zero : Tendsto (fun n => BG n ^ 2 / (n : ℝ) ^ 2) atTop (𝓝 0) := by
  have habs : Tendsto (fun n => |lamg n| / (n : ℝ)) atTop (𝓝 0) := by
    simpa [abs_div] using geo_hln.abs
  have hp := habs.mul (tendsto_inv_atTop_zero.comp geo_n_eps_top)
  norm_num at hp
  have hp0 : Tendsto (fun n => |lamg n| / (n : ℝ) / ((n : ℝ) * (1 - bg n)))
      atTop (𝓝 0) := by
    apply hp.congr'
    filter_upwards with n
    simp only [div_eq_mul_inv, mul_inv_rev]
  apply hp0.congr'
  filter_upwards [geo_hb, eventually_ge_atTop 1] with n hb hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  change |lamg n| / (n : ℝ) / ((n : ℝ) * (1 - bg n)) = BG n ^ 2 / (n : ℝ) ^ 2
  unfold BG boundaryScale
  have he : 0 ≤ 1 - bg n := by linarith [hb.2]
  rw [show (2 : ℝ) - 1 = 1 by norm_num, one_mul,
    Real.sq_sqrt (div_nonneg (abs_nonneg _) he)]
  field_simp [hn0.ne', (show 1 - bg n ≠ 0 by linarith [hb.2])]

private theorem geo_scale_top : Tendsto (fun n => (xg n : ℝ) / BG n) atTop atTop := by
  have hxsq := xg_div_limit.pow 2
  norm_num at hxsq
  have hd := BG_sq_div_zero.div hxsq (by norm_num : (1 / 4 : ℝ) ≠ 0)
  norm_num at hd
  have hQ2 : Tendsto (fun n => (BG n / (xg n : ℝ)) ^ 2) atTop (𝓝 0) := by
    apply hd.congr'
    filter_upwards [BG_pos, bg_cond, eventually_ge_atTop 1] with n hB hc hn
    have hx : (0 : ℝ) < xg n := by exact_mod_cast hc.1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    change BG n ^ 2 / (n : ℝ) ^ 2 / ((xg n : ℝ) / n) ^ 2 = (BG n / (xg n : ℝ)) ^ 2
    field_simp [hB.ne', hx.ne', hn0.ne']
  have hQ := Real.continuous_sqrt.continuousAt.tendsto.comp hQ2
  have hQ0 : Tendsto (fun n => BG n / (xg n : ℝ)) atTop (𝓝 0) := by
    simp only [Function.comp_def, Real.sqrt_zero] at hQ
    apply hQ.congr'
    filter_upwards [BG_pos, bg_cond] with n hB hc
    have hx : (0 : ℝ) < xg n := by exact_mod_cast hc.1
    change Real.sqrt ((BG n / (xg n : ℝ)) ^ 2) = BG n / (xg n : ℝ)
    rw [Real.sqrt_sq_eq_abs, abs_of_pos (div_pos hB hx)]
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < BG n / (xg n : ℝ) := by
    filter_upwards [BG_pos, bg_cond] with n hB hc
    have hx : (0 : ℝ) < xg n := by exact_mod_cast hc.1
    exact div_pos hB hx
  have hQ0' : Tendsto (fun n => BG n / (xg n : ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hQ0, hpos⟩
  have hi := tendsto_inv_nhdsGT_zero.comp hQ0'
  apply hi.congr'
  filter_upwards [BG_pos, bg_cond] with n hB hc
  have hx : (0 : ℝ) < xg n := by exact_mod_cast hc.1
  change (BG n / (xg n : ℝ))⁻¹ = (xg n : ℝ) / BG n
  field_simp

/-- The endpoint dominates the required boundary scale. -/
example : Tendsto (fun n => (xg n : ℝ) / boundaryScale 2 lamg (fun n => 1 - bg n) n)
    atTop atTop := geo_scale_top

private theorem sumMeasureZ_as_map (μ : PMF ℕ) (n : ℕ) :
    sumMeasureZ μ n = Measure.map (fun x : Fin n → ℕ => ∑ i, (x i : ℤ))
      (Measure.pi fun _ : Fin n => μ.toMeasure) := by
  have hpi : Measure.map (fun (x : Fin n → ℕ) (i : Fin n) => (x i : ℤ))
      (Measure.pi (fun _ : Fin n => μ.toMeasure)) =
      Measure.pi (fun _ : Fin n => Measure.map (fun k : ℕ => (k : ℤ)) μ.toMeasure) :=
    (measurePreserving_pi (fun _ : Fin n => μ.toMeasure)
      (fun _ : Fin n => Measure.map (fun k : ℕ => (k : ℤ)) μ.toMeasure)
      (fun _ => ⟨measurable_of_countable _, rfl⟩)).map_eq
  rw [sumMeasureZ, ← BGW.Probability.RandomWalk.map_sum_pi_eq_intWalk, ← hpi,
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  rfl

/-- Below the endpoint boundary, the original walk atom vanishes. -/
example (n : ℕ) (z : ℤ) (hz : z < -(xg n : ℤ)) :
    sumMeasureZ geoThird n {(xg n : ℤ) + z} = 0 := by
  rw [sumMeasureZ_as_map, Measure.map_apply (measurable_of_countable _)
    (measurableSet_singleton _)]
  have he : (fun x : Fin n → ℕ => ∑ i, (x i : ℤ)) ⁻¹' {(xg n : ℤ) + z} = ∅ := by
    ext v
    simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
    have hn : 0 ≤ ∑ i, (v i : ℤ) := by positivity
    omega
  rw [he, measure_empty]

private theorem normalDensity_neg (y : ℝ) : normalDensity 1 (-y) = normalDensity 1 y := by
  simp [normalDensity]

private theorem normalDensity_top : Tendsto (fun y : ℝ => normalDensity 1 y) atTop (𝓝 0) := by
  have hy2 : Tendsto (fun y : ℝ => y ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
  have hy : Tendsto (fun y : ℝ => -y ^ 2 / 2) atTop atBot := by
    simpa only [Function.comp_def, neg_div] using
      tendsto_neg_atTop_atBot.comp (hy2.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  have he := Real.tendsto_exp_atBot.comp hy
  have hd := he.div_const (Real.sqrt (2 * Real.pi * (1 : ℝ)))
  simpa only [normalDensity, zero_div, Function.comp_def, neg_div, mul_one] using hd

private theorem normalDensity_one_le (y : ℝ) : normalDensity 1 y ≤ 1 := by
  have hD : 1 ≤ Real.sqrt (2 * Real.pi) := by
    rw [Real.one_le_sqrt]
    linarith [Real.two_le_pi]
  unfold normalDensity
  norm_num only [mul_one]
  apply (div_le_one (Real.sqrt_pos.2 (by positivity))).2
  exact (Real.exp_le_one_iff.2 (by rw [neg_div, neg_nonpos]; positivity)).trans hD

private theorem normalDensity_abs (y : ℝ) : normalDensity 1 |y| = normalDensity 1 y := by
  by_cases h : 0 ≤ y
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg (lt_of_not_ge h), normalDensity_neg]

private theorem normalDensity_scale_uniform {B C : ℕ → ℝ}
    (hB : ∀ᶠ n in atTop, 0 < B n) (hC : ∀ᶠ n in atTop, 0 < C n)
    (hq : Tendsto (fun n => B n / C n) atTop (𝓝 1)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z : ℤ,
      |normalDensity 1 ((z : ℝ) / B n) - normalDensity 1 ((z : ℝ) / C n)| < ε := by
  have ht : Tendsto (fun y : ℝ => |normalDensity 1 y|) atTop (𝓝 0) := by
    simpa using normalDensity_top.abs
  obtain ⟨A, hA⟩ := eventually_atTop.1
    ((ht.eventually (Iio_mem_nhds (by positivity : 0 < ε / 8))).and
      (eventually_gt_atTop (0 : ℝ)))
  have hApos : 0 < A := (hA A le_rfl).2
  have hsmall (y : ℝ) (hy : A ≤ |y|) : |normalDensity 1 y| < ε / 8 := by
    have h := (hA |y| hy).1
    rwa [normalDensity_abs] at h
  let K := A ^ 2 + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hqabs : Tendsto (fun n => |B n / C n - 1|) atTop (𝓝 0) := by
    simpa using (hq.sub_const 1).abs
  filter_upwards [hB, hC, hq.eventually (Ioo_mem_nhds
      (by norm_num : (1 : ℝ) / 2 < 1) (by norm_num : (1 : ℝ) < 2)),
    hqabs.eventually (Iio_mem_nhds (by positivity : 0 < 1 / (24 * K))),
    hqabs.eventually (Iio_mem_nhds (by positivity : 0 < ε / (48 * K)))]
    with n hBn hCn hqi hq1 hqε
  intro z
  let q := B n / C n
  let y := (z : ℝ) / B n
  have hq0 : 0 < q := div_pos hBn hCn
  have hyq : (z : ℝ) / C n = y * q := by
    dsimp [y, q]
    field_simp
  change |normalDensity 1 y - normalDensity 1 ((z : ℝ) / C n)| < ε
  rw [hyq]
  by_cases hy : 2 * A ≤ |y|
  · have hyA : A ≤ |y| := by linarith
    have hyqA : A ≤ |y * q| := by
      rw [abs_mul, abs_of_pos hq0]
      calc
        A = (2 * A) * (1 / 2) := by ring
        _ ≤ |y| * q := mul_le_mul hy hqi.1.le (by norm_num) (abs_nonneg y)
    calc
      |normalDensity 1 y - normalDensity 1 (y * q)| ≤
          |normalDensity 1 y| + |normalDensity 1 (y * q)| := abs_sub _ _
      _ < ε / 8 + ε / 8 := add_lt_add (hsmall y hyA) (hsmall (y * q) hyqA)
      _ = ε / 4 := by ring
      _ < ε := by linarith
  · have hy' : |y| ≤ 2 * A := le_of_not_ge hy
    have hy2 : y ^ 2 ≤ 4 * A ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg y) hy' 2
      rwa [sq_abs, show (2 * A) ^ 2 = 4 * A ^ 2 by ring] at h
    have hq2 : |1 - q ^ 2| ≤ 3 * |q - 1| := by
      rw [show 1 - q ^ 2 = (1 - q) * (1 + q) by ring, abs_mul,
        abs_of_pos (by linarith [hqi.1] : 0 < 1 + q), abs_sub_comm,
        show 1 + q = q + 1 by ring]
      calc
        |q - 1| * (q + 1) ≤ |q - 1| * 3 :=
          mul_le_mul_of_nonneg_left (by linarith [hqi.2]) (abs_nonneg _)
        _ = 3 * |q - 1| := by ring
    let a := -(y * q) ^ 2 / 2
    let b := -y ^ 2 / 2
    have hform : |b - a| = y ^ 2 / 2 * |1 - q ^ 2| := by
      dsimp [a, b]
      rw [show -y ^ 2 / 2 - -(y * q) ^ 2 / 2 = y ^ 2 / 2 * (q ^ 2 - 1) by ring,
        abs_mul, abs_of_nonneg (by positivity : 0 ≤ y ^ 2 / 2), abs_sub_comm (q ^ 2) 1]
    have hgap : |b - a| ≤ 6 * A ^ 2 * |q - 1| := by
      rw [hform]
      calc
        y ^ 2 / 2 * |1 - q ^ 2| ≤ y ^ 2 / 2 * (3 * |q - 1|) :=
          mul_le_mul_of_nonneg_left hq2 (by positivity)
        _ ≤ (4 * A ^ 2) / 2 * (3 * |q - 1|) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hy2 (by norm_num))
            (by positivity)
        _ = 6 * A ^ 2 * |q - 1| := by ring
    have hgap1 : |b - a| ≤ 1 := by
      apply hgap.trans
      apply le_of_lt
      calc
        6 * A ^ 2 * |q - 1| < 6 * A ^ 2 * (1 / (24 * K)) :=
          mul_lt_mul_of_pos_left hq1 (by positivity)
        _ = A ^ 2 / (4 * K) := by ring
        _ ≤ 1 := (div_le_one (by positivity)).2 (by dsimp [K]; nlinarith [sq_nonneg A])
    have hAK : A ^ 2 / K < 1 :=
      (div_lt_one hK).2 (by dsimp [K]; nlinarith [sq_nonneg A])
    have hcoef : 12 * A ^ 2 * (ε / (48 * K)) < ε / 4 := by
      calc
        12 * A ^ 2 * (ε / (48 * K)) = (ε / 4) * (A ^ 2 / K) := by ring
        _ < (ε / 4) * 1 := mul_lt_mul_of_pos_left hAK (by positivity)
        _ = ε / 4 := by ring
    have h2gap : 2 * |b - a| < ε / 4 := by
      calc
        2 * |b - a| ≤ 12 * A ^ 2 * |q - 1| := by linarith
        _ < 12 * A ^ 2 * (ε / (48 * K)) := mul_lt_mul_of_pos_left hqε (by positivity)
        _ < ε / 4 := hcoef
    have hexp : |Real.exp b - Real.exp a| ≤ 2 * |b - a| := by
      have hfac : Real.exp b - Real.exp a =
          Real.exp a * (Real.exp (b - a) - 1) := by
        rw [show Real.exp b = Real.exp a * Real.exp (b - a) by
          rw [← Real.exp_add]; congr 1; ring]
        ring
      rw [hfac, abs_mul, abs_of_pos (Real.exp_pos a)]
      calc
        Real.exp a * |Real.exp (b - a) - 1| ≤ 1 * (2 * |b - a|) :=
          mul_le_mul (Real.exp_le_one_iff.2 (by dsimp [a]; rw [neg_div, neg_nonpos]; positivity))
            (Real.abs_exp_sub_one_le hgap1) (abs_nonneg _) (by norm_num)
        _ = 2 * |b - a| := by ring
    have hD0 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
    have hD1 : 1 ≤ Real.sqrt (2 * Real.pi) := by
      rw [Real.one_le_sqrt]
      linarith [Real.two_le_pi]
    have hnorm : |normalDensity 1 y - normalDensity 1 (y * q)| ≤
        |Real.exp b - Real.exp a| := by
      dsimp [a, b]
      unfold normalDensity
      norm_num only [mul_one]
      rw [← sub_div, abs_div, abs_of_pos hD0]
      simpa using div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hD1
    exact (hnorm.trans hexp).trans_lt (h2gap.trans (by linarith))

private theorem uniformGaussianLLT_of_ratio {ν : ℕ → PMF ℕ} {B C : ℕ → ℝ} {x : ℕ → ℕ}
    (hB : ∀ᶠ n in atTop, 0 < B n)
    (hr : Tendsto (fun n => C n / B n) atTop (𝓝 1))
    (h : UniformGaussianLLT ν B x) : UniformGaussianLLT ν C x := by
  have hC : ∀ᶠ n in atTop, 0 < C n := by
    filter_upwards [hr.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)), hB] with n hrn hBn
    exact (div_pos_iff_of_pos_right hBn).mp hrn
  have hi := hr.inv₀ one_ne_zero
  rw [inv_one] at hi
  have hq : Tendsto (fun n => B n / C n) atTop (𝓝 1) := by
    apply hi.congr'
    filter_upwards [hB, hC] with n hBn hCn
    field_simp
  intro ε hε
  have hd := normalDensity_scale_uniform hB hC hq (ε / 4) (by positivity)
  have hclose : ∀ᶠ n in atTop, |C n / B n - 1| < ε / 4 := by
    have ht : Tendsto (fun n => |C n / B n - 1|) atTop (𝓝 0) := by
      simpa using (hr.sub_const 1).abs
    exact ht.eventually (Iio_mem_nhds (by positivity))
  filter_upwards [h (ε / 4) (by positivity), hd, hclose,
    hr.eventually (Ioo_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1) (by norm_num : (1 : ℝ) < 2)),
    hB, hC] with n he hd hrn hri hBn hCn
  intro z
  have hez := he z
  unfold endpointLLTError at hez ⊢
  let r := C n / B n
  let p := (sumMeasureZ (ν n) n {(x n : ℤ) + z}).toReal
  let φ := normalDensity 1 ((z : ℝ) / B n)
  let ψ := normalDensity 1 ((z : ℝ) / C n)
  have hr0 : 0 < r := div_pos hCn hBn
  have hφ0 : 0 ≤ φ := by dsimp [φ]; unfold normalDensity; positivity
  have hφ1 : φ ≤ 1 := normalDensity_one_le _
  have hid : C n * p - ψ = r * (B n * p - φ) + (r - 1) * φ + (φ - ψ) := by
    dsimp [r]
    field_simp [hBn.ne']
    ring
  have h1 : |r * (B n * p - φ)| ≤ 2 * (ε / 4) := by
    rw [abs_mul, abs_of_pos hr0]
    exact mul_le_mul hri.2.le hez.le (abs_nonneg _) (by norm_num)
  have h2 : |(r - 1) * φ| < ε / 4 := by
    rw [abs_mul, abs_of_nonneg hφ0]
    calc
      |r - 1| * φ ≤ |r - 1| * 1 := mul_le_mul_of_nonneg_left hφ1 (abs_nonneg _)
      _ < (ε / 4) * 1 := mul_lt_mul_of_pos_right hrn (by positivity)
      _ = ε / 4 := by ring
  change |C n * p - ψ| < ε
  rw [hid]
  calc
    |r * (B n * p - φ) + (r - 1) * φ + (φ - ψ)| ≤
        |r * (B n * p - φ)| + |(r - 1) * φ| + |φ - ψ| := by
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ < 2 * (ε / 4) + ε / 4 + ε / 4 := by linarith [h1, h2, hd z]
    _ = ε := by ring

/-- Hand check 3: the LLT transported by `geo_scale` to `sqrt (n * Var)`. -/
private noncomputable def VG (n : ℕ) : ℝ :=
  Real.sqrt ((n : ℝ) * stepVariance (movingStepLaw geoThird (fun n => Real.log (bg n)) hθg n))

private theorem VG_div_BG : Tendsto (fun n => VG n / BG n) atTop (𝓝 1) := by
  have hne : ∀ᶠ n in atTop, BG n ^ 2 ≠ 0 :=
    BG_pos.mono fun n hn => pow_ne_zero 2 hn.ne'
  have hs : Asymptotics.IsEquivalent atTop (fun n => BG n ^ 2)
      (fun n => (n : ℝ) * stepVariance
        (movingStepLaw geoThird (fun n => Real.log (bg n)) hθg n)) := geo_scale
  have hr := (Asymptotics.isEquivalent_iff_tendsto_one hne).mp hs.symm
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hr
  simp only [Function.comp_def, Real.sqrt_one] at hsqrt
  apply hsqrt.congr'
  filter_upwards [BG_pos] with n hBn
  change Real.sqrt (((n : ℝ) * stepVariance
    (movingStepLaw geoThird (fun n => Real.log (bg n)) hθg n)) / BG n ^ 2) = VG n / BG n
  unfold VG
  rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hBn.le]

example : Asymptotics.IsEquivalent atTop (fun n => BG n ^ 2)
      (fun n => (n : ℝ) * stepVariance
        (movingStepLaw geoThird (fun n => Real.log (bg n)) hθg n)) ∧
    UniformGaussianLLT (movingStepLaw geoThird (fun n => Real.log (bg n)) hθg) VG xg :=
  ⟨geo_scale, uniformGaussianLLT_of_ratio BG_pos VG_div_BG geo_llt⟩

/-- Gaussian errors vanish uniformly below the attainable endpoint boundary. -/
example (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ z : ℤ, z < -(xg n : ℤ) →
    |normalDensity 1 ((z : ℝ) / BG n)| < ε := by
  have hlim : Tendsto (fun n => normalDensity 1 (-((xg n : ℝ) / BG n))) atTop (𝓝 0) := by
    have h := normalDensity_top.comp geo_scale_top
    simp only [Function.comp_def] at h
    apply h.congr'
    filter_upwards with n
    exact (normalDensity_neg ((xg n : ℝ) / BG n)).symm
  have hev : ∀ᶠ n : ℕ in atTop, |normalDensity 1 (-((xg n : ℝ) / BG n))| < ε := by
    have ha : Tendsto (fun n => |normalDensity 1 (-((xg n : ℝ) / BG n))|) atTop (𝓝 0) := by
      simpa using hlim.abs
    exact ha.eventually (Iio_mem_nhds hε)
  filter_upwards [hev, BG_pos, bg_cond] with n hn hB hc
  intro z hz
  have hx : (0 : ℝ) < xg n := by exact_mod_cast hc.1
  have hq : 0 < (xg n : ℝ) / BG n := div_pos hx hB
  have hzy : (z : ℝ) / BG n ≤ -((xg n : ℝ) / BG n) := by
    rw [← neg_div]
    apply (div_le_div_iff_of_pos_right hB).2
    exact_mod_cast (show z ≤ -(xg n : ℤ) by omega)
  have hsq : ((xg n : ℝ) / BG n) ^ 2 ≤ ((z : ℝ) / BG n) ^ 2 := by nlinarith
  have hd : normalDensity 1 ((z : ℝ) / BG n) ≤ normalDensity 1 (-((xg n : ℝ) / BG n)) := by
    unfold normalDensity
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact Real.exp_le_exp.mpr (by nlinarith)
  have h0 : 0 ≤ normalDensity 1 ((z : ℝ) / BG n) := by
    unfold normalDensity
    positivity
  rw [abs_of_nonneg h0]
  have hnon : 0 ≤ normalDensity 1 (-((xg n : ℝ) / BG n)) := by
    unfold normalDensity
    positivity
  rw [abs_of_nonneg hnon] at hn
  exact lt_of_le_of_lt hd hn

example (n : ℕ) : normalDensity 1 ((0 : ℤ) / BG n) = 1 / Real.sqrt (2 * Real.pi) := by
  simp [normalDensity]

end BoundaryNarrow

end BGW.Probability.BridgeConvergence
