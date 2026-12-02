/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module
import BGW.ContinuumTrees.BridgeConvergence.CriticalGaussianBoundary
public import BGW.Probability.BridgeConvergence.ArbitraryWeights
public import BGW.StableTrees.Attraction.GeneratingFunctionSource
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-!
# Critical Gaussian boundary consumer; copied geometric and repaired mixture fixtures.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Asymptotics Topology ENNReal NNReal BigOperators
namespace BGW.Probability.BridgeConvergence
open BGW.Analysis.RegularVariation BGW.Probability.RandomWalk BGW.StableTrees.Attraction
private theorem normalizer_pos_of_weights (w : ℕ → ℝ≥0) {m : ℕ}
    (h0 : w 0 ≠ 0) (hm : w m ≠ 0) (n : ℕ) (hn : 0 < n) :
    0 < WeightedBridge.normalizer w n m := by
  classical
  let i₀ : Fin n := ⟨0, hn⟩
  let p : WeightedBridge.Bridge n m :=
    ⟨fun i => if i = i₀ then m else 0, by simp⟩
  apply bot_lt_iff_ne_bot.mpr
  change _ ≠ 0
  intro he
  have hz := (WeightedBridge.normalizer_eq_zero_iff _ _ _).mp he p
  have hp : 0 < WeightedBridge.weight w p := by
    apply Finset.prod_pos
    intro i _
    by_cases hi : i = i₀
    · simpa only [p, hi, ↓reduceIte] using pos_iff_ne_zero.mpr hm
    · simpa only [p, hi, ↓reduceIte] using pos_iff_ne_zero.mpr h0
  exact hp.ne' hz

namespace BoundaryNarrow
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
noncomputable def xg (n : ℕ) : ℕ := ⌊(n : ℝ) / 2 - (n : ℝ) ^ ((2 : ℝ) / 3)⌋₊
noncomputable def lamg (n : ℕ) : ℝ := (xg n : ℝ) - n * mean (stepIntegerMeasure geoThird)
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
private theorem geo_hpos (n : ℕ) :
    0 < WeightedBridge.normalizer (stepWeights geoThird) n (xg n) := by
  by_cases hn : n = 0
  · subst n; simp [xg]
  · apply normalizer_pos_of_weights _ _ _ _ (Nat.pos_of_ne_zero hn)
    · exact ENNReal.toNNReal_ne_zero.mpr ⟨geoThird_ne_zero 0, PMF.apply_ne_top _ _⟩
    · exact ENNReal.toNNReal_ne_zero.mpr ⟨geoThird_ne_zero _, PMF.apply_ne_top _ _⟩
example := criticalGaussianBridge_tendsto geoThird 2 geoL bg lamg xg hθg geo_stable
  (by norm_num) geo_span geo_hlr geo_hln geo_hb geo_hmatch geo_hx geo_hpos
example := criticalGaussianSquaredIncrementSum_tendsto geoThird 2 geoL bg lamg xg hθg
  geo_stable (by norm_num) geo_span geo_hlr geo_hln geo_hb geo_hmatch geo_hx geo_hpos
example : criticalGaussianRawSquareLimit geoThird 2 = 4 / 3 := by
  rw [criticalGaussianRawSquareLimit_of_integrable _ _ geo_integrable_sq, geo_mean,
    geo_variance]
  norm_num
end BoundaryNarrow
namespace BoundaryInfinite
private theorem alternating_choose_pos {α : ℝ} (hα : 1 < α) (hα2 : α < 2)
    {k : ℕ} (hk : 2 ≤ k) : 0 < (-1 : ℝ) ^ k * Ring.choose α k := by
  have hp : 0 < (ascPochhammer ℕ k).smeval (-α) := by
    rw [Polynomial.ascPochhammer_smeval_eq_eval]
    induction k, hk using Nat.le_induction with
    | base => norm_num [ascPochhammer_succ_eval]; nlinarith
    | succ k hk ih =>
      rw [ascPochhammer_succ_eval]; have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
      exact mul_pos ih (by linarith)
  rw [Ring.choose_eq_smul, smul_eq_mul]
  have h := Polynomial.ascPochhammer_smeval_neg_eq_descPochhammer α k
  have h' : (ascPochhammer ℕ k).smeval (-α) = (-1 : ℝ) ^ k * (descPochhammer ℤ k).smeval α := by
    simpa [Int.negOnePow, Units.smul_def] using h
  calc
    0 < ((k.factorial : ℝ)⁻¹ * (ascPochhammer ℕ k).smeval (-α)) := mul_pos (by positivity) hp
    _ = (-1 : ℝ) ^ k * ((k.factorial : ℝ)⁻¹ * (descPochhammer ℤ k).smeval α) := by
      rw [h']
      ring
private noncomputable def intLaw (μ : PMF ℕ) : Measure ℤ := μ.toMeasure.map fun k : ℕ => (k : ℤ)
private instance (μ : PMF ℕ) : IsProbabilityMeasure (intLaw μ) := by unfold intLaw; infer_instance
private theorem intLaw_natural (μ : PMF ℕ) : intLaw μ {z : ℤ | z < 0} = 0 := by
  rw [intLaw, Measure.map_apply (measurable_of_countable _) (MeasurableSet.of_discrete)]
  rw [show (fun k : ℕ => (k : ℤ)) ⁻¹' {z : ℤ | z < 0} = ∅ by ext k; simp]; exact measure_empty
private theorem intLaw_gf (μ : PMF ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    generatingFunction (intLaw μ) s = ∑' k : ℕ, (μ k).toReal * s ^ k := by
  have hi : Integrable (fun k : ℕ => s ^ k) μ.toMeasure := by
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards with k; rw [Real.norm_of_nonneg (pow_nonneg hs.1 k)]
    exact pow_le_one₀ hs.1 hs.2
  rw [generatingFunction, intLaw, integral_map (by fun_prop) (by fun_prop)]
  simp only [zpow_natCast]; rw [PMF.integral_eq_tsum μ _ hi]
  apply tsum_congr
  intro k; simp only [smul_eq_mul]
private theorem intLaw_mean_of_integrable (μ : PMF ℕ)
    (hi : Integrable (fun k : ℕ => (k : ℝ)) μ.toMeasure) :
    mean (intLaw μ) = ∑' k : ℕ, (k : ℝ) * (μ k).toReal := by
  rw [mean, intLaw, integral_map (by fun_prop) (by fun_prop)]; simp only [Int.cast_natCast]
  rw [PMF.integral_eq_tsum μ _ hi]
  apply tsum_congr
  intro k; simp only [smul_eq_mul]
  ring
private theorem integrable_pmf_iff_local (μ : PMF ℕ) (f : ℕ → ℝ) :
    Integrable f μ.toMeasure ↔ Summable (fun j => (μ j).toReal * ‖f j‖) := by
  rw [← Measure.sum_smul_dirac μ.toMeasure]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact integrable_sum_dirac_iff (x := fun j : ℕ => j) (c := fun j => μ j) (f := f)
    (fun j => PMF.apply_ne_top μ j)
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
      norm_num [ascPochhammer_succ_eval]; nlinarith
    | succ k hk ih =>
      rw [ascPochhammer_succ_eval]; have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
      exact mul_nonneg ih (by linarith)
  rw [Ring.choose_eq_smul, smul_eq_mul]
  have h := Polynomial.ascPochhammer_smeval_neg_eq_descPochhammer α k
  have h' : (ascPochhammer ℕ k).smeval (-α) = (-1 : ℝ) ^ k * (descPochhammer ℤ k).smeval α := by
    simpa [Int.negOnePow, Units.smul_def] using h
  calc
    0 ≤ ((k.factorial : ℝ)⁻¹ * (ascPochhammer ℕ k).smeval (-α)) := mul_nonneg (by positivity) hp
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
  have hx' : ‖-x‖ < 1 := by
    simpa
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := α)).hasSum
    (y := -x) (by simpa [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm] using! hx')
  simp only [binomialSeries, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] at h
  have h' := h.mul_left α⁻¹
  convert h'.add (hasSum_ite_eq 1 x) using 1
  · ext (_ | _ | k)
    · simp [stableAtom]
    · simp [stableAtom, hα]
    · rw [stableAtom_add_two]
      rw [neg_pow]; simp only [show k + 2 ≠ 1 by omega, ↓reduceIte, add_zero]
      ring
  · simp only [sub_eq_add_neg]
    field_simp; ring_nf
private theorem hasSum_one_of_power_series_nonneg {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k)
    {A : ℝ → ℝ} (hA : ∀ x ∈ Ioo (0 : ℝ) 1, HasSum (fun k => p k * x ^ k) (A x))
    (hbound : ∀ x ∈ Ioo (0 : ℝ) 1, A x ≤ 1) (hlim : Tendsto A (𝓝[<] 1) (𝓝 1)) : HasSum p 1 := by
  have hs : Summable p := by
    apply summable_of_sum_range_le hp
    intro N; have ht : Tendsto (fun x : ℝ => ∑ k ∈ Finset.range N, p k * x ^ k)
        (𝓝[<] 1) (𝓝 (∑ k ∈ Finset.range N, p k)) := by
      have hc : Continuous (fun x : ℝ => ∑ k ∈ Finset.range N, p k * x ^ k) := by
        apply continuous_finsetSum
        intro k hk; exact continuous_const.mul (continuous_id.pow k)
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
  have ht : ∑' k, p k = 1 := tendsto_nhds_unique hab heq; exact ht ▸ hs.hasSum
private theorem stableAtom_hasSum_one {α : ℝ} (hα : 1 < α) (hα2 : α < 2) :
    HasSum (stableAtom α) 1 := by
  apply hasSum_one_of_power_series_nonneg (stableAtom_nonneg hα hα2)
    (fun x hx => stableAtom_hasSum (by linarith) (by
      rw [Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2))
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
  have hp : (descPochhammer ℤ (n + 1)).smeval α = α * (descPochhammer ℤ n).smeval (α - 1) := by
    simp only [Polynomial.descPochhammer_smeval_eq_ascPochhammer, Nat.cast_add, Nat.cast_one]
    rw [show α - (n + 1 : ℝ) + 1 = α - n by ring, show α - 1 - (n : ℝ) + 1 = α - n by ring]
    rw [Polynomial.ascPochhammer_smeval_eq_eval, ascPochhammer_succ_eval,
      ← Polynomial.ascPochhammer_smeval_eq_eval]
    ring
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, smul_eq_mul, hp, Nat.factorial_succ]
  push_cast
  have hfact : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp [hfact]
  symm
  simp only [smul_eq_mul, one_div]; field_simp [hfact]
private theorem stableAtom_moment_hasSum {α : ℝ} (hα : α ≠ 0) {x : ℝ} (hx : ‖x‖ < 1) :
    HasSum (fun k : ℕ => (k : ℝ) * stableAtom α k * x ^ k) (x * (1 - (1 - x) ^ (α - 1))) := by
  have hx' : ‖-x‖ < 1 := by simpa
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := α - 1)).hasSum
    (y := -x) (by simpa [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm] using! hx')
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
      simp only [Nat.cast_add, Nat.cast_one]; have hc := choose_mul_succ α (k + 1)
      simp only [Nat.cast_add, Nat.cast_one] at hc; rw [neg_pow]
      simp only [show k + 1 ≠ 0 by omega, ↓reduceIte, add_zero]; simp only [sub_eq_add_neg] at hc ⊢
      calc
        _ = ((-1 : ℝ) ^ (k + 2) * x ^ (k + 2)) *
            (((k : ℝ) + 1 + 1) * Ring.choose α (k + 2) / α) := by ring
        _ = ((-1 : ℝ) ^ (k + 2) * x ^ (k + 2)) * Ring.choose (α + -1) (k + 1) := by
          rw [hc]
          field_simp [hα]
        _ = _ := by ring
  rw [show x * (1 - (1 - x) ^ (α - 1)) = (1 - x) ^ (α - 1) * (-x) + x by ring]
  simp only [sub_eq_add_neg]; have hfinal := htail'.zero_add
  simp only [sub_eq_add_neg] at hfinal ⊢
  simpa only [q, Nat.cast_zero, zero_mul, zero_add] using hfinal
private theorem stableAtom_moment_hasSum_one {α : ℝ} (hα : 1 < α) (hα2 : α < 2) :
    HasSum (fun k : ℕ => (k : ℝ) * stableAtom α k) 1 := by
  have hq : ∀ k : ℕ, 0 ≤ (k : ℝ) * stableAtom α k := fun k =>
    mul_nonneg (Nat.cast_nonneg _) (stableAtom_nonneg hα hα2 k)
  apply hasSum_one_of_power_series_nonneg hq
    (fun x hx => stableAtom_moment_hasSum (x := x) (by linarith) (by
      rw [Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2))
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
  positivity [stableAtom_nonneg (by norm_num : (1 : ℝ) < 3 / 2) (by norm_num : (3 / 2 : ℝ) < 2) k]
private theorem mixture_hasSum : HasSum mixtureAtom 1 := by
  have hs := (stableAtom_hasSum_one (by norm_num : (1 : ℝ) < 3 / 2)
    (by norm_num : (3 / 2 : ℝ) < 2)).mul_left (1 / 2 : ℝ)
  convert (hasSum_ite_eq 0 (1 / 2 : ℝ)).add hs using 1
  · ext k
    rfl
  · norm_num
private theorem mixture_moment_hasSum : HasSum (fun k : ℕ => (k : ℝ) * mixtureAtom k) (1 / 2) := by
  have hs := (stableAtom_moment_hasSum_one (by norm_num : (1 : ℝ) < 3 / 2)
    (by norm_num : (3 / 2 : ℝ) < 2)).mul_left (1 / 2 : ℝ)
  convert hs using 1
  · ext (_ | k)
    · simp [mixtureAtom]
    · simp [mixtureAtom]
      ring
  · norm_num
private theorem mixture_gf_hasSum {x : ℝ} (hx : ‖x‖ < 1) : HasSum (fun k => mixtureAtom k * x ^ k)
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
private instance : IsProbabilityMeasure mixtureInt := by unfold mixtureInt; infer_instance
private theorem mixture_integrable : Integrable (fun k : ℕ => (k : ℝ)) mixturePMF.toMeasure := by
  rw [integrable_pmf_iff_local]
  apply mixture_moment_hasSum.summable.congr
  intro k; simp only [mixturePMF_toReal, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  ring
private theorem mixture_mean : mean mixtureInt = 1 / 2 := by
  rw [mixtureInt, intLaw_mean_of_integrable _ mixture_integrable]
  calc
    (∑' k : ℕ, (k : ℝ) * (mixturePMF k).toReal) = ∑' k : ℕ, (k : ℝ) * mixtureAtom k := by
      apply tsum_congr
      intro k; rw [mixturePMF_toReal]
    _ = 1 / 2 := mixture_moment_hasSum.tsum_eq
private theorem mixture_gf {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    generatingFunction mixtureInt s = (1 + s) / 2 + (1 - s) ^ (3 / 2 : ℝ) / 3 := by
  rw [mixtureInt, intLaw_gf _ ⟨hs.1.le, hs.2.le⟩]
  calc
    (∑' k : ℕ, (mixturePMF k).toReal * s ^ k) = ∑' k : ℕ, mixtureAtom k * s ^ k := by
      apply tsum_congr
      intro k; rw [mixturePMF_toReal]
    _ = (1 + s) / 2 + (1 - s) ^ (3 / 2 : ℝ) / 3 := by
      apply HasSum.tsum_eq
      apply mixture_gf_hasSum
      rw [Real.norm_eq_abs, abs_of_pos hs.1]; exact hs.2
private theorem mixture_stable : IsGeneratingFunctionStable mixtureInt (3 / 2 : ℝ)
    (fun _ => 1 / 3) := by
  constructor
  · intro c hc
    simp
  · intro s hs
    rw [mixture_gf hs, mixture_mean]; ring
private theorem stableAtom_pos (α : ℝ) (hα : 1 < α) (hα2 : α < 2)
    (k : ℕ) (hk : 2 ≤ k) : 0 < stableAtom α k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  rw [stableAtom_add_two]; exact div_pos (alternating_choose_pos hα hα2 (by omega)) (by linarith)
private theorem mixtureAtom_pos (k : ℕ) (hk : k ≠ 1) : 0 < mixtureAtom k := by
  by_cases hk0 : k = 0
  · norm_num [mixtureAtom, stableAtom, hk0]
  have hk2 : 2 ≤ k := by omega
  have hpos := stableAtom_pos (3 / 2 : ℝ) (by norm_num) (by norm_num) k hk2
  simp only [mixtureAtom, hk0, ↓reduceIte, zero_add]; positivity
private theorem mixture_span : HasSpan (stepIntegerMeasure mixturePMF) 1 := by
  have ha (k : ℕ) (hk : k ≠ 1) : stepIntegerMeasure mixturePMF {(k : ℤ)} ≠ 0 := by
    rw [stepIntegerMeasure, Measure.map_apply (measurable_of_countable _)
      (measurableSet_singleton _)]
    have he : (fun j : ℕ => (j : ℤ)) ⁻¹' {(k : ℤ)} = {k} := by ext j; simp
    rw [he, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]; intro h
    have hz : (mixturePMF k).toReal = 0 := by rw [h]; rfl
    exact (mixtureAtom_pos k hk).ne' (by simpa only [mixturePMF_toReal] using hz)
  refine ⟨by norm_num, ⟨0, ae_of_all _ (fun z => by simp)⟩, ?_⟩
  rintro d ⟨b, hb⟩
  have h2 := (ae_iff_of_countable.mp hb) 2 (ha 2 (by omega))
  have h3 := (ae_iff_of_countable.mp hb) 3 (ha 3 (by omega)); have h := dvd_sub h3 h2
  norm_num at h
  exact_mod_cast h
private noncomputable def thirdScale (n : ℕ) : ℝ := (n / 3 : ℝ) ^ (2 / 3 : ℝ)
private theorem thirdScale_tendsto : Tendsto thirdScale atTop atTop := by
  apply tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3) |>.comp
  exact tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
private noncomputable def xs (n : ℕ) : ℕ := ⌊(n : ℝ) / 2 - (n : ℝ) ^ ((3 : ℝ) / 4)⌋₊
private noncomputable def lams (n : ℕ) : ℝ := (xs n : ℝ) - n * mean (stepIntegerMeasure mixturePMF)
private theorem rpow_div_tendsto :
    Tendsto (fun n : ℕ => (n : ℝ) ^ ((3 : ℝ) / 4) / n) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
    tendsto_natCast_atTop_atTop
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn; have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp_apply]
  rw [← Real.rpow_sub_one hn0.ne', show (3 : ℝ) / 4 - 1 = -(1 / 4) by norm_num]
private theorem xs_facts : ∀ᶠ n : ℕ in atTop, 8 ≤ n ∧ (n : ℝ) ^ ((3 : ℝ) / 4) ≤ n / 4 ∧
    (n : ℝ) / 2 - (n : ℝ) ^ ((3 : ℝ) / 4) - 1 < xs n ∧
    (xs n : ℝ) ≤ n / 2 - (n : ℝ) ^ ((3 : ℝ) / 4) := by
  filter_upwards [eventually_ge_atTop 8, rpow_div_tendsto.eventually (gt_mem_nhds
    (by norm_num : (0 : ℝ) < 1 / 4))] with n hn hy
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hy' : (n : ℝ) ^ ((3 : ℝ) / 4) ≤ n / 4 := by
    rw [div_lt_iff₀ hn0] at hy
    linarith
  have hnn : 0 ≤ (n : ℝ) / 2 - (n : ℝ) ^ ((3 : ℝ) / 4) := by linarith
  refine ⟨hn, hy', ?_, Nat.floor_le hnn⟩
  have := Nat.lt_floor_add_one ((n : ℝ) / 2 - (n : ℝ) ^ ((3 : ℝ) / 4)); unfold xs
  linarith
private theorem xs_cond : ∀ᶠ n : ℕ in atTop, 0 < xs n ∧ 2 * xs n < n := by
  filter_upwards [xs_facts] with n ⟨hn, hy, hlo, hhi⟩
  have hn0 : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hy0 : 0 < (n : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos (by linarith) _
  constructor
  · have : (0 : ℝ) < xs n := by linarith
    exact_mod_cast this
  · have : (2 : ℝ) * xs n < n := by linarith
    exact_mod_cast this
private theorem mixture_hx : ∀ᶠ n : ℕ in atTop,
    (xs n : ℝ) = (n : ℝ) * mean (stepIntegerMeasure mixturePMF) + lams n :=
  Filter.Eventually.of_forall fun n => by unfold lams; ring
private theorem mixture_hln : Tendsto (fun n => lams n / (n : ℝ)) atTop (𝓝 0) := by
  have hup : Tendsto (fun n : ℕ => -((n : ℝ) ^ ((3 : ℝ) / 4) / n + 1 / n)) atTop (𝓝 0) := by
    have h := (rpow_div_tendsto.add tendsto_one_div_atTop_nhds_zero_nat).neg; simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hup tendsto_const_nhds ?_ ?_
  · filter_upwards [xs_facts] with n ⟨hn, hy, hlo, hhi⟩
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h : -((n : ℝ) ^ ((3 : ℝ) / 4) + 1) ≤ lams n := by
      unfold lams
      rw [show mean (stepIntegerMeasure mixturePMF) = 1 / 2 from mixture_mean]; linarith
    calc -((n : ℝ) ^ ((3 : ℝ) / 4) / n + 1 / n) = -((n : ℝ) ^ ((3 : ℝ) / 4) + 1) / n := by ring
      _ ≤ lams n / n := div_le_div_of_nonneg_right h hn0.le
  · filter_upwards [xs_facts] with n ⟨hn, hy, hlo, hhi⟩
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hy0 : 0 ≤ (n : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_nonneg hn0.le _; unfold lams
    rw [show mean (stepIntegerMeasure mixturePMF) = 1 / 2 from mixture_mean, div_nonpos_iff]
    right
    exact ⟨by linarith, hn0.le⟩
private noncomputable def mixN (q : ℝ) : ℝ := q / 2 * (1 - (1 - q) ^ ((1 : ℝ) / 2))
private noncomputable def mixD (q : ℝ) : ℝ := (1 + q) / 2 + (1 - q) ^ ((3 : ℝ) / 2) / 3
private theorem mixture_moment_gf_hasSum {q : ℝ} (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ => (k : ℝ) * mixtureAtom k * q ^ k)
      ((1 / 2 : ℝ) * (q * (1 - (1 - q) ^ ((1 : ℝ) / 2)))) := by
  have hs := (stableAtom_moment_hasSum (α := (3 / 2 : ℝ)) (by norm_num) hq).mul_left (1 / 2 : ℝ)
  convert hs using 1
  · ext (_ | k)
    · simp [mixtureAtom]
    · simp [mixtureAtom]
      ring
  · norm_num
private theorem mixture_weight_toReal (k : ℕ) :
    (stepWeights mixturePMF k : ℝ) = mixtureAtom k := mixturePMF_toReal k
private theorem tiltMean_mixture {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    tiltMean (stepWeights mixturePMF) q = mixN q / mixD q := by
  have hnorm : ‖q‖ < 1 := by simpa [Real.norm_of_nonneg hq.1.le] using hq.2
  have hm : (∑' k : ℕ, (k : ℝ) * (stepWeights mixturePMF k : ℝ) * q ^ k) =
      (1 / 2 : ℝ) * (q * (1 - (1 - q) ^ ((1 : ℝ) / 2))) := by
    simpa only [mixture_weight_toReal] using (mixture_moment_gf_hasSum hnorm).tsum_eq
  have hd : (∑' k : ℕ, (stepWeights mixturePMF k : ℝ) * q ^ k) =
      (1 + q) / 2 + (1 - q) ^ (3 / 2 : ℝ) / 3 := by
    simpa only [mixture_weight_toReal] using (mixture_gf_hasSum hnorm).tsum_eq
  simp only [tiltMean, mixN, mixD, hm, hd]; ring
private theorem mixture_hsum (q : ℝ) (hq : q ∈ Ioo (0 : ℝ) 1) :
    Summable (fun k : ℕ => (stepWeights mixturePMF k : ℝ) * q ^ k) ∧
      Summable (fun k : ℕ => (k : ℝ) * (stepWeights mixturePMF k : ℝ) * q ^ k) := by
  have hnorm : ‖q‖ < 1 := by simpa [Real.norm_of_nonneg hq.1.le] using hq.2
  constructor
  · simpa only [mixture_weight_toReal] using (mixture_gf_hasSum hnorm).summable
  · simpa only [mixture_weight_toReal] using (mixture_moment_gf_hasSum hnorm).summable
private theorem tiltMean_mixture_limit :
    Tendsto (tiltMean (stepWeights mixturePMF)) (𝓝[<] 1) (𝓝 (1 / 2 : ℝ)) := by
  have hN : Tendsto mixN (𝓝[<] 1) (𝓝 (1 / 2 : ℝ)) := by
    have hc : ContinuousAt mixN 1 := by
      exact (continuousAt_id.div_const 2).mul (continuousAt_const.sub
        ((continuousAt_const.sub continuousAt_id).rpow_const
          (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2))))
    convert hc.tendsto.mono_left nhdsWithin_le_nhds using 1
    norm_num [mixN, Real.zero_rpow]
  have hD : Tendsto mixD (𝓝[<] 1) (𝓝 1) := by
    have hc : ContinuousAt mixD 1 := by
      exact (continuousAt_const.add continuousAt_id).div_const 2 |>.add
        (((continuousAt_const.sub continuousAt_id).rpow_const
          (Or.inr (by norm_num : (0 : ℝ) ≤ 3 / 2))).div_const 3)
    convert hc.tendsto.mono_left nhdsWithin_le_nhds using 1
    norm_num [mixD, Real.zero_rpow]
  have hdiv := hN.div hD one_ne_zero; rw [div_one] at hdiv
  apply hdiv.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with q hq
  exact (tiltMean_mixture hq).symm
private theorem exists_upper_mixture {m : ℝ} (hm : m < 1 / 2) :
    ∃ q ∈ Ioo (0 : ℝ) 1, m < tiltMean (stepWeights mixturePMF) q := by
  have hev := tiltMean_mixture_limit.eventually (Ioi_mem_nhds hm)
  obtain ⟨q, hmq, hq⟩ := (hev.and (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))).exists
  exact ⟨q, hq, hmq⟩
private theorem mixture_weight_zero : stepWeights mixturePMF 0 ≠ 0 := by
  rw [ne_eq, ← NNReal.coe_eq_zero]; change (mixturePMF 0).toReal ≠ 0
  rw [mixturePMF_toReal]; norm_num [mixtureAtom, stableAtom]
private theorem mixture_least : leastPositiveDegree (stepWeights mixturePMF) = 0 := by
  apply le_antisymm _ (Nat.zero_le _)
  exact Nat.sInf_le (show 0 ∈ {k | stepWeights mixturePMF k ≠ 0} from mixture_weight_zero)
private theorem exists_mixture_tilt {m : ℝ} (hm0 : 0 < m) (hm : m < 1 / 2) :
    ∃ q, 0 < q ∧ q < 1 ∧ tiltMean (stepWeights mixturePMF) q = m := by
  obtain ⟨q₁, hq₁, hmq₁⟩ := exists_upper_mixture hm
  apply exists_tilt_mean (stepWeights mixturePMF) 1 ⟨0, mixture_weight_zero⟩
    mixture_hsum hq₁
  · rw [mixture_least]
    simpa using hm0
  · exact hmq₁
private theorem xs_div_mem (n : ℕ) (hc : 0 < xs n ∧ 2 * xs n < n) :
    0 < (xs n : ℝ) / (n : ℝ) ∧ (xs n : ℝ) / (n : ℝ) < 1 / 2 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hx1 : (0 : ℝ) < xs n := by exact_mod_cast hc.1
  have hx2 : (2 : ℝ) * xs n < n := by exact_mod_cast hc.2
  exact ⟨div_pos hx1 hn, (div_lt_iff₀ hn).2 (by linarith)⟩
private noncomputable def bs (n : ℕ) : ℝ := if hc : 0 < xs n ∧ 2 * xs n < n then
    Classical.choose (exists_mixture_tilt (m := (xs n : ℝ) / (n : ℝ))
      (xs_div_mem n hc).1 (xs_div_mem n hc).2)
  else 1
private theorem bs_spec (n : ℕ) (hc : 0 < xs n ∧ 2 * xs n < n) :
    0 < bs n ∧ bs n < 1 ∧ tiltMean (stepWeights mixturePMF) (bs n) = (xs n : ℝ) / (n : ℝ) := by
  simp only [bs, hc, and_self, ↓reduceDIte]
  exact Classical.choose_spec (exists_mixture_tilt (m := (xs n : ℝ) / (n : ℝ))
    (xs_div_mem n hc).1 (xs_div_mem n hc).2)
private theorem bs_mem (n : ℕ) : 0 < bs n ∧ bs n ≤ 1 := by
  by_cases hc : 0 < xs n ∧ 2 * xs n < n
  · exact ⟨(bs_spec n hc).1, (bs_spec n hc).2.1.le⟩
  · simp [bs, hc]
private theorem hθs (n : ℕ) :
    Summable (fun k : ℕ => Real.exp (Real.log (bs n) * (k : ℝ)) * (mixturePMF k).toReal) := by
  obtain ⟨h0, h1⟩ := bs_mem n
  have hs : Summable (fun k : ℕ => (mixturePMF k).toReal) :=
    ENNReal.summable_toReal (by rw [mixturePMF.tsum_coe]; exact ENNReal.one_ne_top)
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hs
  rw [mul_comm (Real.log (bs n)), Real.exp_nat_mul, Real.exp_log h0]
  exact mul_le_of_le_one_left ENNReal.toReal_nonneg (pow_le_one₀ h0.le h1)
private theorem stepWeights_toReal (μ : PMF ℕ) (k : ℕ) : (stepWeights μ k : ℝ) = (μ k).toReal := by
  change ((μ k).toNNReal : ℝ) = (μ k).toReal
  rw [← ENNReal.coe_toReal, ENNReal.coe_toNNReal (PMF.apply_ne_top μ k)]
private theorem stepMean_tiltMean (μ : PMF ℕ) {b : ℝ} (hb : 0 < b)
    (hθ : Summable (fun k : ℕ => Real.exp (Real.log b * (k : ℝ)) * (μ k).toReal)) :
    stepMean (tiltedStepLaw μ (Real.log b) hθ) = tiltMean (stepWeights μ) b := by
  rw [← stepRawMoment_one, stepRawMoment_tiltedStepLaw, tiltMass, tiltMean]
  congr 1
  · apply tsum_congr
    intro k; rw [pow_one, mul_comm (Real.log b), Real.exp_nat_mul, Real.exp_log hb]
    rw [stepWeights_toReal]; ring
  · apply tsum_congr
    intro k; rw [mul_comm (Real.log b), Real.exp_nat_mul, Real.exp_log hb, stepWeights_toReal]
    ring
private theorem mixture_hb : ∀ᶠ n : ℕ in atTop, 0 < bs n ∧ bs n < 1 := by
  filter_upwards [xs_cond] with n hc; exact ⟨(bs_spec n hc).1, (bs_spec n hc).2.1⟩
private theorem mixture_hmatch : ∀ᶠ n : ℕ in atTop,
    stepMean (movingStepLaw mixturePMF (fun n => Real.log (bs n)) hθs n) =
      (xs n : ℝ) / (n : ℝ) := by
  filter_upwards [xs_cond] with n hc
  change stepMean (tiltedStepLaw mixturePMF (Real.log (bs n)) (hθs n)) = _
  rw [stepMean_tiltMean mixturePMF (bs_spec n hc).1]; exact (bs_spec n hc).2.2
private theorem mixture_hnat : stepIntegerMeasure mixturePMF {z : ℤ | z < 0} = 0 :=
  intLaw_natural mixturePMF
private theorem mixture_no_sq : ¬ Integrable (fun z : ℤ => (z : ℝ) ^ 2) mixtureInt := by
  intro hs; have h := mixture_stable.eq_two_of_integrable_sq mixture_hnat hs; norm_num at h
private theorem mixture_norming_facts :
    Tendsto (norming (stepIntegerMeasure mixturePMF) (3 / 2)) atTop atTop ∧
      Asymptotics.IsEquivalent atTop
        (fun n => norming (stepIntegerMeasure mixturePMF) (3 / 2) n ^ (3 / 2 : ℝ))
        (fun n => (n : ℝ) * (1 / 3 : ℝ)) :=
  mixture_stable.norming_rpow_isEquivalent mixture_hnat (by norm_num)
    (fun h => by norm_num at h)
private theorem mixture_norming_equiv :
    Asymptotics.IsEquivalent atTop (norming (stepIntegerMeasure mixturePMF) (3 / 2))
      thirdScale := by
  have hp := Asymptotics.IsEquivalent.rpow
    (fun n : ℕ => show 0 ≤ (n : ℝ) * (1 / 3 : ℝ) by positivity)
    mixture_norming_facts.2 (r := (2 : ℝ) / 3)
  apply hp.congr'
  · filter_upwards [mixture_norming_facts.1.eventually_gt_atTop 0] with n hn
    change (norming (stepIntegerMeasure mixturePMF) (3 / 2) n ^ (3 / 2 : ℝ)) ^
        (2 / 3 : ℝ) - ((n : ℝ) * (1 / 3 : ℝ)) ^ (2 / 3 : ℝ) =
      norming (stepIntegerMeasure mixturePMF) (3 / 2) n - thirdScale n
    rw [← Real.rpow_mul hn.le]; norm_num [thirdScale]
    congr 1
    ring
  · filter_upwards with n
    change ((n : ℝ) * (1 / 3 : ℝ)) ^ (2 / 3 : ℝ) = thirdScale n; unfold thirdScale
    congr 1
    ring
private theorem mixture_hlr :
    Tendsto (fun n => lams n / norming (stepIntegerMeasure mixturePMF) (3 / 2) n) atTop atBot := by
  have hden : ∀ᶠ n : ℕ in atTop, 0 < norming (stepIntegerMeasure mixturePMF) (3 / 2) n ∧
      norming (stepIntegerMeasure mixturePMF) (3 / 2) n ≤ 2 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
    have hthird : ∀ᶠ n in atTop, thirdScale n ≠ 0 := thirdScale_tendsto.eventually_ne_atTop 0
    have hratio := (Asymptotics.isEquivalent_iff_tendsto_one hthird).mp mixture_norming_equiv
    filter_upwards [hratio.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)),
      mixture_norming_facts.1.eventually_gt_atTop 0,
      thirdScale_tendsto.eventually_gt_atTop 0, eventually_ge_atTop 1] with n hn hr ht hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hle : norming (stepIntegerMeasure mixturePMF) (3 / 2) n ≤ 2 * thirdScale n := by
      change norming (stepIntegerMeasure mixturePMF) (3 / 2) n / thirdScale n < 2 at hn
      rw [div_lt_iff₀ ht] at hn; linarith
    refine ⟨hr, hle.trans ?_⟩
    have hbase : (n : ℝ) / 3 ≤ n := by linarith
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hbase (by norm_num))
      (by norm_num)
  have hbot : Tendsto (fun n : ℕ => -((1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 12))) atTop atBot := by
    have hp : Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 12)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, mul_comm] using
      tendsto_neg_atTop_atBot.comp (hp.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2))
  refine tendsto_atBot_mono' _ ?_ hbot
  filter_upwards [xs_facts, hden] with n hx ⟨hr0, hrle⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hy0 : 0 ≤ (n : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_nonneg hn0.le _
  have hlam : lams n ≤ -(n : ℝ) ^ ((3 : ℝ) / 4) := by
    unfold lams
    rw [show mean (stepIntegerMeasure mixturePMF) = 1 / 2 from mixture_mean]; linarith [hx.2.2.1]
  calc lams n / norming (stepIntegerMeasure mixturePMF) (3 / 2) n ≤
        -(n : ℝ) ^ ((3 : ℝ) / 4) / norming (stepIntegerMeasure mixturePMF) (3 / 2) n :=
      div_le_div_of_nonneg_right hlam hr0.le
    _ ≤ -(n : ℝ) ^ ((3 : ℝ) / 4) / (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) := by
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left hy0 hr0 (by simpa [mul_comm] using hrle)
    _ = -((1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 12)) := by
      rw [show -(n : ℝ) ^ ((3 : ℝ) / 4) / (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) =
        -((1 / 2 : ℝ) * ((n : ℝ) ^ ((3 : ℝ) / 4) / (n : ℝ) ^ ((2 : ℝ) / 3))) by ring,
        ← Real.rpow_sub hn0]
      norm_num
private noncomputable def xp (n : ℕ) : ℕ := if xs n = 1 then 0 else xs n
private noncomputable def lamp (n : ℕ) : ℝ :=
  (xp n : ℝ) - n * mean (stepIntegerMeasure mixturePMF)
private theorem xp_eq : ∀ᶠ n in atTop, xp n = xs n := by
  filter_upwards [xs_facts] with n hn
  have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast hn.1
  have hlo : (1 : ℝ) < xs n := by nlinarith [hn.2.1, hn.2.2.1]
  have hx1 : xs n ≠ 1 := by
    have : 1 < xs n := by exact_mod_cast hlo
    omega
  simp [xp, hx1]
private theorem lamp_eq : ∀ᶠ n in atTop, lamp n = lams n := by
  filter_upwards [xp_eq] with n hn; simp only [lamp, lams, hn]
private theorem mixture_hxp : ∀ᶠ n in atTop,
    (xp n : ℝ) = (n : ℝ) * mean (stepIntegerMeasure mixturePMF) + lamp n :=
  Filter.Eventually.of_forall fun n => by unfold lamp; ring
private theorem mixture_hmatchp : ∀ᶠ n in atTop,
    stepMean (movingStepLaw mixturePMF (fun n => Real.log (bs n)) hθs n) =
      (xp n : ℝ) / (n : ℝ) := by
  filter_upwards [mixture_hmatch, xp_eq] with n hn hx; rw [hx]; exact hn
private theorem mixture_hlnp : Tendsto (fun n => lamp n / (n : ℝ)) atTop (𝓝 0) :=
  mixture_hln.congr' (lamp_eq.mono fun n hn => by simp only [hn])
private theorem mixture_hlrp :
    Tendsto (fun n => lamp n / norming (stepIntegerMeasure mixturePMF) (3 / 2) n) atTop atBot :=
  mixture_hlr.congr' (lamp_eq.mono fun n hn => by simp only [hn])
private theorem mixtureWeight_pos {k : ℕ} (hk : k ≠ 1) : stepWeights mixturePMF k ≠ 0 := by
  apply ENNReal.toNNReal_ne_zero.mpr
  refine ⟨?_, PMF.apply_ne_top _ _⟩
  have hpos : 0 < (mixturePMF k).toReal := by
    rw [mixturePMF_toReal]; exact mixtureAtom_pos k hk
  intro hne; rw [hne] at hpos; simp at hpos
private theorem mixture_hpos (n : ℕ) :
    0 < WeightedBridge.normalizer (stepWeights mixturePMF) n (xp n) := by
  by_cases hn : n = 0
  · subst n; simp [xp, xs, WeightedBridge.normalizer_empty]
  · apply normalizer_pos_of_weights _ (mixtureWeight_pos (by norm_num)) _
      _ (Nat.pos_of_ne_zero hn)
    apply mixtureWeight_pos
    simp only [xp]
    split_ifs with h <;> simp [h]
example := criticalGaussianBridge_tendsto mixturePMF (3 / 2) (fun _ => 1 / 3) bs lamp xp hθs
  mixture_stable (by norm_num) mixture_span mixture_hlrp mixture_hlnp mixture_hb
  mixture_hmatchp mixture_hxp mixture_hpos
example := criticalGaussianSquaredIncrementSum_tendsto mixturePMF (3 / 2) (fun _ => 1 / 3)
  bs lamp xp hθs mixture_stable (by norm_num) mixture_span mixture_hlrp mixture_hlnp
  mixture_hb mixture_hmatchp mixture_hxp mixture_hpos
example : criticalGaussianRawSquareLimit mixturePMF (3 / 2) = 1 / 2 := by
  rw [criticalGaussianRawSquareLimit_of_not_integrable _ _ (by
    simpa only [mixtureInt, intLaw, stepIntegerMeasure] using mixture_no_sq)]
  norm_num
end BoundaryInfinite
end BGW.Probability.BridgeConvergence
