/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Ratio cutoffs for the compensated [BertoinKortchemski2016] exponential. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace BGW.Probability.TimeChange.FosterEstimates

private noncomputable def clipUnit (x : ℝ) := max 0 (min 1 x)

private theorem continuous_clipUnit : Continuous clipUnit :=
  continuous_const.max (continuous_const.min continuous_id)

private theorem clipUnit_nonneg (x : ℝ) : 0 ≤ clipUnit x := le_max_left _ _

private theorem clipUnit_le_one (x : ℝ) : clipUnit x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private theorem clipUnit_of_nonpos {x : ℝ} (hx : x ≤ 0) : clipUnit x = 0 :=
  max_eq_left ((min_le_right _ _).trans hx)

private theorem clipUnit_of_one_le {x : ℝ} (hx : 1 ≤ x) : clipUnit x = 1 := by
  rw [clipUnit, min_eq_left hx, max_eq_right zero_le_one]

private noncomputable def ratio (y : ℝ) := ENNReal.ofReal (Real.exp y)

private noncomputable def cappedRatio (R : ℝ) (z : ℝ≥0∞) : ℝ :=
  (min z (ratio R)).toReal

private theorem continuous_cappedRatio (R : ℝ) : Continuous (cappedRatio R) :=
  ENNReal.continuousOn_toReal.comp_continuous (continuous_id.min continuous_const)
    fun z => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right z _)

private theorem cappedRatio_apply (R y : ℝ) : cappedRatio R (ratio y) = Real.exp (min y R) := by
  unfold cappedRatio ratio
  rw [← ENNReal.ofReal_min, ENNReal.toReal_ofReal (le_min (Real.exp_nonneg _) (Real.exp_nonneg _))]
  exact Real.exp_strictMono.monotone.map_min.symm

private noncomputable def clippedLog (z : ℝ≥0∞) : ℝ :=
  Real.log (max (Real.exp (-2)) (cappedRatio 2 z))

private theorem continuous_clippedLog : Continuous clippedLog :=
  (continuous_const.max (continuous_cappedRatio 2)).log fun _ =>
    (lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)).ne'

private theorem clippedLog_apply (y : ℝ) : clippedLog (ratio y) = max (-2) (min y 2) := by
  rw [clippedLog, cappedRatio_apply, ← Real.exp_strictMono.monotone.map_max, Real.log_exp]

private theorem clippedLog_of_abs_le_two {y : ℝ} (hy : |y| ≤ 2) : clippedLog (ratio y) = y := by
  rw [clippedLog_apply, min_eq_left (abs_le.mp hy).2, max_eq_right (abs_le.mp hy).1]

private theorem abs_clippedLog (y : ℝ) : |clippedLog (ratio y)| = min |y| 2 := by
  by_cases hy : |y| ≤ 2
  · rw [clippedLog_of_abs_le_two hy, min_eq_left hy]
  · rw [clippedLog_apply]
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h] at hy
      rw [min_eq_right (le_of_not_ge hy), max_eq_right (by norm_num), abs_of_nonneg (by norm_num),
        abs_of_nonneg h, min_eq_right (le_of_not_ge hy)]
    · rw [abs_of_nonpos h] at hy
      have h' : y ≤ -2 := by linarith [lt_of_not_ge hy]
      rw [min_eq_left (by linarith : y ≤ 2), max_eq_left h',
        abs_of_nonpos (by norm_num : (-2 : ℝ) ≤ 0)]
      simp [abs_of_nonpos h, min_eq_right (by linarith : (2 : ℝ) ≤ -y)]

private theorem exists_continuous_compact_ratio_test (F : ℝ≥0∞ → ℝ) (hF : Continuous F)
    {δ : ℝ} (hδ : 0 < δ) (hzero : ∀ z ∈ Ioo (ratio (-δ)) (ratio δ), F z = 0) :
    ∃ f : C({z : ℝ≥0∞ // z ≠ 1}, ℝ), HasCompactSupport f ∧
      ∀ y, (if h : ratio y = 1 then 0 else f ⟨ratio y, h⟩) = F (ratio y) := by
  let f : C({z : ℝ≥0∞ // z ≠ 1}, ℝ) := ⟨F ∘ Subtype.val, hF.comp continuous_subtype_val⟩
  have hmem : (1 : ℝ≥0∞) ∈ Ioo (ratio (-δ)) (ratio δ) := by
    change ratio (-δ) < 1 ∧ 1 < ratio δ
    rw [← ENNReal.ofReal_one]
    exact ⟨(ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (Real.exp_lt_one_iff.mpr (by linarith)),
      (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr (Real.one_lt_exp_iff.mpr hδ)⟩
  let S : Set {z : ℝ≥0∞ // z ≠ 1} := Subtype.val ⁻¹' (Ioo (ratio (-δ)) (ratio δ))ᶜ
  have hS : IsCompact S := by
    apply Subtype.isCompact_iff.mpr
    have hsub : (Ioo (ratio (-δ)) (ratio δ))ᶜ ⊆
        Set.range (Subtype.val : {z : ℝ≥0∞ // z ≠ 1} → ℝ≥0∞) := by
      intro z hz
      exact ⟨⟨z, fun he => hz (he ▸ hmem)⟩, rfl⟩
    rw [Set.image_preimage_eq_inter_range, inter_eq_left.mpr hsub]
    exact isOpen_Ioo.isClosed_compl.isCompact
  refine ⟨f, HasCompactSupport.of_support_subset_isCompact hS ?_, ?_⟩
  · intro z hz
    exact fun h => hz (hzero z.1 h)
  · intro y
    split_ifs with h
    · exact (hzero _ (h.symm ▸ hmem)).symm
    · rfl

private theorem ratio_mem_near {δ : ℝ} (hδ : δ ≤ 2) {z : ℝ≥0∞}
    (hz : z ∈ Ioo (ratio (-δ)) (ratio δ)) : |clippedLog z| ≤ δ := by
  have hu : z ≠ ⊤ := ne_top_of_lt hz.2
  have hl : 0 < z.toReal := ENNReal.toReal_pos
    (ne_zero_of_lt (bot_le.trans_lt hz.1)) hu
  have hzR : Real.exp (-δ) ≤ z.toReal := by
    rw [← ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    exact ENNReal.toReal_mono hu hz.1.le
  have hRz : z.toReal ≤ Real.exp δ := by
    rw [← ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hz.2.le
  have heq : cappedRatio 2 z = z.toReal := by
    have h : z ≤ ratio 2 := hz.2.le.trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hδ))
    rw [cappedRatio, min_eq_left h]
  have hmax : max (Real.exp (-2)) z.toReal = z.toReal :=
    max_eq_right ((Real.exp_le_exp.mpr (by linarith : (-2 : ℝ) ≤ -δ)).trans hzR)
  rw [clippedLog, heq, hmax, abs_le]
  constructor
  · simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hzR
  · simpa only [Real.log_exp] using Real.log_le_log hl hRz

private noncomputable def compensationBump (η : ℝ) (y : ℝ) :=
  clipUnit (2 - |(|y| - 1)| / η)

private theorem compensationBump_zero {η y : ℝ} (hη : 0 < η) (hy : 2 * η ≤ |(|y| - 1)|) :
    compensationBump η y = 0 := by
  apply clipUnit_of_nonpos
  linarith [(le_div_iff₀ hη).2 hy]

private theorem compensationBump_one {η y : ℝ} (hη : 0 < η) (hy : |(|y| - 1)| ≤ η) :
    compensationBump η y = 1 := by
  apply clipUnit_of_one_le
  linarith [(div_le_iff₀ hη).2 (by simpa only [one_mul] using hy : |(|y| - 1)| ≤ 1 * η)]

private theorem compensationBump_le_moment {η y : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 4) :
    compensationBump η y ≤ 4 * min 1 (y ^ 2) := by
  by_cases hy : |y| ≤ 1 / 2
  · rw [compensationBump_zero hη (by linarith [neg_le_abs (|y| - 1)])]
    positivity
  · have hs : (1 / 2 : ℝ) ^ 2 ≤ y ^ 2 := by
      rw [← sq_abs y]
      exact pow_le_pow_left₀ (by norm_num) (le_of_not_ge hy) 2
    apply (clipUnit_le_one _).trans
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4)]
    exact le_min (by norm_num) (by linarith)

private theorem continuous_compensationBump (η : ℝ) : Continuous (compensationBump η) :=
  continuous_clipUnit.comp
    (continuous_const.sub ((continuous_abs.sub continuous_const).abs.div_const η))

private theorem compensationBump_clippedLog {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 4) (y : ℝ) :
    compensationBump η (clippedLog (ratio y)) = compensationBump η y := by
  by_cases hy : |y| ≤ 2
  · rw [clippedLog_of_abs_le_two hy]
  · have hc : |clippedLog (ratio y)| = 2 := by rw [abs_clippedLog, min_eq_right (le_of_not_ge hy)]
    rw [compensationBump_zero hη (by rw [hc]; norm_num; linarith),
      compensationBump_zero hη (by linarith [lt_of_not_ge hy, le_abs_self (|y| - 1)])]

private theorem exists_small_compensationBump {μ : Measure ℝ}
    (hneg : μ {-1} = 0) (hpos : μ {1} = 0)
    (hμ : Integrable (fun y : ℝ => min 1 (y ^ 2)) μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧ (∫ y, compensationBump η y ∂μ) < ε := by
  let d : ℕ → ℝ := fun k => (1 / 4) * (1 / ((k : ℝ) + 1))
  have hd (k : ℕ) : 0 < d k := by dsimp [d]; positivity
  have hd' (k : ℕ) : d k ≤ 1 / 4 := by
    have h : 1 / ((k : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).2 (le_add_of_nonneg_left (Nat.cast_nonneg k))
    dsimp [d]
    linarith
  have hd0 : Tendsto d atTop (𝓝 0) := by
    simpa only [d, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 4)
  have hnull : μ ({-1} ∪ {1} : Set ℝ) = 0 := measure_union_null hneg hpos
  have hlim : Tendsto (fun k => ∫ y, compensationBump (d k) y ∂μ) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      (tendsto_integral_of_dominated_convergence (μ := μ)
        (f := fun _ => (0 : ℝ)) (fun y => 4 * min 1 (y ^ 2))
        (fun k => (continuous_compensationBump (d k)).aestronglyMeasurable) (hμ.const_mul 4)
        (fun k => ae_of_all _ fun y => by
          have hn : 0 ≤ compensationBump (d k) y := clipUnit_nonneg _
          rw [Real.norm_of_nonneg hn]
          exact compensationBump_le_moment (hd k) (hd' k)) (by
          filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with y hy
          have hy' : 0 < |(|y| - 1)| := by
            apply abs_pos.mpr
            intro h
            rcases (abs_eq (zero_le_one : (0 : ℝ) ≤ 1)).mp (sub_eq_zero.mp h) with h | h
            · exact hy (by simp [h])
            · exact hy (by simp [h])
          apply tendsto_const_nhds.congr'
          filter_upwards [(tendsto_order.1 hd0).2 _ (half_pos hy')] with k hk
          exact (compensationBump_zero (hd k) (by linarith)).symm))
  obtain ⟨k, hk⟩ := ((tendsto_order.1 hlim).2 ε hε).exists
  exact ⟨d k, hd k, hd' k, hk⟩

private noncomputable def truncatedSquare (y : ℝ) :=
  (Icc (-1 : ℝ) 1).indicator (fun u => u ^ 2) y

private noncomputable def upperExponential (β y : ℝ) :=
  (Ici (1 : ℝ)).indicator (fun u => Real.exp (β * u)) y

private noncomputable def compensation (q y : ℝ) := q * y + q ^ 2 * y ^ 2 / 2

/-- The exponential remainder after subtracting the two truncated moment terms. -/
@[expose] public noncomputable def expRemainder (q y : ℝ) :=
  Real.exp (q * y) - 1 - (Icc (-1 : ℝ) 1).indicator (fun u => q * u + q ^ 2 * u ^ 2 / 2) y

private noncomputable def nearCut (δ : ℝ) (z : ℝ≥0∞) :=
  clipUnit ((|clippedLog z| - δ) / δ)

private noncomputable def smoothCompensation (η y : ℝ) :=
  clipUnit ((1 + η - |y|) / η)

private noncomputable def expApprox (q δ η R : ℝ) (z : ℝ≥0∞) :=
  nearCut δ z * (cappedRatio R z ^ q - 1 -
    smoothCompensation η (clippedLog z) * compensation q (clippedLog z))

private theorem continuous_expApprox {q : ℝ} (hq : 0 ≤ q) (δ η R : ℝ) :
    Continuous (expApprox q δ η R) := by
  unfold expApprox nearCut smoothCompensation compensation
  have hc := continuous_clippedLog
  have hn := continuous_clipUnit
  have he := (Real.continuous_rpow_const hq).comp (continuous_cappedRatio R)
  fun_prop

private theorem expApprox_zero_near {q δ η R : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 2) :
    ∀ z ∈ Ioo (ratio (-δ)) (ratio δ), expApprox q δ η R z = 0 := by
  intro z hz
  have h := ratio_mem_near hδ' hz
  have hn : nearCut δ z = 0 :=
    clipUnit_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hδ.le)
  simp [expApprox, hn]

private theorem exists_expRemainder_bound {q c : ℝ} (hq : 0 < q) (hc : 0 < c) :
    ∃ δ, 0 < δ ∧ δ ≤ 1 / 4 ∧ ∀ y, |y| ≤ 2 * δ →
      |expRemainder q y| ≤ c * truncatedSquare y := by
  have h := (Real.exp_sub_sum_range_succ_isLittleO_pow 2).bound
    (div_pos hc (sq_pos_of_pos hq))
  have hq0 : Tendsto (fun y : ℝ => q * y) (𝓝 0) (𝓝 0) := by
    simpa only [Function.id_def, mul_zero] using
      (tendsto_id : Tendsto (fun y : ℝ => y) (𝓝 0) (𝓝 0)).const_mul q
  obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff_ball.mp (hq0.eventually h)
  let δ := min (1 / 4 : ℝ) (r / 4)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ' : δ ≤ 1 / 4 := min_le_left _ _
  refine ⟨δ, hδ, hδ', fun y hy => ?_⟩
  have hyb : y ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    have := min_le_right (1 / 4 : ℝ) (r / 4)
    dsimp [δ] at hy
    linarith
  have hyI : y ∈ Icc (-1 : ℝ) 1 := abs_le.mp (hy.trans (by linarith))
  have hre := hrb y hyb
  rw [Real.norm_of_nonneg (sq_nonneg (q * y))] at hre
  norm_num [Finset.sum_range_succ, Real.norm_eq_abs] at hre
  rw [expRemainder, truncatedSquare, indicator_of_mem hyI, indicator_of_mem hyI]
  calc
    _ = |Real.exp (q * y) - (1 + q * y + (q * y) ^ 2 / 2)| := by ring_nf
    _ ≤ c / q ^ 2 * (q * y) ^ 2 := by
      exact hre
    _ = _ := by rw [mul_pow]; field_simp

private theorem abs_compensation_error {q η : ℝ} (hq : 0 < q)
    (hη : 0 < η) (hη' : η ≤ 1 / 4) (y : ℝ) :
    |smoothCompensation η (clippedLog (ratio y)) * compensation q (clippedLog (ratio y)) -
      (Icc (-1 : ℝ) 1).indicator (compensation q) y| ≤
      (2 * q + 2 * q ^ 2) * compensationBump η y := by
  have hC : 0 ≤ 2 * q + 2 * q ^ 2 := by positivity
  by_cases hy : |y| ≤ 1
  · have hyI : y ∈ Icc (-1 : ℝ) 1 := abs_le.mp hy
    rw [indicator_of_mem hyI, clippedLog_of_abs_le_two (hy.trans (by norm_num))]
    have hs : smoothCompensation η y = 1 :=
      clipUnit_of_one_le ((le_div_iff₀ hη).mpr (by linarith))
    rw [hs, one_mul, sub_self, abs_zero]
    exact mul_nonneg hC (clipUnit_nonneg _)
  · have hy' : 1 < |y| := lt_of_not_ge hy
    have hyI : y ∉ Icc (-1 : ℝ) 1 := fun h => hy (abs_le.mpr h)
    rw [indicator_of_notMem hyI, sub_zero]
    by_cases hyη : |y| ≤ 1 + η
    · have hy₂ : |y| ≤ 2 := by linarith
      rw [clippedLog_of_abs_le_two hy₂,
        compensationBump_one hη (by rw [abs_of_nonneg (sub_nonneg.mpr hy'.le)]; linarith),
        mul_one, abs_mul, abs_of_nonneg (show 0 ≤ smoothCompensation η y from clipUnit_nonneg _)]
      refine (mul_le_mul_of_nonneg_right (clipUnit_le_one _) (abs_nonneg _)).trans ?_
      rw [one_mul, compensation]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hq.le, abs_of_nonneg (by positivity : 0 ≤ q ^ 2 * y ^ 2 / 2)]
      have hs : y ^ 2 ≤ 4 := by nlinarith [sq_abs y, abs_nonneg y]
      exact add_le_add (by
        simpa only [mul_comm q 2] using mul_le_mul_of_nonneg_left hy₂ hq.le)
        (by linarith [mul_le_mul_of_nonneg_left hs (sq_nonneg q)])
    · have hcut : smoothCompensation η (clippedLog (ratio y)) = 0 := by
        apply clipUnit_of_nonpos
        rw [abs_clippedLog]
        exact div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (le_min (le_of_not_ge hyη) (by linarith))) hη.le
      rw [hcut, zero_mul, abs_zero]
      exact mul_nonneg hC (clipUnit_nonneg _)

private theorem abs_exp_cap_error {q β R : ℝ} (hq : 0 < q) (hβ : q < β)
    (hR : 1 ≤ R) (y : ℝ) :
    |Real.exp (q * y) - cappedRatio R (ratio y) ^ q| ≤
      Real.exp (-(β - q) * R) * upperExponential β y := by
  rw [cappedRatio_apply, ← Real.exp_mul, mul_comm (min y R) q]
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_left y R) hq.le)
  rw [abs_of_nonneg (sub_nonneg.mpr he)]
  by_cases hy : y ≤ R
  · rw [min_eq_left hy, sub_self]
    apply mul_nonneg (Real.exp_nonneg _)
    exact indicator_nonneg (fun _ _ => Real.exp_nonneg _) _
  · have hyI : y ∈ Ici (1 : ℝ) := hR.trans (le_of_not_ge hy)
    rw [upperExponential, indicator_of_mem hyI]
    calc
      _ ≤ Real.exp (q * y) := sub_le_self _ (Real.exp_nonneg _)
      _ = Real.exp (-(β - q) * y) * Real.exp (β * y) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (le_of_not_ge hy) (neg_nonpos.mpr (sub_nonneg.mpr hβ.le))))
        (Real.exp_nonneg _)

private theorem abs_remainder_error {q β δ η R c : ℝ} (hq : 0 < q) (hβ : q < β)
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) (hη : 0 < η) (hη' : η ≤ 1 / 4)
    (hR : 1 ≤ R) (hc : 0 < c)
    (hnear : ∀ y, |y| ≤ 2 * δ → |expRemainder q y| ≤ c * truncatedSquare y) (y : ℝ) :
    |expRemainder q y - expApprox q δ η R (ratio y)| ≤ c * truncatedSquare y +
      (2 * q + 2 * q ^ 2) * compensationBump η y +
      Real.exp (-(β - q) * R) * upperExponential β y := by
  let χ := nearCut δ (ratio y)
  have hχ0 : 0 ≤ χ := clipUnit_nonneg _
  have hχ1 : χ ≤ 1 := clipUnit_le_one _
  let U := Real.exp (q * y) - cappedRatio R (ratio y) ^ q
  let J := smoothCompensation η (clippedLog (ratio y)) * compensation q (clippedLog (ratio y)) -
    (Icc (-1 : ℝ) 1).indicator (compensation q) y
  have heq : expRemainder q y - expApprox q δ η R (ratio y) =
      (1 - χ) * expRemainder q y + χ * (J + U) := by
    have hr : expRemainder q y =
        Real.exp (q * y) - 1 - (Icc (-1 : ℝ) 1).indicator (compensation q) y := rfl
    rw [hr]
    unfold expApprox χ J U
    ring
  have hn : (1 - χ) * |expRemainder q y| ≤ c * truncatedSquare y := by
    by_cases h : |y| ≤ 2 * δ
    · exact ((mul_le_mul_of_nonneg_right (by linarith : 1 - χ ≤ 1) (abs_nonneg _)).trans
        (by simpa only [one_mul] using hnear y h))
    · have hχ : χ = 1 := by
        apply clipUnit_of_one_le
        rw [abs_clippedLog]
        apply (le_div_iff₀ hδ).mpr
        have h2δ : 2 * δ ≤ min |y| 2 := le_min (le_of_not_ge h) (by linarith)
        linarith
      rw [hχ, sub_self, zero_mul]
      exact mul_nonneg hc.le (indicator_nonneg (fun _ _ => sq_nonneg _) _)
  rw [heq]
  have hs : χ * |J + U| ≤ |J| + |U| := by
    calc
      _ ≤ χ * (|J| + |U|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) hχ0
      _ ≤ _ := by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hχ1 (add_nonneg (abs_nonneg _) (abs_nonneg _))
  have ht := abs_exp_cap_error hq hβ hR y
  have hj := abs_compensation_error hq hη hη' y
  have habs := abs_add_le ((1 - χ) * expRemainder q y) (χ * (J + U))
  rw [abs_mul, abs_mul χ, abs_of_nonneg (sub_nonneg.mpr hχ1), abs_of_nonneg hχ0] at habs
  change |U| ≤ _ at ht
  change |J| ≤ _ at hj
  exact habs.trans ((add_le_add hn (hs.trans (add_le_add hj ht))).trans_eq (by ring))

private theorem integrable_truncatedSquare {μ : Measure ℝ}
    (hμ : Integrable (fun y : ℝ => min 1 (y ^ 2)) μ) : Integrable truncatedSquare μ := by
  apply hμ.mono'
    ((measurable_id.pow_const 2).indicator measurableSet_Icc).aestronglyMeasurable
  apply ae_of_all
  intro y
  change ‖truncatedSquare y‖ ≤ min 1 (y ^ 2)
  by_cases hy : y ∈ Icc (-1 : ℝ) 1
  · rw [truncatedSquare, indicator_of_mem hy, Real.norm_of_nonneg (sq_nonneg _)]
    exact le_min (by nlinarith [hy.1, hy.2]) le_rfl
  · rw [truncatedSquare, indicator_of_notMem hy, norm_zero]
    exact le_min zero_le_one (sq_nonneg _)

/-- The truncated square is integrable under the Lévy weight condition. -/
public theorem integrableOn_truncated_square {μ : Measure ℝ}
    (hμ : Integrable (fun y : ℝ => min 1 (y ^ 2)) μ) :
    IntegrableOn (fun y : ℝ => y ^ 2) (Icc (-1) 1) μ :=
  (integrable_indicator_iff measurableSet_Icc).1 (integrable_truncatedSquare hμ)

private theorem integrable_compensationBump {μ : Measure ℝ}
    (hμ : Integrable (fun y : ℝ => min 1 (y ^ 2)) μ) {η : ℝ}
    (hη : 0 < η) (hη' : η ≤ 1 / 4) : Integrable (compensationBump η) μ := by
  apply (hμ.const_mul 4).mono' (continuous_compensationBump η).aestronglyMeasurable
  apply ae_of_all
  intro y
  change ‖compensationBump η y‖ ≤ 4 * min 1 (y ^ 2)
  rw [Real.norm_of_nonneg (show 0 ≤ compensationBump η y from clipUnit_nonneg _)]
  exact compensationBump_le_moment hη hη'

private theorem integrable_levyWeight (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (fun y : ℝ => min 1 (y ^ 2)) μ := by
  refine (integrable_const (1 : ℝ)).mono'
    (continuous_const.min (continuous_id.pow 2)).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [Real.norm_of_nonneg (le_min zero_le_one (sq_nonneg _))]
  exact min_le_left _ _

private theorem abs_integral_remainder_error {μ : Measure ℝ} {q β c δ η R : ℝ}
    (hμ : Integrable (fun y : ℝ => min 1 (y ^ 2)) μ)
    (hi : Integrable (expRemainder q) μ) (ht : Integrable (upperExponential β) μ)
    (hq : 0 < q) (hβ : q < β) (hc : 0 < c) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4)
    (hη : 0 < η) (hη' : η ≤ 1 / 4) (hR : 1 ≤ R)
    (hnear : ∀ y, |y| ≤ 2 * δ → |expRemainder q y| ≤ c * truncatedSquare y) :
    |(∫ y, expRemainder q y ∂μ) - ∫ y, expApprox q δ η R (ratio y) ∂μ| ≤
      c * (∫ y, truncatedSquare y ∂μ) + (2 * q + 2 * q ^ 2) *
        (∫ y, compensationBump η y ∂μ) + Real.exp (-(β - q) * R) *
        (∫ y, upperExponential β y ∂μ) := by
  let F : ℝ → ℝ := expApprox q δ η R ∘ ratio
  let Δ : ℝ → ℝ := expRemainder q - F
  let C := 2 * q + 2 * q ^ 2
  let t := Real.exp (-(β - q) * R)
  let S := fun y => c * truncatedSquare y
  let B := fun y => C * compensationBump η y
  let U := fun y => t * upperExponential β y
  have hS : Integrable S μ := (integrable_truncatedSquare hμ).const_mul c
  have hB : Integrable B μ := (integrable_compensationBump hμ hη hη').const_mul C
  have hU : Integrable U μ := ht.const_mul t
  have hF : AEStronglyMeasurable F μ := ((continuous_expApprox hq.le δ η R).measurable.comp
    (ENNReal.measurable_ofReal.comp Real.continuous_exp.measurable)).aestronglyMeasurable
  have hΔ : Integrable Δ μ := by
    apply ((hS.add hB).add hU).mono' (hi.aestronglyMeasurable.sub hF)
    apply ae_of_all
    intro y
    change ‖expRemainder q y - F y‖ ≤ S y + B y + U y
    rw [Real.norm_eq_abs]
    exact abs_remainder_error hq hβ hδ hδ' hη hη' hR hc hnear y
  have hFi : Integrable F μ := by
    refine (hi.sub hΔ).congr (ae_of_all _ fun y => ?_)
    exact sub_sub_cancel _ _
  change |(∫ y, expRemainder q y ∂μ) - ∫ y, F y ∂μ| ≤ _
  rw [← integral_sub hi hFi, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm Δ).trans ?_
  calc
    _ ≤ ∫ y, S y + B y + U y ∂μ :=
      integral_mono hΔ.norm ((hS.add hB).add hU) fun y => by
        rw [Real.norm_eq_abs]
        exact abs_remainder_error hq hβ hδ hδ' hη hη' hR hc hnear y
    _ = _ := by
      change (∫ y, (S + B) y + U y ∂μ) = _
      rw [integral_add (hS.add hB) hU]
      change ((∫ y, S y + B y ∂μ) + ∫ y, U y ∂μ) = _
      rw [integral_add hS hB]
      simp only [S, B, U, C, t, integral_const_mul]

/-- Vague convergence and the two tail controls give convergence of the compensated remainder. -/
public theorem tendsto_expRemainder
    (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (μ : ℕ → Measure ℝ) [∀ n, IsFiniteMeasure (μ n)]
    (ν : Measure ℝ)
    (hvague : ∀ f : C({z : ℝ≥0∞ // z ≠ 1}, ℝ), HasCompactSupport f →
      Tendsto (fun n => a n * ∫ y,
        (if h : ENNReal.ofReal (Real.exp y) = 1 then 0 else f ⟨_, h⟩) ∂μ n)
        atTop (𝓝 (∫ y, (if h : ENNReal.ofReal (Real.exp y) = 1 then 0 else f ⟨_, h⟩) ∂ν)))
    (hneg : ν {-1} = 0) (hpos : ν {1} = 0)
    (hν : Integrable (fun y : ℝ => min 1 (y ^ 2)) ν)
    {q β m : ℝ} (hq : 0 < q) (hβ : q < β)
    (h₂ : Tendsto (fun n => a n * ∫ y in Icc (-1 : ℝ) 1, y ^ 2 ∂μ n) atTop (𝓝 m))
    (hiν : Integrable (expRemainder q) ν)
    (hiμ : ∀ᶠ n in atTop, Integrable (expRemainder q) (μ n))
    (htν : IntegrableOn (fun y : ℝ => Real.exp (β * y)) (Ici 1) ν)
    (htμ : ∀ᶠ n in atTop, IntegrableOn (fun y : ℝ => Real.exp (β * y)) (Ici 1) (μ n))
    {A : ℝ} (hA : ∀ᶠ n in atTop, a n * ∫ y in Ici (1 : ℝ), Real.exp (β * y) ∂μ n ≤ A) :
    Tendsto (fun n => a n * ∫ y, expRemainder q y ∂μ n) atTop
      (𝓝 (∫ y, expRemainder q y ∂ν)) := by
  have hcont (F : ℝ≥0∞ → ℝ) (hF : Continuous F) {δ : ℝ} (hδ : 0 < δ)
      (h0 : ∀ z ∈ Ioo (ratio (-δ)) (ratio δ), F z = 0) :
      Tendsto (fun n => a n * ∫ y, F (ratio y) ∂μ n) atTop (𝓝 (∫ y, F (ratio y) ∂ν)) := by
    obtain ⟨f, hf, he⟩ := exists_continuous_compact_ratio_test F hF hδ h0
    have h := hvague f hf
    change Tendsto (fun n => a n * ∫ y, (if h : ratio y = 1 then 0 else f ⟨_, h⟩) ∂μ n)
      atTop (𝓝 (∫ y, (if h : ratio y = 1 then 0 else f ⟨_, h⟩) ∂ν)) at h
    simpa only [he] using h
  have hB (η : ℝ) (hη : 0 < η) (hη' : η ≤ 1 / 4) :
      Tendsto (fun n => a n * ∫ y, compensationBump η y ∂μ n) atTop
        (𝓝 (∫ y, compensationBump η y ∂ν)) := by
    have h := hcont (compensationBump η ∘ clippedLog)
      ((continuous_compensationBump η).comp continuous_clippedLog)
      (show 0 < (1 : ℝ) / 2 by norm_num) (by
        intro z hz
        apply compensationBump_zero hη
        linarith [ratio_mem_near (by norm_num : (1 : ℝ) / 2 ≤ 2) hz,
          neg_le_abs (|clippedLog z| - 1)])
    simpa only [Function.comp_apply, compensationBump_clippedLog hη hη'] using h
  have hS (ρ : Measure ℝ) : (∫ y, truncatedSquare y ∂ρ) =
      ∫ y in Icc (-1 : ℝ) 1, y ^ 2 ∂ρ := integral_indicator measurableSet_Icc
  have hT (ρ : Measure ℝ) : (∫ y, upperExponential β y ∂ρ) =
      ∫ y in Ici (1 : ℝ), Real.exp (β * y) ∂ρ := integral_indicator measurableSet_Ici
  let M := max (max (m + 1) (∫ y, truncatedSquare y ∂ν))
    (max 1 (max A (∫ y, upperExponential β y ∂ν)))
  have hM : 0 < M :=
    zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_right _ _))
  have hSμ : ∀ᶠ n in atTop, a n * (∫ y, truncatedSquare y ∂μ n) ≤ M := by
    filter_upwards [h₂.eventually (Iio_mem_nhds (lt_add_one m))] with n hn
    rw [hS]
    exact hn.le.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hSν : (∫ y, truncatedSquare y ∂ν) ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hTμ : ∀ᶠ n in atTop, a n * (∫ y, upperExponential β y ∂μ n) ≤ M :=
    hA.mono fun n hn => (by rwa [hT] : a n * ∫ y, upperExponential β y ∂μ n ≤ A).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hTν : (∫ y, upperExponential β y ∂ν) ≤ M :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let e := ε / 12
  have he : 0 < e := by dsimp [e]; positivity
  let c := e / M
  have hc : 0 < c := div_pos he hM
  have hcm : c * M = e := div_mul_cancel₀ _ hM.ne'
  obtain ⟨δ, hδ, hδ', hnear⟩ := exists_expRemainder_bound hq hc
  let P := 2 * q + 2 * q ^ 2
  have hP : 0 < P := by dsimp [P]; positivity
  obtain ⟨η, hη, hη', hBν⟩ := exists_small_compensationBump hneg hpos hν (div_pos he hP)
  have hBμ := (hB η hη hη').eventually (Iio_mem_nhds hBν)
  have heR : Tendsto (fun R : ℝ => Real.exp (-(β - q) * R)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos (sub_pos.mpr hβ))).mpr tendsto_id)
  obtain ⟨R, hR, hR'⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (heR.eventually (Iio_mem_nhds hc))).exists
  let F := expApprox q δ η R
  have hcore := Metric.tendsto_nhds.mp
    (hcont F (continuous_expApprox hq.le δ η R) hδ (expApprox_zero_near hδ (by linarith)))
    (ε / 3) (by positivity)
  have ht : Real.exp (-(β - q) * R) * M ≤ e :=
    (mul_le_mul_of_nonneg_right hR'.le hM.le).trans_eq hcm
  have htI (ρ : Measure ℝ) (h : IntegrableOn (fun y : ℝ => Real.exp (β * y)) (Ici 1) ρ) :
      Integrable (upperExponential β) ρ := (integrable_indicator_iff measurableSet_Ici).2 h
  have hνerr := abs_integral_remainder_error hν hiν (htI ν htν)
    hq hβ hc hδ hδ' hη hη' hR hnear
  have small (S B U : ℝ) (hS : S ≤ M) (hB : B ≤ e / P) (hU : U ≤ M) :
      c * S + P * B + Real.exp (-(β - q) * R) * U ≤ e + e + e := by
    refine add_le_add (add_le_add
      ((mul_le_mul_of_nonneg_left hS hc.le).trans_eq hcm) ?_) ?_
    · exact (mul_le_mul_of_nonneg_left hB hP.le).trans_eq
        (by rw [mul_comm, div_mul_cancel₀ _ hP.ne'])
    · exact (mul_le_mul_of_nonneg_left hU (Real.exp_nonneg _)).trans ht
  filter_upwards [hSμ, hBμ, hTμ, hiμ, htμ, hcore] with n hnS hnB hnT hni hnt hncore
  have hνerr' := hνerr.trans (small _ _ _ hSν hBν.le hTν)
  have hnerr := abs_integral_remainder_error (integrable_levyWeight (μ n)) hni (htI _ hnt)
    hq hβ hc hδ hδ' hη hη' hR hnear
  have hnerr' : |a n * (∫ y, expRemainder q y ∂μ n) -
      a n * (∫ y, F (ratio y) ∂μ n)| ≤ e + e + e := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (ha n)]
    refine (mul_le_mul_of_nonneg_left hnerr (ha n)).trans ?_
    simp only [mul_add]
    calc
      _ = c * (a n * ∫ y, truncatedSquare y ∂μ n) +
          P * (a n * ∫ y, compensationBump η y ∂μ n) +
          Real.exp (-(β - q) * R) * (a n * ∫ y, upperExponential β y ∂μ n) := by
        dsimp [P]
        ring
      _ ≤ _ := small _ _ _ hnS hnB.le hnT
  have htri := dist_triangle4 (a n * ∫ y, expRemainder q y ∂μ n)
    (a n * ∫ y, F (ratio y) ∂μ n) (∫ y, F (ratio y) ∂ν)
    (∫ y, expRemainder q y ∂ν)
  simp only [Real.dist_eq] at htri hncore ⊢
  rw [abs_sub_comm (∫ y, F (ratio y) ∂ν)] at htri
  have : (e + e + e) + ε / 3 + (e + e + e) < ε := by dsimp [e]; linarith
  linarith only [htri, hncore, hnerr', hνerr', this]

end BGW.Probability.TimeChange.FosterEstimates
