/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.TimeChange.LogJumpGeneratorAuxRemainder
import all BGW.Probability.TimeChange.LogJumpGeneratorAuxBoundary
import all BGW.Probability.TimeChange.LogJumpGeneratorAuxCompactTests
import all BGW.Probability.TimeChange.LogJumpGeneratorAuxTaylor
import all BGW.Probability.TimeChange.LogJumpGeneratorAuxTail
import BGW.Probability.TimeChange.LogJumpGeneratorAuxCompensated

/-!
# Compact generator convergence for [BertoinKortchemski2016]

A2 supplies the linear and quadratic terms. A1 controls the remainder between the neutral
jump and the extreme tail.
-/

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal

namespace BGW.Probability.TimeChange

private noncomputable def truncatedSquare (y : ℝ) : ℝ :=
  (Icc (-1 : ℝ) 1).indicator (fun z => z ^ 2) y

private def levyWeight (y : ℝ) : ℝ := min 1 (y ^ 2)

private theorem integrable_levyWeight (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable levyWeight μ := by
  apply (integrable_const 1).mono'
  · exact (continuous_const.min (continuous_id.pow 2)).aestronglyMeasurable
  · filter_upwards [] with y
    change |min 1 (y ^ 2)| ≤ 1
    rw [abs_of_nonneg (le_min zero_le_one (sq_nonneg y))]
    exact min_le_left _ _

private theorem integrable_truncatedSquare {μ : Measure ℝ} (hμ : Integrable levyWeight μ) :
    Integrable truncatedSquare μ := by
  apply hμ.mono'
  · exact ((continuous_id.pow 2).measurable.indicator measurableSet_Icc).aestronglyMeasurable
  · filter_upwards [] with y
    by_cases hy : y ∈ Icc (-1 : ℝ) 1
    · have hy' := abs_le.mpr hy
      have hs : y ^ 2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg y) hy' 2
      simp [truncatedSquare, hy, Real.norm_eq_abs, levyWeight, min_eq_right hs]
    · simp [truncatedSquare, hy, levyWeight, sq_nonneg]

private theorem integrable_tail_indicator {μ : Measure ℝ} (hμ : Integrable levyWeight μ)
    {R : ℕ} (hR : 1 ≤ R) :
    Integrable ((jumpTail R).indicator (fun _ => (1 : ℝ))) μ := by
  apply hμ.mono'
  · exact (measurable_const.indicator (measurable_jumpTail R)).aestronglyMeasurable
  · filter_upwards [] with y
    by_cases hy : y ∈ jumpTail R
    · have hRy : 1 ≤ |y| := (by exact_mod_cast hR : (1 : ℝ) ≤ R).trans (le_of_lt hy)
      have hs : (1 : ℝ) ≤ y ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ zero_le_one hRy 2
      simp [hy, levyWeight, min_eq_left hs]
    · simp [hy, levyWeight, sq_nonneg]

private theorem integrable_jumpRemainder {μ : Measure ℝ} (hμ : Integrable levyWeight μ)
    (f : ℝ → ℝ) (hf : f ∈ smoothCompactSupportTestSet) (x : ℝ) :
    Integrable (jumpRemainder f x) μ := by
  obtain ⟨C, hC, ht⟩ := second_order_remainder_bound hf
  obtain ⟨B, hB, hb⟩ := exists_bound_of_compactSupport hf.1.continuous hf.2
  apply (hμ.const_mul (C + 2 * B)).mono'
  · apply (Measurable.sub _ _).aestronglyMeasurable
    · exact ((hf.1.continuous.comp (continuous_const.add continuous_id)).sub
        continuous_const).measurable
    · exact ((continuous_const.mul continuous_id).add
        (continuous_const.mul ((continuous_id.pow 2).div_const 2))).measurable.indicator
          measurableSet_Icc
  · filter_upwards [] with y
    by_cases hy : |y| ≤ 1
    · have hs : y ^ 2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg y) hy 2
      have hy' : y ∈ Icc (-1 : ℝ) 1 := abs_le.mp hy
      rw [Real.norm_eq_abs, jumpRemainder, indicator_of_mem hy',
        levyWeight, min_eq_right hs]
      apply (show |jumpIncrement f x y - jumpTaylor f x y| ≤ C * |y| ^ 3 by
        simpa only [jumpIncrement, jumpTaylor, sub_sub, add_assoc] using ht x y).trans
      rw [pow_succ, sq_abs]
      calc
        C * (y ^ 2 * |y|) ≤ C * (y ^ 2 * 1) := by gcongr
        _ ≤ _ := by rw [mul_one]; gcongr; linarith
    · have hs : 1 ≤ y ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ zero_le_one (le_of_not_ge hy) 2
      have hy' : y ∉ Icc (-1 : ℝ) 1 := fun h => hy (abs_le.mpr h)
      rw [Real.norm_eq_abs, jumpRemainder, indicator_of_notMem hy',
        sub_zero, levyWeight, min_eq_left hs, mul_one]
      exact (abs_sub _ _).trans (by linarith [hb (x + y), hb x])

private theorem abs_integral_error_jumpApprox {μ : Measure ℝ}
    {f : ℝ → ℝ} (hf : f ∈ smoothCompactSupportTestSet) {C δ η : ℝ} {R : ℕ} (hR : 1 ≤ R)
    (hμ : Integrable levyWeight μ) (hC : 0 ≤ C)
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) (hη : 0 < η) (hη' : η ≤ 1 / 4)
    (hTaylor : ∀ x y, |jumpIncrement f x y - jumpTaylor f x y| ≤ C * |y| ^ 3)
    (hInc : ∀ x y, |jumpIncrement f x y| ≤ C)
    (hPoly : ∀ x y, |y| ≤ 1 → |jumpTaylor f x y| ≤ C) (x : ℝ) :
    |(∫ y, jumpRemainder f x y ∂μ) - (∫ y, jumpApprox δ η R f x y ∂μ)| ≤
      C * (2 * δ * (∫ y, truncatedSquare y ∂μ) +
        (∫ y, compensationBump η y ∂μ) + μ.real (jumpTail R)) := by
  have hquad := integrable_truncatedSquare hμ
  have hbump : Integrable (compensationBump η) μ := by
    apply (hμ.const_mul 4).mono' (continuous_compensationBump η).aestronglyMeasurable
    exact Eventually.of_forall fun y => by
      have hn : 0 ≤ compensationBump η y := clipUnit_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg hn]
      exact compensationBump_le_moment hη hη'
  have htail := integrable_tail_indicator hμ hR
  let D : ℝ → ℝ := fun y => 2 * δ * truncatedSquare y +
    compensationBump η y + (jumpTail R).indicator (fun _ => (1 : ℝ)) y
  have hD : Integrable D μ := ((hquad.const_mul _).add hbump).add htail
  have hrem := integrable_jumpRemainder hμ f hf x
  have hbound (y : ℝ) : |jumpRemainder f x y - jumpApprox δ η R f x y| ≤ C * D y :=
    abs_error_jumpApprox hC hδ hδ' hη hη' (by exact_mod_cast hR) hTaylor hInc hPoly x y
  have hdiff : Integrable (fun y => jumpRemainder f x y - jumpApprox δ η R f x y) μ := by
    apply (hD.const_mul C).mono'
    · exact hrem.aestronglyMeasurable.sub
        (continuous_jumpApprox hf.1.continuous δ η R x).aestronglyMeasurable
    · exact Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hbound y
  have happ : Integrable (jumpApprox δ η R f x) μ := by
    convert hrem.sub hdiff using 1
    funext y
    simp
  have hd := abs_integral_sub_le hrem happ hD hbound
  dsimp only [D] at hd
  have hsum := integral_add ((hquad.const_mul (2 * δ)).add hbump) htail
  simp only [Pi.add_apply] at hsum
  rwa [hsum, integral_add (hquad.const_mul (2 * δ)) hbump, integral_const_mul,
    integral_indicator_const _ (measurable_jumpTail R), smul_eq_mul, mul_one] at hd

private theorem exists_remainder_constants {f : ℝ → ℝ} (hf : f ∈ smoothCompactSupportTestSet) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ x y, |jumpIncrement f x y - jumpTaylor f x y| ≤ C * |y| ^ 3) ∧
      (∀ x y, |jumpIncrement f x y| ≤ C) ∧
      (∀ x y, |y| ≤ 1 → |jumpTaylor f x y| ≤ C) := by
  obtain ⟨A, hA, ha⟩ := second_order_remainder_bound hf
  obtain ⟨B, hB, hb⟩ := exists_bound_of_compactSupport hf.1.continuous hf.2
  have hf' := contDiff_deriv_top hf.1
  obtain ⟨D, hD, hd⟩ := exists_bound_of_compactSupport hf'.continuous hf.2.deriv
  obtain ⟨E, hE, he⟩ :=
    exists_bound_of_compactSupport (contDiff_deriv_top hf').continuous hf.2.deriv.deriv
  let C := A + 2 * B + D + E
  refine ⟨C, by dsimp [C]; positivity, ?_, ?_, ?_⟩
  · intro x y
    have h := ha x y
    rw [jumpIncrement, jumpTaylor, ← sub_sub]
    exact h.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity))
  · intro x y
    exact (abs_sub _ _).trans (by dsimp [C]; linarith [hb (x + y), hb x])
  · intro x y hy
    have hs : y ^ 2 ≤ 1 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg y) hy 2
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ y ^ 2 / 2)]
    calc
      _ ≤ D * 1 + E * 1 := by gcongr <;> first | exact hd x | exact he x | linarith
      _ ≤ _ := by dsimp [C]; linarith

private theorem tendstoUniformlyOn_remainder (data : LogJumpGeneratorData) (hdata : data.Valid)
    (hA1 : scaledJumpRatioVagueConvergence data) (hA2 : scaledTruncatedLogJumpMomentsConverge data) (f : ℝ → ℝ) (hf : f ∈ smoothCompactSupportTestSet)
    {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun j x => ∫ y, jumpRemainder f x y ∂scaledJumpLaw data j)
      (fun x => ∫ y, jumpRemainder f x y ∂data.Pi) atTop K := by
  let _ : IsMarkovKernel data.P := hdata.1
  have hmom (μ : Measure ℝ) :
      (∫ y, truncatedSquare y ∂μ) = ∫ y in Icc (-1) 1, y ^ 2 ∂μ :=
    integral_indicator measurableSet_Icc
  have hconv : Tendsto (fun j => ∫ y, truncatedSquare y ∂scaledJumpLaw data j) atTop
      (𝓝 ((data.σ : ℝ) ^ 2 + ∫ y, truncatedSquare y ∂data.Pi)) := by
    simpa only [integral_scaledJumpLaw data hdata, hmom] using hA2.2
  obtain ⟨B₀, hB₀⟩ := (Metric.isBounded_range_of_tendsto _ hconv).subset_closedBall 0
  let B := max (max B₀ 0) (∫ y, truncatedSquare y ∂data.Pi)
  have hB : 0 ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have hjB (j : ℕ) : (∫ y, truncatedSquare y ∂scaledJumpLaw data j) ≤ B := by
    have hp := Metric.mem_closedBall.mp (hB₀ ⟨j, rfl⟩)
    rw [Real.dist_eq, sub_zero] at hp
    exact (le_abs_self _).trans (hp.trans ((le_max_left _ _).trans (le_max_left _ _)))
  obtain ⟨C, hC, hTaylor, hInc, hPoly⟩ := exists_remainder_constants hf
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let e := ε / (12 * (C + 1))
  have he : 0 < e := by dsimp [e]; positivity
  let δ := min (1 / 4) (e / (2 * (B + 1)))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ' : δ ≤ 1 / 4 := min_le_left _ _
  have hδB : 2 * δ * B ≤ e := by
    have hδB' := (le_div_iff₀ (by positivity : 0 < 2 * (B + 1))).mp
      (min_le_right (1 / 4) (e / (2 * (B + 1))))
    dsimp [δ] at *
    nlinarith
  obtain ⟨η, hη, hη', hηPi, hηj⟩ :=
    exists_eventually_small_compensationBump data hdata hA1 he
  obtain ⟨R, hR, htailj, htailPi⟩ := exists_uniform_logRatioJumpTail data hdata hA1 he
  have hmiddle := (Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_jumpApprox data hdata hA1 hf hK (η := η) hδ
      (R := R) (by exact_mod_cast hR))) (ε / 3) (by positivity)
  filter_upwards [hηj, hmiddle] with j hj hmid
  intro x hx
  let _ := finite_scaledJumpLaw data j
  have h₁ := abs_integral_error_jumpApprox hf hR (integrable_levyWeight (scaledJumpLaw data j))
    hC hδ hδ' hη hη' hTaylor hInc hPoly x
  have h₂ := abs_integral_error_jumpApprox hf hR hdata.2.2.2.2.2.2.2
    hC hδ hδ' hη hη' hTaylor hInc hPoly x
  have hmid' := hmid x hx
  rw [← integral_scaledJumpLaw data hdata] at hmid'
  have small (m u v : ℝ) (hm : m ≤ B) (hu : u ≤ e) (hv : v ≤ e) :
      C * (2 * δ * m + u + v) ≤ ε / 4 := by
    calc
      _ ≤ C * (e + e + e) := by
        apply mul_le_mul_of_nonneg_left _ hC
        have hh := (mul_le_mul_of_nonneg_left hm (show 0 ≤ 2 * δ by positivity)).trans hδB
        linarith
      _ ≤ (C + 1) * (e + e + e) := by gcongr; linarith
      _ = ε / 4 := by
        dsimp [e]
        field_simp [show C + 1 ≠ 0 by positivity]
        norm_num
  have hj' := h₁.trans (small _ _ _ (hjB j) hj.le (htailj j).le)
  have hp := h₂.trans (small _ _ _ (le_max_right _ _) hηPi.le htailPi.le)
  calc
    _ ≤ dist (∫ y, jumpRemainder f x y ∂data.Pi)
          (∫ y, jumpApprox δ η R f x y ∂data.Pi) +
        dist (∫ y, jumpApprox δ η R f x y ∂data.Pi)
          (∫ y, jumpApprox δ η R f x y ∂scaledJumpLaw data j) +
        dist (∫ y, jumpApprox δ η R f x y ∂scaledJumpLaw data j)
          (∫ y, jumpRemainder f x y ∂scaledJumpLaw data j) := dist_triangle4 _ _ _ _
    _ < ε := by
      rw [Real.dist_eq, Real.dist_eq, Real.dist_eq]
      rw [Real.dist_eq] at hmid'
      rw [abs_sub_comm _ (∫ y, jumpRemainder f x y ∂scaledJumpLaw data j)]
      linarith

private theorem tendstoUniformlyOn_mul_bounded {F : ℕ → ℝ} {b : ℝ}
    (hF : Tendsto F atTop (𝓝 b)) {v : ℝ → ℝ} {K : Set ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hv : ∀ x ∈ K, |v x| ≤ B) :
    TendstoUniformlyOn (fun j x => F j * v x) (fun x => b * v x) atTop K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hε' : 0 < ε / (B + 1) := by positivity
  filter_upwards [hF.eventually (Metric.ball_mem_nhds b hε')] with j hj
  intro x hx
  have hdist : |b - F j| < ε / (B + 1) := by
    simpa [Metric.mem_ball, Real.dist_eq, abs_sub_comm b (F j)] using hj
  rw [Real.dist_eq, ← sub_mul, abs_mul]
  calc
    _ ≤ |b - F j| * (B + 1) :=
      mul_le_mul_of_nonneg_left ((hv x hx).trans (by linarith)) (abs_nonneg _)
    _ < ε := (lt_div_iff₀ (by positivity)).mp hdist

private theorem compound_eq_remainder_add_moments (data : LogJumpGeneratorData) (hdata : data.Valid)
    (f : ℝ → ℝ) (hf : f ∈ smoothCompactSupportTestSet) (j : ℕ) (x : ℝ) :
    compoundGenerator data j f x =
      (∫ y, jumpRemainder f x y ∂scaledJumpLaw data j) +
        (data.a j * ∫ y in Icc (-1) 1, y ∂logRatioJumpLaw data.P j) * deriv f x +
        (data.a j * ∫ y in Icc (-1) 1, y ^ 2 ∂logRatioJumpLaw data.P j) *
          (deriv (deriv f) x / 2) := by
  let _ : IsMarkovKernel data.P := hdata.1
  let _ := finite_scaledJumpLaw data j
  let μ := scaledJumpLaw data j
  let q : Set ℝ := Icc (-1) 1
  have hlin : Integrable (q.indicator (fun y => y)) μ := by
    apply (integrable_const 1).mono'
      (measurable_id.indicator measurableSet_Icc).aestronglyMeasurable
    filter_upwards [] with y
    rw [Real.norm_eq_abs]
    by_cases hy : y ∈ q
    · rw [indicator_of_mem hy]
      exact abs_le.mpr hy
    · rw [indicator_of_notMem hy, abs_zero]
      exact zero_le_one
  have hsq := integrable_truncatedSquare (integrable_levyWeight μ)
  have hr := integrable_jumpRemainder (integrable_levyWeight μ) f hf x
  have hsplit (y : ℝ) :
      jumpIncrement f x y = jumpRemainder f x y +
        deriv f x * q.indicator (fun z => z) y +
        (deriv (deriv f) x / 2) * truncatedSquare y := by
    by_cases hy : y ∈ q
    · change y ∈ Icc (-1 : ℝ) 1 at hy
      unfold jumpRemainder jumpTaylor truncatedSquare q
      simp only [indicator_of_mem hy]
      ring
    · change y ∉ Icc (-1 : ℝ) 1 at hy
      simp [jumpRemainder, truncatedSquare, hy, q]
  unfold compoundGenerator
  rw [← integral_scaledJumpLaw data hdata]
  change (∫ y, jumpIncrement f x y ∂μ) = _
  simp_rw [hsplit]
  have hl := hlin.const_mul (deriv f x)
  have hsum := integral_add (hr.add hl) (hsq.const_mul (deriv (deriv f) x / 2))
  simp only [Pi.add_apply] at hsum
  rw [hsum, integral_add hr hl, integral_const_mul, integral_const_mul]
  change _ + deriv f x * (∫ y, q.indicator (fun z => z) y ∂μ) +
    (deriv (deriv f) x / 2) * (∫ y, q.indicator (fun z => z ^ 2) y ∂μ) = _
  rw [integral_scaledJumpLaw data hdata j (q.indicator (fun z => z)),
    integral_scaledJumpLaw data hdata j (q.indicator (fun z => z ^ 2)),
    integral_indicator measurableSet_Icc, integral_indicator measurableSet_Icc]
  ring

private theorem levy_eq_remainder_add_moments (data : LogJumpGeneratorData)
    (hdata : validLevyData data) (f : ℝ → ℝ) (hf : f ∈ smoothCompactSupportTestSet) (x : ℝ) :
    logJumpLevyGenerator data f x =
      (∫ y, jumpRemainder f x y ∂data.Pi) + data.b * deriv f x +
        ((data.σ : ℝ) ^ 2 + ∫ y in Icc (-1) 1, y ^ 2 ∂data.Pi) *
          (deriv (deriv f) x / 2) := by
  have hsq := integrable_truncatedSquare hdata.2.2.2
  have hr := integrable_jumpRemainder hdata.2.2.2 f hf x
  have hsplit (y : ℝ) : jumpIncrement f x y -
      (Icc (-1 : ℝ) 1).indicator (fun z => deriv f x * z) y =
      jumpRemainder f x y + (deriv (deriv f) x / 2) * truncatedSquare y := by
    by_cases hy : y ∈ Icc (-1 : ℝ) 1
    · unfold jumpRemainder jumpTaylor truncatedSquare
      simp only [indicator_of_mem hy]
      ring
    · simp [jumpRemainder, truncatedSquare, hy]
  unfold logJumpLevyGenerator
  change _ + _ + (∫ y, jumpIncrement f x y -
    (Icc (-1 : ℝ) 1).indicator (fun z => deriv f x * z) y ∂data.Pi) = _
  simp_rw [hsplit]
  rw [integral_add hr (hsq.const_mul _), integral_const_mul]
  change _ + _ + ((∫ y, jumpRemainder f x y ∂data.Pi) +
    deriv (deriv f) x / 2 *
      ∫ y, (Icc (-1 : ℝ) 1).indicator (fun z => z ^ 2) y ∂data.Pi) = _
  rw [integral_indicator measurableSet_Icc]
  ring

private theorem compound_tendstoUniformlyOn (data : LogJumpGeneratorData) (hdata : data.Valid)
    (hA1 : scaledJumpRatioVagueConvergence data) (hA2 : scaledTruncatedLogJumpMomentsConverge data) (f : ℝ → ℝ) (hf : f ∈ smoothCompactSupportTestSet)
    (K : Set ℝ) (hK : IsCompact K) :
    TendstoUniformlyOn (fun n x => compoundGenerator data n f x)
      (logJumpLevyGenerator data f) atTop K := by
  have hf' := contDiff_deriv_top hf.1
  obtain ⟨B₁, hB₁, hb₁⟩ := exists_bound_of_compactSupport hf'.continuous hf.2.deriv
  obtain ⟨B₂, hB₂, hb₂⟩ := exists_bound_of_compactSupport
    (contDiff_deriv_top hf').continuous hf.2.deriv.deriv
  have h₁ := tendstoUniformlyOn_mul_bounded hA2.1 (K := K) hB₁ (fun x _ => hb₁ x)
  have h₂ := tendstoUniformlyOn_mul_bounded hA2.2 (K := K)
    (show 0 ≤ B₂ / 2 by positivity)
    (v := fun x => deriv (deriv f) x / 2) (fun x _ => by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right (hb₂ x) (by norm_num))
  have h := ((tendstoUniformlyOn_remainder data hdata hA1 hA2 f hf hK).add h₁).add h₂
  exact (h.congr (Eventually.of_forall fun j x _ =>
    (compound_eq_remainder_add_moments data hdata f hf j x).symm)).congr_right
    (fun x _ => (levy_eq_remainder_add_moments data hdata.2.2.2.2 f hf x).symm)

end BGW.Probability.TimeChange
