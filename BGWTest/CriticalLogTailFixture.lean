/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.WordStatistics.MaximumSwap
import BGWTest.IndexOneConcentrationNarrow
public import BGW.StableTrees.IndexOne.Witness
public import BGW.Probability.RandomWalk.NegativeDriftHittingTail
public import BGW.Analysis.RegularVariation.SlowVariation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Critical log-tail fixture

The explicit index-one witness mixed with atoms at offspring counts zero and two has
mean one. Its associated integer increment law serves the ladder and deletion consumers.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open BGW.StableTrees BGW.StableTrees.IndexOne BGW.StableTrees.Attraction
open BGW.Probability.WordStatistics (incrementLaw)
open BGW.LocallyFinite
open BGW.Analysis.RegularVariation BGW.Probability.RandomWalk
open BGWTest.IndexOneConcentrationNarrow (indexOneWitness_bergerLocalLimit_hypotheses)

namespace BGWTest.CriticalLogTailFixture

noncomputable section

/-- The base witness's offspring mean. -/
private noncomputable def witnessMean : ℝ≥0∞ :=
  offspringMean indexOneWitness.toMeasure

private theorem witnessMean_ne_top : witnessMean ≠ ⊤ := by
  rw [witnessMean, offspringMean_toMeasure]
  exact indexOneWitness_mean_ne_top

/-- The first coefficient in `1 / (2 * (1 + m))`, with `m = witnessMean`. -/
noncomputable def criticalAlpha : ℝ≥0∞ := (2 * (witnessMean + 1))⁻¹

/-- The weight at offspring count two that sets the mean to one. -/
private noncomputable def criticalDelta : ℝ≥0∞ := (1 - criticalAlpha * witnessMean) / 2

/-- The remaining mass at offspring count zero. -/
private noncomputable def criticalBeta : ℝ≥0∞ := 1 - criticalAlpha - criticalDelta

/-- The critical log-tail mixture `αw + βδ₀ + δδ₂`. -/
noncomputable def criticalMeasure : Measure ℕ :=
  criticalAlpha • indexOneWitness.toMeasure + criticalBeta • Measure.dirac 0 +
    criticalDelta • Measure.dirac 2

private theorem criticalDenominator_ne_zero : 2 * (witnessMean + 1) ≠ 0 := by positivity

private theorem criticalDenominator_ne_top : 2 * (witnessMean + 1) ≠ ⊤ :=
  ENNReal.mul_ne_top (by norm_num)
    (ENNReal.add_ne_top.mpr ⟨witnessMean_ne_top, ENNReal.one_ne_top⟩)

private theorem criticalAlpha_ne_zero : criticalAlpha ≠ 0 :=
  ENNReal.inv_ne_zero.mpr criticalDenominator_ne_top

private theorem criticalAlpha_ne_top : criticalAlpha ≠ ⊤ :=
  ENNReal.inv_ne_top.mpr criticalDenominator_ne_zero

private theorem criticalAlpha_le_one : criticalAlpha ≤ 1 := by
  apply ENNReal.inv_le_one.mpr
  calc
    1 ≤ witnessMean + 1 := by simp
    _ = 1 * (witnessMean + 1) := by rw [one_mul]
    _ ≤ 2 * (witnessMean + 1) := mul_le_mul_left (by norm_num) _

private theorem criticalAlpha_mul_denominator : criticalAlpha * (2 * (witnessMean + 1)) = 1 :=
  ENNReal.inv_mul_cancel criticalDenominator_ne_zero criticalDenominator_ne_top

private theorem criticalAlpha_mean_le_one : criticalAlpha * witnessMean ≤ 1 := by
  calc
    criticalAlpha * witnessMean ≤ criticalAlpha * (2 * (witnessMean + 1)) := by
      gcongr
      calc
        witnessMean ≤ witnessMean + 1 := by simp
        _ = 1 * (witnessMean + 1) := by rw [one_mul]
        _ ≤ 2 * (witnessMean + 1) := mul_le_mul_left (by norm_num) _
    _ = 1 := criticalAlpha_mul_denominator

private theorem criticalAlpha_mean_lt_one : criticalAlpha * witnessMean < 1 := by
  calc
    criticalAlpha * witnessMean < criticalAlpha * (witnessMean + 1) :=
      (ENNReal.mul_lt_mul_iff_right criticalAlpha_ne_zero criticalAlpha_ne_top).mpr
        (ENNReal.lt_add_right witnessMean_ne_top one_ne_zero)
    _ ≤ criticalAlpha * (2 * (witnessMean + 1)) := by
      gcongr
      calc
        witnessMean + 1 = 1 * (witnessMean + 1) := by rw [one_mul]
        _ ≤ 2 * (witnessMean + 1) := mul_le_mul_left (by norm_num) _
    _ = 1 := criticalAlpha_mul_denominator

private theorem criticalDelta_ne_zero : criticalDelta ≠ 0 := by
  apply (ENNReal.div_pos (tsub_pos_of_lt criticalAlpha_mean_lt_one).ne' (by norm_num)).ne'

private theorem criticalMean_one : offspringMean criticalMeasure = 1 := by
  rw [offspringMean, criticalMeasure, lintegral_add_measure, lintegral_add_measure,
    lintegral_smul_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac,
    lintegral_dirac]
  simp only [smul_eq_mul, Nat.cast_zero, Nat.cast_ofNat]
  change criticalAlpha * offspringMean indexOneWitness.toMeasure + criticalBeta * 0 +
    criticalDelta * (2 : ℝ≥0∞) = 1
  rw [mul_zero, add_zero]
  have hd : criticalDelta * 2 = 1 - criticalAlpha * witnessMean := by
    rw [criticalDelta]
    exact ENNReal.div_mul_cancel (by norm_num) (by norm_num)
  rw [hd]
  exact add_tsub_cancel_of_le criticalAlpha_mean_le_one

private theorem criticalAlpha_le_half : criticalAlpha ≤ 1 / 2 := by
  rw [criticalAlpha, ← one_div]
  apply ENNReal.div_le_of_le_mul
  calc
    (1 : ℝ≥0∞) = 1 / 2 * 2 := by
      rw [one_div]
      simpa only [one_div] using (ENNReal.div_mul_cancel (a := (2 : ℝ≥0∞)) (b := 1)
        (by norm_num) (by norm_num)).symm
    _ ≤ 1 / 2 * (2 * (witnessMean + 1)) := by
      apply mul_le_mul_right
      calc
        2 = 2 * 1 := by simp
        _ ≤ 2 * (witnessMean + 1) := mul_le_mul_right (by simp) 2

private theorem criticalDelta_le_half : criticalDelta ≤ 1 / 2 := by
  rw [criticalDelta]
  apply ENNReal.div_le_of_le_mul
  calc
    1 - criticalAlpha * witnessMean ≤ 1 := tsub_le_self
    _ = 1 / 2 * 2 := by
      rw [one_div]
      simpa only [one_div] using (ENNReal.div_mul_cancel (a := (2 : ℝ≥0∞)) (b := 1)
        (by norm_num) (by norm_num)).symm

private theorem criticalDelta_le_one_sub_alpha : criticalDelta ≤ 1 - criticalAlpha := by
  calc
    criticalDelta ≤ 1 / 2 := criticalDelta_le_half
    _ = 1 - 1 / 2 := by norm_num
    _ ≤ 1 - criticalAlpha := tsub_le_tsub_left criticalAlpha_le_half 1

scoped instance isProbabilityMeasure_criticalMeasure : IsProbabilityMeasure criticalMeasure := by
  constructor
  simp only [criticalMeasure, Measure.add_apply, Measure.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  calc
    criticalAlpha + criticalBeta + criticalDelta =
        criticalAlpha + (1 - criticalAlpha - criticalDelta + criticalDelta) := by
      rw [add_assoc, criticalBeta]
    _ = criticalAlpha + (1 - criticalAlpha) := by
      rw [tsub_add_cancel_of_le criticalDelta_le_one_sub_alpha]
    _ = 1 := add_tsub_cancel_of_le criticalAlpha_le_one

private noncomputable def criticalWitness : PMF ℕ := criticalMeasure.toPMF

private theorem criticalWitness_toMeasure : criticalWitness.toMeasure = criticalMeasure :=
  Measure.toPMF_toMeasure _

private theorem indexOneWitness_zero_ne_zero : indexOneWitness 0 ≠ 0 := by
  have hzero : indexOneWitness 0 = ENNReal.ofReal (1 - indexOneTail 1) := rfl
  have hlog0 : 0 < Real.log ((1 : ℝ) + Real.exp 1) := by
    apply Real.log_pos
    have := Real.one_lt_exp_iff.mpr zero_lt_one
    linarith
  have hlog : 1 < Real.log ((1 : ℝ) + Real.exp 1) := by
    apply Real.lt_log_iff_exp_lt (by positivity) |>.2
    linarith
  have htail : indexOneTail 1 < 1 := by
    simp only [indexOneTail, one_ne_zero, ↓reduceIte, Nat.cast_one, one_mul]
    rw [div_lt_one (sq_pos_of_pos hlog0)]
    nlinarith
  rw [hzero]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr htail) |>.ne'

theorem criticalMeasure_zero_ne_zero : criticalMeasure {0} ≠ 0 := by
  have hw : indexOneWitness.toMeasure {0} ≠ 0 := by
    simpa only [PMF.toMeasure_apply_singleton indexOneWitness _ (measurableSet_singleton _)] using
      indexOneWitness_zero_ne_zero
  simp [criticalMeasure, hw, criticalAlpha_ne_zero]

theorem criticalMeasure_two_ne_zero : criticalMeasure {2} ≠ 0 := by
  simp [criticalMeasure, criticalDelta_ne_zero]

private theorem incrementLaw_critical :
    incrementLaw criticalMeasure = stepLaw criticalWitness := by
  rw [stepLaw, criticalWitness_toMeasure]
  rfl

private theorem stepLaw_critical :
    stepLaw criticalWitness = criticalAlpha • stepLaw indexOneWitness +
      criticalBeta • Measure.dirac (-1 : ℤ) + criticalDelta • Measure.dirac 1 := by
  rw [stepLaw, criticalWitness_toMeasure, criticalMeasure,
    Measure.map_add _ _ (measurable_of_countable _),
    Measure.map_add _ _ (measurable_of_countable _),
    Measure.map_smul _ (measurable_of_countable _).aemeasurable,
    Measure.map_smul _ (measurable_of_countable _).aemeasurable,
    Measure.map_smul _ (measurable_of_countable _).aemeasurable,
    Measure.map_dirac' (measurable_of_countable _),
    Measure.map_dirac' (measurable_of_countable _)]
  norm_num [stepLaw]

private theorem stepLaw_critical_real {s : Set ℤ}
    (hminus : (-1 : ℤ) ∉ s) (hone : (1 : ℤ) ∉ s) :
    (stepLaw criticalWitness).real s = criticalAlpha.toReal * (stepLaw indexOneWitness).real s := by
  simp only [measureReal_def, stepLaw_critical, Measure.add_apply, Measure.smul_apply,
    Measure.dirac_apply, Set.indicator_of_notMem hminus, Set.indicator_of_notMem hone,
    smul_eq_mul, mul_zero, add_zero, ENNReal.toReal_mul]

private theorem criticalTail :
    IsRegVaryAtTop
      (fun x : ℝ => (stepLaw criticalWitness).real {z : ℤ | x < (z : ℝ)}) (-1) := by
  intro c hc
  have hbase := indexOneWitness_isIndexOneStepLaw
  apply (hbase.tail c hc).congr'
  filter_upwards [eventually_ge_atTop (max 1 (1 / c))] with x hx
  have hx1 : (1 : ℝ) ≤ x := (le_max_left _ _).trans hx
  have hcx : (1 : ℝ) ≤ c * x := by
    have hxc : 1 / c ≤ x := (le_max_right _ _).trans hx
    have h := (div_le_iff₀ hc).mp hxc
    nlinarith
  have hminus (y : ℝ) (hy : 1 ≤ y) : (-1 : ℤ) ∉ {z : ℤ | y < (z : ℝ)} := by
    intro h
    simp only [Set.mem_ofPred_eq, Int.cast_neg, Int.cast_one] at h
    linarith
  have hone (y : ℝ) (hy : 1 ≤ y) : (1 : ℤ) ∉ {z : ℤ | y < (z : ℝ)} := by
    intro h
    simp only [Set.mem_ofPred_eq, Int.cast_one] at h
    linarith
  rw [stepLaw_critical_real (hminus _ hcx) (hone _ hcx),
    stepLaw_critical_real (hminus _ hx1) (hone _ hx1),
    mul_div_mul_left _ _ (ENNReal.toReal_pos criticalAlpha_ne_zero criticalAlpha_ne_top).ne']

theorem criticalIsIndexOneStepLaw : IsIndexOneStepLaw (incrementLaw criticalMeasure) := by
  rw [incrementLaw_critical]
  apply isIndexOneStepLaw_stepLaw
  · rw [← offspringMean_toMeasure, criticalWitness_toMeasure, criticalMean_one]
    exact ENNReal.one_ne_top
  · exact criticalTail

/-- The witness log scale multiplied by `criticalAlpha.toReal`. -/
noncomputable def criticalLogScale (x : ℝ) : ℝ :=
  criticalAlpha.toReal * indexOneLogScale x

private theorem criticalAlpha_toReal_pos : 0 < criticalAlpha.toReal :=
  ENNReal.toReal_pos criticalAlpha_ne_zero criticalAlpha_ne_top

theorem criticalLogScale_pos {x : ℝ} (hx : 0 < x) : 0 < criticalLogScale x :=
  mul_pos criticalAlpha_toReal_pos
    (indexOneWitness_bergerLocalLimit_hypotheses.2.1 x hx)

theorem criticalLogScale_measurable : Measurable criticalLogScale := by
  exact measurable_const.mul
    indexOneWitness_bergerLocalLimit_hypotheses.2.2.1

theorem criticalLogScale_slowlyVarying : SlowlyVarying criticalLogScale := by
  intro c hc
  apply (indexOneWitness_bergerLocalLimit_hypotheses.2.2.2.1 c hc).congr'
  filter_upwards with x
  exact (mul_div_mul_left _ _ criticalAlpha_toReal_pos.ne').symm

private theorem scaled_local_ratio {q w l d : ℝ} (hq : q ≠ 0) :
    q * w / (q * l / d) = w / (l / d) := by
  rw [div_div_eq_mul_div, div_div_eq_mul_div, mul_assoc, mul_div_mul_left _ _ hq]

theorem criticalLocalModel :
    Tendsto (fun n : ℕ => (incrementLaw criticalMeasure).real {z : ℤ | z = (n : ℤ)} /
      (criticalLogScale n / (n : ℝ) ^ 2)) atTop (𝓝 1) := by
  rw [incrementLaw_critical]
  apply indexOneWitness_bergerLocalLimit_hypotheses.2.2.2.2.1.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hminus : (-1 : ℤ) ∉ {z : ℤ | z = (n : ℤ)} := by simp only [Set.mem_ofPred_eq]; omega
  have hone : (1 : ℤ) ∉ {z : ℤ | z = (n : ℤ)} := by simp only [Set.mem_ofPred_eq]; omega
  rw [stepLaw_critical_real hminus hone, criticalLogScale,
    scaled_local_ratio criticalAlpha_toReal_pos.ne']

theorem criticalNorming :
    Tendsto (fun n : ℕ => (n : ℝ) * (incrementLaw criticalMeasure).real
      {z : ℤ | tailQuantile (incrementLaw criticalMeasure) n ≤ (z : ℝ)}) atTop (𝓝 1) := by
  let _ : IsProbabilityMeasure (incrementLaw criticalMeasure) := by
    unfold incrementLaw
    infer_instance
  exact tendsto_mul_tail_tailQuantile _ criticalIsIndexOneStepLaw

private theorem integrable_and_integral_natCast {μ : Measure ℕ}
    (hfin : offspringMean μ ≠ ⊤) :
    Integrable (fun k : ℕ => (k : ℝ)) μ ∧
      (∫ k, (k : ℝ) ∂μ) = (offspringMean μ).toReal := by
  have hmeas : AEMeasurable (fun k : ℕ => (k : ℝ≥0∞)) μ :=
    (measurable_of_countable _).aemeasurable
  rw [offspringMean] at hfin
  refine ⟨?_, ?_⟩
  · simpa only [ENNReal.toReal_natCast] using integrable_toReal_of_lintegral_ne_top hmeas hfin
  · rw [offspringMean, ← integral_toReal hmeas
      (Eventually.of_forall fun k => ENNReal.natCast_lt_top k)]
    simp only [ENNReal.toReal_natCast]

private theorem integral_incrementLaw_eq_neg {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun k : ℕ => (k : ℝ)) μ) {m : ℝ}
    (hm : (∫ k, (k : ℝ) ∂μ) = m) :
    (∫ z, (z : ℝ) ∂incrementLaw μ) = -(1 - m) := by
  rw [incrementLaw, integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one]
  rw [integral_sub hint (integrable_const _), hm]
  simp

theorem criticalMeanZero : (∫ z, (z : ℝ) ∂incrementLaw criticalMeasure) = 0 := by
  have hfin : offspringMean criticalMeasure ≠ ⊤ := by
    rw [criticalMean_one]
    exact ENNReal.one_ne_top
  obtain ⟨hint, hm⟩ := integrable_and_integral_natCast hfin
  rw [integral_incrementLaw_eq_neg hint hm, criticalMean_one]
  simp


/-- The closed increment tail reads the offspring witness at the ceiling plus one. -/
theorem criticalRightTail {x : ℝ} (hx : 1 < x) :
    rightTail (incrementLaw criticalMeasure) x =
      criticalAlpha.toReal * indexOneTail (⌈x⌉₊ + 1) := by
  rw [rightTail, incrementLaw_critical, stepLaw_critical_real]
  · have hset : (fun k : ℕ => (k : ℤ) - 1) ⁻¹' {z : ℤ | x ≤ (z : ℝ)} =
        Set.Ici (⌈x⌉₊ + 1) := by
      ext k
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ici, Int.cast_sub,
        Int.cast_natCast, Int.cast_one]
      constructor
      · intro hk
        have hk0 : 0 < k := by
          by_contra! hh
          have : k = 0 := by omega
          simp [this] at hk
          linarith
        have hk' : x ≤ ((k - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
          exact hk
        have := Nat.ceil_le.mpr hk'
        omega
      · intro hk
        have hh : (⌈x⌉₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
        linarith [Nat.le_ceil x]
    congr 1
    change ((indexOneWitness.toMeasure.map (fun k : ℕ => (k : ℤ) - 1)) _).toReal = _
    rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete, hset,
      indexOneWitness_tail (by omega)]
  · simp only [Set.mem_ofPred_eq, Int.cast_neg, Int.cast_one]
    linarith
  · simpa using hx.not_ge

/-- Tail calibration for the critical mixture, derived from its prescribed closed tail. -/
theorem criticalRightTail_asymp :
    Tendsto (fun x : ℝ => rightTail (incrementLaw criticalMeasure) x /
      (criticalLogScale x / x)) atTop (𝓝 1) := by
  let m (x : ℝ) := ((⌈x⌉₊ + 1 : ℕ) : ℝ)
  have hm : Tendsto (fun x : ℝ => m x / x) atTop (𝓝 1) := by
    simpa only [m, Nat.cast_add, Nat.cast_one, add_div, add_zero] using
      (tendsto_nat_ceil_div_atTop (R := ℝ)).add
        (tendsto_const_nhds.div_atTop tendsto_id :
          Tendsto (fun x : ℝ => 1 / x) atTop (𝓝 0))
  have hlog : Tendsto (fun x : ℝ => criticalLogScale (m x) / criticalLogScale x)
      atTop (𝓝 1) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨X, hX⟩ := SlowVariation.slow_uniform_convergence criticalLogScale_measurable
      (fun _ hx => (criticalLogScale_pos hx).le) criticalLogScale_slowlyVarying
      (a := 1 / 2) (b := 2) (by norm_num) (by norm_num) hε
    filter_upwards [eventually_ge_atTop X, eventually_gt_atTop (0 : ℝ),
      hm.eventually (Icc_mem_nhds (show 1 / 2 < (1 : ℝ) by norm_num)
        (show (1 : ℝ) < 2 by norm_num))] with x hx hx0 hmx
    simpa [Real.dist_eq, div_mul_cancel₀ _ hx0.ne'] using hX x hx (m x / x) hmx
  have h := hlog.div hm one_ne_zero
  simp only [div_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  rw [criticalRightTail hx]
  have hmpos : 0 < m x := by dsimp [m]; positivity
  have hmx : criticalLogScale (m x) = criticalAlpha.toReal *
      (1 / Real.log (m x + Real.exp 1) ^ 2) := rfl
  simp only [indexOneTail, Nat.succ_ne_zero, ↓reduceIte]
  change (criticalLogScale (m x) / criticalLogScale x) / (m x / x) =
    (criticalAlpha.toReal * (1 / (m x * Real.log (m x + Real.exp 1) ^ 2))) /
      (criticalLogScale x / x)
  rw [hmx, criticalLogScale, indexOneLogScale]
  have hx0 := zero_lt_one.trans hx
  have hexp := Real.one_lt_exp_iff.mpr zero_lt_one
  have hlx := Real.log_pos (show 1 < x + Real.exp 1 by linarith)
  have hlm := Real.log_pos (show 1 < m x + Real.exp 1 by linarith)
  field_simp [criticalAlpha_toReal_pos.ne', hx0.ne', hmpos.ne', hlx.ne', hlm.ne']

end

end BGWTest.CriticalLogTailFixture
