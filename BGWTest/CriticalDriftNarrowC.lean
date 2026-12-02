/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.ContinuumTrees.BridgeConvergence.CriticalDriftSquares
import BGW.ContinuumTrees.BridgeConvergence.LargeEndpointBridgeAuxSquares
import BGW.ContinuumTrees.BridgeConvergence.CriticalDriftSquaresAuxMoments
import BGW.Probability.BridgeConvergence.TiltedA2
import BGW.Probability.BridgeConvergence.TriangularGaussianLLTAuxTilted
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.NumberTheory.ZetaValues

/-!
# Test for Gaussian raw squares

The quartic fixture has finite second moment but no fourth moment. The fair
two-step fixture evaluates both sides of the block transfer.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace BGW.Probability.BridgeConvergence

open BGW.Probability.RandomWalk
open BGW.StableTrees.Attraction

private noncomputable def quarticW (k : ℕ) : ℝ≥0 := ((k + 1 : ℝ≥0) ^ 4)⁻¹

private noncomputable def zetaTwo : ℝ := ∑' k : ℕ, 1 / ((k + 1 : ℕ) : ℝ) ^ 2
private noncomputable def zetaThree : ℝ := ∑' k : ℕ, 1 / ((k + 1 : ℕ) : ℝ) ^ 3
private noncomputable def zetaFour : ℝ := ∑' k : ℕ, 1 / ((k + 1 : ℕ) : ℝ) ^ 4

private theorem quarticW_real (k : ℕ) :
    (quarticW k : ℝ) = 1 / ((k + 1 : ℕ) : ℝ) ^ 4 := by
  simp [quarticW]

private theorem pseries_shift (p : ℕ) (hp : 1 < p) :
    Summable (fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ) ^ p) := by
  apply (summable_nat_add_iff 1 (f := fun n : ℕ => 1 / (n : ℝ) ^ p)).mpr
  simpa using (Real.summable_one_div_nat_pow.mpr hp)

private theorem zetaFour_sum : Summable (fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ) ^ 4) :=
  pseries_shift 4 (by norm_num)

private theorem zetaThree_sum : Summable (fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ) ^ 3) :=
  pseries_shift 3 (by norm_num)

private theorem zetaTwo_sum : Summable (fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
  pseries_shift 2 (by norm_num)

private theorem zetaTwo_value : zetaTwo = Real.pi ^ 2 / 6 := by
  calc
    zetaTwo = ∑' k : ℕ, 1 / (k : ℝ) ^ 2 := by
      rw [zetaTwo, ← (Real.summable_one_div_nat_pow.mpr
        (by norm_num : 1 < 2)).sum_add_tsum_nat_add 1]
      norm_num [Finset.sum_range_succ]
    _ = Real.pi ^ 2 / 6 := hasSum_zeta_two.tsum_eq

private theorem zetaFour_value : zetaFour = Real.pi ^ 4 / 90 := by
  calc
    zetaFour = ∑' k : ℕ, 1 / (k : ℝ) ^ 4 := by
      rw [zetaFour, ← (Real.summable_one_div_nat_pow.mpr
        (by norm_num : 1 < 4)).sum_add_tsum_nat_add 1]
      norm_num [Finset.sum_range_succ]
    _ = Real.pi ^ 4 / 90 := hasSum_zeta_four.tsum_eq

private theorem integrable_one_div_cube {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x : ℝ => 1 / x ^ 3) (Ioi c) := by
  have h := integrableOn_Ioi_rpow_of_lt (a := (-3 : ℝ)) (by norm_num) hc
  apply h.congr_fun _ measurableSet_Ioi
  intro x hx
  have hx0 : x ≠ 0 := (hc.trans hx).ne'
  simp

private theorem integral_one_div_cube {c : ℝ} (hc : 0 < c) :
    (∫ x in Ioi c, 1 / x ^ 3) = 1 / (2 * c ^ 2) := by
  have h := integral_Ioi_rpow_of_lt (a := (-3 : ℝ)) (by norm_num) hc
  rw [show (-3 : ℝ) + 1 = -2 by norm_num] at h
  calc
    (∫ x in Ioi c, 1 / x ^ 3) = ∫ x in Ioi c, x ^ (-3 : ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      have hx0 : x ≠ 0 := (hc.trans hx).ne'
      simp
    _ = -c ^ (-2 : ℝ) / (-2) := h
    _ = 1 / (2 * c ^ 2) := by
      rw [Real.rpow_neg (by positivity : 0 ≤ c)]
      field_simp
      rw [Real.rpow_two]

private theorem zetaThree_bounds :
    1.202056 < zetaThree ∧ zetaThree < 1.202058 := by
  have hanti82 : AntitoneOn (fun x : ℝ => 1 / x ^ 3) (Ici (82 : ℝ)) := by
    intro a ha b _ hab
    change (82 : ℝ) ≤ a at ha
    have ha0 : 0 < a := by linarith
    dsimp
    exact one_div_le_one_div_of_le (by positivity : 0 < a ^ 3) (by gcongr)
  have hanti83 : AntitoneOn (fun x : ℝ => 1 / x ^ 3) (Ici (83 : ℝ)) :=
    hanti82.mono (Ici_subset_Ici.mpr (by norm_num))
  have hnonneg82 : ∀ t ∈ Ioi (82 : ℝ), 0 ≤ 1 / t ^ 3 := by
    intro t ht
    change (82 : ℝ) < t at ht
    have ht0 : 0 < t := by linarith
    positivity
  have hnonneg83 : ∀ t ∈ Ioi (83 : ℝ), 0 ≤ 1 / t ^ 3 := by
    intro t ht
    change (83 : ℝ) < t at ht
    have ht0 : 0 < t := by linarith
    positivity
  have hsum : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 3) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hlo := hanti83.integral_le_tsum_comp_add 83 hsum hnonneg83
  have hhi := hanti82.tsum_comp_add_le_integral 82
    (integrable_one_div_cube (by norm_num : (0 : ℝ) < 82)) hnonneg82
  norm_num only [Nat.cast_ofNat] at hlo hhi
  rw [integral_one_div_cube (by norm_num : (0 : ℝ) < 83)] at hlo
  rw [integral_one_div_cube (by norm_num : (0 : ℝ) < 82)] at hhi
  have hlo' : 1 / (2 * (83 : ℝ) ^ 2) ≤
      ∑' k : ℕ, 1 / ((k + 82 + 1 : ℕ) : ℝ) ^ 3 := by
    convert hlo using 1
  have hhi' : (∑' k : ℕ, 1 / ((k + 82 + 1 : ℕ) : ℝ) ^ 3) ≤
      1 / (2 * (82 : ℝ) ^ 2) := by
    convert hhi using 1
  have hdecomp := zetaThree_sum.sum_add_tsum_nat_add 82
  have hnum :
      1.202056 < (∑ k ∈ Finset.range 82, 1 / ((k + 1 : ℕ) : ℝ) ^ 3) +
          1 / (2 * (83 : ℝ) ^ 2) ∧
        (∑ k ∈ Finset.range 82, 1 / ((k + 1 : ℕ) : ℝ) ^ 3) +
          1 / (2 * (82 : ℝ) ^ 2) < 1.202058 := by
    norm_num [Finset.sum_range_succ]
  rw [zetaThree, ← hdecomp]
  constructor <;> linarith

private theorem zetaFour_pos : 0 < zetaFour := by
  apply zetaFour_sum.tsum_pos (fun k => by positivity) 0
  norm_num [zetaFour]

private theorem quarticWeight_summable : Summable quarticW := by
  apply NNReal.summable_coe.mp
  simpa only [quarticW_real] using zetaFour_sum

private theorem quarticWeight_sum : (∑' k : ℕ, (quarticW k : ℝ)) = zetaFour := by
  apply tsum_congr
  exact quarticW_real

private theorem quarticFirst_sum :
    (∑' k : ℕ, (k : ℝ) * (quarticW k : ℝ)) = zetaThree - zetaFour := by
  have h := (zetaThree_sum.hasSum).sub zetaFour_sum.hasSum
  rw [zetaThree, zetaFour, ← h.tsum_eq]
  apply tsum_congr
  intro k
  rw [quarticW_real]
  have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp
  push_cast
  ring

private theorem quarticSecond_sum :
    (∑' k : ℕ, (k : ℝ) ^ 2 * (quarticW k : ℝ)) =
      zetaTwo - 2 * zetaThree + zetaFour := by
  have h := ((zetaTwo_sum.hasSum).sub (zetaThree_sum.hasSum.mul_left 2)).add
    zetaFour_sum.hasSum
  rw [zetaTwo, zetaThree, zetaFour, ← h.tsum_eq]
  apply tsum_congr
  intro k
  rw [quarticW_real]
  have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp
  push_cast
  ring

private theorem quarticSecond_raw_summable :
    Summable (fun k : ℕ => (k : ℝ) ^ 2 * (quarticW k : ℝ)) := by
  have h := (zetaTwo_sum.sub (zetaThree_sum.mul_left 2)).add zetaFour_sum
  apply h.congr
  intro k
  rw [quarticW_real]
  have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp
  push_cast
  ring

private theorem quarticFirst_raw_summable :
    Summable (fun k : ℕ => (k : ℝ) * (quarticW k : ℝ)) := by
  have h := zetaThree_sum.sub zetaFour_sum
  apply h.congr
  intro k
  rw [quarticW_real]
  have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp
  push_cast
  ring

private theorem quarticTilt_summable : Summable (WeightedBridge.tilt quarticW 1 1) := by
  apply quarticWeight_summable.congr
  intro k
  simp [WeightedBridge.tilt]

private theorem quarticQT :
    WeightedBridge.stepTotalMass (WeightedBridge.tilt quarticW 1 1) ≠ ∞ := by
  rw [WeightedBridge.stepTotalMass]
  exact ENNReal.tsum_coe_ne_top_iff_summable.mpr quarticTilt_summable

private theorem quarticMass_real :
    (WeightedBridge.stepTotalMass (WeightedBridge.tilt quarticW 1 1)).toReal = zetaFour := by
  rw [WeightedBridge.stepTotalMass, ← ENNReal.coe_tsum quarticTilt_summable,
    ENNReal.coe_toReal, NNReal.coe_tsum]
  simpa only [WeightedBridge.tilt, one_mul, one_pow] using quarticWeight_sum

private theorem quarticQ0 :
    WeightedBridge.stepTotalMass (WeightedBridge.tilt quarticW 1 1) ≠ 0 := by
  intro hzero
  have hm := quarticMass_real
  rw [hzero] at hm
  norm_num at hm
  exact zetaFour_pos.ne' hm.symm

private noncomputable abbrev quarticLaw : PMF ℕ :=
  normalizedTiltAt quarticW 1 quarticQ0 quarticQT

private theorem quarticAtom (k : ℕ) :
    (quarticLaw k).toReal = (quarticW k : ℝ) / zetaFour := by
  simp only [quarticLaw, normalizedTiltAt, normalizedTiltStepLaw,
    WeightedBridge.normalizedStepLaw_apply, ENNReal.toReal_div, quarticMass_real]
  simp [WeightedBridge.tilt]

private theorem quarticMean : stepMean quarticLaw = (zetaThree - zetaFour) / zetaFour := by
  change stepMean (normalizedTiltStepLaw quarticW 1 1 quarticQ0 quarticQT) = _
  rw [stepMean_normalizedTiltStepLaw quarticW zero_lt_one]
  simp only [tiltMean, NNReal.coe_one, one_pow, mul_one, quarticFirst_sum, quarticWeight_sum]

private theorem quarticHsq : Integrable (fun z : ℤ => (z : ℝ) ^ 2)
    (stepIntegerMeasure quarticLaw) := by
  rw [stepIntegerMeasure, integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
    (measurable_of_countable _).aemeasurable]
  apply (integrable_pmf_iff quarticLaw (fun j : ℕ => (j : ℝ) ^ 2)).2
  have h := quarticSecond_raw_summable.div_const zetaFour
  apply h.congr
  intro k
  rw [quarticAtom, Real.norm_of_nonneg (sq_nonneg (k : ℝ)), quarticW_real]
  ring

private theorem quarticWalkMean :
    mean (stepIntegerMeasure quarticLaw) = (zetaThree - zetaFour) / zetaFour := by
  have hs : Summable (fun k : ℕ => (k : ℝ) * (quarticLaw k).toReal) := by
    have h := quarticFirst_raw_summable.div_const zetaFour
    apply h.congr
    intro k
    rw [quarticAtom]
    ring
  have hi : Integrable (fun k : ℕ => (k : ℝ)) quarticLaw.toMeasure := by
    apply (integrable_pmf_iff quarticLaw (fun k : ℕ => (k : ℝ))).2
    simpa [Real.norm_of_nonneg (Nat.cast_nonneg _), mul_comm] using hs
  rw [mean, stepIntegerMeasure, integral_map (by fun_prop) (by fun_prop)]
  change (∫ k : ℕ, (k : ℝ) ∂quarticLaw.toMeasure) = _
  rw [PMF.integral_eq_tsum _ _ hi]
  simp only [smul_eq_mul]
  calc
    (∑' k : ℕ, (quarticLaw k).toReal * (k : ℝ)) =
        ∑' k : ℕ, ((k : ℝ) * (quarticW k : ℝ)) / zetaFour := by
      apply tsum_congr
      intro k
      rw [quarticAtom]
      ring
    _ = (∑' k : ℕ, (k : ℝ) * (quarticW k : ℝ)) / zetaFour := tsum_div_const
    _ = _ := by rw [quarticFirst_sum]

private theorem quarticSecond_raw :
    (∫ z : ℤ, (z : ℝ) ^ 2 ∂stepIntegerMeasure quarticLaw) =
      (zetaTwo - 2 * zetaThree + zetaFour) / zetaFour := by
  have hi := quarticHsq
  rw [stepIntegerMeasure, integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
    (measurable_of_countable _).aemeasurable] at hi
  rw [stepIntegerMeasure, integral_map (by fun_prop) (by fun_prop)]
  change (∫ k : ℕ, (k : ℝ) ^ 2 ∂quarticLaw.toMeasure) = _
  change Integrable (fun k : ℕ => (k : ℝ) ^ 2) quarticLaw.toMeasure at hi
  rw [PMF.integral_eq_tsum _ _ hi]
  simp only [smul_eq_mul]
  calc
    (∑' k : ℕ, (quarticLaw k).toReal * (k : ℝ) ^ 2) =
        ∑' k : ℕ, ((k : ℝ) ^ 2 * (quarticW k : ℝ)) / zetaFour := by
      apply tsum_congr
      intro k
      rw [quarticAtom]
      ring
    _ = (∑' k : ℕ, (k : ℝ) ^ 2 * (quarticW k : ℝ)) / zetaFour := tsum_div_const
    _ = _ := by rw [quarticSecond_sum]

private theorem quarticVariance :
    variance (stepIntegerMeasure quarticLaw) =
      (zetaTwo - 2 * zetaThree + zetaFour) / zetaFour -
        ((zetaThree - zetaFour) / zetaFour) ^ 2 := by
  let _ : IsProbabilityMeasure (stepIntegerMeasure quarticLaw) := by
    unfold stepIntegerMeasure
    infer_instance
  have hmem : MemLp (fun z : ℤ => (z : ℝ)) 2 (stepIntegerMeasure quarticLaw) :=
    (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).2 quarticHsq
  have hv := ProbabilityTheory.variance_eq_sub hmem
  rw [ProbabilityTheory.variance_eq_integral hmem.aemeasurable] at hv
  change (∫ z : ℤ, ((z : ℝ) - mean (stepIntegerMeasure quarticLaw)) ^ 2
    ∂stepIntegerMeasure quarticLaw) = _
  change (∫ z : ℤ, ((z : ℝ) - mean (stepIntegerMeasure quarticLaw)) ^ 2
    ∂stepIntegerMeasure quarticLaw) =
    (∫ z : ℤ, (z : ℝ) ^ 2 ∂stepIntegerMeasure quarticLaw) -
      mean (stepIntegerMeasure quarticLaw) ^ 2 at hv
  rw [hv, quarticWalkMean, quarticSecond_raw]

private theorem quarticNoFourth : ¬ Integrable (fun z : ℤ => (z : ℝ) ^ 4)
    (stepIntegerMeasure quarticLaw) := by
  rw [stepIntegerMeasure, integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
    (measurable_of_countable _).aemeasurable]
  intro hint
  have hs := (integrable_pmf_iff quarticLaw (fun j : ℕ => (j : ℝ) ^ 4)).1 hint
  have hlim : Tendsto (fun k : ℕ => (quarticLaw k).toReal * ‖(k : ℝ) ^ 4‖) atTop
      (𝓝 zetaFour⁻¹) := by
    have h := ((tendsto_natCast_div_add_atTop (1 : ℝ)).pow 4).div_const zetaFour
    norm_num at h
    apply h.congr'
    filter_upwards with k
    rw [quarticAtom, quarticW_real, Real.norm_of_nonneg (by positivity : 0 ≤ (k : ℝ) ^ 4)]
    field_simp
    push_cast
    ring
  have hzero := hs.tendsto_atTop_zero
  have heq := tendsto_nhds_unique hzero hlim
  exact (inv_pos.mpr zetaFour_pos).ne' heq.symm

private theorem quarticSpan : HasSpan (stepIntegerMeasure quarticLaw) 1 := by
  refine ⟨one_pos, ⟨0, Eventually.of_forall fun z => by simp⟩, ?_⟩
  rintro d ⟨b, hb⟩
  have hatom (k : ℕ) : (d : ℤ) ∣ (k : ℤ) - b := by
    by_contra hnot
    have hnull : stepIntegerMeasure quarticLaw {z : ℤ | ¬(d : ℤ) ∣ z - b} = 0 := ae_iff.mp hb
    have hsub : ({(k : ℤ)} : Set ℤ) ⊆ {z : ℤ | ¬(d : ℤ) ∣ z - b} := by
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      rw [hz]
      exact hnot
    have h0 := measure_mono_null hsub hnull
    rw [stepIntegerMeasure, Measure.map_apply (measurable_of_countable _)
      (measurableSet_singleton _)] at h0
    have hpre : (fun j : ℕ => (j : ℤ)) ⁻¹' {(k : ℤ)} = {k} := by ext j; simp
    rw [hpre, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at h0
    have hreal := congrArg ENNReal.toReal h0
    rw [quarticAtom] at hreal
    have hp : 0 < (quarticW k : ℝ) / zetaFour := by
      apply div_pos _ zetaFour_pos
      unfold quarticW
      positivity
    exact hp.ne' hreal
  have h12 : (d : ℤ) ∣ 1 := by simpa using dvd_sub (hatom 2) (hatom 1)
  exact_mod_cast h12

private noncomputable def quarticR : ℕ → ℝ := norming (stepIntegerMeasure quarticLaw) 2
private noncomputable def quarticM : ℝ := stepMean quarticLaw
private noncomputable def quarticX (n : ℕ) : ℕ := ⌊n * quarticM + quarticR n⌋₊

private theorem quarticM_nonneg : 0 ≤ quarticM := by
  rw [quarticM, quarticMean]
  apply div_nonneg _ zetaFour_pos.le
  rw [← quarticFirst_sum]
  exact tsum_nonneg fun k => by positivity

private theorem quarticR_nonneg (n : ℕ) : 0 ≤ quarticR n := by
  rw [quarticR, norming_of_integrable_sq quarticHsq]
  positivity

private theorem quarticVariance_pos : 0 < variance (stepIntegerMeasure quarticLaw) := by
  let _ : IsProbabilityMeasure (stepIntegerMeasure quarticLaw) := by
    unfold stepIntegerMeasure
    infer_instance
  have hmem : MemLp (fun z : ℤ => (z : ℝ)) 2 (stepIntegerMeasure quarticLaw) :=
    (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).2 quarticHsq
  have hne : variance (stepIntegerMeasure quarticLaw) ≠ 0 := by
    intro hv
    have hv' : Var[(fun z : ℤ => (z : ℝ)); stepIntegerMeasure quarticLaw] = 0 := by
      rw [ProbabilityTheory.variance_eq_integral hmem.aemeasurable]
      exact hv
    obtain ⟨z₀, hz₀⟩ := (ae_eq_integral_of_variance_eq_zero hmem hv').exists
    have hconst : ∀ᵐ z ∂stepIntegerMeasure quarticLaw, z = z₀ := by
      filter_upwards [ae_eq_integral_of_variance_eq_zero hmem hv'] with z hz
      have hzm : (z : ℝ) = (z₀ : ℝ) := hz.trans hz₀.symm
      exact_mod_cast hzm
    have hlat : IsLatticeLaw (stepIntegerMeasure quarticLaw) := by
      refine ⟨z₀, 2, by omega, ?_⟩
      filter_upwards [hconst] with z hz
      simp [hz]
    rcases hlat with ⟨b, d, hd, hbd⟩
    have hd1 : d ∣ 1 := quarticSpan.2.2 d ⟨b, hbd⟩
    have : d = 1 := Nat.dvd_one.mp hd1
    omega
  have hnonneg : 0 ≤ variance (stepIntegerMeasure quarticLaw) := by
    unfold BGW.Probability.RandomWalk.variance
    exact integral_nonneg fun z => sq_nonneg _
  exact lt_of_le_of_ne hnonneg hne.symm

private theorem quarticR_top : Tendsto quarticR atTop atTop := by
  have hsq := Real.sqrt_pos.2 quarticVariance_pos
  have hn : Tendsto (fun n : ℕ => (n : ℝ) / 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  have hroot := Real.tendsto_sqrt_atTop.comp hn
  apply (hroot.const_mul_atTop hsq).congr'
  filter_upwards with n
  simp only [Function.comp_def, quarticR, norming_of_integrable_sq quarticHsq]

private theorem quarticHx : Tendsto
    (fun n => ((quarticX n : ℝ) - n * quarticM) / quarticR n) atTop (𝓝 1) := by
  have hy (n : ℕ) : 0 ≤ n * quarticM + quarticR n :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) quarticM_nonneg) (quarticR_nonneg n)
  have herr (n : ℕ) : |(quarticX n : ℝ) - (n * quarticM + quarticR n)| < 1 := by
    have hlo := Nat.floor_le (hy n)
    have hhi := Nat.lt_floor_add_one (n * quarticM + quarticR n)
    change |(⌊n * quarticM + quarticR n⌋₊ : ℝ) - (n * quarticM + quarticR n)| < 1
    rw [abs_of_nonpos (by linarith : (⌊n * quarticM + quarticR n⌋₊ : ℝ) -
      (n * quarticM + quarticR n) ≤ 0)]
    linarith
  have hinv : Tendsto (fun n => (quarticR n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp quarticR_top
  have he : Tendsto (fun n => ((quarticX n : ℝ) - n * quarticM - quarticR n) /
      quarticR n) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hinv
    filter_upwards [quarticR_top.eventually_gt_atTop 0] with n hn
    rw [norm_div, Real.norm_of_nonneg hn.le, div_le_iff₀ hn]
    calc
      ‖(quarticX n : ℝ) - n * quarticM - quarticR n‖ =
        |(quarticX n : ℝ) - (n * quarticM + quarticR n)| := by
          congr 1; ring
      _ ≤ (quarticR n)⁻¹ * quarticR n := by
        exact (herr n).le.trans_eq (inv_mul_cancel₀ hn.ne').symm
  have h := he.const_add 1
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [quarticR_top.eventually_gt_atTop 0] with n hn
  field_simp [hn.ne']
  ring

private theorem quarticPos (n : ℕ) : 0 < WeightedBridge.normalizer quarticW n (quarticX n) := by
  cases n with
  | zero =>
      rw [WeightedBridge.normalizer]
      apply Finset.sum_pos' (fun _ _ => zero_le)
      let p : WeightedBridge.Bridge 0 (quarticX 0) :=
        ⟨Fin.elim0, by simp [quarticX, quarticR, quarticM, norming_of_integrable_sq quarticHsq]⟩
      exact ⟨p, Finset.mem_univ _, by simp [WeightedBridge.weight]⟩
  | succ n =>
      rw [WeightedBridge.normalizer]
      apply Finset.sum_pos' (fun _ _ => zero_le)
      let p : WeightedBridge.Bridge (n + 1) (quarticX (n + 1)) :=
        ⟨Fin.snoc (fun _ : Fin n => 0) (quarticX (n + 1)), by
          rw [Fin.sum_univ_castSucc]
          simp⟩
      refine ⟨p, Finset.mem_univ _, ?_⟩
      apply Finset.prod_pos
      intro i _
      unfold quarticW
      positivity

example : Tendsto
    (fun n =>
      let _ : MeasurableSpace (WeightedBridge.Bridge n (quarticX n)) := ⊤
      (WeightedBridge.law quarticW n (quarticX n) (quarticPos n)).toMeasure.real
        {p | (1 / 10 : ℝ) < dist ((∑ i, (p.val i : ℝ) ^ 2) / quarticR n ^ 2)
          (2 + 2 * quarticM ^ 2 / variance (stepIntegerMeasure quarticLaw))})
    atTop (𝓝 0) := by
  exact criticalDriftWeightedSquaredIncrementSum_tendsto_of_integrable_sq quarticW 1 one_pos
    quarticQ0 quarticQT quarticHsq quarticSpan quarticX quarticHx quarticPos (1 / 10) (by norm_num)

/-- The rounded quartic-fixture moments are consistent and recover the reviewed limit. -/
private theorem acceptance_quartic_fixture_approx :
    |(0.298565 : ℝ) - (0.110627 : ℝ) ^ 2 - 0.286327| < 0.000001 ∧
      |2 * (0.298565 : ℝ) / 0.286327 - 2.08548| < 0.00001 := by
  norm_num

private theorem quarticPi_bounds :
    (9.869604 < Real.pi ^ 2 ∧ Real.pi ^ 2 < 9.869605) ∧
      97.40908 < Real.pi ^ 4 ∧ Real.pi ^ 4 < 97.40911 := by
  have hq : 9.869604 < Real.pi ^ 2 ∧ Real.pi ^ 2 < 9.869605 := by
    constructor <;> nlinarith [Real.pi_gt_d20, Real.pi_lt_d20]
  refine ⟨hq, ?_⟩
  rcases hq with ⟨hqlo, hqhi⟩
  constructor
  · calc
      97.40908 < 9.869604 ^ 2 := by norm_num
      _ < (Real.pi ^ 2) ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hqlo.le)
          (show 0 ≤ Real.pi ^ 2 + 9.869604 by positivity)]
      _ = Real.pi ^ 4 := by ring
  · calc
      Real.pi ^ 4 = (Real.pi ^ 2) ^ 2 := by ring
      _ < 9.869605 ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hqhi.le)
          (show 0 ≤ 9.869605 + Real.pi ^ 2 by positivity)]
      _ < 97.40911 := by norm_num

/-- The actual quartic-fixture limit agrees with the reviewed decimal approximation. -/
private theorem acceptance_quartic_limit_approx :
    |2 + 2 * quarticM ^ 2 / variance (stepIntegerMeasure quarticLaw) - 2.08548| <
      0.00001 := by
  have hvar := quarticVariance_pos
  rw [quarticVariance, zetaTwo_value, zetaFour_value] at hvar
  have hdecomp : 2 + 2 * quarticM ^ 2 / variance (stepIntegerMeasure quarticLaw) -
      2.08548 = (2 + 2 * quarticM ^ 2 / variance (stepIntegerMeasure quarticLaw) -
        2 * (0.298565 : ℝ) / 0.286327) +
      (2 * (0.298565 : ℝ) / 0.286327 - 2.08548) := by
    ring
  have hround := acceptance_quartic_fixture_approx.2
  rw [abs_lt] at hround
  rw [quarticM, quarticMean, quarticVariance, zetaTwo_value, zetaFour_value]
  rcases zetaThree_bounds with ⟨hz3lo, hz3hi⟩
  rcases quarticPi_bounds with ⟨⟨hqlo, hqhi⟩, hplo, hphi⟩
  have hD : 0 < Real.pi ^ 4 *
      (90 * (Real.pi ^ 2 - 2 * zetaThree * 6) + Real.pi ^ 4 * 6) -
      (zetaThree * 90 - Real.pi ^ 4) ^ 2 * 6 := by
    have hvar' := hvar
    field_simp [Real.pi_ne_zero] at hvar'
    nlinarith
  rw [abs_lt]
  constructor <;> field_simp [hvar.ne', hD.ne', Real.pi_ne_zero] <;>
    nlinarith [hdecomp, hround.1, hround.2, hqlo, hqhi, hplo, hphi,
      mul_nonneg (sub_nonneg.mpr hplo.le) (sub_nonneg.mpr hqlo.le),
      mul_nonneg (sub_nonneg.mpr hplo.le) (sub_nonneg.mpr hqhi.le),
      mul_nonneg (sub_nonneg.mpr hphi.le) (sub_nonneg.mpr hqlo.le),
      mul_nonneg (sub_nonneg.mpr hphi.le) (sub_nonneg.mpr hqhi.le),
      mul_nonneg (sub_nonneg.mpr hplo.le) (sub_nonneg.mpr hz3lo.le),
      mul_nonneg (sub_nonneg.mpr hplo.le) (sub_nonneg.mpr hz3hi.le),
      mul_nonneg (sub_nonneg.mpr hphi.le) (sub_nonneg.mpr hz3lo.le),
      mul_nonneg (sub_nonneg.mpr hphi.le) (sub_nonneg.mpr hz3hi.le),
      mul_nonneg (sub_nonneg.mpr hplo.le)
        (show 0 ≤ Real.pi ^ 4 + 97.40908 by positivity),
      mul_nonneg (sub_nonneg.mpr hphi.le)
        (show 0 ≤ 97.40911 + Real.pi ^ 4 by positivity),
      sq_nonneg (zetaThree - 1.202056), sq_nonneg (1.202058 - zetaThree)]

/- ### Fair two-step block transfer -/

private noncomputable def fairC : PMF ℕ :=
  (PMF.ofFintype (fun _ : Bool => (1 / 2 : ℝ≥0∞))
    (by simpa [two_mul, one_div] using (ENNReal.add_halves (1 : ℝ≥0∞)))).map
    (fun b => cond b 1 0)

private theorem fairC_zero : fairC 0 = 1 / 2 := by simp [fairC, PMF.map_apply]
private theorem fairC_one : fairC 1 = 1 / 2 := by simp [fairC, PMF.map_apply]

private theorem fairC_step_zero : stepWeights fairC 0 = 1 / 2 := by
  apply NNReal.eq
  change ((fairC 0).toNNReal : ℝ) = 1 / 2
  rw [fairC_zero]
  norm_num [ENNReal.toNNReal_ofNat]

private theorem fairC_step_one : stepWeights fairC 1 = 1 / 2 := by
  apply NNReal.eq
  change ((fairC 1).toNNReal : ℝ) = 1 / 2
  rw [fairC_one]
  norm_num [ENNReal.toNNReal_ofNat]

private theorem fairC_other (k : ℕ) (hk0 : k ≠ 0) (hk1 : k ≠ 1) : fairC k = 0 := by
  simp [fairC, PMF.map_apply, hk0, hk1]

private def fairC01 : WeightedBridge.Bridge 2 1 := ⟨![0, 1], by simp⟩
private def fairC10 : WeightedBridge.Bridge 2 1 := ⟨![1, 0], by simp⟩

private theorem fairC_bridge_cases (p : WeightedBridge.Bridge 2 1) :
    p = fairC01 ∨ p = fairC10 := by
  have hp := p.property
  simp only [Fin.sum_univ_two] at hp
  have hp0 : p.val 0 = 0 ∨ p.val 0 = 1 := by omega
  rcases hp0 with hp0 | hp0
  · left
    apply Subtype.ext
    funext i
    fin_cases i
    · exact hp0
    · simpa [fairC01] using (show p.val 1 = 1 by omega)
  · right
    apply Subtype.ext
    funext i
    fin_cases i
    · exact hp0
    · simpa [fairC10] using (show p.val 1 = 0 by omega)

private theorem fairC_normalizer : WeightedBridge.normalizer (stepWeights fairC) 2 1 = 1 / 2 := by
  classical
  have hpq : fairC01 ≠ fairC10 := by
    intro h
    have h0 := congrArg (fun r : WeightedBridge.Bridge 2 1 => r.val 0) h
    norm_num [fairC01, fairC10] at h0
  have huniv : (Finset.univ : Finset (WeightedBridge.Bridge 2 1)) = {fairC01, fairC10} := by
    ext p
    simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton]
    exact fairC_bridge_cases p
  rw [WeightedBridge.normalizer, huniv, Finset.sum_pair hpq]
  norm_num [WeightedBridge.weight, fairC01, fairC10, fairC_step_zero, fairC_step_one]

private theorem fairC_hm : 0 < WeightedBridge.normalizer (stepWeights fairC) 2 1 := by
  rw [fairC_normalizer]
  norm_num

private theorem fairC_sumMeasureZ_eq_map_sum (n : ℕ) :
    sumMeasureZ fairC n = Measure.map (fun x : Fin n → ℕ => ∑ i, (x i : ℤ))
      (Measure.pi fun _ : Fin n => fairC.toMeasure) := by
  have hpi : Measure.map (fun (x : Fin n → ℕ) (i : Fin n) => (x i : ℤ))
      (Measure.pi fun _ : Fin n => fairC.toMeasure) =
      Measure.pi (fun _ : Fin n => Measure.map (fun k : ℕ => (k : ℤ)) fairC.toMeasure) :=
    (measurePreserving_pi (fun _ : Fin n => fairC.toMeasure)
      (fun _ : Fin n => Measure.map (fun k : ℕ => (k : ℤ)) fairC.toMeasure)
      (fun _ => ⟨measurable_of_countable _, rfl⟩)).map_eq
  rw [sumMeasureZ, ← BGW.Probability.RandomWalk.map_sum_pi_eq_intWalk, ← hpi,
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  rfl

private theorem fairC_sum_one_measure : sumMeasureZ fairC 1 = stepIntegerMeasure fairC := by
  rw [fairC_sumMeasureZ_eq_map_sum]
  have hfun : (fun p : Fin 1 → ℕ => ∑ i, (p i : ℤ)) =
      (fun j : ℕ => (j : ℤ)) ∘ fun p : Fin 1 → ℕ => p 0 := by
    funext p
    simp
  rw [hfun]
  rw [stepIntegerMeasure, ← Measure.map_map (by fun_prop) (by fun_prop),
    (measurePreserving_eval (fun _ : Fin 1 => fairC.toMeasure) 0).map_eq]

private theorem fairC_sum_one (z : ℤ) :
    (sumMeasureZ fairC 1 {z}).toReal = if z = 0 ∨ z = 1 then 1 / 2 else 0 := by
  rw [fairC_sum_one_measure, stepIntegerMeasure,
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton z)]
  by_cases hz0 : z = 0
  · subst z
    rw [show (fun j : ℕ => (j : ℤ)) ⁻¹' {0} = {0} by ext j; simp,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), fairC_zero]
    norm_num
  by_cases hz1 : z = 1
  · subst z
    rw [show (fun j : ℕ => (j : ℤ)) ⁻¹' {1} = {1} by ext j; simp,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), fairC_one]
    norm_num
  rw [ite_eq_right (by tauto)]
  by_cases hznonneg : 0 ≤ z
  · have hpre : (fun j : ℕ => (j : ℤ)) ⁻¹' {z} = {z.toNat} := by
      ext j
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h => by
          have hz : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hznonneg
          have hj : (j : ℤ) = (z.toNat : ℤ) := h.trans hz.symm
          exact_mod_cast hj,
        fun h => by rw [h, Int.toNat_of_nonneg hznonneg]⟩
    rw [hpre, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      fairC_other z.toNat (by omega) (by omega)]
    rfl
  · have hpre : (fun j : ℕ => (j : ℤ)) ⁻¹' {z} = ∅ := by
      ext j
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro h
      have hj : (0 : ℤ) ≤ j := Int.natCast_nonneg j
      omega
    rw [hpre]
    simp

private theorem fairC_sum_two_one : (sumMeasureZ fairC 2 {1}).toReal = 1 / 2 := by
  rw [fairC_sumMeasureZ_eq_map_sum, Measure.map_apply (measurable_of_countable _)
    (measurableSet_singleton 1)]
  have hpq : (![0, 1] : Fin 2 → ℕ) ≠ ![1, 0] := by decide
  have heq : (fun p : Fin 2 → ℕ => ∑ i, (p i : ℤ)) ⁻¹' {1} =
      {![0, 1]} ∪ {![1, 0]} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union]
    have hp : p 0 + p 1 = 1 ↔ (∑ i, (p i : ℤ)) = 1 := by
      rw [Fin.sum_univ_two]
      exact_mod_cast Iff.rfl
    rw [← hp]
    constructor
    · intro h
      have h0 : p 0 = 0 ∨ p 0 = 1 := by omega
      rcases h0 with h0 | h0
      · left
        funext i
        fin_cases i
        · exact h0
        · show p 1 = 1
          omega
      · right
        funext i
        fin_cases i
        · exact h0
        · show p 1 = 0
          omega
    · intro h
      rcases h with rfl | rfl <;> decide
  rw [heq, measure_union (Set.disjoint_singleton.mpr hpq) (measurableSet_singleton _)]
  simp only [Measure.pi_singleton, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    fairC_zero, fairC_one]
  rw [ENNReal.toReal_add
    (by exact ENNReal.mul_ne_top (by norm_num) (by norm_num))
    (by exact ENNReal.mul_ne_top (by norm_num) (by norm_num))]
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_ofNat]

/-- The fair two-step fixture has ratio bound `C = 1` and prefix/suffix sides equal to `1/2`. -/
private theorem acceptance_fair_twoStep_values :
    (1 / 2 : ℝ) / (1 / 2) = 1 ∧
      (1 / 2 : ℝ) + 0 = 1 / 2 ∧ 0 + (1 / 2 : ℝ) = 1 / 2 := by
  norm_num

private theorem fairC_hCk (z : ℤ) :
    (sumMeasureZ fairC 1 {z}).toReal / (sumMeasureZ fairC 2 {1}).toReal ≤ 1 := by
  rw [fairC_sum_one, fairC_sum_two_one]
  split_ifs with hz
  · exact acceptance_fair_twoStep_values.1.le
  · norm_num

private theorem fairC_prefix_event :
    let _ : MeasurableSpace (WeightedBridge.Bridge 2 1) := ⊤
    (WeightedBridge.law (stepWeights fairC) 2 1 fairC_hm).toMeasure
      {p | (fun i : Fin 1 => p.val (Fin.cast rfl (Fin.castAdd 1 i))) ∈
        {u | u 0 = 1} ∨
        (fun j : Fin 1 =>
          p.val (Fin.cast rfl (Fin.natAdd 1 j))) ∈ (∅ : Set (Fin 1 → ℕ))} =
      1 / 2 := by
  let _ : MeasurableSpace (WeightedBridge.Bridge 2 1) := ⊤
  have heq : {p : WeightedBridge.Bridge 2 1 |
      (fun i : Fin 1 => p.val (Fin.cast rfl (Fin.castAdd 1 i))) ∈ {u | u 0 = 1} ∨
        (fun j : Fin 1 => p.val (Fin.cast rfl (Fin.natAdd 1 j))) ∈
        (∅ : Set (Fin 1 → ℕ))} = {fairC10} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_empty_iff_false, or_false]
    constructor
    · intro hp
      rcases fairC_bridge_cases p with rfl | rfl
      · simp [fairC01] at hp
      · rfl
    · intro hp
      subst p
      rfl
  rw [heq]
  change (WeightedBridge.law (stepWeights fairC) 2 1 fairC_hm).toMeasure {fairC10} = 1 / 2
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    WeightedBridge.law_apply, fairC_normalizer]
  norm_num [WeightedBridge.weight, fairC10, fairC_step_zero, fairC_step_one]

private theorem fairC_suffix_event :
    let _ : MeasurableSpace (WeightedBridge.Bridge 2 1) := ⊤
    (WeightedBridge.law (stepWeights fairC) 2 1 fairC_hm).toMeasure
      {p | (fun i : Fin 1 =>
        p.val (Fin.cast rfl (Fin.castAdd 1 i))) ∈ (∅ : Set (Fin 1 → ℕ)) ∨
        (fun j : Fin 1 => p.val (Fin.cast rfl (Fin.natAdd 1 j))) ∈ {u | u 0 = 1}} = 1 / 2 := by
  let _ : MeasurableSpace (WeightedBridge.Bridge 2 1) := ⊤
  have heq : {p : WeightedBridge.Bridge 2 1 |
      (fun i : Fin 1 => p.val (Fin.cast rfl (Fin.castAdd 1 i))) ∈ (∅ : Set (Fin 1 → ℕ)) ∨
        (fun j : Fin 1 => p.val (Fin.cast rfl (Fin.natAdd 1 j))) ∈
        {u | u 0 = 1}} = {fairC01} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, false_or, Set.mem_singleton_iff]
    constructor
    · intro hp
      rcases fairC_bridge_cases p with rfl | rfl
      · rfl
      · simp [fairC10] at hp
    · intro hp
      subst p
      rfl
  rw [heq]
  change (WeightedBridge.law (stepWeights fairC) 2 1 fairC_hm).toMeasure {fairC01} = 1 / 2
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    WeightedBridge.law_apply, fairC_normalizer]
  norm_num [WeightedBridge.weight, fairC01, fairC_step_zero, fairC_step_one]

private theorem fairC_independent_prefix :
    (Measure.pi fun _ : Fin 1 => fairC.toMeasure) {u | u 0 = 1} = 1 / 2 := by
  change (Measure.pi fun _ : Fin 1 => fairC.toMeasure)
    ((fun u : Fin 1 → ℕ => u 0) ⁻¹' {1}) = _
  rw [(measurePreserving_eval (fun _ : Fin 1 => fairC.toMeasure) 0).measure_preimage
    (measurableSet_singleton 1).nullMeasurableSet,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), fairC_one]

private theorem fairC_independent_empty :
    (Measure.pi fun _ : Fin 1 => fairC.toMeasure) (∅ : Set (Fin 1 → ℕ)) = 0 := by
  exact measure_empty

private theorem fairC_prefix_rhs :
    ENNReal.ofReal 1 * ((Measure.pi fun _ : Fin 1 => fairC.toMeasure) {u | u 0 = 1} +
      (Measure.pi fun _ : Fin 1 => fairC.toMeasure) (∅ : Set (Fin 1 → ℕ))) = 1 / 2 := by
  rw [fairC_independent_prefix, fairC_independent_empty]
  rw [ENNReal.ofReal_one, one_mul]
  have h := congrArg ENNReal.ofReal acceptance_fair_twoStep_values.2.1
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ← ENNReal.ofReal_zero,
    ← ENNReal.ofReal_add (p := (1 / 2 : ℝ)) (q := (0 : ℝ)) (by norm_num) (by norm_num)]
  exact h

private theorem fairC_suffix_rhs :
    ENNReal.ofReal 1 *
      ((Measure.pi fun _ : Fin 1 => fairC.toMeasure) (∅ : Set (Fin 1 → ℕ)) +
        (Measure.pi fun _ : Fin 1 => fairC.toMeasure) {u | u 0 = 1}) = 1 / 2 := by
  rw [fairC_independent_prefix, fairC_independent_empty]
  rw [ENNReal.ofReal_one, one_mul]
  have h := congrArg ENNReal.ofReal acceptance_fair_twoStep_values.2.2
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ← ENNReal.ofReal_zero,
    ← ENNReal.ofReal_add (p := (0 : ℝ)) (q := (1 / 2 : ℝ)) (by norm_num) (by norm_num)]
  exact h

example :
    let _ : MeasurableSpace (WeightedBridge.Bridge 2 1) := ⊤
    (WeightedBridge.law (stepWeights fairC) 2 1 fairC_hm).toMeasure
      {p | (fun i : Fin 1 => p.val (Fin.cast rfl (Fin.castAdd 1 i))) ∈ {u | u 0 = 1} ∨
        (fun j : Fin 1 =>
          p.val (Fin.cast rfl (Fin.natAdd 1 j))) ∈ (∅ : Set (Fin 1 → ℕ))} ≤
      ENNReal.ofReal 1 * ((Measure.pi fun _ : Fin 1 => fairC.toMeasure) {u | u 0 = 1} +
        (Measure.pi fun _ : Fin 1 => fairC.toMeasure) (∅ : Set (Fin 1 → ℕ))) := by
  let _ : MeasurableSpace (WeightedBridge.Bridge 2 1) := ⊤
  have h := weightedBridgeLaw_splitBlock_le fairC (k := 1) (r := 1) (n := 2) rfl 1 fairC_hm
    fairC_hCk fairC_hCk {u | u 0 = 1} (∅ : Set (Fin 1 → ℕ))
  exact h

example :
    let _ : MeasurableSpace (WeightedBridge.Bridge 2 1) := ⊤
    (WeightedBridge.law (stepWeights fairC) 2 1 fairC_hm).toMeasure
      {p | (fun i : Fin 1 =>
        p.val (Fin.cast rfl (Fin.castAdd 1 i))) ∈ (∅ : Set (Fin 1 → ℕ)) ∨
        (fun j : Fin 1 => p.val (Fin.cast rfl (Fin.natAdd 1 j))) ∈ {u | u 0 = 1}} ≤
      ENNReal.ofReal 1 *
        ((Measure.pi fun _ : Fin 1 => fairC.toMeasure) (∅ : Set (Fin 1 → ℕ)) +
        (Measure.pi fun _ : Fin 1 => fairC.toMeasure) {u | u 0 = 1}) := by
  let _ : MeasurableSpace (WeightedBridge.Bridge 2 1) := ⊤
  have h := weightedBridgeLaw_splitBlock_le fairC (k := 1) (r := 1) (n := 2) rfl 1 fairC_hm
    fairC_hCk fairC_hCk (∅ : Set (Fin 1 → ℕ)) {u | u 0 = 1}
  exact h

/- ### Infinite variance: statement-level checks -/

example (w : ℕ → ℝ≥0) (q : ℝ≥0) (hq : 0 < q)
    (hq0 : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ 0)
    (hqtop : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ ∞) {lam : ℝ}
    (hint : Integrable (fun z : ℤ => (z : ℝ))
      (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop)))
    (hK : BGW.Analysis.RegularVariation.SlowlyVarying
      (truncSecondMoment (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop))))
    (hKinf : Tendsto (truncSecondMoment
      (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop))) atTop atTop)
    (hspan : HasSpan (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop)) 1)
    (x : ℕ → ℕ)
    (hx : Tendsto (fun n => ((x n : ℝ) - n * stepMean (normalizedTiltAt w q hq0 hqtop)) /
      norming (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop)) 2 n) atTop (𝓝 lam))
    (hpos : ∀ n, 0 < WeightedBridge.normalizer w n (x n)) : Tendsto
      (fun n =>
        let _ : MeasurableSpace (WeightedBridge.Bridge n (x n)) := ⊤
        (WeightedBridge.law w n (x n) (hpos n)).toMeasure.real
          {p | (1 / 10 : ℝ) < dist ((∑ i, (p.val i : ℝ) ^ 2) /
            (norming (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop)) 2 n) ^ 2) 2})
      atTop (𝓝 0) := by
  exact criticalDriftWeightedSquaredIncrementSum_tendsto_of_slowlyVarying w q hq hq0 hqtop
    hint hK hKinf hspan x hx hpos (1 / 10) (by norm_num)

/- infinite-variance theorem not exercised on a concrete fixture -/

end BGW.Probability.BridgeConvergence
