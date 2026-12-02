/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.ContinuumTrees.BridgeConvergence.LargeEndpointWeights
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Shifted geometric weights for the large-endpoint bridge

The weights are zero at zero and one on every positive integer. The two base tilts
exercise different normalizers. The endpoint sequence is `n²`, including the empty row.
-/

namespace BGW.Probability.BridgeConvergence

open BGW.Analysis.Complex BGW.Probability.RandomWalk BGW.Skorokhod
open Filter MeasureTheory ProbabilityTheory Set
open scoped Asymptotics BigOperators ENNReal NNReal Topology

private def geomW (k : ℕ) : ℝ≥0 := if k = 0 then 0 else 1

example : WeightedBridge.stepTotalMass geomW = ∞ := by
  rw [WeightedBridge.stepTotalMass, ENNReal.tsum_coe_eq_top_iff_not_summable_coe]
  intro hs
  have he : ∀ᶠ k : ℕ in atTop, (1 : ℝ) = (geomW k : ℝ) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    simp [geomW, hk.ne']
  exact zero_ne_one (tendsto_nhds_unique hs.tendsto_atTop_zero (tendsto_const_nhds.congr' he))

private noncomputable def geomG (z : ℂ) : ℂ := z / (1 - z)

private theorem geomG_agrees (z : ℂ) (hz : ‖z‖ < 1) : geomG z = weightPGF geomW z := by
  have hne : 1 - z ≠ 0 := by
    intro h
    have hz1 : z = 1 := (sub_eq_zero.mp h).symm
    simp [hz1] at hz
  have h := (hasSum_geometric_of_norm_lt_one hz).sub (hasSum_ite_eq (0 : ℕ) (1 : ℂ))
  have hG : (1 - z)⁻¹ - 1 = geomG z := by
    rw [geomG, inv_eq_one_div, div_sub_one hne, sub_sub_cancel]
  rw [← h.tsum_eq] at hG
  rw [← hG, weightPGF]
  apply tsum_congr
  intro k
  by_cases hk : k = 0 <;> simp [geomW, hk]

private theorem geomDelta : DeltaAnalyticAtRadius geomG 1 := by
  refine ⟨one_pos, 2, Real.pi / 4, by norm_num, by positivity, by linarith [Real.pi_pos], ?_⟩
  intro z hz
  have hne : 1 - z ≠ 0 := by
    intro h
    exact hz.2.1 (by simpa using (sub_eq_zero.mp h).symm)
  exact analyticAt_id.div (analyticAt_const.sub analyticAt_id) hne

private theorem geomSingular : AlgebraicSingularityAtRadius geomG 1 1 1 := by
  have hv : (fun z : ℂ => ((1 : ℝ) : ℂ) * z ^ (-((1 : ℝ) : ℂ))) = fun z => z⁻¹ := by
    funext z
    simp [Complex.cpow_neg_one]
  unfold AlgebraicSingularityAtRadius Asymptotics.IsEquivalent
  rw [hv]
  have hne : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.re}] (0 : ℂ), z ≠ 0 :=
    eventually_nhdsWithin_of_forall fun z hz h => by
      rw [h] at hz
      simp at hz
  have hnorm : Tendsto (fun z : ℂ => ‖z‖) (𝓝[{z : ℂ | 0 < z.re}] (0 : ℂ))
      (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, hne.mono fun z hz => norm_pos_iff.mpr hz⟩
    simpa using ((continuous_norm (E := ℂ)).tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
  have htop : Tendsto (norm ∘ fun z : ℂ => z⁻¹) (𝓝[{z : ℂ | 0 < z.re}] (0 : ℂ))
      atTop := by
    simpa [Function.comp_def, norm_inv] using tendsto_inv_nhdsGT_zero.comp hnorm
  apply ((Asymptotics.isLittleO_const_left (c := (-1 : ℂ))).mpr (Or.inr htop)).congr' _
    EventuallyEq.rfl
  filter_upwards [hne] with z hz
  simp only [Pi.sub_apply, geomG, Complex.ofReal_one]
  rw [sub_sub_cancel, div_eq_mul_inv, sub_mul, mul_inv_cancel₀ hz]
  ring

private theorem geomLeast : leastPositiveDegree geomW = 1 := by
  apply le_antisymm
  · exact Nat.sInf_le (by norm_num [geomW] : (1 : ℕ) ∈ {k | geomW k ≠ 0})
  · apply le_csInf ⟨1, by norm_num [geomW]⟩
    intro k hk
    exact Nat.one_le_iff_ne_zero.mpr (by simpa [geomW] using hk)

private theorem geomMassSum {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasSum (fun k : ℕ => (geomW k : ℝ) * r ^ k) (r / (1 - r)) := by
  have h := (hasSum_geometric_of_lt_one hr.1.le hr.2).sub (hasSum_ite_eq (0 : ℕ) (1 : ℝ))
  have he : (1 - r)⁻¹ - 1 = r / (1 - r) := by
    rw [inv_eq_one_div, div_sub_one (sub_pos.mpr hr.2).ne', sub_sub_cancel]
  have ht : (fun k : ℕ => (geomW k : ℝ) * r ^ k) =
      (fun k : ℕ => r ^ k - if k = 0 then 1 else 0) := by
    funext k
    by_cases hk : k = 0 <;> simp [geomW, hk]
  rw [ht, ← he]
  exact h

private theorem geomFirstSum {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasSum (fun k : ℕ => (k : ℝ) * (geomW k : ℝ) * r ^ k) (r / (1 - r) ^ 2) := by
  have hn : ‖r‖ < 1 := by simpa [Real.norm_of_nonneg hr.1.le] using hr.2
  have ht : (fun k : ℕ => (k : ℝ) * (geomW k : ℝ) * r ^ k) =
      (fun k : ℕ => (k : ℝ) * r ^ k) := by
    funext k
    by_cases hk : k = 0
    · subst k
      simp
    · simp [geomW, hk]
  rw [ht]
  exact hasSum_coe_mul_geometric_of_norm_lt_one hn

private theorem geomSummable (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
    Summable (fun k : ℕ => (geomW k : ℝ) * r ^ k) ∧
      Summable (fun k : ℕ => (k : ℝ) * (geomW k : ℝ) * r ^ k) :=
  ⟨(geomMassSum hr).summable, (geomFirstSum hr).summable⟩

private theorem geomMean {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    tiltMean geomW r = 1 / (1 - r) := by
  rw [tiltMean, (geomMassSum hr).tsum_eq, (geomFirstSum hr).tsum_eq]
  field_simp [hr.1.ne', (sub_pos.mpr hr.2).ne']

private noncomputable abbrev half : ℝ≥0 := 1 / 2

private noncomputable abbrev third : ℝ≥0 := 1 / 3

private theorem half_mem : (half : ℝ) ∈ Ioo 0 1 := by norm_num [half, NNReal.coe_div]

private theorem third_mem : (third : ℝ) ∈ Ioo 0 1 := by norm_num [third, NNReal.coe_div]

private theorem geomG_real (r : ℝ) : geomG (r : ℂ) = ((r / (1 - r) : ℝ) : ℂ) := by
  simp [geomG, Complex.ofReal_div, Complex.ofReal_sub]

private theorem geomG_pos (q : ℝ≥0) (hq : (q : ℝ) ∈ Ioo 0 1) :
    0 < (geomG (q : ℂ)).re := by
  rw [geomG_real, Complex.ofReal_re]
  exact div_pos hq.1 (sub_pos.mpr hq.2)

private theorem geomG_half : geomG (half : ℂ) = 1 := by
  rw [geomG_real]
  norm_num [half, NNReal.coe_div]

private theorem geomG_third : geomG (third : ℂ) = 1 / 2 := by
  rw [geomG_real]
  norm_num [third, NNReal.coe_div]

private theorem geomG_third_re : (geomG (third : ℂ)).re = 1 / 2 := by
  rw [geomG_real, Complex.ofReal_re]
  norm_num [third, NNReal.coe_div]

example : (geomG (third : ℂ)).re⁻¹ = 2 := by
  rw [geomG_third_re]
  norm_num

private theorem raw_ne_zero (q : ℝ≥0) (hq : (q : ℝ) ∈ Ioo 0 1) :
    WeightedBridge.stepTotalMass (WeightedBridge.tilt geomW 1 q) ≠ 0 :=
  stepTotalMass_tilt_ne_zero_of_pgf geomW geomG 1 q hq.1 hq.2 (geomG_pos q hq) geomG_agrees

private theorem raw_ne_top (q : ℝ≥0) (hq : (q : ℝ) ∈ Ioo 0 1) :
    WeightedBridge.stepTotalMass (WeightedBridge.tilt geomW 1 q) ≠ ∞ :=
  stepTotalMass_tilt_ne_top_of_pgf geomW geomG 1 q hq.1 hq.2 (geomG_pos q hq) geomG_agrees

private theorem rawMass_real (q : ℝ≥0) (hq : (q : ℝ) ∈ Ioo 0 1) :
    (WeightedBridge.stepTotalMass (WeightedBridge.tilt geomW 1 q)).toReal =
      (q : ℝ) / (1 - (q : ℝ)) := by
  rw [WeightedBridge.stepTotalMass, ENNReal.tsum_toReal_eq]
  · simpa only [WeightedBridge.tilt, one_mul, ENNReal.coe_toReal, NNReal.coe_mul,
      NNReal.coe_pow, mul_comm ((q : ℝ) ^ _)] using (geomMassSum hq).tsum_eq
  · exact fun _ => ENNReal.coe_ne_top

example : (WeightedBridge.stepTotalMass (WeightedBridge.tilt geomW 1 half)).toReal = 1 := by
  rw [rawMass_real half half_mem]
  norm_num [half, NNReal.coe_div]

example : (WeightedBridge.stepTotalMass (WeightedBridge.tilt geomW 1 third)).toReal = 1 / 2 := by
  rw [rawMass_real third third_mem]
  norm_num [third, NNReal.coe_div]

private noncomputable def geomLaw (q : ℝ≥0) (hq : (q : ℝ) ∈ Ioo 0 1) : PMF ℕ :=
  normalizedTiltAt geomW q (raw_ne_zero q hq) (raw_ne_top q hq)

private theorem geomAtom (q : ℝ≥0) (hq : (q : ℝ) ∈ Ioo 0 1) (k : ℕ) :
    (geomLaw q hq k).toReal = (geomW k : ℝ) * (q : ℝ) ^ k / (geomG (q : ℂ)).re :=
  normalizedTiltAt_apply geomW geomG 1 q hq.1 hq.2 (geomG_pos q hq)
    (raw_ne_zero q hq) (raw_ne_top q hq) geomG_agrees k

example (k : ℕ) (hk : 0 < k) : (geomLaw half half_mem k).toReal = (1 / 2 : ℝ) ^ k := by
  rw [geomAtom, geomG_half]
  simp [geomW, hk.ne', half]

example (k : ℕ) (hk : 0 < k) : (geomLaw third third_mem k).toReal = 2 * (1 / 3 : ℝ) ^ k := by
  rw [geomAtom, geomG_third_re]
  simp [geomW, hk.ne', third]
  ring

example (q : ℝ≥0) (hq : (q : ℝ) ∈ Ioo 0 1) : (geomLaw q hq 0).toReal = 0 := by
  simp [geomAtom, geomW]

private theorem geomActualMean (q : ℝ≥0) (hq : (q : ℝ) ∈ Ioo 0 1) :
    stepMean (geomLaw q hq) = tiltMean geomW q :=
  stepMean_normalizedTiltStepLaw geomW zero_lt_one (raw_ne_zero q hq) (raw_ne_top q hq)

example : tiltMean geomW half = 2 ∧ stepMean (geomLaw half half_mem) = 2 := by
  have hm : tiltMean geomW half = 2 :=
    (geomMean half_mem).trans (by norm_num [half, NNReal.coe_div])
  exact ⟨hm, (geomActualMean half half_mem).trans hm⟩

example : tiltMean geomW third = 3 / 2 ∧ stepMean (geomLaw third third_mem) = 3 / 2 := by
  have hm : tiltMean geomW third = 3 / 2 :=
    (geomMean third_mem).trans (by norm_num [third, NNReal.coe_div])
  exact ⟨hm, (geomActualMean third third_mem).trans hm⟩

example : ∃ q : ℝ, 0 < q ∧ q < 1 ∧ tiltMean geomW q = 3 / 2 := by
  apply exists_tilt_mean geomW 1 ⟨1, by norm_num [geomW]⟩ geomSummable half_mem
  · norm_num [geomLeast]
  · rw [geomMean half_mem]
    norm_num [half, NNReal.coe_div]

example (m : ℝ) (hm : 1 < m) : ∃ q : ℝ, 0 < q ∧ q < 1 ∧ tiltMean geomW q = m :=
  exists_tilt_mean_of_algebraicSingularity geomW geomG 1 1 1 one_pos one_pos one_pos
    geomSingular geomG_agrees (by simpa [geomLeast] using hm)

example : ∀ m ∈ ({2, 3, 10} : Set ℝ),
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ tiltMean geomW q = m := by
  intro m hm
  apply exists_tilt_mean_of_algebraicSingularity geomW geomG 1 1 1 one_pos one_pos one_pos
    geomSingular geomG_agrees
  simp only [mem_insert_iff, mem_singleton_iff] at hm
  rcases hm with rfl | rfl | rfl <;> norm_num [geomLeast]

private theorem geomPGF (q : ℝ≥0) (hq : (q : ℝ) ∈ Ioo 0 1) (z : ℂ)
    (hz : ‖z‖ < 1 / (q : ℝ)) :
    normalizedComplexPGF geomG q z = complexStepPGF (geomLaw q hq) z :=
  normalizedComplexPGF_complexStepPGF geomW geomG 1 q hq.1 hq.2 (geomG_pos q hq)
    (raw_ne_zero q hq) (raw_ne_top q hq) geomG_agrees z hz

example (z : ℂ) (hz : ‖z‖ < 2) : complexStepPGF (geomLaw half half_mem) z = z / (2 - z) := by
  have h := geomPGF half half_mem z (by simpa [half, NNReal.coe_div] using hz)
  rw [← h, normalizedComplexPGF, geomG_half, div_one, geomG]
  have hhalf : (half : ℂ) = 1 / 2 := by
    norm_num [half, NNReal.coe_div]
  rw [hhalf, show (1 / 2 : ℂ) * z = z / 2 by ring,
    show (1 : ℂ) - z / 2 = (2 - z) / 2 by ring,
    div_div_div_cancel_right₀ (by norm_num : (2 : ℂ) ≠ 0)]

example (z : ℂ) (hz : ‖z‖ < 3) :
    weightPGF (stepWeights (geomLaw third third_mem)) z = 2 * z / (3 - z) := by
  rw [← complexStepPGF_eq_weightPGF_stepWeights]
  have h := geomPGF third third_mem z (by simpa [third, NNReal.coe_div] using hz)
  rw [← h, normalizedComplexPGF, geomG_third, geomG]
  have hthird : (third : ℂ) = 1 / 3 := by
    norm_num [third, NNReal.coe_div]
  rw [hthird, show (1 / 3 : ℂ) * z = z / 3 by ring,
    show (1 : ℂ) - z / 3 = (3 - z) / 3 by ring,
    div_div_div_cancel_right₀ (by norm_num : (3 : ℂ) ≠ 0)]
  ring

example : DeltaAnalyticAtRadius (normalizedComplexPGF geomG half) 2 := by
  simpa [half, NNReal.coe_div] using
    deltaAnalyticAtRadius_normalizedComplexPGF geomG 1 half half_mem.1 geomDelta

example : DeltaAnalyticAtRadius (normalizedComplexPGF geomG third) 3 := by
  simpa [third, NNReal.coe_div] using
    deltaAnalyticAtRadius_normalizedComplexPGF geomG 1 third third_mem.1 geomDelta

private theorem geomG_third_im : (geomG (third : ℂ)).im = 0 := by
  rw [geomG_real, Complex.ofReal_im]

example : AlgebraicSingularityAtRadius (normalizedComplexPGF geomG half) 2 2 1 := by
  have h := algebraicSingularityAtRadius_normalizedComplexPGF geomG 1 1 1 half half_mem.1
    (geomG_pos half half_mem).ne' (by rw [geomG_half, Complex.one_im]) geomSingular
  rw [geomG_half, Complex.one_re] at h
  norm_num [half, NNReal.coe_div, Real.rpow_neg_one] at h
  exact h

example : AlgebraicSingularityAtRadius (normalizedComplexPGF geomG third) 3 6 1 := by
  have h := algebraicSingularityAtRadius_normalizedComplexPGF geomG 1 1 1 third third_mem.1
    (geomG_pos third third_mem).ne' geomG_third_im geomSingular
  rw [geomG_third_re] at h
  norm_num [third, NNReal.coe_div, Real.rpow_neg_one] at h
  exact h

private theorem geomDerivative {z : ℂ} (hz : z ≠ 1) : deriv geomG z = 1 / (1 - z) ^ 2 := by
  have hne : 1 - z ≠ 0 := fun h => hz (sub_eq_zero.mp h).symm
  have h : HasDerivAt geomG ((1 * (1 - z) - z * (0 - 1)) / (1 - z) ^ 2) z :=
    (hasDerivAt_id z).div ((hasDerivAt_const z (1 : ℂ)).sub (hasDerivAt_id z)) hne
  rw [h.deriv]
  congr 1
  ring

example :
    tiltMean geomW half = (((half : ℂ) * deriv geomG (half : ℂ)) / geomG (half : ℂ)).re ∧
      (((half : ℂ) * deriv geomG (half : ℂ)) / geomG (half : ℂ)).re = 2 := by
  refine ⟨tiltMean_eq_mul_deriv_div geomW geomG 1 half half_mem.1 half_mem.2
    (raw_ne_zero half half_mem) (raw_ne_top half half_mem) geomG_agrees
    (fun r hr => (geomSummable r hr).1), ?_⟩
  have h₁ : (half : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    norm_num [half, NNReal.coe_div]
  have hne : (half : ℂ) ≠ 1 := by
    rw [h₁, ← Complex.ofReal_one]
    norm_cast
    norm_num
  rw [geomG_half, div_one, geomDerivative hne, h₁]
  simp only [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_pow,
    ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_re]
  norm_num

private def endpoint (n : ℕ) : ℕ := n ^ 2

private noncomputable def tiltB (n : ℕ) : ℝ := if n < 2 then 1 else 2 * (1 - 1 / n)

private theorem tiltB_mem (n : ℕ) : 0 < tiltB n ∧ (half : ℝ) * tiltB n < 1 := by
  unfold tiltB
  split_ifs with hn
  · norm_num [half, NNReal.coe_div]
  · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast Nat.le_of_not_gt hn
    have h₁ : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn2
    have h₂ : 0 < 1 / (n : ℝ) := by positivity
    rw [show (half : ℝ) = 1 / 2 by norm_num [half, NNReal.coe_div]]
    constructor <;> linarith

private theorem endpoint_div (n : ℕ) (hn : 0 < n) : (endpoint n : ℝ) / (n : ℝ) = n := by
  push_cast [endpoint]
  apply (div_eq_iff (by positivity : (n : ℝ) ≠ 0)).2
  ring

private theorem geomHx : Tendsto (fun n => (endpoint n : ℝ) / (n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.congr' (by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (endpoint_div n hn).symm)

example :
    ∃ b : ℕ → ℝ, (∀ n, 0 < b n ∧ (half : ℝ) * b n < 1) ∧
      ∀ᶠ n in atTop, tiltMean geomW ((half : ℝ) * b n) = (endpoint n : ℝ) / (n : ℝ) :=
  exists_eventually_tilt_mean geomW geomG 1 1 1 half one_pos one_pos half_mem.1 half_mem.2
    geomSingular geomG_agrees endpoint
    (geomHx.eventually_gt_atTop (leastPositiveDegree geomW : ℝ))

example (n : ℕ) : 0 < tiltB n ∧ (half : ℝ) * tiltB n < 1 := tiltB_mem n

example (n : ℕ) (hn : 2 ≤ n) :
    tiltMean geomW ((half : ℝ) * tiltB n) = (endpoint n : ℝ) / (n : ℝ) := by
  have hn0 : 0 < n := by omega
  rw [geomMean ⟨mul_pos half_mem.1 (tiltB_mem n).1, (tiltB_mem n).2⟩, endpoint_div n hn0]
  have he : (half : ℝ) * tiltB n = 1 - 1 / (n : ℝ) := by
    simp [tiltB, not_lt.mpr hn, half]
  rw [he, sub_sub_cancel, one_div_div, div_one]

example : tiltB 0 = 1 ∧ tiltB 1 = 1 := by norm_num [tiltB]

example : tiltMean geomW ((half : ℝ) * tiltB 1) ≠ (endpoint 1 : ℝ) / (1 : ℝ) := by
  have he : tiltB 1 = 1 := by norm_num [tiltB]
  rw [he, mul_one, geomMean half_mem]
  norm_num [half, NNReal.coe_div, endpoint]

private def allN (n : ℕ) : WeightedBridge.Bridge n (endpoint n) :=
  ⟨fun _ => n, by simp [endpoint, pow_two]⟩

private theorem allN_weight_pos (n : ℕ) : 0 < WeightedBridge.weight geomW (allN n) := by
  rw [WeightedBridge.weight]
  apply Finset.prod_pos
  intro i _
  have hn : n ≠ 0 := Nat.ne_zero_of_lt i.isLt
  simp [allN, geomW, hn]

private theorem geomPos (n : ℕ) : 0 < WeightedBridge.normalizer geomW n (endpoint n) := by
  rw [WeightedBridge.normalizer]
  exact Finset.sum_pos' (fun _ _ => zero_le) ⟨allN n, Finset.mem_univ _, allN_weight_pos n⟩

private theorem scale_two_atom (k : ℕ) :
    (WeightedBridge.tilt geomW 2 third k : ℝ≥0∞) =
      2 * (WeightedBridge.tilt geomW 1 third k : ℝ≥0∞) := by
  simp [WeightedBridge.tilt, mul_assoc]

private theorem scale_two_mass :
    WeightedBridge.stepTotalMass (WeightedBridge.tilt geomW 2 third) =
      2 * WeightedBridge.stepTotalMass (WeightedBridge.tilt geomW 1 third) := by
  simp only [WeightedBridge.stepTotalMass, scale_two_atom, ENNReal.tsum_mul_left]

example : (WeightedBridge.stepTotalMass (WeightedBridge.tilt geomW 2 third)).toReal = 1 := by
  rw [scale_two_mass, ENNReal.toReal_mul, rawMass_real third third_mem]
  norm_num [third, NNReal.coe_div]

private theorem scale_two_ne_zero :
    WeightedBridge.stepTotalMass (WeightedBridge.tilt geomW 2 third) ≠ 0 := by
  rw [scale_two_mass]
  exact mul_ne_zero (by norm_num) (raw_ne_zero third third_mem)

private theorem scale_two_ne_top :
    WeightedBridge.stepTotalMass (WeightedBridge.tilt geomW 2 third) ≠ ∞ := by
  rw [scale_two_mass]
  exact ENNReal.mul_ne_top (by simp) (raw_ne_top third third_mem)

private noncomputable def scaledLaw : PMF ℕ :=
  normalizedTiltStepLaw geomW 2 third scale_two_ne_zero scale_two_ne_top

example : scaledLaw = geomLaw third third_mem := by
  ext k
  change WeightedBridge.normalizedStepLaw _ scale_two_ne_zero scale_two_ne_top k =
    WeightedBridge.normalizedStepLaw _ (raw_ne_zero third third_mem)
      (raw_ne_top third third_mem) k
  rw [WeightedBridge.normalizedStepLaw_apply, WeightedBridge.normalizedStepLaw_apply,
    scale_two_atom, scale_two_mass, ENNReal.mul_div_mul_left _ _ (by norm_num) (by simp)]

private theorem geomPosScaled (n : ℕ) :
    0 < WeightedBridge.normalizer (stepWeights scaledLaw) n (endpoint n) :=
  (normalizer_stepWeights_normalizedTiltStepLaw_pos_iff geomW zero_lt_two third_mem.1
    scale_two_ne_zero scale_two_ne_top n (endpoint n)).2 (geomPos n)

example (n : ℕ) :
    WeightedBridge.law (stepWeights scaledLaw) n (endpoint n) (geomPosScaled n) =
      WeightedBridge.law geomW n (endpoint n) (geomPos n) :=
  weightedLaw_normalizedTilt geomW zero_lt_two third_mem.1 scale_two_ne_zero scale_two_ne_top
    n (endpoint n) (geomPos n)

private noncomputable abbrev geomNorm : ℕ → ℝ := largeEndpointNorm 1 endpoint

private theorem geomPosHalf (n : ℕ) :
    0 < WeightedBridge.normalizer (stepWeights (geomLaw half half_mem)) n (endpoint n) :=
  (normalizer_stepWeights_normalizedTiltStepLaw_pos_iff geomW zero_lt_one half_mem.1
    (raw_ne_zero half half_mem) (raw_ne_top half half_mem) n (endpoint n)).2 (geomPos n)

example (n : ℕ) :
    movingBridgeLaw (geomLaw half half_mem) endpoint geomNorm n (geomPosHalf n) =
      weightedMovingBridgeLaw (stepWeights (geomLaw half half_mem)) endpoint geomNorm n
        (geomPosHalf n) :=
  movingBridgeLaw_eq_weightedMovingBridgeLaw _ _ _ _ _

example (n : ℕ) :
    movingBridgeLaw (geomLaw half half_mem) endpoint geomNorm n (geomPosHalf n) =
      weightedMovingBridgeLaw geomW endpoint geomNorm n (geomPos n) :=
  movingBridgeLaw_normalizedTiltAt geomW half half_mem.1 (raw_ne_zero half half_mem)
    (raw_ne_top half half_mem) endpoint geomNorm n (geomPos n)

private theorem geomSpan : HasSpan (stepIntegerMeasure (geomLaw half half_mem)) 1 := by
  let μ := geomLaw half half_mem
  refine ⟨one_pos, ⟨0, Eventually.of_forall fun z => by simp⟩, ?_⟩
  rintro d ⟨b, hb⟩
  have hatom (k : ℕ) (hk : 0 < k) : (d : ℤ) ∣ (k : ℤ) - b := by
    by_contra hnot
    have hnull : stepIntegerMeasure μ {z : ℤ | ¬ (d : ℤ) ∣ z - b} = 0 := ae_iff.mp hb
    have hsub : ({(k : ℤ)} : Set ℤ) ⊆ {z : ℤ | ¬ (d : ℤ) ∣ z - b} := by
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
    change (geomLaw half half_mem k).toReal = 0 at hreal
    rw [geomAtom, geomG_half, Complex.one_re, div_one] at hreal
    have hp : 0 < (geomW k : ℝ) * (half : ℝ) ^ k := by
      simp [geomW, hk.ne']
    exact hp.ne' hreal
  have h12 : (d : ℤ) ∣ 1 := by
    simpa using dvd_sub (hatom 2 (by norm_num)) (hatom 1 one_pos)
  exact_mod_cast h12

example :
    Tendsto (fun n => weightedMovingBridgeLaw geomW endpoint geomNorm n (geomPos n)) atTop
      (𝓝 (BGW.ContinuumTrees.BrownianD.bridgeD 1)) :=
  largeEndpointWeightedBridge_tendsto geomW geomG 1 1 1 half one_pos one_pos half_mem.1 half_mem.2
    (geomG_pos half half_mem) (raw_ne_zero half half_mem) (raw_ne_top half half_mem)
    endpoint geomDelta geomSingular geomG_agrees geomSpan geomHx geomPos

private theorem geomNorm_sq (n : ℕ) : geomNorm n ^ 2 = (n : ℝ) ^ 3 := by
  rw [geomNorm, largeEndpointNorm, endpoint, div_pow, one_mul, Real.sq_sqrt (Nat.cast_nonneg n)]
  rcases Nat.eq_zero_or_pos n with h | h
  · subst n
    simp
  · have hn0 : (n : ℝ) ≠ 0 := by positivity
    push_cast
    rw [div_eq_iff hn0]
    ring

private theorem allN_squares (n : ℕ) : (∑ i, ((allN n).val i : ℝ) ^ 2) = (n : ℝ) ^ 3 := by
  simp [allN, pow_succ, mul_assoc]

private theorem allN_tail (n : ℕ) (hn : 0 < n) :
    (1 / 2 : ℝ) < dist ((∑ i, ((allN n).val i : ℝ) ^ 2) / geomNorm n ^ 2) 2 := by
  rw [allN_squares, geomNorm_sq, div_self (by positivity : (n : ℝ) ^ 3 ≠ 0)]
  norm_num [Real.dist_eq]

example :
    Tendsto
      (fun n =>
        let _ : MeasurableSpace (WeightedBridge.Bridge n (endpoint n)) := ⊤
        (WeightedBridge.law geomW n (endpoint n) (geomPos n)).toMeasure.real
          {p | (1 / 2 : ℝ) < dist ((∑ i, (p.val i : ℝ) ^ 2) / geomNorm n ^ 2) 2})
      atTop (𝓝 0) := by
  simpa only [one_add_one_eq_two] using
    largeEndpointWeightedSquaredIncrementSum_tendsto geomW geomG 1 1 1 half
      one_pos one_pos half_mem.1 half_mem.2 (geomG_pos half half_mem)
      (raw_ne_zero half half_mem) (raw_ne_top half half_mem) endpoint geomDelta geomSingular
      geomG_agrees geomSpan geomHx geomPos (1 / 2) (by norm_num)

example (n : ℕ) (hn : 0 < n) :
    let _ : MeasurableSpace (WeightedBridge.Bridge n (endpoint n)) := ⊤
    0 < (WeightedBridge.law geomW n (endpoint n) (geomPos n)).toMeasure.real
      {p | (1 / 2 : ℝ) < dist ((∑ i, (p.val i : ℝ) ^ 2) / geomNorm n ^ 2) 2} := by
  let _ : MeasurableSpace (WeightedBridge.Bridge n (endpoint n)) := ⊤
  let A : Set (WeightedBridge.Bridge n (endpoint n)) :=
    {p | (1 / 2 : ℝ) < dist ((∑ i, (p.val i : ℝ) ^ 2) / geomNorm n ^ 2) 2}
  change 0 < ((WeightedBridge.law geomW n (endpoint n) (geomPos n)).toMeasure A).toReal
  rw [ENNReal.toReal_pos_iff]
  refine ⟨?_, measure_lt_top _ _⟩
  have hs : {allN n} ⊆ A := by
    intro p hp
    rw [Set.mem_singleton_iff.mp hp]
    exact allN_tail n hn
  refine lt_of_lt_of_le ?_ (measure_mono hs)
  rw [PMF.toMeasure_apply_singleton _ _ (by trivial), WeightedBridge.law_apply]
  exact_mod_cast div_pos (allN_weight_pos n) (geomPos n)

example :
    Tendsto
      (fun n => (weightedMovingBridgeLaw geomW endpoint geomNorm n (geomPos n)).map
        (vervaatD : D 1 ℝ → D 1 ℝ))
      atTop (𝓝 ((BGW.ContinuumTrees.BrownianD.bridgeD 1).map
        (vervaatD : D 1 ℝ → D 1 ℝ))) :=
  largeEndpointWeightedVervaat_tendsto geomW geomG 1 1 1 half one_pos one_pos half_mem.1 half_mem.2
    (geomG_pos half half_mem) (raw_ne_zero half half_mem) (raw_ne_top half half_mem)
    endpoint geomDelta geomSingular geomG_agrees geomSpan geomHx geomPos

example (x : ℕ → ℕ) : 0 < WeightedBridge.normalizer geomW 0 (x 0) ↔ x 0 = 0 := by
  constructor
  · intro h
    by_contra hne
    rw [WeightedBridge.normalizer_empty_of_ne_zero geomW hne] at h
    exact (lt_irrefl _) h
  · intro h
    rw [h, WeightedBridge.normalizer_empty]
    exact zero_lt_one

example : WeightedBridge.law geomW 0 (endpoint 0) (geomPos 0) =
    PMF.pure WeightedBridge.emptyBridge :=
  WeightedBridge.law_empty geomW

example : geomNorm 0 = 0 := by simp [geomNorm, largeEndpointNorm, endpoint]

example (p : WeightedBridge.Bridge 0 (endpoint 0)) :
    (∑ i, (p.val i : ℝ) ^ 2) / geomNorm 0 ^ 2 = 0 := by
  simp [geomNorm, largeEndpointNorm, endpoint]

end BGW.Probability.BridgeConvergence
