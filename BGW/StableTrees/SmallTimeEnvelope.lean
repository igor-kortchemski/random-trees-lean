/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.StablePassageSubordinator
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Small-time stable upper envelope

This module states the small-time upper-envelope interfaces for the running infimum of the
normalized spectrally positive stable Lévy process. The source is
[CurienKortchemski2014], arXiv:1304.1044, lines 927--946, especially the upper-envelope estimate at
line 946.

The stable range is `1 < θ ∧ θ ≤ 2` throughout. The optimized Chernoff parameter is
`q = (x / (θ * t)) ^ (θ / (θ - 1))`, and
`passageSmallTimeConstant θ = (θ - 1) * θ ^ (-θ / (θ - 1))`. The optimized exponent is
`-(passageSmallTimeConstant θ) * x ^ (θ / (θ - 1)) * t ^ (-1 / (θ - 1))`.

The finite `ℝ≥0` reading `passageTime`, with junk value zero at infinite passage, is distinct
from `firstPassageBelow`. The existing simultaneous almost-sure identification controls the
totalization. The running-infimum event is the strict crossing `runningInfLoc f t < -x`; it is
bounded by the weak event `passageTime x f ≤ t`, without a converse or event equality.

The main interfaces are the Chernoff and optimized passage bounds, the strict-to-weak measure
comparison, an almost-sure eventually dyadic bound, and an all-small-times envelope with
deterministic constant `(2 : ℝ) ^ κ` and a random positive `ℝ≥0` threshold. Tail inequalities
are `ℝ≥0∞` measure bounds against `ENNReal.ofReal` of a real exponential.

The scope is only the stable upper envelope: no lower envelope, two-sided or excursion transfer,
looptree-mass assembly, or dimension claim is included.

-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal
open BGW.Skorokhod

namespace BGW.StableTrees

/-- The positive constant obtained by optimizing the downward-passage Chernoff exponent,
`(θ - 1) * θ ^ (-θ / (θ - 1))`. Outside `1 < θ`, this total formula is a junk value. -/
noncomputable def passageSmallTimeConstant (θ : ℝ) : ℝ :=
  (θ - 1) * θ ^ (-θ / (θ - 1))

/-- The optimized passage constant is strictly positive on the stable range `1 < θ ≤ 2`. -/
theorem passageSmallTimeConstant_pos {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    0 < passageSmallTimeConstant θ := by
  have h1 : 0 < θ - 1 := by linarith [hθ.1]
  exact mul_pos h1 (Real.rpow_pos_of_pos (by linarith [hθ.1]) _)

/-- Chernoff bound for the event that the downward passage time below `-x` is at most `t`.
The event is weak (`≤ t`); strict crossing is handled by
`measure_runningInfLoc_lt_le_passageTime_le`. The totalized reading `passageTime x f : ℝ≥0`
has junk value zero at infinite passage, controlled by the a.s. finite-passage identification
from `StablePassageSubordinator`. The normalized Laplace transform gives `q ^ (1 / θ)`.
At `q = 0`, the right side is `ENNReal.ofReal 1 = 1`. -/
theorem measure_passageTime_le_le_chernoff {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    (x : ℝ≥0) {t q : ℝ} (hq : 0 ≤ q) :
    (stableLocalLaw θ : Measure DLoc) {f | (passageTime x f : ℝ) ≤ t} ≤
      ENNReal.ofReal (Real.exp (q * t - (x : ℝ) * q ^ (1 / θ))) := by
  have hTm : Measurable fun f : DLoc => ((passageTime x f : ℝ≥0) : ℝ) :=
    (measurable_passageTime x).coe_nnreal_real
  have hgm : Measurable fun f : DLoc =>
      Real.exp (q * t) * Real.exp (-q * ((passageTime x f : ℝ≥0) : ℝ)) :=
    measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul hTm))
  have hgint : Integrable (fun f : DLoc =>
      Real.exp (q * t) * Real.exp (-q * ((passageTime x f : ℝ≥0) : ℝ)))
      (stableLocalLaw θ : Measure DLoc) := by
    refine Integrable.of_bound hgm.aestronglyMeasurable (Real.exp (q * t)) ?_
    refine Eventually.of_forall fun f => ?_
    have hT0 : 0 ≤ ((passageTime x f : ℝ≥0) : ℝ) := (passageTime x f).2
    have h1 : Real.exp (-q * ((passageTime x f : ℝ≥0) : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    rw [Real.norm_of_nonneg (by positivity)]
    calc _ ≤ Real.exp (q * t) * 1 := by gcongr
      _ = _ := mul_one _
  have hint : ∫ f, Real.exp (q * t) * Real.exp (-q * ((passageTime x f : ℝ≥0) : ℝ))
      ∂(stableLocalLaw θ : Measure DLoc) = Real.exp (q * t - (x : ℝ) * q ^ (1 / θ)) := by
    rw [integral_const_mul]
    have h2 := integral_exp_neg_passageLaw hθ x hq
    rw [passageLaw, integral_map hTm.aemeasurable
      (by fun_prop : Measurable fun s : ℝ => Real.exp (-q * s)).aestronglyMeasurable] at h2
    rw [h2, ← Real.exp_add]
    ring_nf
  calc (stableLocalLaw θ : Measure DLoc) {f | (passageTime x f : ℝ) ≤ t}
      ≤ ∫⁻ f, ENNReal.ofReal
          (Real.exp (q * t) * Real.exp (-q * ((passageTime x f : ℝ≥0) : ℝ)))
          ∂(stableLocalLaw θ : Measure DLoc) := by
        refine meas_le_lintegral₀ hgm.ennreal_ofReal.aemeasurable fun f hf => ?_
        have hf' : ((passageTime x f : ℝ≥0) : ℝ) ≤ t := hf
        rw [ENNReal.one_le_ofReal, ← Real.exp_add]
        exact Real.one_le_exp (by nlinarith [mul_nonneg hq (sub_nonneg.mpr hf')])
    _ = ENNReal.ofReal (∫ f, Real.exp (q * t) *
          Real.exp (-q * ((passageTime x f : ℝ≥0) : ℝ)) ∂(stableLocalLaw θ : Measure DLoc)) :=
        (ofReal_integral_eq_lintegral_ofReal hgint
          (Eventually.of_forall fun f => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)).symm
    _ = _ := by rw [hint]

/-- Optimized Chernoff lower-tail bound for arbitrary `x : ℝ≥0` and `t > 0`, including `x = 0`.
It uses the explicit positive constant and stable exponents `θ / (θ - 1)` and `-1 / (θ - 1)`.
The totalized `passageTime` reading and its zero junk value at infinite passage are as in
`measure_passageTime_le_le_chernoff`. -/
theorem measure_passageTime_le_le_optimized {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    (x : ℝ≥0) {t : ℝ} (ht : 0 < t) :
    (stableLocalLaw θ : Measure DLoc) {f | (passageTime x f : ℝ) ≤ t} ≤
      ENNReal.ofReal (Real.exp (-(passageSmallTimeConstant θ *
        (x : ℝ) ^ (θ / (θ - 1)) * t ^ (-1 / (θ - 1))))) := by
  have hθ0 : 0 < θ := by linarith [hθ.1]
  have hθ1 : 0 < θ - 1 := by linarith [hθ.1]
  have hx0 : (0 : ℝ) ≤ x := x.2
  set a : ℝ := (x : ℝ) / (θ * t) with ha_def
  have ha : 0 ≤ a := by positivity
  set p : ℝ := θ / (θ - 1) with hp_def
  set α : ℝ := 1 / (θ - 1) with hα_def
  have hα : 0 < α := by positivity
  have hp : p = 1 + α := by rw [hp_def, hα_def]; field_simp; ring
  have hpθ : p * (1 / θ) = α := by rw [hp_def, hα_def]; field_simp
  have hxa : (x : ℝ) = a * (θ * t) := by rw [ha_def]; field_simp
  have hq0 : 0 ≤ a ^ p := Real.rpow_nonneg ha _
  have hq1 : (a ^ p) ^ (1 / θ) = a ^ α := by rw [← Real.rpow_mul ha, hpθ]
  have hap : a ^ p = a * a ^ α := by
    rw [hp, Real.rpow_add' ha (by linarith), Real.rpow_one]
  have h1 : a ^ p * t - (x : ℝ) * (a ^ p) ^ (1 / θ) = -((θ - 1) * t * a ^ p) := by
    rw [hq1, hxa, hap]
    ring
  have h2 : a ^ p = (x : ℝ) ^ p / (θ ^ p * t ^ p) := by
    rw [ha_def, Real.div_rpow hx0 (by positivity), Real.mul_rpow hθ0.le ht.le]
  have h3 : θ ^ (-θ / (θ - 1)) = (θ ^ p)⁻¹ := by
    rw [neg_div, Real.rpow_neg hθ0.le]
  have h4 : t ^ (-1 / (θ - 1)) = t / t ^ p := by
    rw [show -1 / (θ - 1) = 1 - p by rw [hp, hα_def]; ring, Real.rpow_sub ht, Real.rpow_one]
  have hexp : a ^ p * t - (x : ℝ) * (a ^ p) ^ (1 / θ) =
      -(passageSmallTimeConstant θ * (x : ℝ) ^ p * t ^ (-1 / (θ - 1))) := by
    rw [h1, h2, passageSmallTimeConstant, h3, h4]
    ring
  refine (measure_passageTime_le_le_chernoff hθ x hq0).trans_eq ?_
  rw [hexp]

/-- The strict running-infimum crossing has measure at most that of the weak totalized
passage-time event. This is an inclusion almost everywhere, using the simultaneous finite
identification of `firstPassageBelow` and `passageTime`; it is not an event equality. -/
theorem measure_runningInfLoc_lt_le_passageTime_le {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    (x t : ℝ≥0) :
    (stableLocalLaw θ : Measure DLoc) {f | runningInfLoc f t < -(x : ℝ)} ≤
      (stableLocalLaw θ : Measure DLoc) {f | (passageTime x f : ℝ) ≤ (t : ℝ)} := by
  apply measure_mono_ae
  filter_upwards [ae_passageTime_eq_firstPassageBelow hθ] with f hf hlt
  have h := (runningInf_lt_sandwich x t f).2 hlt
  rw [hf.1 x] at h
  change ((passageTime x f : ℝ≥0) : ℝ) ≤ (t : ℝ)
  exact_mod_cast h

/-- Elementary tail bound: `exp (-(C / y)) ≤ y / C` for positive `C` and `y`. -/
private lemma exp_neg_mul_inv_le {C y : ℝ} (hC : 0 < C) (hy : 0 < y) :
    Real.exp (-(C * y⁻¹)) ≤ y / C := by
  have hz : 0 < C * y⁻¹ := by positivity
  have h1 : C * y⁻¹ ≤ Real.exp (C * y⁻¹) := by linarith [Real.add_one_le_exp (C * y⁻¹)]
  rw [Real.exp_neg]
  calc (Real.exp (C * y⁻¹))⁻¹ ≤ (C * y⁻¹)⁻¹ := inv_anti₀ hz h1
    _ = y / C := by field_simp

/-- The dyadic strict-crossing probabilities are dominated by a geometric sequence with ratio
`2⁻¹ ^ β`, where `β = 1 / (θ - 1) - θ * κ / (θ - 1)`. -/
private lemma measure_dyadic_crossing_le {θ κ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) (k : ℕ) :
    (stableLocalLaw θ : Measure DLoc)
        {f | runningInfLoc f ((2⁻¹ : ℝ≥0) ^ k) < -((((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ) ^ κ)} ≤
      ENNReal.ofReal (((2⁻¹ : ℝ) ^ (1 / (θ - 1) - θ * κ / (θ - 1))) ^ k /
        passageSmallTimeConstant θ) := by
  set s : ℝ≥0 := (2⁻¹ : ℝ≥0) ^ k with hs_def
  set β : ℝ := 1 / (θ - 1) - θ * κ / (θ - 1) with hβ_def
  have hs : (0 : ℝ) < s := by rw [hs_def]; positivity
  have hC := passageSmallTimeConstant_pos hθ
  have hxs : ((s : ℝ) ^ κ) = ((s ^ κ : ℝ≥0) : ℝ) := (NNReal.coe_rpow s κ).symm
  rw [hxs]
  refine (measure_runningInfLoc_lt_le_passageTime_le hθ (s ^ κ) s).trans
    ((measure_passageTime_le_le_optimized hθ (s ^ κ) hs).trans (ENNReal.ofReal_le_ofReal ?_))
  have hpow : (((s ^ κ : ℝ≥0) : ℝ)) ^ (θ / (θ - 1)) * (s : ℝ) ^ (-1 / (θ - 1)) =
      ((s : ℝ) ^ β)⁻¹ := by
    rw [NNReal.coe_rpow, ← Real.rpow_mul hs.le, ← Real.rpow_add hs, ← Real.rpow_neg hs.le,
      hβ_def]
    congr 1
    ring
  have hsβ : (s : ℝ) ^ β = ((2⁻¹ : ℝ) ^ β) ^ k := by
    have h2 : (0 : ℝ) ≤ 2⁻¹ := by norm_num
    rw [hs_def, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat, ← Real.rpow_natCast_mul h2,
      ← Real.rpow_mul_natCast h2, mul_comm]
  rw [mul_assoc, hpow, ← hsβ]
  exact exp_neg_mul_inv_le hC (Real.rpow_pos_of_pos hs _)

/-- Almost surely, for every sufficiently large dyadic index, the running infimum at time
`(2⁻¹ : ℝ≥0) ^ k` is at least minus its real coercion raised to `κ`. The proof first uses the
strict-to-weak comparison and then Borel--Cantelli; summability follows from
`1 / (θ - 1) - θ * κ / (θ - 1) > 0`. Positivity of `κ` is used by the all-small-times
interpolation interface. -/
theorem ae_eventually_dyadic_runningInfLoc_ge_neg_rpow {θ κ : ℝ}
    (hθ : 1 < θ ∧ θ ≤ 2) (hκ : 0 < κ ∧ κ < 1 / θ) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), ∀ᶠ k : ℕ in atTop,
      -((((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ) ^ κ) ≤
        runningInfLoc f ((2⁻¹ : ℝ≥0) ^ k) := by
  have hθ0 : 0 < θ := by linarith [hθ.1]
  have hθ1 : 0 < θ - 1 := by linarith [hθ.1]
  have hC := passageSmallTimeConstant_pos hθ
  have hθκ : κ * θ < 1 := (lt_div_iff₀ hθ0).mp hκ.2
  have hβ : 0 < 1 / (θ - 1) - θ * κ / (θ - 1) := by
    rw [← sub_div]
    exact div_pos (by linarith) hθ1
  have hr0 : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ (1 / (θ - 1) - θ * κ / (θ - 1)) :=
    Real.rpow_nonneg (by norm_num) _
  have hr1 : (2⁻¹ : ℝ) ^ (1 / (θ - 1) - θ * κ / (θ - 1)) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) hβ
  have hsumm := (summable_geometric_of_lt_one hr0 hr1).div_const (passageSmallTimeConstant θ)
  have hsum : (∑' k : ℕ, (stableLocalLaw θ : Measure DLoc)
      {f | runningInfLoc f ((2⁻¹ : ℝ≥0) ^ k) <
        -((((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ) ^ κ)}) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_
      (ENNReal.tsum_le_tsum fun k => measure_dyadic_crossing_le (κ := κ) hθ k)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => div_nonneg (pow_nonneg hr0 k) hC.le) hsumm]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with f hf
  filter_upwards [hf] with k hk
  exact not_lt.mp hk

/-- Almost-sure small-time upper envelope for the negative running infimum. The multiplicative
constant is deterministically `2 ^ κ`; only the positive threshold depends on the path. -/
theorem ae_smallTime_neg_runningInfLoc_le_rpow {θ κ : ℝ}
    (hθ : 1 < θ ∧ θ ≤ 2) (hκ : 0 < κ ∧ κ < 1 / θ) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), ∃ ε : ℝ≥0, 0 < ε ∧
      ∀ t : ℝ≥0, 0 < t → t ≤ ε →
        -runningInfLoc f t ≤ (2 : ℝ) ^ κ * (t : ℝ) ^ κ := by
  filter_upwards [ae_eventually_dyadic_runningInfLoc_ge_neg_rpow hθ hκ] with f hf
  obtain ⟨K, hK⟩ := eventually_atTop.mp hf
  refine ⟨(2⁻¹ : ℝ≥0) ^ K, pow_pos (by norm_num) K, fun t ht htε => ?_⟩
  have hex : ∃ n : ℕ, (2⁻¹ : ℝ≥0) ^ n < t := NNReal.exists_pow_lt_of_lt_one ht (by norm_num)
  classical
  obtain ⟨n, hn, hmin⟩ : ∃ n : ℕ, (2⁻¹ : ℝ≥0) ^ n < t ∧ ∀ m < n, ¬ (2⁻¹ : ℝ≥0) ^ m < t :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hn
    exact absurd (hn.trans_le htε) (not_lt.mpr (pow_le_one₀ (by norm_num) (by norm_num)))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hkt : t ≤ (2⁻¹ : ℝ≥0) ^ k := not_lt.mp (hmin k (Nat.lt_succ_self k))
  have hKk : K ≤ k := by
    by_contra h
    have hle : (2⁻¹ : ℝ≥0) ^ K ≤ (2⁻¹ : ℝ≥0) ^ (k + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    exact absurd (hn.trans_le htε) (not_lt.mpr hle)
  have h1 := hK k hKk
  have h2 : runningInfLoc f ((2⁻¹ : ℝ≥0) ^ k) ≤ runningInfLoc f t := runningInfLoc_antitone f hkt
  have h3 : (((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ) ^ κ =
      (2 : ℝ) ^ κ * (((2⁻¹ : ℝ≥0) ^ (k + 1) : ℝ≥0) : ℝ) ^ κ := by
    rw [show (((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ) = 2 * (((2⁻¹ : ℝ≥0) ^ (k + 1) : ℝ≥0) : ℝ) by
      push_cast; ring, Real.mul_rpow (by norm_num) (by positivity)]
  have h4 : (((2⁻¹ : ℝ≥0) ^ (k + 1) : ℝ≥0) : ℝ) ^ κ ≤ (t : ℝ) ^ κ :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn.le) hκ.1.le
  have h5 := mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) κ)
  linarith

/-! ## Numerical normalizations -/

/-- Gaussian normalization: the optimized passage constant at index two is `1 / 4`. -/
theorem passageSmallTimeConstant_two : passageSmallTimeConstant 2 = 1 / 4 := by
  rw [passageSmallTimeConstant, show (-2 : ℝ) / (2 - 1) = -(2 : ℝ) by norm_num,
    Real.rpow_neg (by norm_num), Real.rpow_two]
  norm_num

/-- Non-Gaussian normalization: the optimized passage constant at index `3 / 2` is `4 / 27`. -/
theorem passageSmallTimeConstant_three_halves : passageSmallTimeConstant (3 / 2) = 4 / 27 := by
  rw [passageSmallTimeConstant, show -(3 / 2 : ℝ) / (3 / 2 - 1) = -(3 : ℝ) by norm_num,
    Real.rpow_neg (by norm_num), Real.rpow_ofNat]
  norm_num

end BGW.StableTrees
