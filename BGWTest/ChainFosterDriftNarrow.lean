/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.TimeChange.ChainFosterDrift
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Narrow consumer for [BertoinKortchemski2016] Foster drift

Executable checks of the whole-line normalization, deterministic descent, equivalent scales and
the modified chain.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace BGW.Probability.TimeChange

open scoped BGW.Probability.TimeChange

open BGW.Skorokhod BGW.Probability BGW.Analysis.RegularVariation

example (data : LogJumpGeneratorData) {β₀ : ℝ} (hβ₀ : 0 < β₀)
    (hP : data.P 2 = Measure.dirac 1) :
    compoundWholeLineDrift data 2 β₀ = data.a 2 * ((2 : ℝ) ^ (-β₀) - 1) ∧
      (compoundWholeLineDrift data 2 β₀ < 0 ↔ 0 < data.a 2) := by
  have hexp : Real.exp (β₀ * (Real.log (1 : ℝ) - Real.log (2 : ℝ))) =
      (2 : ℝ) ^ (-β₀) := by
    rw [Real.log_one, zero_sub, mul_neg,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  have heq : compoundWholeLineDrift data 2 β₀ = data.a 2 * ((2 : ℝ) ^ (-β₀) - 1) := by
    rw [compoundWholeLineDrift, logRatioJumpLaw, ite_eq_right (by norm_num : (2 : ℕ) ≠ 0), hP,
      Measure.map_dirac, integral_dirac]
    norm_num only [Nat.cast_one, Nat.cast_ofNat]
    rw [hexp]
  refine ⟨heq, ?_⟩
  have hd : (2 : ℝ) ^ (-β₀) - 1 < 0 :=
    sub_neg.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hβ₀))
  rw [heq]
  constructor
  · intro h
    by_contra ha
    have hnonneg : 0 ≤ data.a 2 * ((2 : ℝ) ^ (-β₀) - 1) :=
      mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt ha) hd.le
    exact h.not_ge hnonneg
  · intro ha
    exact mul_neg_of_pos_of_neg ha hd

example (data : LogJumpGeneratorData) {β₀ : ℝ} (hP : data.P 2 = Measure.dirac 1) :
    data.a 2 * ∫ y in Set.Ioi (0 : ℝ), (Real.exp (β₀ * y) - 1)
      ∂logRatioJumpLaw data.P 2 = 0 := by
  have hmem : Real.log (1 : ℝ) - Real.log (2 : ℝ) ∉ Ioi (0 : ℝ) := by
    rw [Real.log_one, zero_sub, mem_Ioi, not_lt]
    exact neg_nonpos.mpr (Real.log_nonneg (by norm_num))
  rw [logRatioJumpLaw, ite_eq_right (by norm_num : (2 : ℕ) ≠ 0), hP, Measure.map_dirac]
  norm_num only [Nat.cast_one, Nat.cast_ofNat]
  have hzero : (Measure.dirac (Real.log (1 : ℝ) - Real.log (2 : ℝ))).restrict
      (Ioi (0 : ℝ)) = 0 := by
    apply Measure.restrict_eq_zero.mpr
    rw [Measure.dirac_apply' _ measurableSet_Ioi, indicator_of_notMem hmem]
  rw [hzero]
  simp

private noncomputable def narrowIncrement (n : ℕ) : ℝ :=
  Real.log ((if n ≤ 1 then 1 else n - 1 : ℕ) : ℝ) - Real.log n

private theorem narrow_jumpLaw (data : LogJumpGeneratorData)
    (hP : ∀ n, data.P n = Measure.dirac (if n ≤ 1 then 1 else n - 1))
    {n : ℕ} (hn : 1 ≤ n) :
    logRatioJumpLaw data.P n = Measure.dirac (narrowIncrement n) := by
  rw [logRatioJumpLaw, ite_eq_right (by omega : n ≠ 0), hP, Measure.map_dirac]
  rfl

private theorem narrowIncrement_mem {n : ℕ} (hn : 2 ≤ n) :
    narrowIncrement n ∈ Icc (-1 : ℝ) 1 := by
  have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hne : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hrpos : 0 < ((n : ℝ) - 1) / n := div_pos (by linarith) (by linarith)
  have hrle : ((n : ℝ) - 1) / n ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have hrinv : (((n : ℝ) - 1) / n)⁻¹ ≤ 2 := by
    rw [inv_div, div_le_iff₀ (by linarith : (0 : ℝ) < n - 1)]
    nlinarith
  have hlow := Real.one_sub_inv_le_log_of_pos hrpos
  have hupp := Real.log_le_sub_one_of_pos hrpos
  rw [Real.log_div hne hn0] at hlow hupp
  rw [narrowIncrement, ite_eq_right (by omega : ¬n ≤ 1), hcast]
  constructor <;> linarith

private theorem narrowIncrement_neg {n : ℕ} (hn : 2 ≤ n) : narrowIncrement n < 0 := by
  have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  rw [narrowIncrement, ite_eq_right (by omega : ¬n ≤ 1), hcast, sub_neg, Real.log_lt_log_iff]
  · linarith
  · linarith
  · linarith

private theorem narrowIncrement_tendsto_zero : Tendsto narrowIncrement atTop (𝓝 0) := by
  have hlim := (Real.tendsto_log_comp_add_sub_log (-1)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [narrowIncrement, ite_eq_right (by omega : ¬n ≤ 1), Nat.cast_sub (by omega : 1 ≤ n)]
  norm_num
  congr 1

private theorem narrowFirstMoment_tendsto :
    Tendsto (fun n : ℕ => (n : ℝ) * narrowIncrement n) atTop (𝓝 (-1)) := by
  have hlim := (Real.tendsto_mul_log_one_add_div_atTop (-1)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hne : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  rw [narrowIncrement, ite_eq_right (by omega : ¬n ≤ 1), hcast, ← Real.log_div hne hn0]
  rw [show ((n : ℝ) - 1) / n = 1 + -1 / n by
    field_simp [hn0]
    ring]
  rfl

private theorem narrow_tail_restrict (data : LogJumpGeneratorData)
    (hP : ∀ n, data.P n = Measure.dirac (if n ≤ 1 then 1 else n - 1))
    {n : ℕ} (hn : 2 ≤ n) : (logRatioJumpLaw data.P n).restrict (Ici (1 : ℝ)) = 0 := by
  rw [narrow_jumpLaw data hP (by omega), Measure.restrict_eq_zero]
  have hnmem : narrowIncrement n ∉ Ici (1 : ℝ) := by
    simp only [mem_Ici, not_le]
    exact (narrowIncrement_neg hn).trans zero_lt_one
  simp [hnmem]

example (data : LogJumpGeneratorData)
    (hP : ∀ n, data.P n = Measure.dirac (if n ≤ 1 then 1 else n - 1))
    (hPi : data.Pi = 0) : scaledJumpRatioVagueConvergence data := by
  intro f hf
  let K : Set ℝ≥0∞ := Subtype.val '' tsupport f
  have hK : IsCompact K := hf.image continuous_subtype_val
  have h1 : (1 : ℝ≥0∞) ∉ K := by
    rintro ⟨z, _hz, hz1⟩
    exact z.2 hz1
  have hKnhds : Kᶜ ∈ 𝓝 (1 : ℝ≥0∞) := hK.isClosed.compl_mem_nhds h1
  have hexp : Tendsto (fun n => Real.exp (narrowIncrement n)) atTop (𝓝 1) := by
    change Tendsto (Real.exp ∘ narrowIncrement) atTop (𝓝 1)
    simpa using (Real.continuous_exp.tendsto 0).comp narrowIncrement_tendsto_zero
  have hofReal := (ENNReal.continuous_ofReal.tendsto 1).comp hexp
  have hratio : Tendsto (fun n => vagueRatioExp (narrowIncrement n)) atTop
      (𝓝 (1 : ℝ≥0∞)) := by
    change Tendsto (ENNReal.ofReal ∘ fun n => Real.exp (narrowIncrement n)) atTop
      (𝓝 (1 : ℝ≥0∞))
    simpa using hofReal
  have hzero : Tendsto (fun n => data.a n *
      ∫ y, vagueRatioExtend f (vagueRatioExp y) ∂logRatioJumpLaw data.P n) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hratio.eventually hKnhds, eventually_ge_atTop 2] with n hnK hn
    rw [narrow_jumpLaw data hP (by omega : 1 ≤ n), integral_dirac]
    have hrne : vagueRatioExp (narrowIncrement n) ≠ 1 := by
      simp [vagueRatioExp, ENNReal.ofReal_eq_one, (narrowIncrement_neg hn).ne]
    rw [vagueRatioExtend, dite_eq_right hrne]
    have hfn : f ⟨vagueRatioExp (narrowIncrement n), hrne⟩ = 0 := by
      by_contra hne
      exact hnK ⟨_, subset_tsupport f (Function.mem_support.mpr hne), rfl⟩
    simp [hfn]
  simpa [hPi] using hzero

example (data : LogJumpGeneratorData)
    (hP : ∀ n, data.P n = Measure.dirac (if n ≤ 1 then 1 else n - 1))
    (ha : data.a = fun n : ℕ => (n : ℝ)) (hPi : data.Pi = 0)
    (hb : data.b = -1) (hσ : data.σ = 0) : scaledTruncatedLogJumpMomentsConverge data := by
  have hsecond : Tendsto (fun n : ℕ => (n : ℝ) * narrowIncrement n ^ 2) atTop (𝓝 0) := by
    convert narrowFirstMoment_tendsto.mul narrowIncrement_tendsto_zero using 1
    · ext n
      ring
    · norm_num
  rw [scaledTruncatedLogJumpMomentsConverge, hPi, hb, hσ, ha]
  simp only [Measure.restrict_zero, integral_zero_measure, NNReal.coe_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  constructor
  · apply narrowFirstMoment_tendsto.congr'
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [narrow_jumpLaw data hP (by omega : 1 ≤ n), setIntegral_dirac,
      ite_eq_left (narrowIncrement_mem hn)]
  · apply hsecond.congr'
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [narrow_jumpLaw data hP (by omega : 1 ≤ n), setIntegral_dirac,
      ite_eq_left (narrowIncrement_mem hn)]

example (data : LogJumpGeneratorData)
    (hP : ∀ n, data.P n = Measure.dirac (if n ≤ 1 then 1 else n - 1))
    (ha : data.a = fun n : ℕ => (n : ℝ)) (hPi : data.Pi = 0)
    (hb : data.b = -1) (hσ : data.σ = 0) : HasUpwardTailBoundAndNegativeLaplaceExponentAboveIndex data 2 1 := by
  have htail : UpwardTailBound data 2 := by
    refine ⟨0, ?_, ?_⟩
    · filter_upwards [eventually_ge_atTop 2] with n hn
      unfold IntegrableOn
      rw [narrow_tail_restrict data hP hn]
      simp
    · filter_upwards [eventually_ge_atTop 2] with n hn
      rw [upwardExponentialTail, ha, narrow_tail_restrict data hP hn]
      simp
  refine ⟨by norm_num, by norm_num, htail, ?_, ?_⟩
  · simp [hPi]
  · simp [levyLaplaceExponent, hPi, hb, hσ]

example (data : LogJumpGeneratorData)
    (hP : ∀ n, data.P n = Measure.dirac (if n ≤ 1 then 1 else n - 1))
    (ha : data.a = fun n : ℕ => (n : ℝ)) :
    FosterDrift data.P data.a 2 (3 / 2 : ℝ) := by
  refine ⟨1, zero_lt_one, ?_, ?_⟩
  · intro j hj
    rw [ha, hP j, ite_eq_right (by omega : ¬j ≤ 1)]
    dsimp only
    exact integrable_dirac (by simp)
  · intro j hj
    rw [ha, hP j, ite_eq_right (by omega : ¬j ≤ 1), integral_dirac]
    dsimp only
    have hjR : (3 : ℝ) ≤ j := by exact_mod_cast (show 3 ≤ j by omega)
    have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ j)]
      norm_num
    rw [hcast]
    have hpow (y : ℝ) (hy : 0 < y) : y ^ (3 / 2 : ℝ) = y ^ (1 / 2 : ℝ) * y := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add_one hy.ne']
    rw [hpow ((j : ℝ) - 1) (by linarith), hpow (j : ℝ) (by linarith),
      show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, neg_one_mul]
    have hsqrt : ((j : ℝ) - 1) ^ (1 / 2 : ℝ) ≤ (j : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ (j : ℝ) - 1 by linarith)]

private theorem narrow_nat_regularlyVarying : RegularlyVaryingSeq 1 (fun n : ℕ => (n : ℝ)) := by
  intro c hc
  simpa only [Function.comp_def, Real.rpow_one] using
    (tendsto_nat_floor_mul_div_atTop (R := ℝ) hc.le).comp tendsto_natCast_atTop_atTop

private theorem narrow_regularlyVarying_of_ratio_one {ρ : ℝ} {u v : ℕ → ℝ}
    (hu : RegularlyVaryingSeq ρ u) (hupos : ∀ n, 1 ≤ n → 0 < u n)
    (hvpos : ∀ n, 1 ≤ n → 0 < v n) (huv : Tendsto (fun n => v n / u n) atTop (𝓝 1)) :
    RegularlyVaryingSeq ρ v := by
  intro c hc
  have htop : Tendsto (fun n : ℕ => ⌊c * (n : ℝ)⌋₊) atTop atTop :=
    tendsto_nat_floor_mul_atTop c hc
  have h₁ := huv.comp htop
  have h₂ := hu c hc
  have hlim := (h₁.mul h₂).div huv one_ne_zero
  simp only [one_mul, div_one] at hlim
  apply hlim.congr'
  filter_upwards [htop.eventually_ge_atTop 1, eventually_ge_atTop 1] with n hn hnn
  have hu₁ := (hupos _ hn).ne'
  have hu₂ := (hupos _ hnn).ne'
  have hv₂ := (hvpos _ hnn).ne'
  change (v ⌊c * (n : ℝ)⌋₊ / u ⌊c * (n : ℝ)⌋₊ *
    (u ⌊c * (n : ℝ)⌋₊ / u n)) / (v n / u n) = v ⌊c * (n : ℝ)⌋₊ / v n
  field_simp

private noncomputable def narrowOscillatingScale (n : ℕ) : ℝ :=
  (n : ℝ) + if Even n then 2 else 0

private theorem narrowOscillatingScale_pos (n : ℕ) : 0 < narrowOscillatingScale n := by
  cases n with
  | zero => norm_num [narrowOscillatingScale]
  | succ n =>
      unfold narrowOscillatingScale
      split_ifs <;> positivity

private theorem narrowOscillatingScale_not_mono : ¬Monotone narrowOscillatingScale := by
  intro h
  have hle := h (show 2 ≤ 3 by omega)
  have hodd : ¬Even 3 := by decide
  norm_num [narrowOscillatingScale, hodd] at hle

private theorem narrowOscillatingScale_ratio :
    Tendsto (fun n => narrowOscillatingScale n / n) atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have htwo : Tendsto (fun n : ℕ => 2 * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hinv
  have hzero : Tendsto (fun n : ℕ => (if Even n then (2 : ℝ) else 0) / n) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htwo
    · filter_upwards with n
      split_ifs <;> positivity
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      split_ifs <;> simp [div_eq_mul_inv]
  have hlim : Tendsto (fun n : ℕ => (1 : ℝ) + (if Even n then (2 : ℝ) else 0) / n)
      atTop (𝓝 (1 + 0)) := tendsto_const_nhds.add hzero
  rw [add_zero] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  simp only [narrowOscillatingScale, add_div]
  rw [div_self hn0]

private theorem narrowOscillatingScale_rv : RegularlyVaryingSeq 1 narrowOscillatingScale :=
  narrow_regularlyVarying_of_ratio_one narrow_nat_regularlyVarying
    (fun n hn => by exact_mod_cast (show 0 < n by omega))
    (fun n _hn => narrowOscillatingScale_pos n) narrowOscillatingScale_ratio

example : ∃ a : ℕ → ℝ, RegularlyVaryingSeq 1 a ∧ (∀ n, 0 < a n) ∧
    Tendsto (fun n => a n / n) atTop (𝓝 1) ∧ ¬ Monotone a := by
  exact ⟨narrowOscillatingScale, narrowOscillatingScale_rv, narrowOscillatingScale_pos,
    narrowOscillatingScale_ratio, narrowOscillatingScale_not_mono⟩

example (P : Kernel ℕ ℕ) [IsMarkovKernel P]
    (hP : ∀ n, P n = Measure.dirac (if n ≤ 1 then 1 else n - 1)) :
    ∃ a : ℕ → ℝ, RegularlyVaryingSeq 1 a ∧ (∀ n, 0 < a n) ∧
      ¬ Monotone a ∧ ∀ M : ℕ, ¬ FosterDrift P a M (3 / 2 : ℝ) := by
  refine ⟨narrowOscillatingScale, narrowOscillatingScale_rv, narrowOscillatingScale_pos,
    narrowOscillatingScale_not_mono, ?_⟩
  intro M hfoster
  obtain ⟨c, hc, _hint, hdrift⟩ := hfoster
  let j := 2 * (M + 1) + 1
  have hjM : M < j := by simp [j]; omega
  have hodd : ¬Even j := by
    rw [Nat.even_iff]
    simp [j]
  have heven : Even (j - 1) := by
    rw [Nat.even_iff]
    simp [j]
  have hd := hdrift j hjM
  rw [hP j, ite_eq_right (by omega : ¬j ≤ 1), integral_dirac] at hd
  have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ j)]
    norm_num
  simp only [narrowOscillatingScale, hodd, heven, ite_false, ite_true, hcast] at hd
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hup : (0 : ℝ) < ((j : ℝ) + 1) ^ (3 / 2 : ℝ) - (j : ℝ) ^ (3 / 2 : ℝ) := by
    apply sub_pos.mpr
    exact Real.rpow_lt_rpow (by positivity) (by linarith) (by norm_num)
  have hdown : -c * (j : ℝ) ^ ((3 / 2 : ℝ) - 1) < 0 := by
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hc)
      (Real.rpow_pos_of_pos (by linarith) _)
  have heq : (j : ℝ) - 1 + 2 = (j : ℝ) + 1 := by ring
  rw [heq, add_zero] at hd
  linarith

example (data : LogJumpGeneratorData) [IsMarkovKernel data.P] (M i : ℕ) (hi : M < i) :
    hittingAfter (fun k (ω : ℕ → ℕ) => ω k) (Iic M) 0
      =ᵐ[canonicalChainMeasure data.P i]
        hittingAfter (fun k (ω : ℕ → ℕ) => ω k) (Iic M) 1 :=
  ae_hittingAfter_zero_eq_one_of_lt_start data M i hi

example (data : LogJumpGeneratorData) [IsMarkovKernel data.P]
    (β : ℝ) (M i : ℕ) (hi : M < i) (hP0 : ∀ j, M < j → data.P j {0} = 0) :
    ∀ᵐ ω ∂canonicalChainMeasure data.P i, ∀ k : ℕ,
      0 < stoppedProcess (fun k (ω : ℕ → ℕ) => (ω k : ℝ) ^ β)
        (hittingAfter (fun k ω => ω k) (Iic M) 0) k ω :=
  ae_stoppedPower_pos_of_lt_start data β M i hi hP0

example (data : LogJumpGeneratorData) [IsMarkovKernel data.P]
    (β : ℝ) (M : ℕ) (hM : 1 ≤ M) (hP0 : ∀ j, M ≤ j → data.P j {0} = 0) :
    ∀ᵐ ω ∂canonicalChainMeasure data.P M, ∀ k : ℕ,
      0 < stoppedProcess (fun k (ω : ℕ → ℕ) => (ω k : ℝ) ^ β)
        (hittingAfter (fun k ω => ω k) (Iic M) 1) k ω :=
  ae_strictReturn_stoppedPower_pos data β M hM hP0

example (P Q : Kernel ℕ ℕ) [IsMarkovKernel P] [IsMarkovKernel Q] (K : ℕ) :
    IsMarkovKernel (lowStateModifiedKernel P Q K) := by infer_instance

example (P Q : Kernel ℕ ℕ) {K j : ℕ} (hj : K < j) :
    lowStateModifiedKernel P Q K j = P j := by
  exact lowStateModifiedKernel_apply_of_lt P Q hj

example (P Q : Kernel ℕ ℕ) {K j : ℕ} (hj : j ≤ K) :
    lowStateModifiedKernel P Q K j = Q j := by
  exact lowStateModifiedKernel_apply_of_le P Q hj

example (P Q : Kernel ℕ ℕ) [IsMarkovKernel P] [IsMarkovKernel Q]
    {K i : ℕ} (hi : K < i) :
    (canonicalChainMeasure P i).map
        (extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) K) =
      (canonicalChainMeasure (lowStateModifiedKernel P Q K) i).map
        (extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) K) := by
  exact firstEntrance_law_modified P Q hi

end BGW.Probability.TimeChange
