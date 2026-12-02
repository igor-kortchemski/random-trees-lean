/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.TimeChange.ChainFosterDrift
import BGW.Probability.TimeChange.LogJumpGenerator
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Canonical joint Foster-drift test fixture

The deterministic descent fixture checks the selected marginal, the state-two mean obtained
through the Foster modified-chain transfer, and the canonical restricted convergence at `M = 2`.
This joint test consumer excludes `cor:super`.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace BGWTest.ChainFosterDriftCanonicalNarrow

open BGW.Skorokhod BGW.Probability BGW.Analysis.RegularVariation
open BGW.Probability.TimeChange
open scoped BGW.Probability.TimeChange

private noncomputable def descentStep (n : ℕ) : ℕ := if n ≤ 1 then 1 else n - 1

private noncomputable def descentIncrement (n : ℕ) : ℝ :=
  Real.log ((if n ≤ 1 then 1 else n - 1 : ℕ) : ℝ) - Real.log n

private noncomputable def rawScale (n : ℕ) : ℝ :=
  if Even n then (n : ℝ) else max 1 ((n : ℝ) - 2)

private theorem jumpLaw_descent (data : LogJumpGeneratorData)
    (hP : ∀ n, data.P n = Measure.dirac (descentStep n)) {n : ℕ} (hn : 1 ≤ n) :
    logRatioJumpLaw data.P n = Measure.dirac (descentIncrement n) := by
  rw [logRatioJumpLaw, ite_eq_right (by omega : n ≠ 0), hP, Measure.map_dirac]
  rfl

private theorem descentIncrement_mem {n : ℕ} (hn : 2 ≤ n) :
    descentIncrement n ∈ Icc (-1 : ℝ) 1 := by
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
  rw [descentIncrement, ite_eq_right (by omega : ¬n ≤ 1), hcast]
  constructor <;> linarith

private theorem descentIncrement_neg {n : ℕ} (hn : 2 ≤ n) : descentIncrement n < 0 := by
  have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  rw [descentIncrement, ite_eq_right (by omega : ¬n ≤ 1), hcast,
    sub_neg, Real.log_lt_log_iff]
  · linarith
  · linarith
  · linarith

private theorem descentIncrement_tendsto_zero :
    Tendsto descentIncrement atTop (𝓝 0) := by
  have hlim := (Real.tendsto_log_comp_add_sub_log (-1)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [descentIncrement, ite_eq_right (by omega : ¬n ≤ 1),
    Nat.cast_sub (by omega : 1 ≤ n)]
  norm_num
  congr 1

private theorem descentFirstMoment_tendsto :
    Tendsto (fun n : ℕ => (n : ℝ) * descentIncrement n) atTop (𝓝 (-1)) := by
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
  rw [descentIncrement, ite_eq_right (by omega : ¬n ≤ 1), hcast,
    ← Real.log_div hne hn0]
  rw [show ((n : ℝ) - 1) / n = 1 + -1 / n by
    field_simp [hn0]
    ring]
  rfl

private theorem descent_tail_restrict (data : LogJumpGeneratorData)
    (hP : ∀ n, data.P n = Measure.dirac (descentStep n)) {n : ℕ} (hn : 2 ≤ n) :
    (logRatioJumpLaw data.P n).restrict (Ici (1 : ℝ)) = 0 := by
  rw [jumpLaw_descent data hP (by omega), Measure.restrict_eq_zero]
  have hnmem : descentIncrement n ∉ Ici (1 : ℝ) := by
    simp only [mem_Ici, not_le]
    exact (descentIncrement_neg hn).trans zero_lt_one
  simp [hnmem]

private theorem descent_A1 (data : LogJumpGeneratorData)
    (hP : ∀ n, data.P n = Measure.dirac (descentStep n))
    (hPi : data.Pi = 0) : scaledJumpRatioVagueConvergence data := by
  intro f hf
  let K : Set ℝ≥0∞ := Subtype.val '' tsupport f
  have hK : IsCompact K := hf.image continuous_subtype_val
  have h1 : (1 : ℝ≥0∞) ∉ K := by
    rintro ⟨z, _hz, hz1⟩
    exact z.2 hz1
  have hKnhds : Kᶜ ∈ 𝓝 (1 : ℝ≥0∞) := hK.isClosed.compl_mem_nhds h1
  have hexp : Tendsto (fun n => Real.exp (descentIncrement n)) atTop (𝓝 1) := by
    change Tendsto (Real.exp ∘ descentIncrement) atTop (𝓝 1)
    simpa using (Real.continuous_exp.tendsto 0).comp descentIncrement_tendsto_zero
  have hofReal := (ENNReal.continuous_ofReal.tendsto 1).comp hexp
  have hratio : Tendsto (fun n => vagueRatioExp (descentIncrement n)) atTop
      (𝓝 (1 : ℝ≥0∞)) := by
    change Tendsto (ENNReal.ofReal ∘ fun n => Real.exp (descentIncrement n)) atTop
      (𝓝 (1 : ℝ≥0∞))
    simpa using hofReal
  have hzero : Tendsto (fun n => data.a n *
      ∫ y, vagueRatioExtend f (vagueRatioExp y) ∂logRatioJumpLaw data.P n) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hratio.eventually hKnhds, eventually_ge_atTop 2] with n hnK hn
    rw [jumpLaw_descent data hP (by omega : 1 ≤ n), integral_dirac]
    have hrne : vagueRatioExp (descentIncrement n) ≠ 1 := by
      simp [vagueRatioExp, ENNReal.ofReal_eq_one, (descentIncrement_neg hn).ne]
    rw [vagueRatioExtend, dite_eq_right hrne]
    have hfn : f ⟨vagueRatioExp (descentIncrement n), hrne⟩ = 0 := by
      by_contra hne
      exact hnK ⟨_, subset_tsupport f (Function.mem_support.mpr hne), rfl⟩
    simp [hfn]
  simpa [hPi] using hzero

private theorem descent_A2_nat (data : LogJumpGeneratorData) {a' : ℕ → ℝ}
    (ha' : a' = fun n : ℕ => (n : ℝ))
    (hP : ∀ n, data.P n = Measure.dirac (descentStep n)) (hPi : data.Pi = 0)
    (hb : data.b = -1) (hσ : data.σ = 0) : scaledTruncatedLogJumpMomentsConverge {data with a := a'} := by
  have hsecond : Tendsto (fun n : ℕ => (n : ℝ) * descentIncrement n ^ 2) atTop (𝓝 0) := by
    convert descentFirstMoment_tendsto.mul descentIncrement_tendsto_zero using 1
    · ext n
      ring
    · norm_num
  rw [scaledTruncatedLogJumpMomentsConverge, hPi, hb, hσ]
  simp only [Measure.restrict_zero, integral_zero_measure, NNReal.coe_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  simp only [ha']
  constructor
  · apply descentFirstMoment_tendsto.congr'
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [jumpLaw_descent data hP (by omega : 1 ≤ n), setIntegral_dirac,
      ite_eq_left (descentIncrement_mem hn)]
  · apply hsecond.congr'
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [jumpLaw_descent data hP (by omega : 1 ≤ n), setIntegral_dirac,
      ite_eq_left (descentIncrement_mem hn)]

private theorem descent_A4 (data : LogJumpGeneratorData) {a : ℕ → ℝ}
    (hP : ∀ n, data.P n = Measure.dirac (descentStep n)) (hPi : data.Pi = 0)
    (hb : data.b = -1) (hσ : data.σ = 0) : HasUpwardTailBoundAndNegativeLaplaceExponentAboveIndex {data with a := a} 2 1 := by
  have htail : UpwardTailBound {data with a := a} 2 := by
    refine ⟨0, ?_, ?_⟩
    · filter_upwards [eventually_ge_atTop 2] with n hn
      unfold IntegrableOn
      rw [descent_tail_restrict data hP hn]
      simp
    · filter_upwards [eventually_ge_atTop 2] with n hn
      rw [upwardExponentialTail, descent_tail_restrict data hP hn]
      simp
  refine ⟨by norm_num, by norm_num, htail, ?_, ?_⟩
  · simp [hPi]
  · simp [levyLaplaceExponent, hPi, hb, hσ]

private theorem descent_foster_nat (data : LogJumpGeneratorData) {a' : ℕ → ℝ}
    (ha' : a' = fun n : ℕ => (n : ℝ))
    (hP : ∀ n, data.P n = Measure.dirac (descentStep n)) :
    FosterDrift data.P a' 2 (3 / 2 : ℝ) := by
  refine ⟨1, zero_lt_one, ?_, ?_⟩
  · intro j hj
    rw [ha', hP j, descentStep, ite_eq_right (by omega : ¬j ≤ 1)]
    dsimp only
    exact integrable_dirac (by simp)
  · intro j hj
    rw [ha', hP j, descentStep, ite_eq_right (by omega : ¬j ≤ 1), integral_dirac]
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

private theorem nat_regularlyVarying : RegularlyVaryingSeq 1 (fun n : ℕ => (n : ℝ)) := by
  intro c hc
  simpa only [Function.comp_def, Real.rpow_one] using
    (tendsto_nat_floor_mul_div_atTop (R := ℝ) hc.le).comp tendsto_natCast_atTop_atTop

private theorem regularlyVarying_of_ratio_one {ρ : ℝ} {u v : ℕ → ℝ}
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

private theorem rawScale_pos {n : ℕ} (hn : 1 ≤ n) : 0 < rawScale n := by
  classical
  unfold rawScale
  split_ifs
  · exact_mod_cast (show 0 < n by omega)
  · positivity

private theorem rawScale_ratio : Tendsto (fun n => rawScale n / n) atTop (𝓝 1) := by
  classical
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have htwo : Tendsto (fun n : ℕ => 2 * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hinv
  have hzero : Tendsto (fun n : ℕ => (if Even n then (0 : ℝ) else 2) / n) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htwo
    · filter_upwards with n
      split_ifs <;> positivity
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      split_ifs <;> simp [div_eq_mul_inv]
  have hlim : Tendsto (fun n : ℕ => (1 : ℝ) - (if Even n then (0 : ℝ) else 2) / n)
      atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub hzero
  rw [sub_zero] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  simp only [rawScale]
  split_ifs with h
  · simp [hn0]
  · have hmax : max 1 ((n : ℝ) - 2) = (n : ℝ) - 2 := by
      apply max_eq_right
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [hmax]
    field_simp

private theorem rawScale_rv : RegularlyVaryingSeq 1 rawScale :=
  regularlyVarying_of_ratio_one nat_regularlyVarying
    (fun n hn => by exact_mod_cast (show 0 < n by omega))
    (fun n hn => rawScale_pos hn) rawScale_ratio

private theorem nat_div_rawScale_ratio : Tendsto (fun n : ℕ => (n : ℝ) / rawScale n) atTop (𝓝 1) := by
  have hinv := rawScale_ratio.inv₀ one_ne_zero
  norm_num at hinv
  apply hinv.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hr0 : rawScale n ≠ 0 := (rawScale_pos hn).ne'
  dsimp only

private theorem raw_equivalent_nat {a a' : ℕ → ℝ}
    (ha : a = rawScale) (ha' : a' = fun n : ℕ => (n : ℝ)) :
    EquivalentMonotoneScale a a' := by
  subst a
  subst a'
  refine ⟨fun j => Nat.cast_nonneg j, ?_, ?_, nat_div_rawScale_ratio⟩
  · intro j hj
    change (0 : ℝ) < (j : ℝ)
    exact_mod_cast (show 0 < j by omega)
  · intro m n hmn
    change (m : ℝ) ≤ (n : ℝ)
    exact_mod_cast hmn

private theorem descent_P0 (data : LogJumpGeneratorData)
    (hP : ∀ n, data.P n = Measure.dirac (descentStep n)) :
    ∀ j, 0 < j → data.P j {0} = 0 := by
  intro j hj
  rw [hP j]
  have hne : descentStep j ≠ 0 := by
    unfold descentStep
    split_ifs <;> omega
  simp [Measure.dirac_apply' _ (measurableSet_singleton 0), hne]

private theorem descent_H42 (data : LogJumpGeneratorData)
    (hP : ∀ n, data.P n = Measure.dirac (descentStep n)) : PowerMomentsAboveCutoff data 1 2 := by
  intro n hn
  rw [hP n]
  exact integrable_dirac (by simp)

private theorem descent_accessible (data : LogJumpGeneratorData) [IsMarkovKernel data.P]
    (hP : ∀ n, data.P n = Measure.dirac (descentStep n)) : LowStateAccessible data.P 1 := by
  have hkernel : data.P = Kernel.deterministic descentStep (measurable_of_countable _) := by
    ext j s hs
    rw [hP j]
    simp [Kernel.deterministic_apply, descentStep]
  intro j hj
  simp only [hkernel, canonicalChainMeasure_deterministic]
  have hiter : ∀ i : ℕ, descentStep^[i + 1] i = 1 := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
        rw [Function.iterate_succ_apply]
        by_cases hi : i = 0
        · subst i
          rfl
        · have hstep : descentStep (i + 1) = i := by
            simp [descentStep, show ¬i + 1 ≤ 1 by omega]
          rw [hstep]
          exact ih
  have hhit : (fun k => descentStep^[k] j) ∈ {x : ℕ → ℕ | ∃ k, x k ∈ Iic (1 : ℕ)} := by
    refine ⟨j + 1, ?_⟩
    change descentStep^[j + 1] j ≤ 1
    rw [hiter j]
  rw [Measure.dirac_real_apply_of_mem hhit]
  norm_num

private theorem canonical_validLevy (data : LogJumpGeneratorData) (hPi : data.Pi = 0) :
    validLevyData data := by
  simp [validLevyData, hPi]

private theorem canonical_valid_nat (data : LogJumpGeneratorData) [IsMarkovKernel data.P]
    {a' : ℕ → ℝ} (ha' : a' = fun n : ℕ => (n : ℝ))
    (hP : ∀ n, data.P n = Measure.dirac (descentStep n)) (hPi : data.Pi = 0) :
    ({data with a := a'}).Valid := by
  refine ⟨inferInstance, descent_P0 data hP, ?_, ?_, canonical_validLevy data hPi⟩
  · intro j
    change 0 ≤ a' j
    rw [ha']
    exact Nat.cast_nonneg j
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [ha']
    change (0 : ℝ) < (n : ℝ)
    exact_mod_cast (show 0 < n by omega)

private theorem canonical_exponent (data : LogJumpGeneratorData) {a' : ℕ → ℝ}
    (hPi : data.Pi = 0) (hb : data.b = -1) (hσ : data.σ = 0) (u : ℝ) :
    logJumpLevyExponent {data with a := a'} u = -Complex.I * u := by
  simp [logJumpLevyExponent, hPi, hb, hσ]

/-- The selected unit-descent marginal at time `s` is `δ₋ₛ`. -/
private theorem canonical_marginal (data : LogJumpGeneratorData) {a' : ℕ → ℝ}
    (hPi : data.Pi = 0) (hb : data.b = -1) (hσ : data.σ = 0)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (ν : ProbabilityMeasure Ω₀) {x₀ : Ω₀ → DLoc}
    (hx₀ : Measurable x₀) (hlimit : ν.map x₀ = levyLocalLaw ({data with a := a'}) 0) :
    ∀ s : ℝ≥0, (ν : Measure Ω₀).map (fun ω => (x₀ ω).1 s) = Measure.dirac (-(s : ℝ)) := by
  intro s
  have heval :
      ((levyLocalLaw {data with a := a'} 0 : ProbabilityMeasure DLoc) :
        Measure DLoc).map (DLoc.eval s) = (ν : Measure Ω₀).map (fun ω => (x₀ ω).1 s) := by
    rw [← hlimit]
    exact Measure.map_map (DLoc.measurable_eval s) hx₀
  rw [← heval]
  apply Measure.ext_of_charFun
  funext u
  rw [charFun_levyLocalLaw {data with a := a'} (canonical_validLevy data hPi),
    canonical_exponent data hPi hb hσ, charFun_dirac, Real.inner_apply]
  congr 1
  push_cast
  ring

/-- The selected unit-descent marginal integrates to `exp (-s)`. -/
private theorem canonical_exp (data : LogJumpGeneratorData) {a' : ℕ → ℝ}
    (hPi : data.Pi = 0) (hb : data.b = -1) (hσ : data.σ = 0)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (ν : ProbabilityMeasure Ω₀) {x₀ : Ω₀ → DLoc}
    (hx₀ : Measurable x₀) (hlimit : ν.map x₀ = levyLocalLaw ({data with a := a'}) 0) :
    ∀ s : ℝ≥0, (∫⁻ ω, ENNReal.ofReal (Real.exp ((x₀ ω).1 s))
      ∂(ν : Measure Ω₀)) = ENNReal.ofReal (Real.exp (-(s : ℝ))) := by
  intro s
  have hm : Measurable (fun x : ℝ => Real.exp x) := Real.measurable_exp
  calc
    (∫⁻ ω, ENNReal.ofReal (Real.exp ((x₀ ω).1 s)) ∂(ν : Measure Ω₀)) =
        ∫⁻ x, ENNReal.ofReal (Real.exp x)
          ∂(ν : Measure Ω₀).map (fun ω => (x₀ ω).1 s) :=
      (lintegral_map hm.ennreal_ofReal ((DLoc.measurable_eval s).comp hx₀)).symm
    _ = ∫⁻ x, ENNReal.ofReal (Real.exp x) ∂Measure.dirac (-(s : ℝ)) := by
      rw [canonical_marginal data hPi hb hσ ν hx₀ hlimit s]
    _ = ENNReal.ofReal (Real.exp (-(s : ℝ))) := by rw [lintegral_dirac]

set_option maxHeartbeats 800000 in
-- The low-state modified-chain transfer exceeds the default heartbeat budget during elaboration.
/-- State two has finite first-entrance mean through the low-state modified-chain transfer. -/
private theorem canonical_mean_two (data : LogJumpGeneratorData) [IsMarkovKernel data.P]
    {a' : ℕ → ℝ} (ha' : a' = fun n : ℕ => (n : ℝ))
    (hP : ∀ n, data.P n = Measure.dirac (descentStep n))
    (ha : data.a = rawScale) (hPi : data.Pi = 0) (hb : data.b = -1) (hσ : data.σ = 0) :
    (∫⁻ x, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 1 x
      ∂canonicalChainMeasure data.P 2) ≠ ⊤ := by
  have hscale : EquivalentMonotoneScale data.a a' := raw_equivalent_nat ha ha'
  have hrv' : RegularlyVaryingSeq 1 a' := by rw [ha']; exact nat_regularlyVarying
  have hrv : RegularlyVaryingSeq 1 data.a := by rw [ha]; exact rawScale_rv
  have hpos : ∀ n, 1 ≤ n → 0 < data.a n := by
    intro n hn
    rw [ha]
    exact rawScale_pos hn
  have hdrift : FosterDrift data.P a' 2 ((3 / 2 : ℝ) / (1 : ℝ)) := by
    simpa using descent_foster_nat data ha' hP
  exact absorptionTime_mean_ne_top_of_fosterDrift_of_lt data (b := 3 / 2) (β₀ := 2) (γ := 1) (K := 1) (M := 2)
    (by norm_num) (by norm_num) (descent_A4 data hP hPi hb hσ) (descent_H42 data hP)
    (descent_accessible data hP) hrv hpos (by norm_num) (by norm_num) (by norm_num)
    (descent_P0 data hP) hscale hrv' hdrift 2 (by norm_num)

/-- The canonical adapter gives restricted convergence at `M = 2`, without a path premise. -/
private theorem canonical_restricted (data : LogJumpGeneratorData) [IsMarkovKernel data.P]
    {a' : ℕ → ℝ} (ha' : a' = fun n : ℕ => (n : ℝ))
    (hP : ∀ n, data.P n = Measure.dirac (descentStep n))
    (hPi : data.Pi = 0) (hb : data.b = -1) (hσ : data.σ = 0)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (C : (n : ℕ) → LampertiCoupling (Ω n) data.P a' n)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (ν : ProbabilityMeasure Ω₀) {x₀ : Ω₀ → DLoc}
    (hx₀ : Measurable x₀) (hlimit : ν.map x₀ = levyLocalLaw ({data with a := a'}) 0) :
    ∀ T : ℝ≥0, Tendsto
      (fun n => (C n).law.map (fun ω => DLoc.restrict T ((C n).logPath 2 ω))) atTop
      (𝓝 (ν.map (fun ω => DLoc.restrict T (x₀ ω)))) := by
  intro T
  have hpos : ∀ j, 1 ≤ j → 0 < ({data with a := a'}).a j := by
    intro j hj
    simp only [ha']
    exact_mod_cast (show 0 < j by omega)
  exact logPath_restrict_tendsto_of_canonical {data with a := a'}
    (canonical_valid_nat data ha' hP hPi) (descent_A1 {data with a := a'} hP hPi)
    (descent_A2_nat data ha' hP hPi hb hσ) hpos C 2 ν hx₀ hlimit T

/-- The assembled canonical consumer: normalized absorption means converge to one. -/
example (data : LogJumpGeneratorData) [IsMarkovKernel data.P]
    {a' : ℕ → ℝ} (ha' : a' = fun n : ℕ => (n : ℝ))
    (hP : ∀ n, data.P n = Measure.dirac (if n ≤ 1 then 1 else n - 1))
    (ha : data.a = fun n : ℕ =>
      if Even n then (n : ℝ) else max 1 ((n : ℝ) - 2))
    (hPi : data.Pi = 0) (hb : data.b = -1) (hσ : data.σ = 0)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (C : (n : ℕ) → LampertiCoupling (Ω n) data.P a' n)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (ν : ProbabilityMeasure Ω₀) {x₀ : Ω₀ → DLoc}
    (hx₀ : Measurable x₀) (hdecay₀ : ∀ ω, Tendsto (x₀ ω).1 atTop atBot)
    (hlimit : ν.map x₀ = levyLocalLaw ({data with a := a'}) 0) :
    Tendsto (fun n => (∫ x,
      (extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 1 x).toReal
        ∂canonicalChainMeasure data.P n) / data.a n) atTop (𝓝 1) := by
  have hscale : EquivalentMonotoneScale data.a a' := raw_equivalent_nat ha ha'
  have hrv' : RegularlyVaryingSeq 1 a' := by rw [ha']; exact nat_regularlyVarying
  have hdrift : FosterDrift data.P a' 2 ((3 / 2 : ℝ) / (1 : ℝ)) := by
    simpa using descent_foster_nat data ha' hP
  have hexp : ∀ s : ℝ≥0, (∫⁻ ω, ENNReal.ofReal (Real.exp (1 * (x₀ ω).1 s))
      ∂(ν : Measure Ω₀)) = ENNReal.ofReal
        (Real.exp ((s : ℝ) * levyLaplaceExponent data 1)) := by
    intro s
    simpa [levyLaplaceExponent, hPi, hb, hσ] using
      canonical_exp data hPi hb hσ ν hx₀ hlimit s
  have hPsi : levyLaplaceExponent data 1 < 0 := by
    simp [levyLaplaceExponent, hPi, hb, hσ]
  have hKmean : ∀ j, 1 < j → j ≤ 2 →
      (∫⁻ x, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 1 x
        ∂canonicalChainMeasure data.P j) ≠ ⊤ := by
    intro j hj hjM
    interval_cases j
    exact canonical_mean_two data ha' hP ha hPi hb hσ
  have hmean := tendsto_absorptionTime_mean_div_of_equivalentScale data C (K := 1) (M := 2) (b := 3 / 2) (γ := 1)
    (by norm_num) (by norm_num) hscale hrv' (by norm_num) (by norm_num)
    (descent_P0 data hP) hdrift ν hx₀ hdecay₀ hexp hPsi
    (canonical_restricted data ha' hP hPi hb hσ C ν hx₀ hlimit) hKmean
  simpa [levyLaplaceExponent, hPi, hb, hσ] using hmean

/-- The modified-chain law transfer used by the state-two finite-mean argument. -/
example (P Q : Kernel ℕ ℕ) [IsMarkovKernel P] [IsMarkovKernel Q] :
    (canonicalChainMeasure P 2).map
        (extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 1) =
      (canonicalChainMeasure (lowStateModifiedKernel P Q 1) 2).map
        (extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 1) := by
  exact firstEntrance_law_modified P Q (by norm_num)

end BGWTest.ChainFosterDriftCanonicalNarrow
