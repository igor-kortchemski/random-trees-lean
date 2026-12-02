/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.StablePassageSubordinator
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import BGW.StableTrees.SmallTimeLowerEnvelopeAux
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Small-time stable lower envelope

The one-block Chernoff route gives an almost-sure lower envelope for the negative running infimum
of the normalized spectrally positive stable Lévy process. The interpolation constant is
`2 ^ (-κ)`. The source is [CurienKortchemski2014], without using Bertoin's sharp constants.
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal
open BGW.Skorokhod

namespace BGW.StableTrees

/-- One-sided Chernoff lower bound for the downward passage law. It follows by integrating
`exp (-q * T) ≤ 1_{T ≤ t} + exp (-q * t)` and using the normalized passage Laplace transform.
No sign hypothesis on the real time `t` is needed; `0 ≤ q` is assumed. At `x = 0`, the
passage law is Dirac at zero. For `t < 0`, both sides vanish. At `q = 0`, the left side is
`ENNReal.ofReal (1 - 1) = 0`. -/
theorem chernoff_le_passageLaw_Iic {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    (x : ℝ≥0) {t q : ℝ} (hq : 0 ≤ q) :
    ENNReal.ofReal (Real.exp (-(x : ℝ) * q ^ (1 / θ)) - Real.exp (-q * t)) ≤
      passageLaw θ x (Set.Iic t) := by
  have hTm : Measurable fun f : DLoc => ((passageTime x f : ℝ≥0) : ℝ) :=
    (measurable_passageTime x).coe_nnreal_real
  have hgm : Measurable fun f : DLoc =>
      Real.exp (-q * ((passageTime x f : ℝ≥0) : ℝ)) :=
    Real.measurable_exp.comp (measurable_const.mul hTm)
  have hgint : Integrable (fun f : DLoc =>
      Real.exp (-q * ((passageTime x f : ℝ≥0) : ℝ)))
      (stableLocalLaw θ : Measure DLoc) := by
    refine Integrable.of_bound hgm.aestronglyMeasurable 1 (Eventually.of_forall fun f => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) (by positivity))
  have hint : ∫ f, Real.exp (-q * ((passageTime x f : ℝ≥0) : ℝ))
      ∂(stableLocalLaw θ : Measure DLoc) = Real.exp (-(x : ℝ) * q ^ (1 / θ)) := by
    have h := integral_exp_neg_passageLaw hθ x hq
    rw [passageLaw, integral_map hTm.aemeasurable
      (by fun_prop : Measurable fun s : ℝ => Real.exp (-q * s)).aestronglyMeasurable] at h
    exact h
  have hbound : ENNReal.ofReal (Real.exp (-(x : ℝ) * q ^ (1 / θ))) ≤
      (stableLocalLaw θ : Measure DLoc) {f | ((passageTime x f : ℝ≥0) : ℝ) ≤ t} +
        ENNReal.ofReal (Real.exp (-q * t)) := by
    rw [← hint, ofReal_integral_eq_lintegral_ofReal hgint
      (Eventually.of_forall fun f => (Real.exp_pos _).le)]
    calc
      (∫⁻ f, ENNReal.ofReal (Real.exp (-q * ((passageTime x f : ℝ≥0) : ℝ)))
          ∂(stableLocalLaw θ : Measure DLoc)) ≤
          ∫⁻ f, ((if ((passageTime x f : ℝ≥0) : ℝ) ≤ t then (1 : ℝ≥0∞) else 0) +
            ENNReal.ofReal (Real.exp (-q * t)))
            ∂(stableLocalLaw θ : Measure DLoc) := by
        apply lintegral_mono
        intro f
        change ENNReal.ofReal (Real.exp (-q * ((passageTime x f : ℝ≥0) : ℝ))) ≤
          (if ((passageTime x f : ℝ≥0) : ℝ) ≤ t then (1 : ℝ≥0∞) else 0) +
            ENNReal.ofReal (Real.exp (-q * t))
        by_cases hf : ((passageTime x f : ℝ≥0) : ℝ) ≤ t
        · simp only [hf, ↓reduceIte]
          have he : Real.exp (-q * ((passageTime x f : ℝ≥0) : ℝ)) ≤ 1 :=
            Real.exp_le_one_iff.mpr
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) (by positivity))
          exact (ENNReal.ofReal_le_ofReal he).trans (by simp)
        · simp only [hf, ↓reduceIte, zero_add]
          apply ENNReal.ofReal_le_ofReal
          apply Real.exp_le_exp.mpr
          have hf' : t < ((passageTime x f : ℝ≥0) : ℝ) := lt_of_not_ge hf
          nlinarith
      _ = (stableLocalLaw θ : Measure DLoc) {f | ((passageTime x f : ℝ≥0) : ℝ) ≤ t} +
          ENNReal.ofReal (Real.exp (-q * t)) := by
        rw [lintegral_add_right _ (measurable_const.ennreal_ofReal)]
        have hms : MeasurableSet {f : DLoc | ((passageTime x f : ℝ≥0) : ℝ) ≤ t} :=
          hTm measurableSet_Iic
        rw [show (fun f : DLoc =>
            if ((passageTime x f : ℝ≥0) : ℝ) ≤ t then (1 : ℝ≥0∞) else 0) =
          {f : DLoc | ((passageTime x f : ℝ≥0) : ℝ) ≤ t}.indicator 1 by
            funext f
            by_cases hf : ((passageTime x f : ℝ≥0) : ℝ) ≤ t <;>
              simp [Set.indicator, hf]]
        have hi := lintegral_indicator_one
          (μ := (stableLocalLaw θ : Measure DLoc)) hms
        rw [hi]
        simp
  rw [ENNReal.ofReal_sub _ (Real.exp_pos _).le, tsub_le_iff_right]
  have hmap : passageLaw θ x (Set.Iic t) =
      (stableLocalLaw θ : Measure DLoc) {f | ((passageTime x f : ℝ≥0) : ℝ) ≤ t} := by
    rw [passageLaw, Measure.map_apply hTm measurableSet_Iic]
    congr 1
  rw [hmap]
  exact hbound

/-- Convert a lower bound on a truncated exponential difference into an upper bound on the
complementary probability. -/
private lemma one_sub_le_ofReal_one_sub_of_ofReal_sub_le {a b : ℝ} {m : ℝ≥0∞}
    (h : ENNReal.ofReal (a - b) ≤ m) :
    1 - m ≤ ENNReal.ofReal (1 - a + b) := by
  by_cases hab : 0 ≤ a - b
  · rw [show 1 - a + b = 1 - (a - b) by ring, ENNReal.ofReal_sub _ hab,
      ENNReal.ofReal_one]
    exact tsub_le_tsub_left h 1
  · have hab' : 1 ≤ 1 - a + b := by linarith
    exact (tsub_le_self).trans (ENNReal.one_le_ofReal.mpr hab')

/-- The real sequence arising from the one-block Chernoff estimate is summable. -/
private lemma summable_lowerEnvelope_chernoff {θ κ : ℝ} (hθ : 1 ≤ θ)
    (hκ : 1 / θ < κ) :
    Summable (fun k : ℕ =>
      ((((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ) ^ (κ - 1 / θ)) *
          ((k : ℝ) + 1) ^ (1 / θ) + Real.exp (-((k : ℝ) + 1))) := by
  have hθ0 : 0 < θ := zero_lt_one.trans_le hθ
  have hβ : 0 < κ - 1 / θ := sub_pos.mpr hκ
  let r : ℝ := (2⁻¹ : ℝ) ^ (κ - 1 / θ)
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hβ
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have hpolyNat : Summable (fun k : ℕ => (k : ℝ) * r ^ k) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have hpoly : Summable (fun k : ℕ => ((k : ℝ) + 1) * r ^ k) := by
    simpa [add_mul] using hpolyNat.add (summable_geometric_of_lt_one hr0 hr1)
  have hpow (k : ℕ) :
      ((((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ) ^ (κ - 1 / θ)) = r ^ k := by
    rw [NNReal.coe_pow]
    push_cast
    change (((2 : ℝ)⁻¹ ^ k) ^ (κ - 1 / θ)) = (((2 : ℝ)⁻¹) ^ (κ - 1 / θ)) ^ k
    calc
      (((2 : ℝ)⁻¹ ^ k) ^ (κ - 1 / θ)) =
          (((2 : ℝ)⁻¹ ^ (k : ℝ)) ^ (κ - 1 / θ)) := by rw [Real.rpow_natCast]
      _ = (2 : ℝ)⁻¹ ^ ((k : ℝ) * (κ - 1 / θ)) :=
        (Real.rpow_mul (by norm_num) _ _).symm
      _ = (2 : ℝ)⁻¹ ^ ((κ - 1 / θ) * (k : ℝ)) := by rw [mul_comm]
      _ = (((2 : ℝ)⁻¹) ^ (κ - 1 / θ)) ^ (k : ℝ) := Real.rpow_mul (by norm_num) _ _
      _ = (((2 : ℝ)⁻¹) ^ (κ - 1 / θ)) ^ k := by rw [Real.rpow_natCast]
  have hθle : 1 / θ ≤ 1 := (div_le_one hθ0).mpr hθ
  have hfirst : Summable (fun k : ℕ =>
      ((((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ) ^ (κ - 1 / θ)) *
        ((k : ℝ) + 1) ^ (1 / θ)) := by
    apply Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hpoly
    rw [hpow k]
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
    have hle : ((k : ℝ) + 1) ^ (1 / θ) ≤ (k : ℝ) + 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le hk1 hθle
    calc
      r ^ k * ((k : ℝ) + 1) ^ (1 / θ) ≤ r ^ k * ((k : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hle (pow_nonneg hr0 k)
      _ = ((k : ℝ) + 1) * r ^ k := mul_comm _ _
  have hexp : Summable (fun k : ℕ => Real.exp (-((k : ℝ) + 1))) := by
    simpa using Real.summable_exp_nat_mul_of_ge (c := -1) (f := fun k : ℕ => (k : ℝ) + 1)
      (by norm_num) (fun k => le_add_of_nonneg_right (show (0 : ℝ) ≤ 1 by norm_num))
  exact hfirst.add hexp

/-- Almost surely, for every sufficiently large dyadic index, the negative running infimum at
time `t_k = (2⁻¹ : ℝ≥0) ^ k` is at least `(t_k : ℝ) ^ κ`. A single passage block at level
`x = t_k ^ κ` bounds the measure of `{f | -x < runningInfLoc f t_k}` by
`1 - passageLaw θ x (Iic t_k)`. The Chernoff estimate with `q = (k + 1) / t_k` makes this
bound summable because `1 / θ < κ`, so the result follows by Borel--Cantelli. -/
theorem ae_eventually_dyadic_rpow_le_neg_runningInfLoc {θ κ : ℝ}
    (hθ : 1 < θ ∧ θ ≤ 2) (hκ : 1 / θ < κ) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), ∀ᶠ k : ℕ in atTop,
      ((((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ) ^ κ) ≤
        -runningInfLoc f ((2⁻¹ : ℝ≥0) ^ k) := by
  have hmeasure (k : ℕ) :
      (stableLocalLaw θ : Measure DLoc)
          {f | -((((2⁻¹ : ℝ≥0) ^ k) ^ κ : ℝ≥0) : ℝ) <
            runningInfLoc f ((2⁻¹ : ℝ≥0) ^ k)} ≤
        ENNReal.ofReal
          (((((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ) ^ (κ - 1 / θ)) *
            ((k : ℝ) + 1) ^ (1 / θ) + Real.exp (-((k : ℝ) + 1))) := by
    let s : ℝ≥0 := (2⁻¹ : ℝ≥0) ^ k
    let q : ℝ := ((k : ℝ) + 1) / (s : ℝ)
    have hs : 0 < (s : ℝ) := by dsimp [s]; positivity
    have hq : 0 ≤ q := by dsimp [q]; positivity
    have hqs : q * (s : ℝ) = (k : ℝ) + 1 := by dsimp [q]; field_simp
    have hqp : q ^ (1 / θ) = ((k : ℝ) + 1) ^ (1 / θ) / (s : ℝ) ^ (1 / θ) := by
      dsimp [q]
      exact Real.div_rpow (by positivity) hs.le _
    have hprod : ((s ^ κ : ℝ≥0) : ℝ) * q ^ (1 / θ) =
        (s : ℝ) ^ (κ - 1 / θ) * ((k : ℝ) + 1) ^ (1 / θ) := by
      rw [NNReal.coe_rpow, hqp, Real.rpow_sub hs]
      ring
    refine (measure_lowerEnvelope_failure_le hθ (s ^ κ) s).trans ?_
    refine (one_sub_le_ofReal_one_sub_of_ofReal_sub_le
      (chernoff_le_passageLaw_Iic hθ (s ^ κ) hq)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hexp : Real.exp (-q * (s : ℝ)) = Real.exp (-((k : ℝ) + 1)) := by
      rw [show -q * (s : ℝ) = -(q * (s : ℝ)) by ring, hqs]
    rw [hexp]
    have hu : 1 - Real.exp (-((s ^ κ : ℝ≥0) : ℝ) * q ^ (1 / θ)) ≤
        ((s ^ κ : ℝ≥0) : ℝ) * q ^ (1 / θ) := by
      have h := Real.add_one_le_exp (-(((s ^ κ : ℝ≥0) : ℝ) * q ^ (1 / θ)))
      rw [show -((s ^ κ : ℝ≥0) : ℝ) * q ^ (1 / θ) =
        -(((s ^ κ : ℝ≥0) : ℝ) * q ^ (1 / θ)) by ring]
      linarith
    rw [hprod] at hu
    change 1 - Real.exp (-((s ^ κ : ℝ≥0) : ℝ) * q ^ (1 / θ)) +
      Real.exp (-((k : ℝ) + 1)) ≤ (s : ℝ) ^ (κ - 1 / θ) *
        ((k : ℝ) + 1) ^ (1 / θ) + Real.exp (-((k : ℝ) + 1))
    linarith
  have hsumm := summable_lowerEnvelope_chernoff hθ.1.le hκ
  have hsum : (∑' k : ℕ, (stableLocalLaw θ : Measure DLoc)
      {f | -((((2⁻¹ : ℝ≥0) ^ k) ^ κ : ℝ≥0) : ℝ) <
        runningInfLoc f ((2⁻¹ : ℝ≥0) ^ k)}) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hmeasure)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsumm]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with f hf
  filter_upwards [hf] with k hk
  rw [NNReal.coe_rpow] at hk
  change ¬-((((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ) ^ κ) <
    runningInfLoc f ((2⁻¹ : ℝ≥0) ^ k) at hk
  linarith

/-- Almost-sure small-time lower envelope for the negative running infimum. Dyadic interpolation
gives the deterministic multiplicative constant `2 ^ (-κ)`; only the positive threshold depends
on the path. The bound holds at every positive `t : ℝ≥0` up to and including that threshold. -/
theorem ae_smallTime_rpow_le_neg_runningInfLoc {θ κ : ℝ}
    (hθ : 1 < θ ∧ θ ≤ 2) (hκ : 1 / θ < κ) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), ∃ ε : ℝ≥0, 0 < ε ∧
      ∀ t : ℝ≥0, 0 < t → t ≤ ε →
        (2 : ℝ) ^ (-κ) * (t : ℝ) ^ κ ≤ -runningInfLoc f t := by
  have hθ0 : 0 < θ := by linarith [hθ.1]
  have hinv : 0 ≤ 1 / θ := div_nonneg zero_le_one hθ0.le
  have hκ0 : 0 ≤ κ := hinv.trans hκ.le
  filter_upwards [ae_eventually_dyadic_rpow_le_neg_runningInfLoc hθ hκ] with f hf
  obtain ⟨K, hK⟩ := eventually_atTop.mp hf
  refine ⟨(2⁻¹ : ℝ≥0) ^ K, pow_pos (by norm_num) K, fun t ht htε => ?_⟩
  have hex : ∃ n : ℕ, (2⁻¹ : ℝ≥0) ^ n < t :=
    NNReal.exists_pow_lt_of_lt_one ht (by norm_num)
  classical
  obtain ⟨n, hn, hmin⟩ : ∃ n : ℕ, (2⁻¹ : ℝ≥0) ^ n < t ∧
      ∀ m < n, ¬(2⁻¹ : ℝ≥0) ^ m < t :=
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
  have h1 := hK (k + 1) (hKk.trans (Nat.le_succ k))
  have hInf := runningInfLoc_antitone f hn.le
  have h3 : (((2⁻¹ : ℝ≥0) ^ (k + 1) : ℝ≥0) : ℝ) ^ κ =
      (2 : ℝ) ^ (-κ) * (((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ) ^ κ := by
    rw [show (((2⁻¹ : ℝ≥0) ^ (k + 1) : ℝ≥0) : ℝ) =
      (2 : ℝ)⁻¹ * (((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ) by push_cast; ring,
      Real.mul_rpow (by norm_num) (by positivity), Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  have h4 : (t : ℝ) ^ κ ≤ (((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ) ^ κ :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hkt) hκ0
  have h5 := mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-κ))
  rw [h3] at h1
  linarith

/-- Source-shaped lower envelope for the barrier argument of [CurienKortchemski2014]. For
`0 < η < 1`, the exponent `κ = (1 - η / 2) / (θ * (1 - η))` satisfies
`1 / θ < κ`. Applying the
all-small-times envelope at time `δ ^ (1 - η)` gives the amplitude exponent `(1 - η / 2) / θ`.
Given an envelope threshold `ε₀`, take `ε = ε₀ ^ (1 / (1 - η))` so that `δ ≤ ε` implies
`δ ^ (1 - η) ≤ ε₀`. -/
theorem ae_smallTime_barrier_rpow_le_neg_runningInfLoc {θ η : ℝ}
    (hθ : 1 < θ ∧ θ ≤ 2) (hη : 0 < η ∧ η < 1) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), ∃ ε : ℝ≥0, 0 < ε ∧
      ∀ δ : ℝ≥0, 0 < δ → δ ≤ ε →
        (2 : ℝ) ^ (-((1 - η / 2) / (θ * (1 - η)))) *
            (δ : ℝ) ^ ((1 - η / 2) / θ) ≤
          -runningInfLoc f (δ ^ (1 - η)) := by
  have hθ0 : 0 < θ := by linarith [hθ.1]
  have hη1 : 0 < 1 - η := by linarith [hη.2]
  let κ : ℝ := (1 - η / 2) / (θ * (1 - η))
  have hκ : 1 / θ < κ := by
    have heq : κ - 1 / θ = (η / 2) / (θ * (1 - η)) := by
      dsimp [κ]
      field_simp
      ring
    have hpos : 0 < κ - 1 / θ := by
      rw [heq]
      exact div_pos (div_pos hη.1 (by norm_num)) (mul_pos hθ0 hη1)
    linarith
  filter_upwards [ae_smallTime_rpow_le_neg_runningInfLoc hθ hκ] with f hf
  obtain ⟨ε₀, hε₀, hbound⟩ := hf
  refine ⟨ε₀ ^ (1 / (1 - η)), NNReal.rpow_pos hε₀, fun δ hδ hδε => ?_⟩
  have htime : 0 < δ ^ (1 - η) := NNReal.rpow_pos hδ
  have htimeε : δ ^ (1 - η) ≤ ε₀ := by
    have h := NNReal.rpow_le_rpow hδε hη1.le
    have he : (1 / (1 - η)) * (1 - η) = 1 := by field_simp
    rw [← NNReal.rpow_mul, he, NNReal.rpow_one] at h
    exact h
  have h := hbound (δ ^ (1 - η)) htime htimeε
  have hexp : (1 - η) * κ = (1 - η / 2) / θ := by
    dsimp [κ]
    field_simp
  have hpow : (((δ ^ (1 - η) : ℝ≥0) : ℝ) ^ κ) =
      (δ : ℝ) ^ ((1 - η / 2) / θ) := by
    rw [NNReal.coe_rpow]
    calc
      ((δ : ℝ) ^ (1 - η)) ^ κ = (δ : ℝ) ^ ((1 - η) * κ) :=
        (Real.rpow_mul δ.2 _ _).symm
      _ = (δ : ℝ) ^ ((1 - η / 2) / θ) := by rw [hexp]
  rw [hpow] at h
  exact h

end BGW.StableTrees
