/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.SubcriticalSurvivalCriterion
import Mathlib.Analysis.PSeries
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Narrow checks for the subcritical survival criterion

These private checks cover affine Bernoulli laws, a finite-support non-Bernoulli law, and a
Bertrand-type law with divergent logarithmic moment.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal MeasureTheory BigOperators

namespace BGW.LocallyFinite

/-- A Bernoulli offspring law on `{0,1}` with mass `p` at one and `1-p` at zero. -/
private noncomputable def bernoulliOffspring (p : ℝ≥0) (hp : p ≤ 1) : PMF ℕ :=
  (PMF.ofFintype (fun b : Bool => cond b p (1 - p)) (by simp [hp])).map
    (fun b => cond b 1 0)

/-- The Bernoulli zero offspring atom has mass `1-p`. -/
private theorem bernoulliOffspring_zero (p : ℝ≥0) (hp : p ≤ 1) :
    bernoulliOffspring p hp 0 = 1 - p := by
  simp [bernoulliOffspring, PMF.map_apply, tsum_fintype]

/-- The Bernoulli one offspring atom has mass `p`. -/
private theorem bernoulliOffspring_one (p : ℝ≥0) (hp : p ≤ 1) :
    bernoulliOffspring p hp 1 = p := by
  simp [bernoulliOffspring, PMF.map_apply, tsum_fintype]

/-- Every Bernoulli offspring atom outside `{0,1}` vanishes. -/
private theorem bernoulliOffspring_eq_zero_of_ne_zero_one
    (p : ℝ≥0) (hp : p ≤ 1) {k : ℕ} (hk0 : k ≠ 0) (hk1 : k ≠ 1) :
    bernoulliOffspring p hp k = 0 := by
  simp [bernoulliOffspring, PMF.map_apply, tsum_fintype, hk0, hk1]

/-- The Bernoulli offspring mean is `p`. -/
private theorem offspringMean_bernoulliOffspring (p : ℝ≥0) (hp : p ≤ 1) :
    offspringMean (bernoulliOffspring p hp).toMeasure = (p : ℝ≥0∞) := by
  rw [offspringMean_toMeasure]
  rw [tsum_eq_sum (s := {0, 1}) (fun k hk => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [bernoulliOffspring_eq_zero_of_ne_zero_one p hp hk.1 hk.2])]
  simp [bernoulliOffspring_zero, bernoulliOffspring_one]

/-- The affine Bernoulli PGF has identically zero survival correction. -/
private theorem survivalCorrection_bernoulliOffspring (p : ℝ≥0) (hp : p ≤ 1) (q : ℝ) :
    survivalCorrection (bernoulliOffspring p hp).toMeasure q = 0 := by
  rw [survivalCorrection, offspringSlope, offspringMean_bernoulliOffspring]
  rw [tsum_eq_sum (s := {0, 1}) (fun k hk => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k),
      bernoulliOffspring_eq_zero_of_ne_zero_one p hp hk.1 hk.2]
    simp)]
  simp [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    bernoulliOffspring_zero, bernoulliOffspring_one]

/-- Test: Bernoulli survival is exact, `q n=p^n`, including `p=0` and `p=1`. -/
private theorem bernoulliOffspring_heightTail_toReal (p : ℝ≥0) (hp : p ≤ 1) (n : ℕ) :
    (heightTail (bernoulliOffspring p hp).toMeasure n).toReal = (p : ℝ) ^ n := by
  have hfin : offspringMean (bernoulliOffspring p hp).toMeasure ≠ ∞ := by
    rw [offspringMean_bernoulliOffspring]
    exact ENNReal.coe_ne_top
  induction n with
  | zero => simp [heightTail_zero]
  | succ n ih =>
    rw [survival_toReal_succ_correction _ hfin, ih,
      survivalCorrection_bernoulliOffspring, offspringMean_bernoulliOffspring]
    simp only [ENNReal.coe_toReal, sub_zero]
    ring

/-- For `p>0`, Bernoulli normalized survival is identically one. -/
private theorem bernoulliOffspring_normalizedSurvival_eq_one
    (p : ℝ≥0) (hp : p ≤ 1) (hp0 : 0 < p) (n : ℕ) :
    (heightTail (bernoulliOffspring p hp).toMeasure n).toReal /
      (offspringMean (bernoulliOffspring p hp).toMeasure).toReal ^ n = 1 := by
  rw [bernoulliOffspring_heightTail_toReal, offspringMean_bernoulliOffspring]
  simp only [ENNReal.coe_toReal]
  exact div_self (pow_ne_zero _ (by exact_mod_cast hp0.ne'))

/-- Test: for explicit real `0<p<1`, Bernoulli normalized survival has limit one and the
logarithmic offspring moment is finite. The positive-limit half is obtained through
`survival_div_mean_pow_tendsto_pos_iff`. -/
private theorem bernoulliOffspring_limit_one_and_logMoment
    (p : ℝ≥0) (hp : p ≤ 1) (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun n : ℕ => (heightTail (bernoulliOffspring p hp).toMeasure n).toReal /
        (p : ℝ) ^ n) atTop (𝓝 1) ∧
      Summable (fun k : ℕ => (k : ℝ) * Real.log k *
        ((bernoulliOffspring p hp).toMeasure {k}).toReal) := by
  have hp0' : 0 < offspringMean (bernoulliOffspring p hp).toMeasure := by
    rw [offspringMean_bernoulliOffspring]
    exact_mod_cast hp0
  have hp1' : offspringMean (bernoulliOffspring p hp).toMeasure < 1 := by
    rw [offspringMean_bernoulliOffspring]
    exact_mod_cast hp1
  have hlim : Tendsto (fun n : ℕ =>
      (heightTail (bernoulliOffspring p hp).toMeasure n).toReal / (p : ℝ) ^ n)
      atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr
    intro n
    symm
    simpa only [offspringMean_bernoulliOffspring, ENNReal.coe_toReal] using
      bernoulliOffspring_normalizedSurvival_eq_one p hp hp0 n
  have hs := (survival_div_mean_pow_tendsto_pos_iff _ hp0' hp1').mp
    ⟨1, zero_lt_one, by simpa only [offspringMean_bernoulliOffspring,
      ENNReal.coe_toReal] using hlim⟩
  exact ⟨hlim, by
    simpa only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] using hs⟩

/-- The nondegenerate subcritical law with masses `3/4` at zero and `1/4` at two. -/
private noncomputable def zeroTwoPMF : PMF ℕ :=
  (PMF.ofFintype (fun b : Bool => cond b ((4 : ℝ≥0∞)⁻¹) ((3 : ℝ≥0∞) / 4)) (by
    simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false, ENNReal.div_eq_inv_mul]
    calc
      (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ * 3 = (4 : ℝ≥0∞)⁻¹ * (1 + 3) := by
        rw [mul_add, mul_one]
      _ = 1 := by
        norm_num
        exact ENNReal.inv_mul_cancel (a := (4 : ℝ≥0∞)) (by norm_num) (by norm_num))).map
    (fun b => cond b 2 0)

/-- The `{0,2}` law has zero atom `3/4`. -/
private theorem zeroTwoPMF_zero : zeroTwoPMF 0 = (3 : ℝ≥0∞) / 4 := by
  simp [zeroTwoPMF, PMF.map_apply, tsum_fintype]

/-- The `{0,2}` law has two atom `1/4`. -/
private theorem zeroTwoPMF_two : zeroTwoPMF 2 = (4 : ℝ≥0∞)⁻¹ := by
  simp [zeroTwoPMF, PMF.map_apply, tsum_fintype]

/-- The `{0,2}` law has real offspring mean `1/2`. -/
private theorem offspringMean_zeroTwoPMF :
    (offspringMean zeroTwoPMF.toMeasure).toReal = (1 / 2 : ℝ) := by
  have hz (k : ℕ) (hk0 : k ≠ 0) (hk2 : k ≠ 2) : zeroTwoPMF k = 0 := by
    simp [zeroTwoPMF, PMF.map_apply, tsum_fintype, hk0, hk2]
  rw [offspringMean_pmf_eq_tsum]
  rw [tsum_eq_sum (s := {0, 2}) (fun k hk => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [hz k hk.1 hk.2])]
  simp [zeroTwoPMF_zero, zeroTwoPMF_two]
  norm_num

/-- The `{0,2}` law has explicit extended mean bounds `0<mean<1`. -/
private theorem zeroTwoPMF_mean_mem :
    0 < offspringMean zeroTwoPMF.toMeasure ∧ offspringMean zeroTwoPMF.toMeasure < 1 := by
  have hz (k : ℕ) (hk0 : k ≠ 0) (hk2 : k ≠ 2) : zeroTwoPMF k = 0 := by
    simp [zeroTwoPMF, PMF.map_apply, tsum_fintype, hk0, hk2]
  have he : offspringMean zeroTwoPMF.toMeasure = (1 / 2 : ℝ≥0∞) := by
    rw [offspringMean_toMeasure]
    rw [tsum_eq_sum (s := {0, 2}) (fun k hk => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [hz k hk.1 hk.2])]
    simp [zeroTwoPMF_zero, zeroTwoPMF_two]
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp),
      ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  rw [he]
  constructor <;> norm_num

/-- Test: the non-Bernoulli finite-support `{0,2}` law has finite `k log k` moment. -/
private theorem zeroTwoPMF_logMoment_summable :
    Summable (fun k : ℕ => (k : ℝ) * Real.log k * (zeroTwoPMF.toMeasure {k}).toReal) := by
  apply summable_of_ne_finset_zero (s := {0, 2})
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  have hz : zeroTwoPMF k = 0 := by
    simp [zeroTwoPMF, PMF.map_apply, tsum_fintype, hk.1, hk.2]
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k), hz]
  simp

/-- Test: normalized survival for the `{0,2}` law has a positive finite real limit,
obtained through `survival_div_mean_pow_tendsto_pos_iff`. -/
private theorem zeroTwoPMF_normalizedSurvival_tendsto_pos :
    ∃ c : ℝ, 0 < c ∧ Tendsto
      (fun n : ℕ => (heightTail zeroTwoPMF.toMeasure n).toReal / (1 / 2 : ℝ) ^ n)
      atTop (𝓝 c) := by
  simpa only [offspringMean_zeroTwoPMF] using
    (survival_div_mean_pow_tendsto_pos_iff zeroTwoPMF.toMeasure
      zeroTwoPMF_mean_mem.1 zeroTwoPMF_mean_mem.2).mpr zeroTwoPMF_logMoment_summable

/-- The offspring counts used by the Bertrand-type test law. -/
private def heavyIndex : ℕ → ℕ
  | 0 => 0
  | n + 1 => 3 ^ (n + 1)

/-- Unnormalized masses; the positive indices carry `C/(k log² k)` masses. -/
private noncomputable def heavyWeight (n : ℕ) : ℝ :=
  if n = 0 then 1 else 1 / (4 * 3 ^ n * (n : ℝ) ^ 2)

private theorem heavyIndex_injective : Function.Injective heavyIndex := by
  intro a b hab
  cases a with
  | zero =>
    cases b with
    | zero => rfl
    | succ b =>
      simp only [heavyIndex] at hab
      have hp : 0 < 3 ^ (b + 1) := by positivity
      omega
  | succ a =>
    cases b with
    | zero => simp [heavyIndex] at hab
    | succ b =>
      simp only [heavyIndex] at hab
      have hp : 3 ^ (a + 1) = 3 ^ (b + 1) := hab
      have he : a + 1 = b + 1 := Nat.pow_right_injective (by omega) hp
      omega

private theorem heavyWeight_pos (n : ℕ) : 0 < heavyWeight n := by
  cases n with
  | zero => simp [heavyWeight]
  | succ n =>
    simp only [heavyWeight, Nat.succ_ne_zero, ↓reduceIte]
    positivity

private theorem heavyWeight_summable : Summable heavyWeight := by
  apply (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3)
    (by norm_num : (1 / 3 : ℝ) < 1)).of_nonneg_of_le
  · exact fun n => (heavyWeight_pos n).le
  · intro n
    cases n with
    | zero => simp [heavyWeight]
    | succ n =>
      simp only [heavyWeight, Nat.succ_ne_zero, ↓reduceIte, one_div, inv_pow]
      rw [inv_le_iff_one_le_mul₀ (by positivity), inv_mul_eq_div,
        le_div_iff₀ (by positivity)]
      have hn : (1 : ℝ) ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
      have hp : (0 : ℝ) < 3 ^ (n + 1) := by positivity
      have hfactor : (1 : ℝ) ≤ 4 * (↑(n + 1)) ^ 2 := by
        push_cast at hn ⊢
        nlinarith [sq_nonneg ((n : ℝ) + 1)]
      calc
        (1 : ℝ) * 3 ^ (n + 1) = 3 ^ (n + 1) * 1 := by ring
        _ ≤ 3 ^ (n + 1) * (4 * (↑(n + 1)) ^ 2) :=
          mul_le_mul_of_nonneg_left hfactor hp.le
        _ = 4 * 3 ^ (n + 1) * ↑(n + 1) ^ 2 := by ring

/-- Extended-real version of the unnormalized masses. -/
private noncomputable def heavyWeightENN (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (heavyWeight n)

private theorem heavyWeightENN_tsum_ne_top : ∑' n, heavyWeightENN n ≠ ∞ := by
  simpa only [heavyWeightENN] using heavyWeight_summable.tsum_ofReal_ne_top

private theorem heavyWeightENN_tsum_ne_zero : ∑' n, heavyWeightENN n ≠ 0 := by
  intro hzero
  have h := (ENNReal.tsum_eq_zero.mp hzero) 0
  simp [heavyWeightENN, heavyWeight] at h

/-- The normalized distribution on the indexing set. -/
private noncomputable def heavyBase : PMF ℕ :=
  PMF.normalize heavyWeightENN heavyWeightENN_tsum_ne_zero heavyWeightENN_tsum_ne_top

private theorem heavyBase_toReal (n : ℕ) :
    (heavyBase n).toReal = heavyWeight n * (∑' j, heavyWeightENN j).toReal⁻¹ := by
  rw [heavyBase, PMF.normalize_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
    heavyWeightENN, ENNReal.toReal_ofReal (heavyWeight_pos n).le]

/-- The Bertrand-type offspring law on zero and powers of three. -/
private noncomputable def heavyLaw : PMF ℕ := heavyBase.map heavyIndex

private theorem heavyLaw_apply_index (n : ℕ) : heavyLaw (heavyIndex n) = heavyBase n := by
  rw [heavyLaw, PMF.map_apply]
  have h (j : ℕ) : heavyIndex n = heavyIndex j ↔ n = j := heavyIndex_injective.eq_iff
  simp_rw [h]
  simp

private theorem heavySum_toReal_pos : 0 < (∑' n, heavyWeightENN n).toReal :=
  ENNReal.toReal_pos heavyWeightENN_tsum_ne_zero heavyWeightENN_tsum_ne_top

private theorem heavySum_toReal_one_le : 1 ≤ (∑' n, heavyWeightENN n).toReal := by
  calc
    (1 : ℝ) = (1 : ℝ≥0∞).toReal := by simp
    _ ≤ (∑' n, heavyWeightENN n).toReal := by
      apply ENNReal.toReal_mono heavyWeightENN_tsum_ne_top
      calc
        (1 : ℝ≥0∞) = heavyWeightENN 0 := by simp [heavyWeightENN, heavyWeight]
        _ ≤ ∑' n, heavyWeightENN n := ENNReal.le_tsum 0

/-- An explicit summable majorant for the indexed first-moment terms. -/
private noncomputable def heavyMeanBound (n : ℕ) : ℝ :=
  if n = 0 then 0 else 1 / (4 * (n : ℝ) ^ 2)

private theorem heavyMean_term_le (n : ℕ) :
    (heavyIndex n * heavyBase n : ℝ≥0∞).toReal ≤ heavyMeanBound n := by
  cases n with
  | zero => simp [heavyIndex, heavyMeanBound]
  | succ n =>
    rw [ENNReal.toReal_mul, heavyIndex, heavyBase_toReal, heavyWeight, heavyMeanBound]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one,
      ENNReal.toReal_natCast]
    have hinv : (∑' j, heavyWeightENN j).toReal⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ heavySum_toReal_one_le
    rw [← mul_assoc]
    calc
      _ ≤ ↑(3 ^ (n + 1)) * (1 / (4 * 3 ^ (n + 1) * ((n : ℝ) + 1) ^ 2)) := by
        have hnonneg : 0 ≤ ↑(3 ^ (n + 1)) *
            (1 / (4 * 3 ^ (n + 1) * ((n : ℝ) + 1) ^ 2)) := by positivity
        simpa using mul_le_mul_of_nonneg_left hinv hnonneg
      _ = 1 / (4 * ((n : ℝ) + 1) ^ 2) := by
        field_simp

private theorem heavyMeanBound_summable : Summable heavyMeanBound := by
  have hp : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hs : Summable (fun n : ℕ => heavyMeanBound (n + 1)) := by
    apply (((summable_nat_add_iff 1).mpr hp).mul_left (1 / 4 : ℝ)).congr
    intro n
    simp only [heavyMeanBound, Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    field_simp
  exact (summable_nat_add_iff 1).mp hs

private theorem heavyMean_summable :
    Summable (fun n : ℕ => (heavyIndex n * heavyBase n : ℝ≥0∞).toReal) :=
  heavyMeanBound_summable.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg) heavyMean_term_le

private theorem offspringMean_heavyLaw_toReal :
    (offspringMean heavyLaw.toMeasure).toReal =
      ∑' n : ℕ, (heavyIndex n * heavyBase n : ℝ≥0∞).toReal := by
  rw [offspringMean]
  change (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂(heavyBase.map heavyIndex).toMeasure).toReal = _
  rw [← PMF.toMeasure_map (f := heavyIndex) heavyBase (measurable_of_countable _),
    lintegral_map (measurable_of_countable _) (measurable_of_countable _),
    lintegral_countable', ENNReal.tsum_toReal_eq]
  · apply tsum_congr
    intro n
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton n)]
  · intro n
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top _ _)

private theorem heavyMeanBound_zero_add_tsum :
    (∑' n : ℕ, heavyMeanBound n) = ∑' n : ℕ, heavyMeanBound (n + 1) := by
  have h := heavyMeanBound_summable.sum_add_tsum_nat_add 1
  simpa [heavyMeanBound] using h.symm

private theorem heavyMeanBound_tsum_le : (∑' n : ℕ, heavyMeanBound n) ≤ 1 / 2 := by
  rw [heavyMeanBound_zero_add_tsum]
  let c : ℕ → ℝ := fun n => heavyMeanBound (n + 1)
  let d : ℕ → ℝ := fun n => 1 / (2 * ((n : ℝ) + 1)) - 1 / (2 * ((n : ℝ) + 2))
  have hcd (n : ℕ) : c n ≤ d n := by
    dsimp [c, d, heavyMeanBound]
    push_cast
    rw [show 1 / (2 * ((n : ℝ) + 1)) - 1 / (2 * ((n : ℝ) + 2)) =
      1 / (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) by field_simp; ring]
    apply div_le_div_of_nonneg_left zero_le_one (by positivity)
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [sq_nonneg ((n : ℝ) + 1)]
  have hd_sum (N : ℕ) : (∑ n ∈ Finset.range N, d n) =
      1 / 2 - 1 / (2 * ((N : ℝ) + 1)) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      dsimp [d]
      push_cast
      field_simp
      ring
  apply Real.tsum_le_of_sum_range_le (fun n => by dsimp [c, heavyMeanBound]; positivity)
  intro N
  calc
    (∑ n ∈ Finset.range N, c n) ≤ ∑ n ∈ Finset.range N, d n :=
      Finset.sum_le_sum (fun n _ => hcd n)
    _ = 1 / 2 - 1 / (2 * ((N : ℝ) + 1)) := hd_sum N
    _ ≤ 1 / 2 := by
      have hnonneg : 0 ≤ 1 / (2 * ((N : ℝ) + 1)) := by positivity
      linarith

private theorem offspringMean_heavyLaw_toReal_pos :
    0 < (offspringMean heavyLaw.toMeasure).toReal := by
  rw [offspringMean_heavyLaw_toReal]
  apply heavyMean_summable.tsum_pos (fun _ => ENNReal.toReal_nonneg) 1
  apply ENNReal.toReal_pos
  · apply mul_ne_zero
    · simp [heavyIndex]
    · have hW : heavyWeightENN 1 ≠ 0 := by simp [heavyWeightENN, heavyWeight]
      have hSinv : (∑' x : ℕ, heavyWeightENN x)⁻¹ ≠ 0 :=
        ENNReal.inv_ne_zero.mpr heavyWeightENN_tsum_ne_top
      simp only [heavyBase, PMF.normalize_apply]
      exact mul_ne_zero hW hSinv
  · exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (PMF.apply_ne_top _ _)

private theorem offspringMean_heavyLaw_pos : 0 < offspringMean heavyLaw.toMeasure :=
  (ENNReal.toReal_pos_iff.mp offspringMean_heavyLaw_toReal_pos).1

private theorem offspringMean_heavyLaw_ne_top : offspringMean heavyLaw.toMeasure ≠ ∞ :=
  (ENNReal.toReal_pos_iff.mp offspringMean_heavyLaw_toReal_pos).2.ne

private theorem offspringMean_heavyLaw_lt_one : offspringMean heavyLaw.toMeasure < 1 := by
  apply (ENNReal.toReal_lt_toReal offspringMean_heavyLaw_ne_top ENNReal.one_ne_top).mp
  rw [ENNReal.toReal_one, offspringMean_heavyLaw_toReal]
  calc
    (∑' n : ℕ, (heavyIndex n * heavyBase n : ℝ≥0∞).toReal) ≤
        ∑' n : ℕ, heavyMeanBound n :=
      heavyMean_summable.tsum_le_tsum heavyMean_term_le heavyMeanBound_summable
    _ ≤ 1 / 2 := heavyMeanBound_tsum_le
    _ < 1 := by norm_num

private theorem heavyLaw_logMoment_formula (n : ℕ) :
    ((heavyIndex (n + 1) : ℕ) : ℝ) * Real.log ((heavyIndex (n + 1) : ℕ) : ℝ) *
        (heavyLaw.toMeasure {heavyIndex (n + 1)}).toReal =
      (Real.log 3 / (4 * (∑' j, heavyWeightENN j).toReal)) *
        (1 / ((n : ℝ) + 1)) := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), heavyLaw_apply_index,
    heavyBase_toReal, heavyIndex, heavyWeight]
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one, Nat.cast_pow,
    Nat.cast_ofNat]
  rw [Real.log_pow]
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hS : (∑' j, heavyWeightENN j).toReal ≠ 0 := heavySum_toReal_pos.ne'
  push_cast
  field_simp

private theorem heavyLaw_logMoment_not_summable :
    ¬ Summable (fun k : ℕ => (k : ℝ) * Real.log k * (heavyLaw.toMeasure {k}).toReal) := by
  intro hs
  have hscomp := hs.comp_injective heavyIndex_injective
  have htail : Summable (fun n : ℕ =>
      ((heavyIndex (n + 1) : ℕ) : ℝ) * Real.log ((heavyIndex (n + 1) : ℕ) : ℝ) *
        (heavyLaw.toMeasure {heavyIndex (n + 1)}).toReal) :=
    (summable_nat_add_iff 1).mpr hscomp
  let C : ℝ := Real.log 3 / (4 * (∑' j, heavyWeightENN j).toReal)
  have hC : C ≠ 0 := by
    apply div_ne_zero (Real.log_pos (by norm_num)).ne'
    exact mul_ne_zero (by norm_num) heavySum_toReal_pos.ne'
  have hscaled : Summable (fun n : ℕ => C * (1 / ((n : ℝ) + 1))) := by
    apply htail.congr
    intro n
    rw [heavyLaw_logMoment_formula]
  have hharm : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)) := by
    apply (hscaled.mul_left C⁻¹).congr
    intro n
    rw [← mul_assoc, inv_mul_cancel₀ hC, one_mul]
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  simpa only [Nat.cast_add, Nat.cast_one] using hharm

/-- Test: there is a subcritical PMF with explicit real `0<m<1`, infinite `k log k` moment,
and normalized survival tending to zero. Its Bertrand-type witness uses masses proportional to
`1/(k log² k)` at `k = 3^n`; its mean bound telescopes with
`1/(2(n+1)) − 1/(2(n+2))`. -/
private theorem exists_subcritical_infiniteLogMoment_zero_limit :
    ∃ (μ : PMF ℕ) (m : ℝ),
      (offspringMean μ.toMeasure).toReal = m ∧ 0 < m ∧ m < 1 ∧
        ¬ Summable (fun k : ℕ => (k : ℝ) * Real.log k * (μ.toMeasure {k}).toReal) ∧
        Tendsto (fun n : ℕ => (heightTail μ.toMeasure n).toReal / m ^ n)
          atTop (𝓝 0) := by
  have hm1 : (offspringMean heavyLaw.toMeasure).toReal < 1 := by
    exact (ENNReal.toReal_lt_toReal offspringMean_heavyLaw_ne_top ENNReal.one_ne_top).mpr
      (by simpa using offspringMean_heavyLaw_lt_one)
  exact ⟨heavyLaw, (offspringMean heavyLaw.toMeasure).toReal, rfl,
    offspringMean_heavyLaw_toReal_pos, hm1, heavyLaw_logMoment_not_summable,
    survival_div_mean_pow_tendsto_zero_real heavyLaw.toMeasure _ rfl
      offspringMean_heavyLaw_toReal_pos hm1 heavyLaw_logMoment_not_summable⟩

end BGW.LocallyFinite
