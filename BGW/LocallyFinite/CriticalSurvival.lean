/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.SubcriticalSurvivalCriterion
public import BGW.LocallyFinite.CriticalSupport

/-!
# First critical survival-ratio estimate

For a critical offspring law, the survival correction is the residual of the real generating
function. Its kernel-series representation gives a cross inequality, which in turn yields an
explicit linear bound for successive survival-correction ratios.

The results are adapted from donor `critical-trees-candidate`, revision
`96b7595cda3a0dedf6f97af3dbcae2ed694c0b11`: the cross inequality comes from
`Cauchy/ResidualSeries.lean:49-58`, the deficit estimates from
`Probability/BernoulliDeficit.lean:21-32` and `:34-51`, and the survival-ratio estimates from
`Cauchy/SurvivalEstimate.lean:16-43` and `:45-51`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal MeasureTheory BigOperators

namespace BGW.LocallyFinite

open BGW.StableTrees BGW.StableTrees.Survival

private theorem offspringMean_toMeasure_eq_one_of_critical
    (μ : PMF ℕ) (hc : IsCritical μ) : offspringMean μ.toMeasure = 1 := by
  rw [offspringMean_toMeasure]
  exact hc

private theorem offspringMean_toReal_eq_one_of_critical
    (μ : PMF ℕ) (hc : IsCritical μ) : (offspringMean μ.toMeasure).toReal = 1 := by
  rw [offspringMean_toMeasure_eq_one_of_critical μ hc, ENNReal.toReal_one]

private theorem survivalProb_pos_of_critical
    (μ : PMF ℕ) (hc : IsCritical μ) (n : ℕ) : 0 < survivalProb μ n := by
  rw [← heightTail_toReal]
  apply heightTail_toReal_pos
  rw [offspringMean_toMeasure_eq_one_of_critical μ hc]
  exact zero_lt_one

private theorem exists_branch_of_critical
    (μ : PMF ℕ) (hc : IsCritical μ) (hne : μ 1 ≠ 1) :
    ∃ k : ℕ, 2 ≤ k ∧ 0 < μ.toMeasure {k} := by
  obtain ⟨k, hk, hμk⟩ := hc.exists_two_le_ne_zero hne
  refine ⟨k, hk, ?_⟩
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact bot_lt_iff_ne_bot.mpr hμk

/-- For a critical law on the unit interval, the existing survival correction is the real-PGF
residual `(G(1-s) - (1-s)) / s`; both sides use totalized division at zero. Equivalently,
`s * r s = offspringDefect μ s`, the decrement in `survivalProb_sub_succ`. -/
theorem survivalCorrection_eq_realGF_residual_of_critical
    (μ : PMF ℕ) (hc : IsCritical μ) {s : ℝ} (hs : 0 ≤ s) (hsone : s ≤ 1) :
    survivalCorrection μ.toMeasure s = (realGF μ (1 - s) - (1 - s)) / s := by
  have hm : offspringMean μ.toMeasure ≠ ∞ := by
    rw [offspringMean_toMeasure_eq_one_of_critical μ hc]
    exact ENNReal.one_ne_top
  have h := pgfReal_survivalCorrection μ.toMeasure hm hs hsone
  rw [offspringMean_toReal_eq_one_of_critical μ hc,
    ← realGF_eq_pgfReal μ (sub_nonneg.mpr hsone)] at h
  by_cases hs0 : s = 0
  · subst s
    simp at h ⊢
  · apply (eq_div_iff hs0).mpr
    linarith

/-- Critical finite-generation survival obeys `q(n+1) = q(n) * (1-r(q(n)))`, using the
library's actual survival probabilities and correction. Equivalently,
`s * r s = offspringDefect μ s`, the decrement in `survivalProb_sub_succ`. -/
theorem survivalProb_succ_correction_of_critical
    (μ : PMF ℕ) (hc : IsCritical μ) (n : ℕ) :
    survivalProb μ (n + 1) =
      survivalProb μ n * (1 - survivalCorrection μ.toMeasure (survivalProb μ n)) := by
  have hm : offspringMean μ.toMeasure ≠ ∞ := by
    rw [offspringMean_toMeasure_eq_one_of_critical μ hc]
    exact ENNReal.one_ne_top
  obtain ⟨hq0, hq1⟩ := survivalProb_mem_Icc μ n
  have h := pgfReal_survivalCorrection μ.toMeasure hm hq0 hq1
  rw [offspringMean_toReal_eq_one_of_critical μ hc,
    ← realGF_eq_pgfReal μ (sub_nonneg.mpr hq1)] at h
  rw [survivalProb_succ]
  linarith

private theorem bernoulli_deficit_cross_le {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) (j : ℕ) :
    x * (1 - (1 - y) ^ j) ≤ y * (1 - (1 - x) ^ j) := by
  have hy0 : 0 ≤ y := hx.trans hxy
  induction j with
  | zero => simp
  | succ j ih =>
    have hpow : (1 - y) ^ j ≤ (1 - x) ^ j :=
      pow_le_pow_left₀ (by linarith) (by linarith) j
    have hmul : x * y * (1 - y) ^ j ≤ y * x * (1 - x) ^ j := by
      have h := mul_le_mul_of_nonneg_left hpow (mul_nonneg hx hy0)
      convert h using 1
      ring
    calc
      x * (1 - (1 - y) ^ (j + 1)) =
          x * (1 - (1 - y) ^ j) + x * y * (1 - y) ^ j := by
        rw [pow_succ]
        ring
      _ ≤ y * (1 - (1 - x) ^ j) + y * x * (1 - x) ^ j := add_le_add ih hmul
      _ = y * (1 - (1 - x) ^ (j + 1)) := by
        rw [pow_succ]
        ring

/-- For a critical law and `0 ≤ x ≤ y ≤ 1`, the residual satisfies the cross inequality
`x * r(y) ≤ y * r(x)`. The proof is re-indexed onto `survivalCorrection_eq_tsum_kernel`;
the donor's `bernoulli_deficit_cross_le` is the termwise step. -/
private theorem survivalCorrection_cross_le_of_critical
    (μ : PMF ℕ) (hc : IsCritical μ) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    x * survivalCorrection μ.toMeasure y ≤ y * survivalCorrection μ.toMeasure x := by
  have hm : offspringMean μ.toMeasure ≠ ∞ := by
    rw [offspringMean_toMeasure_eq_one_of_critical μ hc]
    exact ENNReal.one_ne_top
  have hy0 : 0 ≤ y := hx.trans hxy
  have hx1 : x ≤ 1 := hxy.trans hy
  rw [survivalCorrection_eq_tsum_kernel μ.toMeasure hm hx hx1,
    survivalCorrection_eq_tsum_kernel μ.toMeasure hm hy0 hy]
  have hsum (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
      Summable (fun j : ℕ => (μ.toMeasure (Set.Ioi j)).toReal * (1 - (1 - z) ^ j)) := by
    apply (summable_offspringTail μ.toMeasure hm).of_nonneg_of_le
    · intro j
      exact mul_nonneg ENNReal.toReal_nonneg
        (sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith)))
    · intro j
      have hk : 1 - (1 - z) ^ j ≤ 1 := by
        have hp := pow_nonneg (show 0 ≤ 1 - z by linarith) j
        linarith
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hk ENNReal.toReal_nonneg
  rw [← tsum_mul_left, ← tsum_mul_left]
  exact ((hsum y hy0 hy).mul_left x).tsum_le_tsum
    (fun j => by
      have h := mul_le_mul_of_nonneg_left (bernoulli_deficit_cross_le hx hxy hy j)
        (show 0 ≤ (μ.toMeasure (Set.Ioi j)).toReal from ENNReal.toReal_nonneg)
      convert h using 1 <;> ring)
    ((hsum x hx hx1).mul_left y)

/-- If `b < 1` and `0 ≤ z ≤ b`, then the inverse square at `1-z` has the explicit linear
upper bound used by the ratio estimate. -/
private theorem one_sub_inv_sq_le_linear {b z : ℝ}
    (hb : b < 1) (hz : 0 ≤ z) (hzb : z ≤ b) :
    1 / (1 - z) ^ 2 ≤ 1 + (2 / (1 - b) ^ 2) * z := by
  have hb0 : 0 < 1 - b := sub_pos.mpr hb
  have hz1 : z < 1 := hzb.trans_lt hb
  have hzden : 0 < 1 - z := sub_pos.mpr hz1
  have hsq : (1 - b) ^ 2 ≤ (1 - z) ^ 2 := by nlinarith
  have hcoef : 2 / (1 - z) ^ 2 ≤ 2 / (1 - b) ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hb0) hsq
  have h := mul_le_mul_of_nonneg_right hcoef (mul_nonneg hz (sq_nonneg (1 - z)))
  have hid : 2 / (1 - z) ^ 2 * (z * (1 - z) ^ 2) = 2 * z := by
    field_simp
  rw [hid] at h
  rw [div_le_iff₀ (sq_pos_of_pos hzden)]
  nlinarith [sq_nonneg z]

private theorem critical_survival_ratio_bound_aux
    (μ : PMF ℕ) (hc : IsCritical μ) (hne : μ 1 ≠ 1) (n : ℕ) :
    (1 / (1 - survivalCorrection μ.toMeasure (survivalProb μ n))) *
        (survivalCorrection μ.toMeasure (survivalProb μ n) /
          survivalCorrection μ.toMeasure (survivalProb μ (n + 1))) ≤
      1 + (2 / (1 - (μ 0).toReal) ^ 2) *
        survivalCorrection μ.toMeasure (survivalProb μ n) := by
  have hm : offspringMean μ.toMeasure ≠ ∞ := by
    rw [offspringMean_toMeasure_eq_one_of_critical μ hc]
    exact ENNReal.one_ne_top
  have hmpos : 0 < offspringMean μ.toMeasure := by
    rw [offspringMean_toMeasure_eq_one_of_critical μ hc]
    exact zero_lt_one
  obtain ⟨hq0, hq1⟩ := survivalProb_mem_Icc μ n
  obtain ⟨hqn0, hqn1⟩ := survivalProb_mem_Icc μ (n + 1)
  have hqpos := survivalProb_pos_of_critical μ hc n
  have hqnpos := survivalProb_pos_of_critical μ hc (n + 1)
  have hbranch := exists_branch_of_critical μ hc hne
  have hr0 := (survivalCorrection_bounds μ.toMeasure hm hq0 hq1).1
  have hrpos := survivalCorrection_pos μ.toMeasure hm hbranch hqpos hq1
  have hrnpos := survivalCorrection_pos μ.toMeasure hm hbranch hqnpos hqn1
  have hrlt := survivalCorrection_lt_mean μ.toMeasure hm hmpos hq0 hq1
  rw [offspringMean_toReal_eq_one_of_critical μ hc] at hrlt
  have hrlt1 : survivalCorrection μ.toMeasure 1 < 1 := by
    have h := survivalCorrection_lt_mean μ.toMeasure hm hmpos zero_le_one le_rfl
    rwa [offspringMean_toReal_eq_one_of_critical μ hc] at h
  have hr1 : survivalCorrection μ.toMeasure 1 = (μ 0).toReal := by
    rw [survivalCorrection_one μ.toMeasure hm,
      offspringMean_toReal_eq_one_of_critical μ hc,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    ring
  have hqnext : survivalProb μ (n + 1) ≤ survivalProb μ n :=
    antitone_survivalProb μ (Nat.le_succ n)
  have hrec := survivalProb_succ_correction_of_critical μ hc n
  have hcross := survivalCorrection_cross_le_of_critical μ hc hqn0 hqnext hq1
  have hinv := one_sub_inv_sq_le_linear
    (b := survivalCorrection μ.toMeasure 1)
    (z := survivalCorrection μ.toMeasure (survivalProb μ n)) hrlt1 hr0
    (survivalCorrection_monotoneOn μ.toMeasure hm ⟨hq0, hq1⟩ ⟨zero_le_one, le_rfl⟩ hq1)
  rw [hr1] at hinv
  have hcross' : (1 - survivalCorrection μ.toMeasure (survivalProb μ n)) *
      survivalCorrection μ.toMeasure (survivalProb μ n) ≤
      survivalCorrection μ.toMeasure (survivalProb μ (n + 1)) := by
    apply (mul_le_mul_iff_right₀ hqpos).mp
    calc
      _ = survivalProb μ n * (1 - survivalCorrection μ.toMeasure (survivalProb μ n)) *
          survivalCorrection μ.toMeasure (survivalProb μ n) := by ring
      _ ≤ survivalProb μ n * survivalCorrection μ.toMeasure
          (survivalProb μ (n + 1)) := by
        rw [← hrec]
        exact hcross
  have hratio : survivalCorrection μ.toMeasure (survivalProb μ n) /
      survivalCorrection μ.toMeasure (survivalProb μ (n + 1)) ≤
      1 / (1 - survivalCorrection μ.toMeasure (survivalProb μ n)) := by
    apply (div_le_div_iff₀ hrnpos (sub_pos.mpr hrlt)).mpr
    simpa only [one_mul, mul_comm] using hcross'
  calc
    (1 / (1 - survivalCorrection μ.toMeasure (survivalProb μ n))) *
        (survivalCorrection μ.toMeasure (survivalProb μ n) /
          survivalCorrection μ.toMeasure (survivalProb μ (n + 1))) ≤
        (1 / (1 - survivalCorrection μ.toMeasure (survivalProb μ n))) *
          (1 / (1 - survivalCorrection μ.toMeasure (survivalProb μ n))) :=
      mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = 1 / (1 - survivalCorrection μ.toMeasure (survivalProb μ n)) ^ 2 := by
      simp only [one_div, pow_two, mul_inv]
    _ ≤ 1 + (2 / (1 - (μ 0).toReal) ^ 2) *
        survivalCorrection μ.toMeasure (survivalProb μ n) := hinv

/-- For non-unary critical offspring, the first survival-ratio estimate holds at every
generation, with explicit constant `2 / (1 - (μ 0).toReal)^2`. The hypotheses ensure
`1 - r(q n) ≠ 0`, `r(q (n + 1)) ≠ 0`, and `1 - (μ 0).toReal ≠ 0`, so none of the displayed
divisions uses totalized `x / 0 = 0`. Since `μ 0 ≤ 1`, `(μ 0).toReal` is its honest real
value. -/
theorem critical_survival_ratio_bound
    (μ : PMF ℕ) (hc : IsCritical μ) (hne : μ 1 ≠ 1) (n : ℕ) :
    (1 / (1 - survivalCorrection μ.toMeasure (survivalProb μ n))) *
        (survivalCorrection μ.toMeasure (survivalProb μ n) /
          survivalCorrection μ.toMeasure (survivalProb μ (n + 1))) ≤
      1 + (2 / (1 - (μ 0).toReal) ^ 2) *
        survivalCorrection μ.toMeasure (survivalProb μ n) := by
  exact critical_survival_ratio_bound_aux μ hc hne n

/-- Some positive uniform constant gives the critical survival-ratio estimate at every generation;
restriction to positive generations yields the paper-shaped statement. The inequality uses real
division; criticality and non-unarity exclude zero denominators as in
`critical_survival_ratio_bound`. The constant `C` may depend on `μ` but not on `n`. -/
theorem exists_critical_survival_ratio_bound
    (μ : PMF ℕ) (hc : IsCritical μ) (hne : μ 1 ≠ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (1 / (1 - survivalCorrection μ.toMeasure (survivalProb μ n))) *
          (survivalCorrection μ.toMeasure (survivalProb μ n) /
            survivalCorrection μ.toMeasure (survivalProb μ (n + 1))) ≤
        1 + C * survivalCorrection μ.toMeasure (survivalProb μ n) := by
  have hμ0lt : μ 0 < 1 :=
    lt_of_le_of_ne (PMF.coe_le_one μ 0) (hc.apply_zero_ne_one hne)
  have hμ0reallt : (μ 0).toReal < 1 :=
    (ENNReal.toReal_lt_toReal (by finiteness) ENNReal.one_ne_top).mpr hμ0lt
  have hpos : 0 < 2 / (1 - (μ 0).toReal) ^ 2 := by
    have hsquare : 0 < (1 - (μ 0).toReal) ^ 2 := sq_pos_of_pos (sub_pos.mpr hμ0reallt)
    positivity
  exact ⟨2 / (1 - (μ 0).toReal) ^ 2, hpos, critical_survival_ratio_bound μ hc hne⟩

end BGW.LocallyFinite
