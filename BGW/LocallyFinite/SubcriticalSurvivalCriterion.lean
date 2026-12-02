/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Analysis.SummableComparison
public import BGW.LocallyFinite.SubcriticalSurvivalCriterionAux
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# The Heathcote–Seneta–Vere-Jones survival criterion

For a positive-mean subcritical Bienaymé law, normalized survival has a positive finite limit
exactly when the offspring law has finite `k log k` moment. Otherwise its limit is zero.
The declarations are adapted from `SubcriticalCauchy/BienaymeCorrection.lean`,
`SubcriticalCauchy/SurvivalCriterionAux.lean`, and `SubcriticalCauchy/SurvivalCriterion.lean` in
the read-only donor project `arXiv-2503.07530v2`, revision
`a406f0387164ec7ce22108a97aa634c129b6b8c8`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal MeasureTheory BigOperators

namespace BGW.LocallyFinite

open BGW.Analysis

/-- The real offspring mean minus the PGF secant slope. For probability measures its value at the
origin is zero. -/
noncomputable def survivalCorrection (μ : Measure ℕ) (q : ℝ) : ℝ :=
  (offspringMean μ).toReal - offspringSlope μ q

/-- The secant slope is nonnegative and bounded by the finite real mean on `[0,1]`. -/
theorem offspringSlope_bounds (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm : offspringMean μ ≠ ∞) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ offspringSlope μ q ∧ offspringSlope μ q ≤ (offspringMean μ).toReal := by
  constructor
  · exact tsum_nonneg (fun k => (offspringSlope_term_bounds μ q hq0 hq1 k).1)
  · rw [offspringMean_eq_tsum]
    exact (summable_offspringSlope μ hm q hq0 hq1).tsum_le_tsum
      (fun k => (offspringSlope_term_bounds μ q hq0 hq1 k).2)
      (summable_offspringMean μ hm)

/-- On `[0,1]`, the correction is nonnegative; the second conjunct expresses nonnegativity of
the PGF secant slope. -/
theorem survivalCorrection_bounds (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm : offspringMean μ ≠ ∞) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ survivalCorrection μ q ∧ survivalCorrection μ q ≤ (offspringMean μ).toReal := by
  obtain ⟨h0, h1⟩ := offspringSlope_bounds μ hm hq0 hq1
  unfold survivalCorrection
  constructor <;> linarith

/-- The PGF secant slope decreases on `[0,1]`. -/
theorem offspringSlope_antitoneOn (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm : offspringMean μ ≠ ∞) : AntitoneOn (offspringSlope μ) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  apply (summable_offspringSlope μ hm y hy.1 hy.2).tsum_le_tsum _
    (summable_offspringSlope μ hm x hx.1 hx.2)
  intro k
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  apply Finset.sum_le_sum
  intro j _
  exact pow_le_pow_left₀ (sub_nonneg.mpr hy.2) (sub_le_sub_left hxy 1) j

/-- The survival correction increases on `[0,1]`. -/
theorem survivalCorrection_monotoneOn (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm : offspringMean μ ≠ ∞) : MonotoneOn (survivalCorrection μ) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  exact sub_le_sub_left (offspringSlope_antitoneOn μ hm hx hy hxy) _

/-- The secant slope at zero is the real offspring mean. -/
@[simp] theorem offspringSlope_zero (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    offspringSlope μ 0 = (offspringMean μ).toReal := by
  simpa [offspringSlope] using (offspringMean_eq_tsum μ).symm

/-- The zero extension of the correction is consistent at zero. -/
@[simp] theorem survivalCorrection_zero (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    survivalCorrection μ 0 = 0 := by
  simp [survivalCorrection]

/-- Finite mean makes the secant slope continuous on `[0,1]`. -/
theorem offspringSlope_continuousOn (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm : offspringMean μ ≠ ∞) : ContinuousOn (offspringSlope μ) (Set.Icc 0 1) := by
  have hc (k : ℕ) : Continuous (fun q : ℝ =>
      (μ {k}).toReal * ∑ j ∈ Finset.range k, (1 - q) ^ j) :=
    continuous_const.mul (continuous_finsetSum _ (fun j _ =>
      (continuous_const.sub continuous_id).pow j))
  exact continuousOn_tsum (fun k => (hc k).continuousOn) (summable_offspringMean μ hm)
    (fun k q hq => by
      rw [Real.norm_eq_abs, abs_of_nonneg (offspringSlope_term_bounds μ q hq.1 hq.2 k).1]
      exact (offspringSlope_term_bounds μ q hq.1 hq.2 k).2)

/-- Finite mean makes the correction continuous on `[0,1]`. -/
theorem survivalCorrection_continuousOn (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm : offspringMean μ ≠ ∞) : ContinuousOn (survivalCorrection μ) (Set.Icc 0 1) := by
  exact continuousOn_const.sub (offspringSlope_continuousOn μ hm)

/-- The correction tends to zero along positive real arguments. -/
theorem survivalCorrection_tendsto_zero (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm : offspringMean μ ≠ ∞) : Tendsto (survivalCorrection μ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hc := (survivalCorrection_continuousOn μ hm) 0
    (show (0 : ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
  rw [ContinuousWithinAt, survivalCorrection_zero] at hc
  apply hc.mono_left
  apply nhdsWithin_le_of_mem
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iic_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))] with q hq0 hq1
  exact ⟨hq0.le, hq1⟩

/-- Positive mass at an offspring count at least two makes the correction strictly positive away
from zero; this hypothesis excludes exactly the affine `{0,1}` PGF case. -/
theorem survivalCorrection_pos (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm : offspringMean μ ≠ ∞) (hbranch : ∃ k : ℕ, 2 ≤ k ∧ 0 < μ {k})
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) : 0 < survivalCorrection μ q := by
  obtain ⟨k, hk, hμk⟩ := hbranch
  have hgeo : (∑ j ∈ Finset.range k, (1 - q) ^ j) < (k : ℝ) := by
    calc
      _ < ∑ _j ∈ Finset.range k, (1 : ℝ) := by
        apply Finset.sum_lt_sum
        · intro j _
          exact pow_le_one₀ (sub_nonneg.mpr hq1) (sub_le_self _ hq0.le)
        · refine ⟨1, Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hk), ?_⟩
          simpa using sub_lt_self (1 : ℝ) hq0
      _ = k := by simp
  have hp : 0 < (μ {k}).toReal := ENNReal.toReal_pos hμk.ne' (measure_ne_top _ _)
  have hlt := (summable_offspringSlope μ hm q hq0.le hq1).tsum_lt_tsum
    (fun j => (offspringSlope_term_bounds μ q hq0.le hq1 j).2)
    (mul_lt_mul_of_pos_left hgeo hp) (summable_offspringMean μ hm)
  rw [← offspringMean_eq_tsum] at hlt
  exact sub_pos.mpr hlt

/-- Positive mean makes the correction strictly smaller than the real mean on `[0,1]`. -/
theorem survivalCorrection_lt_mean (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm : offspringMean μ ≠ ∞) (hm0 : 0 < offspringMean μ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    survivalCorrection μ q < (offspringMean μ).toReal := by
  obtain ⟨k, hk, hμk⟩ := exists_pos_offspring μ hm0
  have hgeo : 1 ≤ ∑ j ∈ Finset.range k, (1 - q) ^ j := by
    calc
      (1 : ℝ) = (1 - q) ^ 0 := by simp
      _ ≤ _ := Finset.single_le_sum (fun j _ => pow_nonneg (sub_nonneg.mpr hq1) j)
        (Finset.mem_range.mpr hk)
  have hp : 0 < (μ {k}).toReal := ENNReal.toReal_pos hμk.ne' (measure_ne_top _ _)
  have hs : 0 < offspringSlope μ q :=
    (summable_offspringSlope μ hm q hq0 hq1).tsum_pos
      (fun j => (offspringSlope_term_bounds μ q hq0 hq1 j).1) k
      (mul_pos hp (lt_of_lt_of_le zero_lt_one hgeo))
  exact sub_lt_self _ hs

/-- The PGF remainder identity, including both endpoints of `[0,1]`. -/
theorem pgfReal_survivalCorrection (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm : offspringMean μ ≠ ∞) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    pgfReal μ (1 - q) = 1 - (offspringMean μ).toReal * q + q * survivalCorrection μ q := by
  have h := mul_offspringSlope μ hm q hq0 hq1
  unfold survivalCorrection
  nlinarith

/-- At one, the correction exposes the zero offspring atom. The donor's `hm` hypothesis is
unused there, but is retained verbatim. -/
theorem survivalCorrection_one (μ : Measure ℕ) [IsProbabilityMeasure μ] (hm : offspringMean μ ≠ ∞) :
    survivalCorrection μ 1 = (offspringMean μ).toReal - 1 + (μ {0}).toReal := by
  have h := mul_offspringSlope μ hm 1 zero_le_one le_rfl
  simp [pgfReal, offspringGF_zero] at h
  unfold survivalCorrection
  rw [h]
  ring

/-- Finite offspring mean implies summability of the real strict-tail sequence. -/
theorem summable_offspringTail (μ : Measure ℕ)
    (hm : offspringMean μ ≠ ∞) : Summable (fun j : ℕ => (μ (Set.Ioi j)).toReal) := by
  rw [offspringMean_eq_tsum_tail] at hm
  exact ENNReal.summable_toReal hm

/-- The real offspring mean is the sum of its real strict tails. -/
theorem offspringMean_toReal_eq_tsum_tail (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    (offspringMean μ).toReal = ∑' j : ℕ, (μ (Set.Ioi j)).toReal := by
  rw [offspringMean_eq_tsum_tail, ENNReal.tsum_toReal_eq (fun j => measure_ne_top μ (Set.Ioi j))]

/-- A geometric weight on `[0,1]` preserves strict-tail summability under finite mean. -/
theorem summable_offspringTail_geometric (μ : Measure ℕ)
    (hm : offspringMean μ ≠ ∞) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Summable (fun j : ℕ => (μ (Set.Ioi j)).toReal * (1 - q) ^ j) := by
  apply (summable_offspringTail μ hm).of_nonneg_of_le
  · intro j
    exact mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (sub_nonneg.mpr hq1) j)
  · intro j
    simpa using mul_le_mul_of_nonneg_left
      (pow_le_one₀ (sub_nonneg.mpr hq1) (sub_le_self 1 hq0))
      (show 0 ≤ (μ (Set.Ioi j)).toReal from ENNReal.toReal_nonneg)

/-- The secant slope is the weighted strict-tail generating series. -/
theorem offspringSlope_eq_tsum_tail (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {q : ℝ} (hq1 : q ≤ 1) :
    offspringSlope μ q = ∑' j : ℕ, (μ (Set.Ioi j)).toReal * (1 - q) ^ j := by
  have hinner (k : ℕ) : (∑ j ∈ Finset.range k, ENNReal.ofReal (1 - q) ^ j) ≠ ∞ :=
    ENNReal.sum_ne_top.mpr (fun j _ => ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hgeom (k : ℕ) : (∑ j ∈ Finset.range k, ENNReal.ofReal (1 - q) ^ j).toReal =
      ∑ j ∈ Finset.range k, (1 - q) ^ j := by
    rw [ENNReal.toReal_sum (fun j _ => ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
    simp only [ENNReal.toReal_pow, ENNReal.toReal_ofReal (sub_nonneg.mpr hq1)]
  calc
    offspringSlope μ q =
        (∑' k : ℕ, μ {k} * ∑ j ∈ Finset.range k, ENNReal.ofReal (1 - q) ^ j).toReal := by
      rw [ENNReal.tsum_toReal_eq (fun k => ENNReal.mul_ne_top (measure_ne_top _ _) (hinner k))]
      simp only [offspringSlope, ENNReal.toReal_mul, hgeom]
    _ = (∑' j : ℕ, μ (Set.Ioi j) * ENNReal.ofReal (1 - q) ^ j).toReal :=
      congrArg ENNReal.toReal (offspringSlopeENN_eq_tsum_tail μ _)
    _ = _ := by
      rw [ENNReal.tsum_toReal_eq (fun j => ENNReal.mul_ne_top (measure_ne_top _ _)
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))]
      simp only [ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hq1)]

/-- The correction is the real mean minus the strict-tail generating series. -/
theorem survivalCorrection_eq_tsum_tail (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {q : ℝ} (hq1 : q ≤ 1) :
    survivalCorrection μ q = (offspringMean μ).toReal -
      ∑' j : ℕ, (μ (Set.Ioi j)).toReal * (1 - q) ^ j := by
  rw [survivalCorrection, offspringSlope_eq_tsum_tail μ hq1]

/-- A nonnegative geometric-kernel series represents the correction. -/
theorem survivalCorrection_eq_tsum_kernel (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm : offspringMean μ ≠ ∞) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : survivalCorrection μ q =
      ∑' j : ℕ, (μ (Set.Ioi j)).toReal * (1 - (1 - q) ^ j) := by
  rw [survivalCorrection_eq_tsum_tail μ hq1, offspringMean_toReal_eq_tsum_tail,
    ← (summable_offspringTail μ hm).tsum_sub (summable_offspringTail_geometric μ hm hq0 hq1)]
  exact tsum_congr (fun j => by ring)

/-- Dyadic summability of the correction is equivalent to a logarithmic strict-tail sum. -/
private theorem summable_survivalCorrection_half_iff_tail_log
    (μ : Measure ℕ) [IsProbabilityMeasure μ] (hm : offspringMean μ ≠ ∞) :
    Summable (fun n : ℕ => survivalCorrection μ ((1 / 2 : ℝ) ^ n)) ↔
      Summable (fun j : ℕ => (μ (Set.Ioi j)).toReal * Real.log (j + 1)) := by
  let a : ℕ → ℝ := fun j => (μ (Set.Ioi j)).toReal
  let K : ℕ → ℕ → ℝ := fun j n => a j * geometricKernel j ((1 / 2 : ℝ) ^ n)
  have ha0 (j : ℕ) : 0 ≤ a j := ENNReal.toReal_nonneg
  have ha : Summable a := summable_offspringTail μ hm
  have hrow (j : ℕ) : Summable (K j) :=
    (geometricKernel_summable_half j).mul_left (a j)
  have hcol (n : ℕ) : Summable (fun j => K j n) := by
    apply ha.of_nonneg_of_le
    · intro j
      exact mul_nonneg (ha0 j) (geometricKernel_nonneg (by positivity)
        (by norm_num [pow_le_one₀]) j)
    · intro j
      simpa only [K, mul_one] using mul_le_mul_of_nonneg_left
        (geometricKernel_le_one (by positivity) (by norm_num [pow_le_one₀]) j) (ha0 j)
  have htonelli : Summable (fun j => ∑' n, K j n) ↔ Summable (fun n => ∑' j, K j n) :=
    summable_tsum_swap_iff_of_nonneg K (fun j n => mul_nonneg (ha0 j)
      (geometricKernel_nonneg (by positivity) (by norm_num [pow_le_one₀]) j)) hrow hcol
  have hcorr (n : ℕ) : (∑' j, K j n) = survivalCorrection μ ((1 / 2 : ℝ) ^ n) := by
    rw [survivalCorrection_eq_tsum_kernel μ hm (by positivity) (by norm_num [pow_le_one₀])]
    exact (tsum_congr fun j => rfl)
  have hleft (j : ℕ) : (∑' n, K j n) =
      a j * ∑' n, geometricKernel j ((1 / 2 : ℝ) ^ n) := tsum_mul_left
  rw [show Summable (fun n : ℕ => survivalCorrection μ ((1 / 2 : ℝ) ^ n)) ↔
      Summable (fun n => ∑' j, K j n) from summable_congr (fun n => (hcorr n).symm)]
  rw [← htonelli]
  simp_rw [hleft]
  let L : ℕ → ℝ := fun j => a j * Real.log (j + 1)
  let T : ℕ → ℝ := fun j => a j * ∑' n, geometricKernel j ((1 / 2 : ℝ) ^ n)
  change Summable T ↔ Summable L
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · intro h
    apply (summable_nat_add_iff 2).mp
    apply (((summable_nat_add_iff 2).mpr h).mul_left (4 * Real.log 2)).of_nonneg_of_le
    · intro j
      exact mul_nonneg (ha0 _) (by simpa using Real.log_natCast_nonneg (j + 2 + 1))
    · intro j
      have hb := mul_le_mul_of_nonneg_left (geometricKernel_sum_half_comparable (j := j + 2)
        (by omega)).1 (ha0 (j + 2))
      calc
        L (j + 2) = (4 * Real.log 2) * (a (j + 2) *
            (Real.log (j + 2 + 1) / (4 * Real.log 2))) := by
          dsimp [L]
          push_cast
          field_simp [hlog2.ne']
        _ ≤ (4 * Real.log 2) * T (j + 2) := by
          simpa only [T, Nat.cast_add, Nat.cast_ofNat] using
            mul_le_mul_of_nonneg_left hb (by positivity)
  · intro h
    apply (summable_nat_add_iff 2).mp
    apply (((summable_nat_add_iff 2).mpr h).mul_left (5 / Real.log 2)).of_nonneg_of_le
    · intro j
      exact mul_nonneg (ha0 _) (tsum_nonneg fun n => geometricKernel_nonneg (by positivity)
        (by norm_num [pow_le_one₀]) _)
    · intro j
      have hb := mul_le_mul_of_nonneg_left (geometricKernel_sum_half_comparable (j := j + 2)
        (by omega)).2 (ha0 (j + 2))
      calc
        T (j + 2) ≤ a (j + 2) * (5 * Real.log (j + 2 + 1) / Real.log 2) := by
          simpa only [T, Nat.cast_add, Nat.cast_ofNat] using hb
        _ = (5 / Real.log 2) * L (j + 2) := by
          dsimp [L]
          push_cast
          ring

/-- Dyadic correction summability is exactly finiteness of the `k log k` offspring moment. -/
private theorem summable_survivalCorrection_half_iff_mass_mul_log
    (μ : Measure ℕ) [IsProbabilityMeasure μ] (hm : offspringMean μ ≠ ∞) :
    Summable (fun n : ℕ => survivalCorrection μ ((1 / 2 : ℝ) ^ n)) ↔
      Summable (fun k : ℕ => (k : ℝ) * Real.log k * (μ {k}).toReal) := by
  exact (summable_survivalCorrection_half_iff_tail_log μ hm).trans
      ((summable_tail_log_iff_mass_logSum μ).trans (summable_mass_logSum_iff_mass_mul_log μ))

/-- The exact height-tail recurrence `q(n+1)=q(n)*(m-ℓ(q n))`, valid under finite mean. -/
theorem survival_toReal_succ_correction (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm : offspringMean μ ≠ ∞) (n : ℕ) : (heightTail μ (n + 1)).toReal = (heightTail μ n).toReal *
      ((offspringMean μ).toReal - survivalCorrection μ (heightTail μ n).toReal) := by
  rw [heightTail_toReal_succ, ← mul_offspringSlope μ hm _ ENNReal.toReal_nonneg
    (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using heightTail_le_one μ n))]
  simp only [survivalCorrection, sub_sub_cancel]

/-- Iterating the recurrence gives the finite product, including the empty product at zero. -/
theorem survival_toReal_eq_prod_correction (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm : offspringMean μ ≠ ∞) (n : ℕ) : (heightTail μ n).toReal = ∏ k ∈ Finset.range n,
      ((offspringMean μ).toReal - survivalCorrection μ (heightTail μ k).toReal) := by
  induction n with
  | zero => simp [heightTail_zero]
  | succ n ih =>
    rw [survival_toReal_succ_correction μ hm n, Finset.prod_range_succ]
    exact congrArg (fun x : ℝ => x *
      ((offspringMean μ).toReal - survivalCorrection μ (heightTail μ n).toReal)) ih

/-- Normalized survival is the product of correction factors `1-ℓ(q k)/m`. -/
theorem survival_div_mean_pow_eq_prod (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : 0 < offspringMean μ) (hm1 : offspringMean μ < 1) (n : ℕ) :
    (heightTail μ n).toReal / (offspringMean μ).toReal ^ n = ∏ k ∈ Finset.range n,
        (1 - survivalCorrection μ (heightTail μ k).toReal / (offspringMean μ).toReal) := by
  have hm : offspringMean μ ≠ ∞ := ne_top_of_lt (hm1.trans ENNReal.one_lt_top)
  have hM : 0 < (offspringMean μ).toReal := ENNReal.toReal_pos hm0.ne' hm
  induction n with
  | zero => simp [heightTail_zero]
  | succ n ih =>
    calc
      (heightTail μ (n + 1)).toReal / (offspringMean μ).toReal ^ (n + 1) =
          ((heightTail μ n).toReal / (offspringMean μ).toReal ^ n) *
            (1 - survivalCorrection μ (heightTail μ n).toReal / (offspringMean μ).toReal) := by
        rw [survival_toReal_succ_correction μ hm n, pow_succ]
        field_simp [hM.ne']
      _ = _ := by rw [ih, Finset.prod_range_succ]

/-- Correction summability along the actual survival sequence is equivalent to the `k log k`
offspring moment. -/
theorem summable_survivalCorrection_survival_iff (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : 0 < offspringMean μ) (hm1 : offspringMean μ < 1) :
    Summable (fun n : ℕ => survivalCorrection μ (heightTail μ n).toReal) ↔
      Summable (fun k : ℕ => (k : ℝ) * Real.log k * (μ {k}).toReal) := by
  have hm : offspringMean μ ≠ ∞ := ne_top_of_lt (hm1.trans ENNReal.one_lt_top)
  have hM0 : 0 < (offspringMean μ).toReal := ENNReal.toReal_pos hm0.ne' hm
  have hM1 : (offspringMean μ).toReal < 1 :=
    (ENNReal.toReal_lt_toReal hm ENNReal.one_ne_top).mpr hm1
  let M := (offspringMean μ).toReal
  let a : ℕ → ℝ := fun n => survivalCorrection μ (M ^ n)
  have ha0 (n : ℕ) : 0 ≤ a n :=
    (survivalCorrection_bounds μ hm (pow_nonneg hM0.le _) (pow_le_one₀ hM0.le hM1.le)).1
  have hanti : Antitone a := by
    intro m n hmn
    exact survivalCorrection_monotoneOn μ hm
      ⟨pow_nonneg hM0.le _, pow_le_one₀ hM0.le hM1.le⟩
      ⟨pow_nonneg hM0.le _, pow_le_one₀ hM0.le hM1.le⟩
      (pow_le_pow_of_le_one hM0.le hM1.le hmn)
  have hupper (n : ℕ) : survivalCorrection μ (heightTail μ n).toReal ≤ a n := by
    apply survivalCorrection_monotoneOn μ hm
      ⟨ENNReal.toReal_nonneg, (ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by simpa using heightTail_le_one μ n))⟩
      ⟨pow_nonneg hM0.le _, pow_le_one₀ hM0.le hM1.le⟩
    exact (survival_geometric_bounds μ hm0 hm1).1 n
  have hmain : Summable (fun n : ℕ => survivalCorrection μ (heightTail μ n).toReal) ↔
      Summable a := by
    constructor
    · intro hs
      have heta0 : 0 < M - M ^ 2 := by dsimp [M]; nlinarith
      have hetaM : M - M ^ 2 < M := by nlinarith
      have hlower := (survival_geometric_bounds μ hm0 hm1).2 (M - M ^ 2) heta0 hetaM
      have hlower' : ∀ᶠ n : ℕ in atTop, (M ^ 2) ^ n ≤ (heightTail μ n).toReal := by
        simpa only [M, sub_sub_cancel] using hlower
      have hsample : Summable (fun n : ℕ => a (2 * n)) := by
        apply hs.of_norm_bounded_eventually
        filter_upwards [Nat.cofinite_eq_atTop ▸ hlower'] with n hn
        have hpow : M ^ (2 * n) ≤ (heightTail μ n).toReal := by
          simpa only [pow_mul, pow_two] using hn
        have hle := survivalCorrection_monotoneOn μ hm
          ⟨pow_nonneg hM0.le _, pow_le_one₀ hM0.le hM1.le⟩
          ⟨ENNReal.toReal_nonneg, (ENNReal.toReal_le_of_le_ofReal zero_le_one
            (by simpa using heightTail_le_one μ n))⟩ hpow
        rw [Real.norm_eq_abs, abs_of_nonneg (ha0 (2 * n))]
        simpa only [a, pow_mul, pow_two] using hle
      exact summable_of_summable_mul_of_antitone hanti ha0 (by omega : 0 < 2) hsample
    · intro hs
      exact hs.of_nonneg_of_le
        (fun n => (survivalCorrection_bounds μ hm ENNReal.toReal_nonneg
          (ENNReal.toReal_le_of_le_ofReal zero_le_one
            (by simpa using heightTail_le_one μ n))).1) hupper
  have hgeom : Summable a ↔ Summable (fun n : ℕ => survivalCorrection μ ((1 / 2 : ℝ) ^ n)) := by
    apply summable_geometric_comp_iff hM0 hM1 (by norm_num) (by norm_num)
    · exact survivalCorrection_monotoneOn μ hm
    · intro q hq
      exact (survivalCorrection_bounds μ hm hq.1 hq.2).1
  exact hmain.trans (hgeom.trans (summable_survivalCorrection_half_iff_mass_mul_log μ hm))

/-- For explicit extended-real `0<mean<1`, normalized survival decreases with generation. -/
theorem survival_div_mean_pow_antitone (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : 0 < offspringMean μ) (hm1 : offspringMean μ < 1) :
    Antitone (fun n : ℕ => (heightTail μ n).toReal / (offspringMean μ).toReal ^ n) := by
  have hm : offspringMean μ ≠ ∞ := ne_top_of_lt (hm1.trans ENNReal.one_lt_top)
  have hM0 : 0 < (offspringMean μ).toReal := ENNReal.toReal_pos hm0.ne' hm
  simp_rw [survival_div_mean_pow_eq_prod μ hm0 hm1]
  apply antitone_prod_one_sub
  · intro n
    exact div_nonneg (survivalCorrection_bounds μ hm ENNReal.toReal_nonneg
      (ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by simpa using heightTail_le_one μ n))).1 hM0.le
  · intro n
    exact (div_lt_one hM0).mpr (survivalCorrection_lt_mean μ hm hm0
      ENNReal.toReal_nonneg (ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by simpa using heightTail_le_one μ n)))

/-- The nonnegative antitone normalized survival sequence converges to its real infimum. -/
theorem survival_div_mean_pow_tendsto_ciInf (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : 0 < offspringMean μ) (hm1 : offspringMean μ < 1) :
    Tendsto (fun n : ℕ => (heightTail μ n).toReal / (offspringMean μ).toReal ^ n)
      atTop (𝓝 (⨅ n : ℕ, (heightTail μ n).toReal / (offspringMean μ).toReal ^ n)) := by
  let u : ℕ → ℝ := fun n => (heightTail μ n).toReal / (offspringMean μ).toReal ^ n
  have hanti : Antitone u := survival_div_mean_pow_antitone μ hm0 hm1
  have hbdd : BddBelow (Set.range u) := ⟨0, by
    rintro _ ⟨n, rfl⟩
    exact div_nonneg ENNReal.toReal_nonneg (pow_nonneg ENNReal.toReal_nonneg _)⟩
  exact tendsto_atTop_ciInf hanti hbdd

/-- Heathcote–Seneta–Vere-Jones: normalized survival has a positive finite real limit exactly
when the `k log k` offspring moment is finite. -/
theorem survival_div_mean_pow_tendsto_pos_iff (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : 0 < offspringMean μ) (hm1 : offspringMean μ < 1) : (∃ c : ℝ, 0 < c ∧ Tendsto
        (fun n : ℕ => (heightTail μ n).toReal / (offspringMean μ).toReal ^ n) atTop (𝓝 c)) ↔
      Summable (fun k : ℕ => (k : ℝ) * Real.log k * (μ {k}).toReal) := by
  have hm : offspringMean μ ≠ ∞ := ne_top_of_lt (hm1.trans ENNReal.one_lt_top)
  have hM0 : 0 < (offspringMean μ).toReal := ENNReal.toReal_pos hm0.ne' hm
  simp_rw [survival_div_mean_pow_eq_prod μ hm0 hm1]
  have hx0 (n : ℕ) : 0 ≤ survivalCorrection μ (heightTail μ n).toReal /
      (offspringMean μ).toReal :=
    div_nonneg (survivalCorrection_bounds μ hm ENNReal.toReal_nonneg
      (ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by simpa using heightTail_le_one μ n))).1 hM0.le
  have hx1 (n : ℕ) : survivalCorrection μ (heightTail μ n).toReal /
      (offspringMean μ).toReal < 1 :=
    (div_lt_one hM0).mpr (survivalCorrection_lt_mean μ hm hm0
      ENNReal.toReal_nonneg (ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by simpa using heightTail_le_one μ n)))
  rw [exists_pos_tendsto_prod_one_sub_iff_summable hx0 hx1]
  have hdiv : Summable (fun n : ℕ => survivalCorrection μ (heightTail μ n).toReal /
      (offspringMean μ).toReal) ↔
      Summable (fun n : ℕ => survivalCorrection μ (heightTail μ n).toReal) :=
    summable_div_const_iff hM0.ne'
  exact hdiv.trans (summable_survivalCorrection_survival_iff μ hm0 hm1)

/-- If the `k log k` offspring moment is infinite, normalized survival tends to zero. -/
theorem survival_div_mean_pow_tendsto_zero (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : 0 < offspringMean μ) (hm1 : offspringMean μ < 1)
    (h : ¬ Summable (fun k : ℕ => (k : ℝ) * Real.log k * (μ {k}).toReal)) :
    Tendsto (fun n : ℕ => (heightTail μ n).toReal / (offspringMean μ).toReal ^ n) atTop (𝓝 0) := by
  let u : ℕ → ℝ := fun n => (heightTail μ n).toReal / (offspringMean μ).toReal ^ n
  have hanti : Antitone u := survival_div_mean_pow_antitone μ hm0 hm1
  have hu0 (n : ℕ) : 0 ≤ u n := by
    exact div_nonneg ENNReal.toReal_nonneg (pow_nonneg ENNReal.toReal_nonneg _)
  have hbdd : BddBelow (Set.range u) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hu0 n⟩
  have hlim : Tendsto u atTop (𝓝 (⨅ n, u n)) := tendsto_atTop_ciInf hanti hbdd
  have hc0 : 0 ≤ ⨅ n, u n := ge_of_tendsto hlim (Eventually.of_forall hu0)
  have hc : (⨅ n, u n) = 0 := by
    apply le_antisymm _ hc0
    by_contra hn
    have hcpos : 0 < ⨅ n, u n := lt_of_not_ge hn
    have hmass := (survival_div_mean_pow_tendsto_pos_iff μ hm0 hm1).mp
      ⟨⨅ n, u n, hcpos, hlim⟩
    exact h hmass
  simpa only [u, hc] using hlim

/-- Real-mean consumer form of the positive-limit criterion, with explicit `0<m<1`. -/
theorem survival_div_mean_pow_tendsto_pos_iff_real (μ : Measure ℕ) [IsProbabilityMeasure μ] (m : ℝ)
    (hm : (offspringMean μ).toReal = m) (hm0 : 0 < m) (hm1 : m < 1) : (∃ c : ℝ, 0 < c ∧ Tendsto
        (fun n : ℕ => (heightTail μ n).toReal / m ^ n) atTop (𝓝 c)) ↔
      Summable (fun k : ℕ => (k : ℝ) * Real.log k * (μ {k}).toReal) := by
  subst m
  have hfin : offspringMean μ ≠ ∞ := by
    intro htop
    simp [htop] at hm0
  have hm0' : 0 < offspringMean μ := (ENNReal.toReal_pos_iff.mp hm0).1
  have hm1' : offspringMean μ < 1 :=
    (ENNReal.toReal_lt_toReal hfin ENNReal.one_ne_top).mp (by simpa using hm1)
  exact survival_div_mean_pow_tendsto_pos_iff μ hm0' hm1'

/-- Identified-infimum real-mean form of the positive-limit criterion. -/
theorem survival_div_mean_pow_ciInf_pos_iff_real (μ : Measure ℕ) [IsProbabilityMeasure μ] (m : ℝ)
    (hm : (offspringMean μ).toReal = m) (hm0 : 0 < m) (hm1 : m < 1) :
    0 < (⨅ n : ℕ, (heightTail μ n).toReal / m ^ n) ↔
      Summable (fun k : ℕ => (k : ℝ) * Real.log k * (μ {k}).toReal) := by
  subst m
  have hfin : offspringMean μ ≠ ∞ := by
    intro htop
    simp [htop] at hm0
  have hm0' : 0 < offspringMean μ := (ENNReal.toReal_pos_iff.mp hm0).1
  have hm1' : offspringMean μ < 1 :=
    (ENNReal.toReal_lt_toReal hfin ENNReal.one_ne_top).mp (by simpa using hm1)
  let u : ℕ → ℝ := fun n => (heightTail μ n).toReal / (offspringMean μ).toReal ^ n
  have hlim : Tendsto u atTop (𝓝 (⨅ n, u n)) := by
    simpa only [u] using survival_div_mean_pow_tendsto_ciInf μ hm0' hm1'
  constructor
  · intro hpos
    apply (survival_div_mean_pow_tendsto_pos_iff_real μ _ rfl hm0 hm1).mp
    exact ⟨⨅ n, u n, hpos, hlim⟩
  · intro hs
    obtain ⟨c, hc, hcu⟩ :=
      (survival_div_mean_pow_tendsto_pos_iff_real μ _ rfl hm0 hm1).mpr hs
    have heq : c = ⨅ n, u n := tendsto_nhds_unique hcu hlim
    rwa [← heq]

/-- Real-mean consumer form of the zero-limit alternative, with explicit `0<m<1`. -/
theorem survival_div_mean_pow_tendsto_zero_real (μ : Measure ℕ) [IsProbabilityMeasure μ] (m : ℝ)
    (hm : (offspringMean μ).toReal = m) (hm0 : 0 < m) (hm1 : m < 1)
    (h : ¬ Summable (fun k : ℕ => (k : ℝ) * Real.log k * (μ {k}).toReal)) :
    Tendsto (fun n : ℕ => (heightTail μ n).toReal / m ^ n) atTop (𝓝 0) := by
  subst m
  have hfin : offspringMean μ ≠ ∞ := by
    intro htop
    simp [htop] at hm0
  have hm0' : 0 < offspringMean μ := (ENNReal.toReal_pos_iff.mp hm0).1
  have hm1' : offspringMean μ < 1 :=
    (ENNReal.toReal_lt_toReal hfin ENNReal.one_ne_top).mp (by simpa using hm1)
  exact survival_div_mean_pow_tendsto_zero μ hm0' hm1' h

/-- The logarithmic-moment summand vanishes at offspring count zero. -/
theorem offspringLogMoment_term_zero (μ : Measure ℕ) :
    ((0 : ℕ) : ℝ) * Real.log ((0 : ℕ) : ℝ) * (μ {0}).toReal = 0 := by simp

/-- The logarithmic-moment summand vanishes at offspring count one. -/
theorem offspringLogMoment_term_one (μ : Measure ℕ) :
    ((1 : ℕ) : ℝ) * Real.log ((1 : ℕ) : ℝ) * (μ {1}).toReal = 0 := by simp

/-- For a finite measure, finiteness of the nonnegative extended-real logarithmic moment is
equivalent to real summability (finiteness is needed: `toReal ∞ = 0`). -/
theorem ennreal_offspringLogMoment_ne_top_iff_summable (μ : Measure ℕ) [IsFiniteMeasure μ] :
    (∑' k : ℕ, ENNReal.ofReal ((k : ℝ) * Real.log k) * μ {k}) ≠ ∞ ↔
      Summable (fun k : ℕ => (k : ℝ) * Real.log k * (μ {k}).toReal) := by
  let f : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal ((k : ℝ) * Real.log k) * μ {k}
  have hnonneg (k : ℕ) : 0 ≤ (k : ℝ) * Real.log k :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg k)
  have hreal (k : ℕ) : (f k).toReal = (k : ℝ) * Real.log k * (μ {k}).toReal := by
    change (ENNReal.ofReal ((k : ℝ) * Real.log k) * μ {k}).toReal = _
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hnonneg k)]
  constructor
  · intro htop
    have hs := ENNReal.summable_toReal htop
    exact hs.congr (fun k => hreal k)
  · intro hs
    have heq : (fun k : ℕ => f k) = fun k : ℕ => ENNReal.ofReal
        ((k : ℝ) * Real.log k * (μ {k}).toReal) := by
      funext k
      change ENNReal.ofReal ((k : ℝ) * Real.log k) * μ ({k} : Set ℕ) = _
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ {k}), ← ENNReal.ofReal_mul (hnonneg k),
        ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    rw [heq]
    exact hs.tsum_ofReal_ne_top

/-- Since the zero and one offspring terms vanish by the two lemmas above, `k log k` summability
is unchanged by starting the series at `k+2`. -/
theorem summable_offspringLogMoment_iff_add_two (μ : Measure ℕ) :
    Summable (fun k : ℕ => (k : ℝ) * Real.log k * (μ {k}).toReal) ↔
      Summable (fun k : ℕ => ((k + 2 : ℕ) : ℝ) * Real.log ((k + 2 : ℕ) : ℝ) *
        (μ {k + 2}).toReal) := by
  let f : ℕ → ℝ := fun k => (k : ℝ) * Real.log k * (μ {k}).toReal
  change Summable f ↔ Summable (fun k => f (k + 2))
  exact (summable_nat_add_iff 2).symm

end BGW.LocallyFinite
