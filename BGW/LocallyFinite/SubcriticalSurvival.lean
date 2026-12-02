/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.SurvivalBridges
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Subcritical survival ratios and geometric bounds

For a positive-mean subcritical offspring law, the finite-mean secant representation of the
real generating function proves convergence of successive height-tail ratios to the mean.
Geometric comparison then gives two-sided exponential bounds and the logarithmic survival rate.
Provenance: donor `arXiv-2503.07530v2`.
Revision: `a406f0387164ec7ce22108a97aa634c129b6b8c8`.
Sources:
`SubcriticalCauchy/BienaymeSurvivalRatio.lean`.
`SubcriticalCauchy/SurvivalBounds.lean`.
`SubcriticalCauchy/SurvivalLog.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal MeasureTheory

namespace BGW.LocallyFinite

/-- An upper multiplicative recurrence with initial value one gives an upper geometric bound. -/
theorem geometric_upper_bound {q : ℕ → ℝ} {m : ℝ}
    (hm : 0 ≤ m) (hzero : q 0 = 1)
    (hstep : ∀ n, q (n + 1) ≤ m * q n) (n : ℕ) :
    q n ≤ m ^ n := by
  simpa only [hzero, mul_one] using le_geom hm n (fun k _ => hstep k)

/-- If a positive sequence has successive ratio tending to `m`, every positive geometric rate
strictly below `m` is eventually a lower bound. -/
theorem eventually_pow_le_of_ratio {q : ℕ → ℝ} {m r : ℝ}
    (hq : ∀ n, 0 < q n) (hr : 0 < r) (hrm : r < m)
    (hratio : Tendsto (fun n => q (n + 1) / q n) atTop (𝓝 m)) :
    ∀ᶠ n in atTop, r ^ n ≤ q n := by
  obtain ⟨s, hrs, hsm⟩ := exists_between hrm
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hratio.eventually_const_le hsm)
  have hnormalized : Tendsto (fun n => q n / r ^ n) atTop atTop := by
    apply (tendsto_add_atTop_iff_nat N).1
    apply tendsto_atTop_of_geom_le
      (c := s / r) (div_pos (hq (0 + N)) (pow_pos hr (0 + N)))
      ((one_lt_div hr).2 hrs)
    intro n
    have hindex : n + 1 + N = n + N + 1 := by
      simp only [Nat.add_assoc, Nat.add_comm 1 N]
    have hstep : s * q (n + N) ≤ q (n + N + 1) :=
      (le_div_iff₀ (hq (n + N))).1 (hN (n + N) (Nat.le_add_left N n))
    rw [div_mul_div_comm, hindex, pow_succ']
    exact div_le_div_of_nonneg_right hstep (mul_nonneg hr.le (pow_nonneg hr.le _))
  filter_upwards [hnormalized.eventually_ge_atTop 1] with n hn
  exact (one_le_div (pow_pos hr n)).1 hn

/-- Deterministic two-sided geometric bounds from positivity, an upper recurrence and the ratio
limit; no subcriticality is needed for this implication. -/
theorem geometric_bounds_of_ratio {q : ℕ → ℝ} {m : ℝ}
    (hm : 0 < m) (hq : ∀ n, 0 < q n) (hzero : q 0 = 1)
    (hstep : ∀ n, q (n + 1) ≤ m * q n)
    (hratio : Tendsto (fun n => q (n + 1) / q n) atTop (𝓝 m)) :
    (∀ n, q n ≤ m ^ n) ∧
      ∀ η : ℝ, 0 < η → η < m →
        ∀ᶠ n in atTop, (m - η) ^ n ≤ q n := by
  refine ⟨geometric_upper_bound hm.le hzero hstep, ?_⟩
  intro η hη hηm
  exact eventually_pow_le_of_ratio hq (sub_pos.mpr hηm) (sub_lt_self m hη) hratio

/-- A nonnegative sequence bounded by a subcritical geometric sequence tends to zero. -/
theorem tendsto_zero_of_geometric_upper_bound {q : ℕ → ℝ} {m : ℝ}
    (hm : 0 ≤ m) (hm1 : m < 1) (hq : ∀ n, 0 ≤ q n)
    (hbound : ∀ n, q n ≤ m ^ n) : Tendsto q atTop (𝓝 0) := by
  exact squeeze_zero hq hbound (tendsto_pow_atTop_nhds_zero_of_lt_one hm hm1)

/-- Subcriticality forces the real height tail to zero. -/
theorem survival_toReal_tendsto_zero (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm : offspringMean μ < 1) :
    Tendsto (fun n => (heightTail μ n).toReal) atTop (𝓝 0) := by
  have hfin : offspringMean μ ≠ ∞ := ne_top_of_lt (hm.trans ENNReal.one_lt_top)
  apply tendsto_zero_of_geometric_upper_bound ENNReal.toReal_nonneg
    ((ENNReal.toReal_lt_toReal hfin ENNReal.one_ne_top).mpr hm)
    (fun _ => ENNReal.toReal_nonneg)
  intro n
  simpa only [ENNReal.toReal_pow] using
    ENNReal.toReal_mono (ENNReal.pow_ne_top hfin) (survival_le_mean_pow μ n)

/-- The finite-geometric-sum representation of the PGF's secant slope at one. The `tsum` default
is zero when this defining series is nonsummable; this can occur, for example, for an infinite
offspring mean, but nonsummability is the precise condition for the default. -/
noncomputable def offspringSlope (μ : Measure ℕ) (q : ℝ) : ℝ :=
  ∑' k : ℕ, (μ {k}).toReal * ∑ j ∈ Finset.range k, (1 - q) ^ j

/-- Each secant-slope summand is nonnegative and bounded by the corresponding mean summand. -/
theorem offspringSlope_term_bounds (μ : Measure ℕ) (q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : ℕ) :
    0 ≤ (μ {k}).toReal * ∑ j ∈ Finset.range k, (1 - q) ^ j ∧
      (μ {k}).toReal * ∑ j ∈ Finset.range k, (1 - q) ^ j ≤
        (μ {k}).toReal * k := by
  constructor
  · exact mul_nonneg ENNReal.toReal_nonneg
      (Finset.sum_nonneg fun j _ => pow_nonneg (sub_nonneg.mpr hq1) j)
  · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    calc
      ∑ j ∈ Finset.range k, (1 - q) ^ j ≤ ∑ _j ∈ Finset.range k, (1 : ℝ) :=
        Finset.sum_le_sum (fun j _ => pow_le_one₀ (by linarith) (by linarith))
      _ = k := by simp

/-- Finite mean makes the secant-slope series summable at every `q ∈ [0,1]`. -/
theorem summable_offspringSlope (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm : offspringMean μ ≠ ∞) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Summable (fun k : ℕ => (μ {k}).toReal * ∑ j ∈ Finset.range k, (1 - q) ^ j) := by
  exact (summable_offspringMean μ hm).of_nonneg_of_le
    (fun k => (offspringSlope_term_bounds μ q hq0 hq1 k).1)
    (fun k => (offspringSlope_term_bounds μ q hq0 hq1 k).2)

/-- Exact PGF secant identity `q * slope(q) = 1 - pgfReal(1-q)`. -/
theorem mul_offspringSlope (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm : offspringMean μ ≠ ∞) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    q * offspringSlope μ q = 1 - pgfReal μ (1 - q) := by
  have hp := summable_pgfReal μ 1 (by norm_num) le_rfl
  have hp' : Summable (fun k : ℕ => (μ {k}).toReal) := by simpa using hp
  have hpsum : ∑' k : ℕ, (μ {k}).toReal = 1 := by
    have h := congrArg ENNReal.toReal (BGW.tsum_measure_singleton μ)
    simpa only [ENNReal.tsum_toReal_eq (fun k => measure_ne_top μ {k}),
      ENNReal.toReal_one] using h
  rw [offspringSlope, ← (summable_offspringSlope μ hm q hq0 hq1).tsum_mul_left,
    pgfReal_eq_tsum μ _ (by linarith)]
  rw [show 1 - (∑' k : ℕ, (μ {k}).toReal * (1 - q) ^ k) =
      (∑' k : ℕ, (μ {k}).toReal) - (∑' k : ℕ, (μ {k}).toReal * (1 - q) ^ k) by rw [hpsum],
    ← hp'.tsum_sub (summable_pgfReal μ (1 - q) (by linarith) (by linarith))]
  apply tsum_congr
  intro k
  have hgeom := geom_sum_mul_neg (1 - q) k
  simp only [sub_sub_cancel] at hgeom
  calc
    q * ((μ {k}).toReal * ∑ j ∈ Finset.range k, (1 - q) ^ j) =
        (μ {k}).toReal * ((∑ j ∈ Finset.range k, (1 - q) ^ j) * q) := by ring
    _ = _ := by rw [hgeom]; ring

/-- Along a sequence in `[0,1]` tending to zero, PGF secant slopes tend to the real offspring
mean, using finite-mean dominated convergence. -/
theorem offspringSlope_tendsto (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm : offspringMean μ ≠ ∞) {q : ℕ → ℝ}
    (hq0 : ∀ n, 0 ≤ q n) (hq1 : ∀ n, q n ≤ 1)
    (hq : Tendsto q atTop (𝓝 0)) :
    Tendsto (fun n => offspringSlope μ (q n)) atTop (𝓝 (offspringMean μ).toReal) := by
  rw [offspringMean_eq_tsum]
  apply tendsto_tsum_of_dominated_convergence (summable_offspringMean μ hm)
  · intro k
    have hsum : Tendsto (fun n => ∑ j ∈ Finset.range k, (1 - q n) ^ j)
        atTop (𝓝 (∑ _j ∈ Finset.range k, (1 : ℝ))) := by
      apply tendsto_finsetSum
      intro j _
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hq).pow j
    simpa using tendsto_const_nhds.mul hsum
  · exact Filter.Eventually.of_forall (fun n k => by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (offspringSlope_term_bounds μ (q n) (hq0 n) (hq1 n) k).1]
      exact (offspringSlope_term_bounds μ (q n) (hq0 n) (hq1 n) k).2)

/-- Successive height-tail ratios tend to the positive subcritical mean. It is stated for the
height tail `heightTail`. -/
theorem survival_ratio_tendsto (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : 0 < offspringMean μ) (hm1 : offspringMean μ < 1) :
    Tendsto (fun n => (heightTail μ (n + 1)).toReal / (heightTail μ n).toReal)
      atTop (𝓝 (offspringMean μ).toReal) := by
  have hm : offspringMean μ ≠ ∞ := ne_top_of_lt (hm1.trans ENNReal.one_lt_top)
  have heq (n : ℕ) : (heightTail μ (n + 1)).toReal / (heightTail μ n).toReal =
      offspringSlope μ (heightTail μ n).toReal := by
    rw [heightTail_toReal_succ, ← mul_offspringSlope μ hm _ ENNReal.toReal_nonneg
      (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using heightTail_le_one μ n))]
    exact mul_div_cancel_left₀ _ (heightTail_toReal_pos μ hm0 n).ne'
  simp_rw [heq]
  exact offspringSlope_tendsto μ hm (fun _ => ENNReal.toReal_nonneg)
    (fun n => ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa using heightTail_le_one μ n)) (survival_toReal_tendsto_zero μ hm1)

/-- Two-sided subcritical geometric bounds. The global upper bound uses the mean; every lower rate
`m - η` with `0 < η < m` is eventually valid.

The strict positivity hypothesis `0 < η` preserves the correction to the lower bound
from the Subcritical Cauchy development for arXiv:2503.07530. -/
theorem survival_geometric_bounds (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : 0 < offspringMean μ) (hm1 : offspringMean μ < 1) :
    (∀ n, (heightTail μ n).toReal ≤ (offspringMean μ).toReal ^ n) ∧
      ∀ η : ℝ, 0 < η → η < (offspringMean μ).toReal →
        ∀ᶠ n in atTop,
          ((offspringMean μ).toReal - η) ^ n ≤ (heightTail μ n).toReal := by
  have hm : offspringMean μ ≠ ∞ := ne_top_of_lt (hm1.trans ENNReal.one_lt_top)
  constructor
  · intro n
    simpa only [ENNReal.toReal_pow] using
      ENNReal.toReal_mono (ENNReal.pow_ne_top hm) (survival_le_mean_pow μ n)
  · intro η hη hηm
    exact eventually_pow_le_of_ratio (heightTail_toReal_pos μ hm0)
      (sub_pos.mpr hηm) (sub_lt_self _ hη) (survival_ratio_tendsto μ hm0 hm1)

/-- Converging successive differences give the corresponding linear growth rate. -/
private theorem tendsto_div_nat_of_tendsto_sub {u : ℕ → ℝ} {l : ℝ}
    (h : Tendsto (fun n => u (n + 1) - u n) atTop (𝓝 l)) :
    Tendsto (fun n => u n / (n : ℝ)) atTop (𝓝 l) := by
  have hbase : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * u 0) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_comm] using
      tendsto_const_div_atTop_nhds_zero_nat (u 0)
  simpa only [Finset.sum_range_sub, mul_sub, sub_add_cancel, add_zero,
    div_eq_mul_inv, mul_comm] using h.cesaro.add hbase

/-- A positive limiting successive ratio determines logarithmic growth. -/
private theorem tendsto_log_div_nat_of_ratio {q : ℕ → ℝ} {m : ℝ}
    (hq : ∀ n, 0 < q n) (hm : 0 < m)
    (hratio : Tendsto (fun n => q (n + 1) / q n) atTop (𝓝 m)) :
    Tendsto (fun n => Real.log (q n) / (n : ℝ)) atTop (𝓝 (Real.log m)) := by
  apply tendsto_div_nat_of_tendsto_sub
  have h := hratio.log hm.ne'
  exact h.congr' (Eventually.of_forall fun n =>
    Real.log_div (hq (n + 1)).ne' (hq n).ne')

/-- The logarithmic exponential rate of subcritical survival is the logarithm of the mean. -/
theorem survival_log_div_nat_tendsto (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : 0 < offspringMean μ) (hm1 : offspringMean μ < 1) :
    Tendsto (fun n => Real.log (heightTail μ n).toReal / (n : ℝ)) atTop
      (𝓝 (Real.log (offspringMean μ).toReal)) := by
  exact tendsto_log_div_nat_of_ratio (heightTail_toReal_pos μ hm0)
    (ENNReal.toReal_pos hm0.ne' (ne_top_of_lt (hm1.trans ENNReal.one_lt_top)))
    (survival_ratio_tendsto μ hm0 hm1)

end BGW.LocallyFinite
