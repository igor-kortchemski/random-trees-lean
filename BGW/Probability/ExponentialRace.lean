/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Finite independent exponential races

This module proves the exponential-tail and two-clock formulas, defines the earliest clock in a
finite family, and identifies its exact summed-rate exponential law.

## Provenance

The declarations below are verbatim ports from the formalization accompanying
[BellinBlancRenaudieKammererKortchemski2023]:
`expMeasure_Ioi_of_nonneg`, `measurable_exponentialPDF`, `exponentialPDF_mul_tail`,
`lintegral_exponential_tail`, `exponential_race_left`, `exponential_race_right`,
`expMeasure_Ioi_of_neg`, `independent_exponential_all_later`, `earliestClock`,
`measurable_earliestClock`, and `earliestClock_law`.
-/

@[expose] public section

namespace BGW.Probability

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- For a positive exponential rate and nonnegative `x`, the upper-tail mass is
`exp (-(r*x))`. Helper lemma. -/
theorem expMeasure_Ioi_of_nonneg {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    expMeasure r (Ioi x) = ENNReal.ofReal (Real.exp (-(r * x))) := by
  have := isProbabilityMeasure_expMeasure hr
  have hsub : 0 ≤ 1 - Real.exp (-(r * x)) := by
    apply sub_nonneg.mpr
    apply Real.exp_le_one_iff.mpr
    nlinarith
  rw [← compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ,
    ← ofReal_cdf, cdf_expMeasure_eq hr, ite_eq_left hx,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hsub]
  congr 1
  ring

/-- The extended-nonnegative exponential density is measurable for every real rate parameter. -/
theorem measurable_exponentialPDF (r : ℝ) : Measurable (exponentialPDF r) := by
  exact (measurable_exponentialPDFReal r).ennreal_ofReal

/-- Multiplying an exponential density by another exponential clock's upper tail gives the
expected race weight times the density at the summed rate. Helper lemma. -/
theorem exponentialPDF_mul_tail {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    exponentialPDF a x * expMeasure b (Ioi x) =
      ENNReal.ofReal (a / (a + b)) * exponentialPDF (a + b) x := by
  by_cases hx : 0 ≤ x
  · rw [exponentialPDF_of_nonneg hx, expMeasure_Ioi_of_nonneg hb hx,
      exponentialPDF_of_nonneg hx,
      ← ENNReal.ofReal_mul (mul_nonneg ha.le (Real.exp_pos _).le),
      ← ENNReal.ofReal_mul (div_nonneg ha.le (by positivity))]
    congr 1
    have hab : a + b ≠ 0 := by positivity
    rw [show -((a + b) * x) = -(a * x) + -(b * x) by ring, Real.exp_add]
    field_simp [hab]
  · have hn : x < 0 := by linarith
    rw [exponentialPDF_of_neg hn, exponentialPDF_of_neg hn, zero_mul, mul_zero]

/-- Integrating one exponential clock's upper tail against another exponential law gives the
first clock's exact probability of winning the two-clock race. Helper lemma.
-/
theorem lintegral_exponential_tail {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫⁻ x, expMeasure b (Ioi x) ∂expMeasure a = ENNReal.ofReal (a / (a + b)) := by
  have := isProbabilityMeasure_expMeasure hb
  have hg : Measurable (fun x : ℝ => expMeasure b (Ioi x)) :=
    measurable_measure_prodMk_left (measurableSet_lt measurable_fst measurable_snd)
  change ∫⁻ x, expMeasure b (Ioi x) ∂volume.withDensity (exponentialPDF a) = _
  rw [lintegral_withDensity_eq_lintegral_mul volume (measurable_exponentialPDF a) hg]
  simp only [Pi.mul_apply, exponentialPDF_mul_tail ha hb]
  rw [lintegral_const_mul _ (measurable_exponentialPDF (a + b)),
    lintegral_exponentialPDF_eq_one (by positivity), mul_one]

/-- In the product of two exponential laws with positive rates, the first clock wins with
probability `a/(a+b)`. Helper lemma. -/
theorem exponential_race_left {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ((expMeasure a).prod (expMeasure b)) {z | z.1 < z.2} =
      ENNReal.ofReal (a / (a + b)) := by
  have := isProbabilityMeasure_expMeasure hb
  rw [Measure.prod_apply (measurableSet_lt measurable_fst measurable_snd)]
  exact lintegral_exponential_tail ha hb

/-- In the product of two exponential laws with positive rates, the second clock wins with
probability `b/(a+b)`. Helper lemma. -/
theorem exponential_race_right {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ((expMeasure a).prod (expMeasure b)) {z | z.2 < z.1} =
      ENNReal.ofReal (b / (a + b)) := by
  have := isProbabilityMeasure_expMeasure ha
  have := isProbabilityMeasure_expMeasure hb
  rw [Measure.prod_apply_symm (measurableSet_lt measurable_snd measurable_fst)]
  change (∫⁻ y, expMeasure a (Ioi y) ∂expMeasure b) = _
  simpa only [add_comm] using lintegral_exponential_tail hb ha

/-- For a positive exponential rate and negative `x`, the upper tail above `x` has full mass.
Helper lemma. -/
theorem expMeasure_Ioi_of_neg {r x : ℝ} (hr : 0 < r) (hx : x < 0) :
    expMeasure r (Ioi x) = 1 := by
  have := isProbabilityMeasure_expMeasure hr
  rw [← compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ,
    ← ofReal_cdf, cdf_expMeasure_eq hr, ite_eq_right (not_le_of_gt hx)]
  simp

/-- For independent positive-rate exponential clocks and `x ≥ 0`, the probability that every
clock exceeds `x` is `exp (-((∑ i, rate i)*x))`. Helper lemma. -/
theorem independent_exponential_all_later {ι : Type*} [Fintype ι]
    (rate : ι → ℝ) (hr : ∀ i, 0 < rate i) (x : ℝ) (hx : 0 ≤ x) :
    (Measure.pi (fun i => expMeasure (rate i))) {t | ∀ i, x < t i} =
      ENNReal.ofReal (Real.exp (-((∑ i, rate i) * x))) := by
  have : ∀ i, IsProbabilityMeasure (expMeasure (rate i)) :=
    fun i => isProbabilityMeasure_expMeasure (hr i)
  have he : {t : ι → ℝ | ∀ i, x < t i} = Set.pi Set.univ (fun _ => Ioi x) := by
    ext t
    simp [Set.mem_pi]
  rw [he, Measure.pi_pi]
  simp_rw [expMeasure_Ioi_of_nonneg (hr _) hx]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le),
    ← Real.exp_sum]
  congr 2
  rw [Finset.sum_neg_distrib, ← Finset.sum_mul]

/-- The earliest time in a nonempty finite family of real-valued clocks. -/
noncomputable def earliestClock {ι : Type*} [Fintype ι] [Nonempty ι]
    (t : ι → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty t

/-- The earliest-clock functional is measurable on the product measurable space. -/
theorem measurable_earliestClock {ι : Type*} [Fintype ι] [Nonempty ι] :
    Measurable (earliestClock : (ι → ℝ) → ℝ) := by
  apply measurable_of_Ioi
  intro x
  have he : earliestClock ⁻¹' Ioi x = ⋂ i : ι, {t : ι → ℝ | x < t i} := by
    ext t
    simp [earliestClock, Finset.lt_inf'_iff]
  rw [he]
  exact MeasurableSet.iInter
    (fun i => measurableSet_lt measurable_const (measurable_pi_apply i))

/-- The minimum of independent positive-rate exponential clocks has the exponential law whose
rate is the sum of the individual rates. This is an equality of actual measures. -/
theorem earliestClock_law {ι : Type*} [Fintype ι] [Nonempty ι]
    (rate : ι → ℝ) (hr : ∀ i, 0 < rate i) :
    (Measure.pi (fun i => expMeasure (rate i))).map earliestClock =
      expMeasure (∑ i, rate i) := by
  have : ∀ i, IsProbabilityMeasure (expMeasure (rate i)) :=
    fun i => isProbabilityMeasure_expMeasure (hr i)
  have hsum : 0 < ∑ i, rate i := Finset.sum_pos (fun i _ => hr i) Finset.univ_nonempty
  have := isProbabilityMeasure_expMeasure hsum
  have htail : ∀ x : ℝ,
      ((Measure.pi (fun i => expMeasure (rate i))).map earliestClock) (Ioi x) =
        expMeasure (∑ i, rate i) (Ioi x) := by
    intro x
    rw [Measure.map_apply measurable_earliestClock measurableSet_Ioi]
    have he : earliestClock ⁻¹' Ioi x = {t : ι → ℝ | ∀ i, x < t i} := by
      ext t
      simp [earliestClock, Finset.lt_inf'_iff]
    rw [he]
    by_cases hx : 0 ≤ x
    · rw [independent_exponential_all_later rate hr x hx, expMeasure_Ioi_of_nonneg hsum hx]
    · have hn : x < 0 := by linarith
      rw [expMeasure_Ioi_of_neg hsum hn]
      have hpi : {t : ι → ℝ | ∀ i, x < t i} = Set.pi Set.univ (fun _ => Ioi x) := by
        ext t
        simp [Set.mem_pi]
      rw [hpi, Measure.pi_pi]
      simp_rw [expMeasure_Ioi_of_neg (hr _) hn]
      simp
  apply Measure.eq_of_cdf
  ext x
  rw [cdf_eq_real, cdf_eq_real]
  apply congrArg ENNReal.toReal
  rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _),
    measure_compl measurableSet_Ioi (measure_ne_top _ _), measure_univ, measure_univ, htail]

/-- On a one-element index type `Fin 1`, the earliest time is the sole clock itself. -/
theorem earliestClock_fin_one (t : Fin 1 → ℝ) : earliestClock t = t 0 := by
  simp [earliestClock]

/-- For one positive-rate exponential clock indexed by `Fin 1`, the canonical finite-product law of
the sole evaluation is exactly its exponential law. -/
theorem independent_exponential_fin_one_law
    (rate : Fin 1 → ℝ) (hr : ∀ j, 0 < rate j) :
    (Measure.pi (fun j => expMeasure (rate j))).map (fun t => t 0) =
      expMeasure (rate 0) := by
  have : ∀ j, IsProbabilityMeasure (expMeasure (rate j)) :=
    fun j => isProbabilityMeasure_expMeasure (hr j)
  exact (measurePreserving_eval (fun j : Fin 1 => expMeasure (rate j)) 0).map_eq

/-- The minimum of one positive-rate exponential clock indexed by `Fin 1` has that clock's
exponential law under the canonical finite-product measure. -/
theorem earliestClock_fin_one_law
    (rate : Fin 1 → ℝ) (hr : ∀ j, 0 < rate j) :
    (Measure.pi (fun j : Fin 1 => expMeasure (rate j))).map earliestClock =
      expMeasure (rate 0) := by
  simpa using earliestClock_law rate hr

end BGW.Probability
